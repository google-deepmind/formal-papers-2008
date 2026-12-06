module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jakub Onufry Wojtaszczyk,
"The square negative correlation property for generalized Orlicz balls",
arXiv:0803.0433 (v1), https://arxiv.org/abs/0803.0433. Original paper copyright
(c) 2008 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_0803_0433.Defs

/-!
# General Four-Dimensional Cross-Section Formula for Coordinate Covariances

This module formalizes Section 2 (*The general formula*) of Jakub Onufry Wojtaszczyk's paper
*"The square negative correlation property for generalized Orlicz balls"* (`arXiv:0803.0433v1`),
expressing the covariance $\mathrm{cov}_{\mu_K}(f(X_i), g(X_j))$ of univariate functions of two
distinct coordinates ($i \ne j$) on a finite-volume body $K \subseteq \mathbb{R}^n$ as a
four-dimensional Lebesgue integral involving the $(n - 2)$-dimensional cross-section slice masses
$m(y, z) = \mathrm{vol}_{n-2}(\{w \mid \mathrm{embed}_{i,j}(y, z, w) \in K\})$:

- **Core general formula on $\mathbb{R}^4$**: both in expectation-difference form under $L^1$
  integrability (`Papers.arxiv_0803_0433.covariance_integral_sub_eq_inv_volume_sq_mul_integral`,
  `Papers.arxiv_0803_0433.covariance_integral_sub_eq_integral_crossSectionMass`) and in
  `ProbabilityTheory.covariance` form under $L^2(\mu_K)$ membership
  (`Papers.arxiv_0803_0433.covariance_comp_coord_eq_inv_volume_sq_mul_integral`,
  `Papers.arxiv_0803_0433.covariance_comp_coord_eq_integral_crossSectionMass`), together with full
  Bochner integrability of the four-dimensional symmetrized integrand
  (`Papers.arxiv_0803_0433.integrable_crossSectionMass_covIntegrand`).
- **Reduction to the positive cone for unconditional bodies and even functions**:
  for $1$-symmetric bodies $K$ and even functions $f, g$, coordinate sign invariance yields a
  factor of $16$ over $\{p \in \mathbb{R}^4 \mid 0 < \bar y < y \land 0 < \bar z < z\}$
  (`Papers.arxiv_0803_0433.covariance_comp_coord_eq_sixteen_div_volume_sq_mul_integral_pos`,
  `Papers.arxiv_0803_0433.covariance_comp_coord_eq_sixteen_mul_integral_pos`).
- **Sign and strict positivity criteria for monotone even functions**: without any external
  measurability or integrability assumptions on $f$ and $g$, log-submodularity or
  log-supermodularity of $m(y, z)$ on $0 < \bar y < y$, $0 < \bar z < z$ controls the sign of
  $\mathrm{cov}_{\mu_K}(f(X_i), g(X_j))$
  (`Papers.arxiv_0803_0433.covariance_comp_coord_nonpos_of_isUnconditional`,
  `Papers.arxiv_0803_0433.covariance_comp_coord_nonpos_of_crossSectionMass_le`,
  `Papers.arxiv_0803_0433.covariance_comp_coord_nonneg_of_isUnconditional`,
  `Papers.arxiv_0803_0433.covariance_comp_coord_nonneg_of_crossSectionMass_ge`), and a strict gap
  on a positive-measure sub-box forces strict positivity for strictly increasing even functions
  (`Papers.arxiv_0803_0433.covariance_comp_coord_pos_of_isUnconditional`).

## Main declarations

All declarations live in `namespace Papers.arxiv_0803_0433`:
- **General four-dimensional covariance formula**:
  `Papers.arxiv_0803_0433.integrable_crossSectionMass_covIntegrand`,
  `Papers.arxiv_0803_0433.covariance_integral_sub_eq_inv_volume_sq_mul_integral`,
  `Papers.arxiv_0803_0433.covariance_integral_sub_eq_integral_crossSectionMass`,
  `Papers.arxiv_0803_0433.covariance_comp_coord_eq_inv_volume_sq_mul_integral`,
  `Papers.arxiv_0803_0433.covariance_comp_coord_eq_integral_crossSectionMass`.
- **Unconditional $16$-fold positive-cone formula**:
  `Papers.arxiv_0803_0433.covariance_comp_coord_eq_sixteen_div_volume_sq_mul_integral_pos`,
  `Papers.arxiv_0803_0433.covariance_comp_coord_eq_sixteen_mul_integral_pos`.
- **Sign and strict positivity criteria**:
  `Papers.arxiv_0803_0433.covariance_comp_coord_nonpos_of_isUnconditional`,
  `Papers.arxiv_0803_0433.covariance_comp_coord_nonpos_of_crossSectionMass_le`,
  `Papers.arxiv_0803_0433.covariance_comp_coord_nonneg_of_isUnconditional`,
  `Papers.arxiv_0803_0433.covariance_comp_coord_nonneg_of_crossSectionMass_ge`,
  `Papers.arxiv_0803_0433.covariance_comp_coord_pos_of_isUnconditional`.

## Source correspondence

`main.tex` (Section 2, lines 187–263):
- Theorem 2.1:
  `Papers.arxiv_0803_0433.covariance_comp_coord_eq_integral_crossSectionMass`,
  `Papers.arxiv_0803_0433.covariance_comp_coord_eq_inv_volume_sq_mul_integral`,
  `Papers.arxiv_0803_0433.covariance_integral_sub_eq_integral_crossSectionMass`,
  `Papers.arxiv_0803_0433.covariance_integral_sub_eq_inv_volume_sq_mul_integral`.
- Corollary 2.2:
  `Papers.arxiv_0803_0433.covariance_comp_coord_eq_sixteen_mul_integral_pos`,
  `Papers.arxiv_0803_0433.covariance_comp_coord_eq_sixteen_div_volume_sq_mul_integral_pos`.
- Corollary 2.3 (and Eq. (1)):
  `Papers.arxiv_0803_0433.covariance_comp_coord_nonpos_of_crossSectionMass_le`,
  `Papers.arxiv_0803_0433.covariance_comp_coord_nonpos_of_isUnconditional`,
  `Papers.arxiv_0803_0433.covariance_comp_coord_nonneg_of_crossSectionMass_ge`,
  `Papers.arxiv_0803_0433.covariance_comp_coord_nonneg_of_isUnconditional`,
  `Papers.arxiv_0803_0433.covariance_comp_coord_pos_of_isUnconditional`.
-/

public section

noncomputable section

open Convex MeasureTheory ProbabilityTheory Set
open PaperLib.Convex (IsUnconditional)
open scoped ENNReal

namespace Papers.arxiv_0803_0433

/-! ### 1. Measure-Preserving Symmetries and Domain Folding on $\mathbb{R}^2$ and $\mathbb{R}^4$ -/

private noncomputable def prodProdCommMeasurableEquiv :
    (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
  ((((MeasurableEquiv.prodAssoc : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ ℝ × (ℝ × (ℝ × ℝ))).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        MeasurableEquiv.prodAssoc.symm)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl ℝ)))).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      MeasurableEquiv.prodAssoc)).trans
  MeasurableEquiv.prodAssoc.symm

private lemma prodProdCommMeasurableEquiv_apply (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    prodProdCommMeasurableEquiv p = ((p.1.1, p.2.1), (p.1.2, p.2.2)) := rfl

private lemma measurePreserving_prodProdCommMeasurableEquiv :
    MeasurePreserving prodProdCommMeasurableEquiv volume volume :=
  (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ × ℝ)).symm.comp <|
    ((MeasurePreserving.id volume).prod
      (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ))).comp <|
      ((MeasurePreserving.id volume).prod
        ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
          (ν := (volume : Measure ℝ))).prod (MeasurePreserving.id volume))).comp <|
        ((MeasurePreserving.id volume).prod
          (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)).symm).comp
          (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ × ℝ))

private lemma integrable_and_integral_fourCoords_mul {F₁ F₂ : ℝ × ℝ → ℝ}
    (h₁ : Integrable F₁ volume) (h₂ : Integrable F₂ volume) :
    Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ F₁ (p.1.1, p.2.1) * F₂ (p.1.2, p.2.2)) volume ∧
      (∫ p : (ℝ × ℝ) × (ℝ × ℝ), F₁ (p.1.1, p.2.1) * F₂ (p.1.2, p.2.2)) =
        (∫ r : ℝ × ℝ, F₁ r) * (∫ r : ℝ × ℝ, F₂ r) := by
  let Φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦ F₁ q.1 * F₂ q.2
  have hmp := measurePreserving_prodProdCommMeasurableEquiv
  have hemb := prodProdCommMeasurableEquiv.measurableEmbedding
  exact ⟨(hmp.integrable_comp_emb hemb).mpr (h₁.mul_prod h₂),
    (hmp.integral_comp hemb Φ).trans (integral_prod_mul F₁ F₂)⟩

private noncomputable def swapFirstMeasurableEquiv :
    (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
  MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl (ℝ × ℝ))

private noncomputable def swapSecondMeasurableEquiv :
    (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl (ℝ × ℝ)) MeasurableEquiv.prodComm

private lemma swapFirstMeasurableEquiv_apply (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    swapFirstMeasurableEquiv p = ((p.1.2, p.1.1), p.2) := rfl

private lemma swapSecondMeasurableEquiv_apply (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    swapSecondMeasurableEquiv p = (p.1, (p.2.2, p.2.1)) := rfl

private lemma measurePreserving_swapFirstMeasurableEquiv :
    MeasurePreserving swapFirstMeasurableEquiv volume volume :=
  Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)

private lemma measurePreserving_swapSecondMeasurableEquiv :
    MeasurePreserving swapSecondMeasurableEquiv volume volume :=
  (MeasurePreserving.id volume).prod Measure.measurePreserving_swap

private lemma volume_graph_eq_zero {φ : ℝ → ℝ} (hφ : Continuous φ) :
    volume {q : ℝ × ℝ | q.2 = φ q.1} = 0 := by
  have hm : MeasurableSet {q : ℝ × ℝ | q.2 = φ q.1} :=
    (isClosed_eq continuous_snd (hφ.comp continuous_fst)).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  simp

private lemma setIntegral_eq_two_mul_of_measurePreserving {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {e : X ≃ᵐ X} (he : MeasurePreserving e μ μ)
    {S A : Set X} (hA : MeasurableSet A) (hdisj : Disjoint A (e ⁻¹' A))
    (hsub : A ∪ e ⁻¹' A ⊆ S) (hnull : μ (S \ (A ∪ e ⁻¹' A)) = 0)
    {h : X → ℝ} (hint : IntegrableOn h S μ) (hinv : ∀ x, h (e x) = h x) :
    ∫ x in S, h x ∂μ = 2 * ∫ x in A, h x ∂μ := by
  have hae : (A ∪ e ⁻¹' A : Set X) =ᵐ[μ] S :=
    ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr hsub], hnull⟩
  rw [← setIntegral_congr_set hae,
    setIntegral_union hdisj (e.measurable hA)
      (hint.mono_set (Set.subset_union_left.trans hsub))
      (hint.mono_set (Set.subset_union_right.trans hsub))]
  have hpre : ∫ x in e ⁻¹' A, h x ∂μ = ∫ x in A, h x ∂μ := by
    have hfun : ∫ x in e ⁻¹' A, h x ∂μ = ∫ x in e ⁻¹' A, h (e x) ∂μ :=
      setIntegral_congr_fun (e.measurable hA) fun x _ ↦ (hinv x).symm
    exact hfun.trans (he.setIntegral_preimage_emb e.measurableEmbedding h A)
  linarith

private lemma integral_eq_two_mul_setIntegral_abs_lt {h : ℝ × ℝ → ℝ}
    (hint : Integrable h volume) (hswap : ∀ q : ℝ × ℝ, h q.swap = h q) :
    ∫ q : ℝ × ℝ, h q = 2 * ∫ q in {q : ℝ × ℝ | |q.2| < |q.1|}, h q := by
  let A : Set (ℝ × ℝ) := {q | |q.2| < |q.1|}
  have hA : MeasurableSet A :=
    (isOpen_lt continuous_snd.abs continuous_fst.abs).measurableSet
  have hdisj : Disjoint A (MeasurableEquiv.prodComm ⁻¹' A) :=
    Set.disjoint_left.mpr fun q (h1 : |q.2| < |q.1|) (h2 : |q.1| < |q.2|) ↦ lt_asymm h1 h2
  have hdiff_sub :
      (Set.univ : Set (ℝ × ℝ)) \ (A ∪ MeasurableEquiv.prodComm ⁻¹' A) ⊆
        {q : ℝ × ℝ | q.2 = q.1} ∪ {q : ℝ × ℝ | q.2 = -q.1} := by
    intro q ⟨_, hnot⟩
    have heq : |q.2| = |q.1| := by
      rcases lt_trichotomy |q.2| |q.1| with hlt | heq | hgt
      · exact (hnot (Or.inl hlt)).elim
      · exact heq
      · exact (hnot (Or.inr hgt)).elim
    exact abs_eq_abs.mp heq
  have hnull : volume ((Set.univ : Set (ℝ × ℝ)) \ (A ∪ MeasurableEquiv.prodComm ⁻¹' A)) = 0 :=
    measure_mono_null hdiff_sub (measure_union_null (volume_graph_eq_zero continuous_id)
      (volume_graph_eq_zero continuous_neg))
  rw [← setIntegral_univ]
  exact setIntegral_eq_two_mul_of_measurePreserving Measure.measurePreserving_swap hA hdisj
    (Set.subset_univ _) hnull hint.integrableOn hswap

private lemma integral_fourCoords_eq_four_mul_setIntegral_abs_lt
    {Φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hΦ : Integrable Φ volume)
    (hswap₁ : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), Φ (p.1.swap, p.2) = Φ p)
    (hswap₂ : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), Φ (p.1, p.2.swap) = Φ p) :
    ∫ p : (ℝ × ℝ) × (ℝ × ℝ), Φ p =
      4 * ∫ p : (ℝ × ℝ) × (ℝ × ℝ) in {p | |p.1.2| < |p.1.1| ∧ |p.2.2| < |p.2.1|}, Φ p := by
  let A : Set (ℝ × ℝ) := {q | |q.2| < |q.1|}
  have hΦ_prod : Integrable Φ ((volume : Measure (ℝ × ℝ)).prod (volume.restrict A)) :=
    hΦ.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hinner_ae : ∀ᵐ q₁ : ℝ × ℝ ∂volume,
      (∫ q₂ : ℝ × ℝ, Φ (q₁, q₂)) = 2 * ∫ q₂ in A, Φ (q₁, q₂) := by
    filter_upwards [hΦ.prod_right_ae] with q₁ hq₁
    exact integral_eq_two_mul_setIntegral_abs_lt hq₁ (fun q₂ ↦ hswap₂ (q₁, q₂))
  have houter_int : Integrable (fun q₁ : ℝ × ℝ ↦ ∫ q₂ in A, Φ (q₁, q₂)) volume :=
    hΦ_prod.integral_prod_left
  have houter_swap : ∀ q₁ : ℝ × ℝ,
      (∫ q₂ in A, Φ (q₁.swap, q₂)) = ∫ q₂ in A, Φ (q₁, q₂) :=
    fun q₁ ↦ setIntegral_congr_fun
      (isOpen_lt continuous_snd.abs continuous_fst.abs).measurableSet
      fun q₂ _ ↦ hswap₁ (q₁, q₂)
  calc ∫ p : (ℝ × ℝ) × (ℝ × ℝ), Φ p
      = ∫ q₁ : ℝ × ℝ, ∫ q₂ : ℝ × ℝ, Φ (q₁, q₂) := integral_prod Φ hΦ
    _ = ∫ q₁ : ℝ × ℝ, 2 * ∫ q₂ in A, Φ (q₁, q₂) := integral_congr_ae hinner_ae
    _ = 2 * ∫ q₁ : ℝ × ℝ, ∫ q₂ in A, Φ (q₁, q₂) := integral_const_mul 2 _
    _ = 2 * (2 * ∫ q₁ in A, ∫ q₂ in A, Φ (q₁, q₂)) := by
        rw [integral_eq_two_mul_setIntegral_abs_lt houter_int houter_swap]
    _ = 4 * ∫ p in A ×ˢ A, Φ p := by
        rw [← setIntegral_prod Φ hΦ.integrableOn, ← Measure.volume_eq_prod]; ring
    _ = 4 * ∫ p : (ℝ × ℝ) × (ℝ × ℝ) in {p | |p.1.2| < |p.1.1| ∧ |p.2.2| < |p.2.1|}, Φ p := rfl

private lemma setIntegral_abs_lt_eq_four_mul_pos {h : ℝ × ℝ → ℝ}
    (hint : IntegrableOn h {q : ℝ × ℝ | |q.2| < |q.1|} volume)
    (hneg₁ : ∀ q : ℝ × ℝ, h (-q.1, q.2) = h q)
    (hneg₂ : ∀ q : ℝ × ℝ, h (q.1, -q.2) = h q) :
    ∫ q in {q : ℝ × ℝ | |q.2| < |q.1|}, h q =
      4 * ∫ q in {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}, h q := by
  let S : Set (ℝ × ℝ) := {q | |q.2| < |q.1|}
  let M : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ q.2 < |q.1|}
  let P : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ q.2 < q.1}
  let e₂ : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (Homeomorph.neg ℝ).toMeasurableEquiv
  let e₁ : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    MeasurableEquiv.prodCongr (Homeomorph.neg ℝ).toMeasurableEquiv (MeasurableEquiv.refl ℝ)
  have he₂ : MeasurePreserving e₂ volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have he₁ : MeasurePreserving e₁ volume volume :=
    (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
  have hM_meas : MeasurableSet M :=
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_fst.abs)).measurableSet
  have hP_meas : MeasurableSet P :=
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_fst)).measurableSet
  have hM_disj : Disjoint M (e₂ ⁻¹' M) :=
    Set.disjoint_left.mpr fun q h1 h2 ↦ by linarith [h1.1, show 0 < -q.2 from h2.1]
  have hM_sub : M ∪ e₂ ⁻¹' M ⊆ S := by
    rintro q (⟨hq0, hq1⟩ | ⟨hq0, hq1⟩)
    · change |q.2| < |q.1|
      rwa [abs_of_pos hq0]
    · change 0 < -q.2 at hq0
      change -q.2 < |q.1| at hq1
      change |q.2| < |q.1|
      rwa [abs_of_neg (neg_pos.mp hq0)]
  have hM_diff : S \ (M ∪ e₂ ⁻¹' M) ⊆ {q : ℝ × ℝ | q.2 = 0} := by
    intro q ⟨hqS, hnot⟩
    change |q.2| < |q.1| at hqS
    rcases lt_trichotomy q.2 0 with hneg | hzero | hpos
    · exfalso
      have hmem : e₂ q ∈ M := ⟨neg_pos.mpr hneg, by change -q.2 < |q.1|; rwa [← abs_of_neg hneg]⟩
      exact hnot (Or.inr hmem)
    · exact hzero
    · exfalso
      have hmem : q ∈ M := ⟨hpos, by rwa [← abs_of_pos hpos]⟩
      exact hnot (Or.inl hmem)
  have hM_null : volume (S \ (M ∪ e₂ ⁻¹' M)) = 0 :=
    measure_mono_null hM_diff (volume_graph_eq_zero continuous_const)
  have hstep1 : ∫ q in S, h q = 2 * ∫ q in M, h q :=
    setIntegral_eq_two_mul_of_measurePreserving he₂ hM_meas hM_disj hM_sub hM_null hint hneg₂
  have hP_disj : Disjoint P (e₁ ⁻¹' P) :=
    Set.disjoint_left.mpr fun q h1 h2 ↦ by
      have hq1_pos : 0 < q.1 := h1.1.trans h1.2
      have hq1_neg : 0 < -q.1 := h2.1.trans h2.2
      linarith
  have hP_sub : P ∪ e₁ ⁻¹' P ⊆ M := by
    rintro q (⟨hq0, hq1⟩ | ⟨hq0, hq1⟩)
    · exact ⟨hq0, hq1.trans_le (le_abs_self q.1)⟩
    · change 0 < q.2 at hq0
      change q.2 < -q.1 at hq1
      exact ⟨hq0, hq1.trans_le (neg_le_abs q.1)⟩
  have hP_diff : M \ (P ∪ e₁ ⁻¹' P) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun q ⟨⟨hq0, hqabs⟩, hnot⟩ ↦ ?_
    rcases le_or_gt 0 q.1 with hge | hlt
    · have hmem : q ∈ P := ⟨hq0, by rwa [abs_of_nonneg hge] at hqabs⟩
      exact hnot (Or.inl hmem)
    · have hmem : e₁ q ∈ P := ⟨hq0, by change q.2 < -q.1; rwa [abs_of_neg hlt] at hqabs⟩
      exact hnot (Or.inr hmem)
  have hP_null : volume (M \ (P ∪ e₁ ⁻¹' P)) = 0 := by rw [hP_diff, measure_empty]
  have hstep2 : ∫ q in M, h q = 2 * ∫ q in P, h q :=
    setIntegral_eq_two_mul_of_measurePreserving he₁ hP_meas hP_disj hP_sub hP_null
      (hint.mono_set (fun q hq ↦ hM_sub (Or.inl hq))) hneg₁
  rw [hstep1, hstep2]; ring

private lemma setIntegral_fourCoords_abs_lt_eq_sixteen_mul_pos
    {Φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hΦ : IntegrableOn Φ {p : (ℝ × ℝ) × (ℝ × ℝ) | |p.1.2| < |p.1.1| ∧ |p.2.2| < |p.2.1|} volume)
    (hneg₁₁ : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), Φ ((-p.1.1, p.1.2), p.2) = Φ p)
    (hneg₁₂ : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), Φ ((p.1.1, -p.1.2), p.2) = Φ p)
    (hneg₂₁ : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), Φ (p.1, (-p.2.1, p.2.2)) = Φ p)
    (hneg₂₂ : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), Φ (p.1, (p.2.1, -p.2.2)) = Φ p) :
    ∫ p : (ℝ × ℝ) × (ℝ × ℝ) in {p | |p.1.2| < |p.1.1| ∧ |p.2.2| < |p.2.1|}, Φ p =
      16 * ∫ p : (ℝ × ℝ) × (ℝ × ℝ) in
        {p | 0 < p.1.2 ∧ p.1.2 < p.1.1 ∧ 0 < p.2.2 ∧ p.2.2 < p.2.1}, Φ p := by
  let S : Set (ℝ × ℝ) := {q | |q.2| < |q.1|}
  let P : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ q.2 < q.1}
  have hP_sub : P ⊆ S := fun q ⟨hq0, hq1⟩ ↦ by
    change |q.2| < |q.1|
    rw [abs_of_pos hq0]
    exact hq1.trans_le (le_abs_self q.1)
  have hΦ_SP : IntegrableOn Φ (S ×ˢ P) volume :=
    hΦ.mono_set (Set.prod_mono le_rfl hP_sub)
  have hΦ_PP : IntegrableOn Φ (P ×ˢ P) volume :=
    hΦ.mono_set (Set.prod_mono hP_sub hP_sub)
  have hΦ_S_prod : Integrable Φ ((volume.restrict S).prod (volume.restrict S)) := by
    rwa [Measure.prod_restrict]
  have hΦ_SP_prod : Integrable Φ ((volume.restrict S).prod (volume.restrict P)) := by
    rwa [Measure.prod_restrict]
  have hinner_ae : ∀ᵐ q₁ : ℝ × ℝ ∂(volume.restrict S),
      (∫ q₂ in S, Φ (q₁, q₂)) = 4 * ∫ q₂ in P, Φ (q₁, q₂) := by
    filter_upwards [hΦ_S_prod.prod_right_ae] with q₁ hq₁
    exact setIntegral_abs_lt_eq_four_mul_pos hq₁ (fun q₂ ↦ hneg₂₁ (q₁, q₂))
      (fun q₂ ↦ hneg₂₂ (q₁, q₂))
  have houter_int : IntegrableOn (fun q₁ : ℝ × ℝ ↦ ∫ q₂ in P, Φ (q₁, q₂)) S volume :=
    hΦ_SP_prod.integral_prod_left
  have hP_meas : MeasurableSet P :=
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_fst)).measurableSet
  have houter_neg₁ : ∀ q₁ : ℝ × ℝ,
      (∫ q₂ in P, Φ ((-q₁.1, q₁.2), q₂)) = ∫ q₂ in P, Φ (q₁, q₂) :=
    fun q₁ ↦ setIntegral_congr_fun hP_meas fun q₂ _ ↦ hneg₁₁ (q₁, q₂)
  have houter_neg₂ : ∀ q₁ : ℝ × ℝ,
      (∫ q₂ in P, Φ ((q₁.1, -q₁.2), q₂)) = ∫ q₂ in P, Φ (q₁, q₂) :=
    fun q₁ ↦ setIntegral_congr_fun hP_meas fun q₂ _ ↦ hneg₁₂ (q₁, q₂)
  have hPP_eq : P ×ˢ P =
      {p : (ℝ × ℝ) × (ℝ × ℝ) | 0 < p.1.2 ∧ p.1.2 < p.1.1 ∧ 0 < p.2.2 ∧ p.2.2 < p.2.1} := by
    ext p; simp [P, and_assoc]
  calc ∫ p in S ×ˢ S, Φ p
      = ∫ q₁ in S, ∫ q₂ in S, Φ (q₁, q₂) := setIntegral_prod Φ hΦ
    _ = ∫ q₁ in S, 4 * ∫ q₂ in P, Φ (q₁, q₂) := integral_congr_ae hinner_ae
    _ = 4 * ∫ q₁ in S, ∫ q₂ in P, Φ (q₁, q₂) := integral_const_mul 4 _
    _ = 4 * (4 * ∫ q₁ in P, ∫ q₂ in P, Φ (q₁, q₂)) := by
        rw [setIntegral_abs_lt_eq_four_mul_pos houter_int houter_neg₁ houter_neg₂]
    _ = 16 * ∫ p in P ×ˢ P, Φ p := by
        rw [← setIntegral_prod Φ hΦ_PP, ← Measure.volume_eq_prod]; ring
    _ = 16 * ∫ p : (ℝ × ℝ) × (ℝ × ℝ) in
          {p | 0 < p.1.2 ∧ p.1.2 < p.1.1 ∧ 0 < p.2.2 ∧ p.2.2 < p.2.1}, Φ p := by
        rw [hPP_eq]

/-! ### 2. Core Four-Dimensional Cross-Section Formula for Covariance -/

private noncomputable def covIntegrand {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (i j : Fin n) (f g : ℝ → ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (crossSectionMass K i j p.1.1 p.2.1 * crossSectionMass K i j p.1.2 p.2.2 -
    crossSectionMass K i j p.1.1 p.2.2 * crossSectionMass K i j p.1.2 p.2.1) *
  (f p.1.1 - f p.1.2) * (g p.2.1 - g p.2.2)

private lemma integrableOn_of_integrable_uniformBodyMeasure {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hpos : 0 < volume.real K) (hfin : volume K ≠ ⊤)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : Integrable h (uniformBodyMeasure K)) :
    IntegrableOn h K volume := by
  have hvol0 : volume K ≠ 0 := (ENNReal.toReal_pos_iff.mp hpos).1.ne'
  rw [uniformBodyMeasure_def] at hh
  exact (integrable_smul_measure (ENNReal.inv_ne_zero.mpr hfin)
    (ENNReal.inv_ne_top.mpr hvol0)).mp hh

private lemma integrable_and_integral_covIntegrand_of_integrableOn {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hmeas : MeasurableSet K) (hfin : volume K ≠ ⊤)
    {i j : Fin n} (hij : i ≠ j) {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun x ↦ f (x i)) K volume)
    (hg : IntegrableOn (fun x ↦ g (x j)) K volume)
    (hfg : IntegrableOn (fun x ↦ f (x i) * g (x j)) K volume) :
    Integrable (covIntegrand K i j f g) volume ∧
      (∫ p : (ℝ × ℝ) × (ℝ × ℝ), covIntegrand K i j f g p) =
        4 * ((∫ x in K, f (x i) * g (x j)) * volume.real K -
          (∫ x in K, f (x i)) * (∫ x in K, g (x j))) := by
  obtain ⟨hmfg_int, hmfg_eq⟩ :=
    setIntegral_coord_mul_eq_integral_crossSectionMass_mul hmeas hij hfg
  obtain ⟨hmf_int, hmf_eq⟩ :=
    setIntegral_comp_coord_left_eq_integral_crossSectionMass_mul hmeas hij hf
  obtain ⟨hmg_int, hmg_eq⟩ :=
    setIntegral_comp_coord_right_eq_integral_crossSectionMass_mul hmeas hij hg
  have hm_int : Integrable (fun r : ℝ × ℝ ↦ crossSectionMass K i j r.1 r.2) volume :=
    integrable_crossSectionMass hmeas hfin hij
  have hm_eq : (∫ r : ℝ × ℝ, crossSectionMass K i j r.1 r.2) = volume.real K :=
    integral_crossSectionMass hmeas hfin hij
  obtain ⟨hA_int, hA_eq⟩ := integrable_and_integral_fourCoords_mul hmfg_int hm_int
  obtain ⟨hB_int, hB_eq⟩ := integrable_and_integral_fourCoords_mul hmf_int hmg_int
  let D₀ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦
    (crossSectionMass K i j p.1.1 p.2.1 * (f p.1.1 * g p.2.1)) *
        crossSectionMass K i j p.1.2 p.2.2 -
      (crossSectionMass K i j p.1.1 p.2.1 * f p.1.1) *
        (crossSectionMass K i j p.1.2 p.2.2 * g p.2.2)
  have hD₀_int : Integrable D₀ volume := hA_int.sub hB_int
  have hD₀_eq : (∫ p : (ℝ × ℝ) × (ℝ × ℝ), D₀ p) =
      (∫ x in K, f (x i) * g (x j)) * volume.real K -
        (∫ x in K, f (x i)) * (∫ x in K, g (x j)) := by
    dsimp only [D₀]
    rw [integral_sub hA_int hB_int, hA_eq, hB_eq, ← hmfg_eq, hm_eq, ← hmf_eq, ← hmg_eq]
  let σ₁ := swapFirstMeasurableEquiv
  let σ₂ := swapSecondMeasurableEquiv
  let σ₁₂ := σ₁.trans σ₂
  have hmp₁ := measurePreserving_swapFirstMeasurableEquiv
  have hmp₂ := measurePreserving_swapSecondMeasurableEquiv
  have hmp₁₂ : MeasurePreserving σ₁₂ volume volume := hmp₂.comp hmp₁
  have hD₁_int : Integrable (D₀ ∘ σ₁) volume :=
    (hmp₁.integrable_comp_emb σ₁.measurableEmbedding).mpr hD₀_int
  have hD₂_int : Integrable (D₀ ∘ σ₂) volume :=
    (hmp₂.integrable_comp_emb σ₂.measurableEmbedding).mpr hD₀_int
  have hD₁₂_int : Integrable (D₀ ∘ σ₁₂) volume :=
    (hmp₁₂.integrable_comp_emb σ₁₂.measurableEmbedding).mpr hD₀_int
  have hsum_eq : covIntegrand K i j f g = ((D₀ + D₀ ∘ σ₁) + D₀ ∘ σ₂) + D₀ ∘ σ₁₂ := by
    ext p
    simp only [Pi.add_apply, Function.comp_apply, σ₁, σ₂, σ₁₂, MeasurableEquiv.trans_apply,
      swapFirstMeasurableEquiv_apply, swapSecondMeasurableEquiv_apply, covIntegrand, D₀]
    ring
  have hcov_int : Integrable (covIntegrand K i j f g) volume := by
    rw [hsum_eq]
    exact ((hD₀_int.add hD₁_int).add hD₂_int).add hD₁₂_int
  refine ⟨hcov_int, ?_⟩
  rw [hsum_eq, integral_add' ((hD₀_int.add hD₁_int).add hD₂_int) hD₁₂_int,
    integral_add' (hD₀_int.add hD₁_int) hD₂_int, integral_add' hD₀_int hD₁_int]
  dsimp only [Function.comp_apply, σ₁, σ₂]
  rw [hmp₁.integral_comp swapFirstMeasurableEquiv.measurableEmbedding D₀,
    hmp₂.integral_comp swapSecondMeasurableEquiv.measurableEmbedding D₀,
    hmp₁₂.integral_comp σ₁₂.measurableEmbedding D₀, hD₀_eq]
  ring

/-- **Bochner integrability of the four-dimensional cross-section covariance integrand**: for any
measurable finite-volume set $K \subseteq \mathbb{R}^n$ of positive volume, $i \ne j$, and
univariate functions $f, g \colon \mathbb{R} \to \mathbb{R}$ with $f(X_i)$, $g(X_j)$, and
$f(X_i)\, g(X_j)$ integrable under `Convex.uniformBodyMeasure K`, the symmetrized integrand
$(m(y, z) m(\bar y, \bar z) - m(y, \bar z) m(\bar y, z)) (f(y) - f(\bar y)) (g(z) - g(\bar z))$
is Bochner-integrable over $\mathbb{R}^4$. -/
theorem integrable_crossSectionMass_covIntegrand {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hmeas : MeasurableSet K)
    (hpos : 0 < volume.real K) (hfin : volume K ≠ ⊤) {i j : Fin n} (hij : i ≠ j)
    {f g : ℝ → ℝ}
    (hf : Integrable (fun x ↦ f (x i)) (uniformBodyMeasure K))
    (hg : Integrable (fun x ↦ g (x j)) (uniformBodyMeasure K))
    (hfg : Integrable (fun x ↦ f (x i) * g (x j)) (uniformBodyMeasure K)) :
    Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (crossSectionMass K i j p.1.1 p.2.1 * crossSectionMass K i j p.1.2 p.2.2 -
        crossSectionMass K i j p.1.1 p.2.2 * crossSectionMass K i j p.1.2 p.2.1) *
      (f p.1.1 - f p.1.2) * (g p.2.1 - g p.2.2)) volume :=
  (integrable_and_integral_covIntegrand_of_integrableOn hmeas hfin hij
    (integrableOn_of_integrable_uniformBodyMeasure hpos hfin hf)
    (integrableOn_of_integrable_uniformBodyMeasure hpos hfin hg)
    (integrableOn_of_integrable_uniformBodyMeasure hpos hfin hfg)).1

/-- **Volume-unnormalized four-dimensional cross-section formula ($L^1$ expectation form)**:
for any measurable set $K \subseteq \mathbb{R}^n$ with $0 < |K| < \infty$, $i \ne j$, and
$f, g \colon \mathbb{R} \to \mathbb{R}$ such that $f(X_i)$, $g(X_j)$, and $f(X_i)\, g(X_j)$ are
integrable under $\mu_K$, the difference
$\mathbb{E}_K[f(X_i)\, g(X_j)] - \mathbb{E}_K[f(X_i)]\,\mathbb{E}_K[g(X_j)]$ equals $|K|^{-2}$
times the integral of
$(m(y, z) m(\bar y, \bar z) - m(y, \bar z) m(\bar y, z)) (f(y) - f(\bar y)) (g(z) - g(\bar z))$
over $\{p \in \mathbb{R}^4 \mid |\bar y| < |y| \land |\bar z| < |z|\}$. -/
theorem covariance_integral_sub_eq_inv_volume_sq_mul_integral {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hmeas : MeasurableSet K)
    (hpos : 0 < volume.real K) (hfin : volume K ≠ ⊤) {i j : Fin n} (hij : i ≠ j)
    {f g : ℝ → ℝ}
    (hf : Integrable (fun x ↦ f (x i)) (uniformBodyMeasure K))
    (hg : Integrable (fun x ↦ g (x j)) (uniformBodyMeasure K))
    (hfg : Integrable (fun x ↦ f (x i) * g (x j)) (uniformBodyMeasure K)) :
    (∫ x, f (x i) * g (x j) ∂(uniformBodyMeasure K)) -
        (∫ x, f (x i) ∂(uniformBodyMeasure K)) * (∫ x, g (x j) ∂(uniformBodyMeasure K)) =
      (volume.real K)⁻¹ ^ 2 *
        ∫ p : (ℝ × ℝ) × (ℝ × ℝ) in {p | |p.1.2| < |p.1.1| ∧ |p.2.2| < |p.2.1|},
          (crossSectionMass K i j p.1.1 p.2.1 * crossSectionMass K i j p.1.2 p.2.2 -
            crossSectionMass K i j p.1.1 p.2.2 * crossSectionMass K i j p.1.2 p.2.1) *
          (f p.1.1 - f p.1.2) * (g p.2.1 - g p.2.2) := by
  obtain ⟨hcov_int, hcov_eq⟩ :=
    integrable_and_integral_covIntegrand_of_integrableOn hmeas hfin hij
      (integrableOn_of_integrable_uniformBodyMeasure hpos hfin hf)
      (integrableOn_of_integrable_uniformBodyMeasure hpos hfin hg)
      (integrableOn_of_integrable_uniformBodyMeasure hpos hfin hfg)
  have hfold := integral_fourCoords_eq_four_mul_setIntegral_abs_lt hcov_int
    (fun p ↦ by simp only [covIntegrand, Prod.fst_swap, Prod.snd_swap]; ring)
    (fun p ↦ by simp only [covIntegrand, Prod.fst_swap, Prod.snd_swap]; ring)
  rw [integral_uniformBodyMeasure_eq, integral_uniformBodyMeasure_eq,
    integral_uniformBodyMeasure_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  change (volume.real K)⁻¹ * (∫ x in K, f (x i) * g (x j)) -
      ((volume.real K)⁻¹ * ∫ x in K, f (x i)) * ((volume.real K)⁻¹ * ∫ x in K, g (x j)) =
    (volume.real K)⁻¹ ^ 2 *
      ∫ p : (ℝ × ℝ) × (ℝ × ℝ) in {p | |p.1.2| < |p.1.1| ∧ |p.2.2| < |p.2.1|},
        covIntegrand K i j f g p
  have hV : volume.real K ≠ 0 := hpos.ne'
  have hset : (∫ p : (ℝ × ℝ) × (ℝ × ℝ) in {p | |p.1.2| < |p.1.1| ∧ |p.2.2| < |p.2.1|},
      covIntegrand K i j f g p) =
      (∫ x in K, f (x i) * g (x j)) * volume.real K -
        (∫ x in K, f (x i)) * (∫ x in K, g (x j)) := by
    linarith [hcov_eq, hfold]
  rw [hset]
  field_simp [hV]

/-- **Isotropic four-dimensional cross-section formula ($L^1$ expectation form)**: for any
centered symmetric convex body $K \subseteq \mathbb{R}^n$ in isotropic position, $i \ne j$, and
$f, g \colon \mathbb{R} \to \mathbb{R}$ with $f(X_i)$, $g(X_j)$, and $f(X_i)\, g(X_j)$ integrable
under $\mu_K$, $\mathbb{E}_K[f(X_i)\, g(X_j)] - \mathbb{E}_K[f(X_i)]\,\mathbb{E}_K[g(X_j)]$ equals
the integral of
$(m(y, z) m(\bar y, \bar z) - m(y, \bar z) m(\bar y, z)) (f(y) - f(\bar y)) (g(z) - g(\bar z))$
over $\{p \in \mathbb{R}^4 \mid |\bar y| < |y| \land |\bar z| < |z|\}$. -/
theorem covariance_integral_sub_eq_integral_crossSectionMass {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCenteredSymmetricConvexBody K)
    (hiso : IsIsotropic K) {i j : Fin n} (hij : i ≠ j) {f g : ℝ → ℝ}
    (hf : Integrable (fun x ↦ f (x i)) (uniformBodyMeasure K))
    (hg : Integrable (fun x ↦ g (x j)) (uniformBodyMeasure K))
    (hfg : Integrable (fun x ↦ f (x i) * g (x j)) (uniformBodyMeasure K)) :
    (∫ x, f (x i) * g (x j) ∂(uniformBodyMeasure K)) -
        (∫ x, f (x i) ∂(uniformBodyMeasure K)) * (∫ x, g (x j) ∂(uniformBodyMeasure K)) =
      ∫ p : (ℝ × ℝ) × (ℝ × ℝ) in {p | |p.1.2| < |p.1.1| ∧ |p.2.2| < |p.2.1|},
        (crossSectionMass K i j p.1.1 p.2.1 * crossSectionMass K i j p.1.2 p.2.2 -
          crossSectionMass K i j p.1.1 p.2.2 * crossSectionMass K i j p.1.2 p.2.1) *
        (f p.1.1 - f p.1.2) * (g p.2.1 - g p.2.2) := by
  have hvol1 : volume.real K = 1 := (isIsotropic_iff.mp hiso).1
  rw [covariance_integral_sub_eq_inv_volume_sq_mul_integral hK.isClosed.measurableSet
    (hvol1 ▸ zero_lt_one) hK.isBounded.measure_lt_top.ne hij hf hg hfg, hvol1, inv_one, one_pow,
    one_mul]

/-- **Volume-unnormalized general four-dimensional cross-section formula for covariance**:
for any measurable set $K \subseteq \mathbb{R}^n$ with $0 < |K| < \infty$, $i \ne j$, and
$f, g \colon \mathbb{R} \to \mathbb{R}$ with $x \mapsto f(x_i)$ and $x \mapsto g(x_j)$ in
$L^2(\mu_K)$, the covariance $\mathrm{cov}_{\mu_K}(f(X_i), g(X_j))$ equals $|K|^{-2}$ times the
four-dimensional integral over $\{|\bar y| < |y| \land |\bar z| < |z|\}$. -/
theorem covariance_comp_coord_eq_inv_volume_sq_mul_integral {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hmeas : MeasurableSet K)
    (hpos : 0 < volume.real K) (hfin : volume K ≠ ⊤) {i j : Fin n} (hij : i ≠ j)
    {f g : ℝ → ℝ}
    (hf : MemLp (fun x ↦ f (x i)) 2 (uniformBodyMeasure K))
    (hg : MemLp (fun x ↦ g (x j)) 2 (uniformBodyMeasure K)) :
    ProbabilityTheory.covariance (fun x ↦ f (x i)) (fun x ↦ g (x j)) (uniformBodyMeasure K) =
      (volume.real K)⁻¹ ^ 2 *
        ∫ p : (ℝ × ℝ) × (ℝ × ℝ) in {p | |p.1.2| < |p.1.1| ∧ |p.2.2| < |p.2.1|},
          (crossSectionMass K i j p.1.1 p.2.1 * crossSectionMass K i j p.1.2 p.2.2 -
            crossSectionMass K i j p.1.1 p.2.2 * crossSectionMass K i j p.1.2 p.2.1) *
          (f p.1.1 - f p.1.2) * (g p.2.1 - g p.2.2) := by
  have hprob : IsProbabilityMeasure (uniformBodyMeasure K) :=
    isProbabilityMeasure_uniformBodyMeasure (ENNReal.toReal_pos_iff.mp hpos).1.ne' hfin
  rw [ProbabilityTheory.covariance_eq_sub hf hg]
  exact covariance_integral_sub_eq_inv_volume_sq_mul_integral hmeas hpos hfin hij
    (hf.integrable one_le_two) (hg.integrable one_le_two) (hf.integrable_mul hg)

/-- **General four-dimensional cross-section formula for coordinate covariance on an isotropic
convex body**: for any centered symmetric convex body $K \subseteq \mathbb{R}^n$ in isotropic
position, $i \ne j$, and $f, g \colon \mathbb{R} \to \mathbb{R}$ with $x \mapsto f(x_i)$ and
$x \mapsto g(x_j)$ in $L^2(\mu_K)$,
$$\mathrm{cov}_{\mu_K}(f(X_i), g(X_j)) = \int_{|\bar y| < |y|,\, |\bar z| < |z|}
  \bigl(m(y, z) m(\bar y, \bar z) - m(y, \bar z) m(\bar y, z)\bigr)
  (f(y) - f(\bar y))(g(z) - g(\bar z))\,dy\,d\bar y\,dz\,d\bar z.$$ -/
theorem covariance_comp_coord_eq_integral_crossSectionMass {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCenteredSymmetricConvexBody K)
    (hiso : IsIsotropic K) {i j : Fin n} (hij : i ≠ j) {f g : ℝ → ℝ}
    (hf : MemLp (fun x ↦ f (x i)) 2 (uniformBodyMeasure K))
    (hg : MemLp (fun x ↦ g (x j)) 2 (uniformBodyMeasure K)) :
    ProbabilityTheory.covariance (fun x ↦ f (x i)) (fun x ↦ g (x j)) (uniformBodyMeasure K) =
      ∫ p : (ℝ × ℝ) × (ℝ × ℝ) in {p | |p.1.2| < |p.1.1| ∧ |p.2.2| < |p.2.1|},
        (crossSectionMass K i j p.1.1 p.2.1 * crossSectionMass K i j p.1.2 p.2.2 -
          crossSectionMass K i j p.1.1 p.2.2 * crossSectionMass K i j p.1.2 p.2.1) *
        (f p.1.1 - f p.1.2) * (g p.2.1 - g p.2.2) := by
  have hvol1 : volume.real K = 1 := (isIsotropic_iff.mp hiso).1
  rw [covariance_comp_coord_eq_inv_volume_sq_mul_integral hK.isClosed.measurableSet
    (hvol1 ▸ zero_lt_one) hK.isBounded.measure_lt_top.ne hij hf hg, hvol1, inv_one, one_pow,
    one_mul]

/-! ### 3. Unconditional Bodies and Even Functions: Positive-Cone Formula with Factor $16$ -/

private lemma isConvexBody_of_isCenteredSymmetricConvexBody {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCenteredSymmetricConvexBody K) :
    IsConvexBody K :=
  isConvexBody_iff.mpr
    ⟨hK.convex, Metric.isCompact_of_isClosed_isBounded hK.isClosed hK.isBounded,
      ⟨0, hK.zero_mem_interior⟩⟩

/-- **Volume-unnormalized $16$-fold positive-cone covariance formula for unconditional bodies**:
for any centered symmetric unconditional convex body $K \subseteq \mathbb{R}^n$, $i \ne j$, and
even functions $f, g \colon \mathbb{R} \to \mathbb{R}$ with $x \mapsto f(x_i)$ and
$x \mapsto g(x_j)$ in $L^2(\mu_K)$, $\mathrm{cov}_{\mu_K}(f(X_i), g(X_j))$ equals $16\,|K|^{-2}$
times the integral over $\{p \in \mathbb{R}^4 \mid 0 < \bar y < y \land 0 < \bar z < z\}$. -/
theorem covariance_comp_coord_eq_sixteen_div_volume_sq_mul_integral_pos {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCenteredSymmetricConvexBody K)
    (hunc : IsUnconditional K) {i j : Fin n} (hij : i ≠ j) {f g : ℝ → ℝ}
    (hf_even : Function.Even f) (hg_even : Function.Even g)
    (hf : MemLp (fun x ↦ f (x i)) 2 (uniformBodyMeasure K))
    (hg : MemLp (fun x ↦ g (x j)) 2 (uniformBodyMeasure K)) :
    ProbabilityTheory.covariance (fun x ↦ f (x i)) (fun x ↦ g (x j)) (uniformBodyMeasure K) =
      16 * (volume.real K)⁻¹ ^ 2 *
        ∫ p : (ℝ × ℝ) × (ℝ × ℝ) in
            {p | 0 < p.1.2 ∧ p.1.2 < p.1.1 ∧ 0 < p.2.2 ∧ p.2.2 < p.2.1},
          (crossSectionMass K i j p.1.1 p.2.1 * crossSectionMass K i j p.1.2 p.2.2 -
            crossSectionMass K i j p.1.1 p.2.2 * crossSectionMass K i j p.1.2 p.2.1) *
          (f p.1.1 - f p.1.2) * (g p.2.1 - g p.2.2) := by
  have hbody : IsConvexBody K := isConvexBody_of_isCenteredSymmetricConvexBody hK
  have hprob : IsProbabilityMeasure (uniformBodyMeasure K) :=
    isProbabilityMeasure_uniformBodyMeasure hbody.volume_ne_zero hbody.volume_ne_top
  have hcov_int : Integrable (covIntegrand K i j f g) volume :=
    integrable_crossSectionMass_covIntegrand hbody.measurableSet hbody.volumeReal_pos
      hbody.volume_ne_top hij (hf.integrable one_le_two) (hg.integrable one_le_two)
      (hf.integrable_mul hg)
  rw [covariance_comp_coord_eq_inv_volume_sq_mul_integral hbody.measurableSet
    hbody.volumeReal_pos hbody.volume_ne_top hij hf hg]
  change (volume.real K)⁻¹ ^ 2 *
      (∫ p : (ℝ × ℝ) × (ℝ × ℝ) in {p | |p.1.2| < |p.1.1| ∧ |p.2.2| < |p.2.1|},
        covIntegrand K i j f g p) =
    16 * (volume.real K)⁻¹ ^ 2 *
      ∫ p : (ℝ × ℝ) × (ℝ × ℝ) in
        {p | 0 < p.1.2 ∧ p.1.2 < p.1.1 ∧ 0 < p.2.2 ∧ p.2.2 < p.2.1},
        covIntegrand K i j f g p
  rw [setIntegral_fourCoords_abs_lt_eq_sixteen_mul_pos hcov_int.integrableOn
    (fun p ↦ by simp only [covIntegrand, crossSectionMass_neg_left hunc, hf_even p.1.1])
    (fun p ↦ by simp only [covIntegrand, crossSectionMass_neg_left hunc, hf_even p.1.2])
    (fun p ↦ by simp only [covIntegrand, crossSectionMass_neg_right hunc, hg_even p.2.1])
    (fun p ↦ by simp only [covIntegrand, crossSectionMass_neg_right hunc, hg_even p.2.2])]
  ring

/-- **Positive-cone covariance formula for isotropic unconditional bodies and even functions**:
for any centered symmetric unconditional convex body $K \subseteq \mathbb{R}^n$ in isotropic
position, $i \ne j$, and even functions $f, g \colon \mathbb{R} \to \mathbb{R}$ with
$x \mapsto f(x_i)$ and $x \mapsto g(x_j)$ in $L^2(\mu_K)$,
$$\mathrm{cov}_{\mu_K}(f(X_i), g(X_j)) = 16 \int_{0 < \bar y < y,\, 0 < \bar z < z}
  \bigl(m(y, z) m(\bar y, \bar z) - m(y, \bar z) m(\bar y, z)\bigr)
  (f(y) - f(\bar y))(g(z) - g(\bar z))\,dy\,d\bar y\,dz\,d\bar z.$$ -/
theorem covariance_comp_coord_eq_sixteen_mul_integral_pos {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCenteredSymmetricConvexBody K)
    (hunc : IsUnconditional K) (hiso : IsIsotropic K) {i j : Fin n} (hij : i ≠ j)
    {f g : ℝ → ℝ} (hf_even : Function.Even f) (hg_even : Function.Even g)
    (hf : MemLp (fun x ↦ f (x i)) 2 (uniformBodyMeasure K))
    (hg : MemLp (fun x ↦ g (x j)) 2 (uniformBodyMeasure K)) :
    ProbabilityTheory.covariance (fun x ↦ f (x i)) (fun x ↦ g (x j)) (uniformBodyMeasure K) =
      16 * ∫ p : (ℝ × ℝ) × (ℝ × ℝ) in
          {p | 0 < p.1.2 ∧ p.1.2 < p.1.1 ∧ 0 < p.2.2 ∧ p.2.2 < p.2.1},
        (crossSectionMass K i j p.1.1 p.2.1 * crossSectionMass K i j p.1.2 p.2.2 -
          crossSectionMass K i j p.1.1 p.2.2 * crossSectionMass K i j p.1.2 p.2.1) *
        (f p.1.1 - f p.1.2) * (g p.2.1 - g p.2.2) := by
  rw [covariance_comp_coord_eq_sixteen_div_volume_sq_mul_integral_pos hK hunc hij
    hf_even hg_even hf hg, (isIsotropic_iff.mp hiso).1, inv_one, one_pow, mul_one]

/-! ### 4. Sign and Strict Positivity Criteria for Monotone Even Functions -/

private lemma measurableSet_posConeFourCoords :
    MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) |
      0 < p.1.2 ∧ p.1.2 < p.1.1 ∧ 0 < p.2.2 ∧ p.2.2 < p.2.1} :=
  ((isOpen_lt continuous_const (continuous_snd.comp continuous_fst)).inter
    ((isOpen_lt (continuous_snd.comp continuous_fst)
        (continuous_fst.comp continuous_fst)).inter
      ((isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
        (isOpen_lt (continuous_snd.comp continuous_snd)
          (continuous_fst.comp continuous_snd))))).measurableSet

private lemma covIntegrand_nonpos_on_posCone {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {i j : Fin n} {f g : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ici 0))
    (hg_mono : MonotoneOn g (Set.Ici 0))
    (hmass : ∀ ⦃y yb z zb : ℝ⦄, 0 < yb → yb < y → 0 < zb → zb < z →
      crossSectionMass K i j y z * crossSectionMass K i j yb zb ≤
        crossSectionMass K i j y zb * crossSectionMass K i j yb z)
    {p : (ℝ × ℝ) × (ℝ × ℝ)}
    (hp : p ∈ {p : (ℝ × ℝ) × (ℝ × ℝ) |
      0 < p.1.2 ∧ p.1.2 < p.1.1 ∧ 0 < p.2.2 ∧ p.2.2 < p.2.1}) :
    covIntegrand K i j f g p ≤ 0 := by
  obtain ⟨hyb, hy, hzb, hz⟩ := hp
  have hf_nonneg : 0 ≤ f p.1.1 - f p.1.2 :=
    sub_nonneg.mpr (hf_mono hyb.le (hyb.trans hy).le hy.le)
  have hg_nonneg : 0 ≤ g p.2.1 - g p.2.2 :=
    sub_nonneg.mpr (hg_mono hzb.le (hzb.trans hz).le hz.le)
  have hm_nonpos :
      crossSectionMass K i j p.1.1 p.2.1 * crossSectionMass K i j p.1.2 p.2.2 -
        crossSectionMass K i j p.1.1 p.2.2 * crossSectionMass K i j p.1.2 p.2.1 ≤ 0 :=
    sub_nonpos.mpr (hmass hyb hy hzb hz)
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hm_nonpos hf_nonneg) hg_nonneg

private lemma covIntegrand_nonneg_on_posCone {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {i j : Fin n} {f g : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ici 0))
    (hg_mono : MonotoneOn g (Set.Ici 0))
    (hmass : ∀ ⦃y yb z zb : ℝ⦄, 0 < yb → yb < y → 0 < zb → zb < z →
      crossSectionMass K i j y zb * crossSectionMass K i j yb z ≤
        crossSectionMass K i j y z * crossSectionMass K i j yb zb)
    {p : (ℝ × ℝ) × (ℝ × ℝ)}
    (hp : p ∈ {p : (ℝ × ℝ) × (ℝ × ℝ) |
      0 < p.1.2 ∧ p.1.2 < p.1.1 ∧ 0 < p.2.2 ∧ p.2.2 < p.2.1}) :
    0 ≤ covIntegrand K i j f g p := by
  obtain ⟨hyb, hy, hzb, hz⟩ := hp
  have hf_nonneg : 0 ≤ f p.1.1 - f p.1.2 :=
    sub_nonneg.mpr (hf_mono hyb.le (hyb.trans hy).le hy.le)
  have hg_nonneg : 0 ≤ g p.2.1 - g p.2.2 :=
    sub_nonneg.mpr (hg_mono hzb.le (hzb.trans hz).le hz.le)
  have hm_nonneg :
      0 ≤ crossSectionMass K i j p.1.1 p.2.1 * crossSectionMass K i j p.1.2 p.2.2 -
        crossSectionMass K i j p.1.1 p.2.2 * crossSectionMass K i j p.1.2 p.2.1 :=
    sub_nonneg.mpr (hmass hyb hy hzb hz)
  exact mul_nonneg (mul_nonneg hm_nonneg hf_nonneg) hg_nonneg

/-- **Nonpositive covariance criterion for unconditional bodies**: for any centered symmetric
unconditional convex body $K \subseteq \mathbb{R}^n$, $i \ne j$, and even functions
$f, g \colon \mathbb{R} \to \mathbb{R}$ nondecreasing on $[0, \infty)$, if
$m(y, z)\, m(\bar y, \bar z) \le m(y, \bar z)\, m(\bar y, z)$ for all $0 < \bar y < y$ and
$0 < \bar z < z$, then $\mathrm{cov}_{\mu_K}(f(X_i), g(X_j)) \le 0$. -/
theorem covariance_comp_coord_nonpos_of_isUnconditional {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCenteredSymmetricConvexBody K)
    (hunc : IsUnconditional K) {i j : Fin n} (hij : i ≠ j) {f g : ℝ → ℝ}
    (hf_even : Function.Even f) (hg_even : Function.Even g)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hg_mono : MonotoneOn g (Set.Ici 0))
    (hmass : ∀ ⦃y yb z zb : ℝ⦄, 0 < yb → yb < y → 0 < zb → zb < z →
      crossSectionMass K i j y z * crossSectionMass K i j yb zb ≤
        crossSectionMass K i j y zb * crossSectionMass K i j yb z) :
    ProbabilityTheory.covariance (fun x ↦ f (x i)) (fun x ↦ g (x j))
      (uniformBodyMeasure K) ≤ 0 := by
  rw [covariance_comp_coord_eq_sixteen_div_volume_sq_mul_integral_pos hK hunc hij hf_even hg_even
    (memLp_two_comp_coord_of_even_monotoneOn hK.isClosed.measurableSet hK.isBounded i
      hf_even hf_mono)
    (memLp_two_comp_coord_of_even_monotoneOn hK.isClosed.measurableSet hK.isBounded j
      hg_even hg_mono)]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (setIntegral_nonpos measurableSet_posConeFourCoords fun _ hp ↦
      covIntegrand_nonpos_on_posCone hf_mono hg_mono hmass hp)

/-- **Nonpositive covariance criterion for isotropic unconditional bodies**: for any centered
symmetric unconditional convex body $K \subseteq \mathbb{R}^n$ in isotropic position, $i \ne j$,
and even functions $f, g \colon \mathbb{R} \to \mathbb{R}$ nondecreasing on $[0, \infty)$, if
$m(y, z)\, m(\bar y, \bar z) \le m(y, \bar z)\, m(\bar y, z)$ for all $0 < \bar y < y$ and
$0 < \bar z < z$, then $\mathrm{cov}_{\mu_K}(f(X_i), g(X_j)) \le 0$. -/
theorem covariance_comp_coord_nonpos_of_crossSectionMass_le {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCenteredSymmetricConvexBody K)
    (hunc : IsUnconditional K) (hiso : IsIsotropic K) {i j : Fin n} (hij : i ≠ j)
    {f g : ℝ → ℝ} (hf_even : Function.Even f) (hg_even : Function.Even g)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hg_mono : MonotoneOn g (Set.Ici 0))
    (hmass : ∀ ⦃y yb z zb : ℝ⦄, 0 < yb → yb < y → 0 < zb → zb < z →
      crossSectionMass K i j y z * crossSectionMass K i j yb zb ≤
        crossSectionMass K i j y zb * crossSectionMass K i j yb z) :
    ProbabilityTheory.covariance (fun x ↦ f (x i)) (fun x ↦ g (x j))
      (uniformBodyMeasure K) ≤ 0 := by
  rw [covariance_comp_coord_eq_sixteen_mul_integral_pos hK hunc hiso hij hf_even hg_even
    (memLp_two_comp_coord_of_even_monotoneOn hK.isClosed.measurableSet hK.isBounded i
      hf_even hf_mono)
    (memLp_two_comp_coord_of_even_monotoneOn hK.isClosed.measurableSet hK.isBounded j
      hg_even hg_mono)]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (setIntegral_nonpos measurableSet_posConeFourCoords fun _ hp ↦
      covIntegrand_nonpos_on_posCone hf_mono hg_mono hmass hp)

/-- **Nonnegative covariance criterion for unconditional bodies**: for any centered symmetric
unconditional convex body $K \subseteq \mathbb{R}^n$, $i \ne j$, and even functions
$f, g \colon \mathbb{R} \to \mathbb{R}$ nondecreasing on $[0, \infty)$, if
$m(y, \bar z)\, m(\bar y, z) \le m(y, z)\, m(\bar y, \bar z)$ for all $0 < \bar y < y$ and
$0 < \bar z < z$, then $0 \le \mathrm{cov}_{\mu_K}(f(X_i), g(X_j))$. -/
theorem covariance_comp_coord_nonneg_of_isUnconditional {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCenteredSymmetricConvexBody K)
    (hunc : IsUnconditional K) {i j : Fin n} (hij : i ≠ j) {f g : ℝ → ℝ}
    (hf_even : Function.Even f) (hg_even : Function.Even g)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hg_mono : MonotoneOn g (Set.Ici 0))
    (hmass : ∀ ⦃y yb z zb : ℝ⦄, 0 < yb → yb < y → 0 < zb → zb < z →
      crossSectionMass K i j y zb * crossSectionMass K i j yb z ≤
        crossSectionMass K i j y z * crossSectionMass K i j yb zb) :
    0 ≤ ProbabilityTheory.covariance (fun x ↦ f (x i)) (fun x ↦ g (x j))
      (uniformBodyMeasure K) := by
  rw [covariance_comp_coord_eq_sixteen_div_volume_sq_mul_integral_pos hK hunc hij hf_even hg_even
    (memLp_two_comp_coord_of_even_monotoneOn hK.isClosed.measurableSet hK.isBounded i
      hf_even hf_mono)
    (memLp_two_comp_coord_of_even_monotoneOn hK.isClosed.measurableSet hK.isBounded j
      hg_even hg_mono)]
  exact mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_posConeFourCoords fun _ hp ↦
      covIntegrand_nonneg_on_posCone hf_mono hg_mono hmass hp)

/-- **Nonnegative covariance criterion for isotropic unconditional bodies**: for any centered
symmetric unconditional convex body $K \subseteq \mathbb{R}^n$ in isotropic position, $i \ne j$,
and even functions $f, g \colon \mathbb{R} \to \mathbb{R}$ nondecreasing on $[0, \infty)$, if
$m(y, \bar z)\, m(\bar y, z) \le m(y, z)\, m(\bar y, \bar z)$ for all $0 < \bar y < y$ and
$0 < \bar z < z$, then $0 \le \mathrm{cov}_{\mu_K}(f(X_i), g(X_j))$. -/
theorem covariance_comp_coord_nonneg_of_crossSectionMass_ge {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCenteredSymmetricConvexBody K)
    (hunc : IsUnconditional K) (hiso : IsIsotropic K) {i j : Fin n} (hij : i ≠ j)
    {f g : ℝ → ℝ} (hf_even : Function.Even f) (hg_even : Function.Even g)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hg_mono : MonotoneOn g (Set.Ici 0))
    (hmass : ∀ ⦃y yb z zb : ℝ⦄, 0 < yb → yb < y → 0 < zb → zb < z →
      crossSectionMass K i j y zb * crossSectionMass K i j yb z ≤
        crossSectionMass K i j y z * crossSectionMass K i j yb zb) :
    0 ≤ ProbabilityTheory.covariance (fun x ↦ f (x i)) (fun x ↦ g (x j))
      (uniformBodyMeasure K) := by
  rw [covariance_comp_coord_eq_sixteen_mul_integral_pos hK hunc hiso hij hf_even hg_even
    (memLp_two_comp_coord_of_even_monotoneOn hK.isClosed.measurableSet hK.isBounded i
      hf_even hf_mono)
    (memLp_two_comp_coord_of_even_monotoneOn hK.isClosed.measurableSet hK.isBounded j
      hg_even hg_mono)]
  exact mul_nonneg (by norm_num)
    (setIntegral_nonneg measurableSet_posConeFourCoords fun _ hp ↦
      covIntegrand_nonneg_on_posCone hf_mono hg_mono hmass hp)

/-- **Strict positivity criterion for coordinate covariance on unconditional bodies**: for any
centered symmetric unconditional convex body $K \subseteq \mathbb{R}^n$, $i \ne j$, and even
functions $f, g \colon \mathbb{R} \to \mathbb{R}$ strictly increasing on $[0, \infty)$, if
$m(y, \bar z)\, m(\bar y, z) \le m(y, z)\, m(\bar y, \bar z)$ throughout
$\{0 < \bar y < y,\, 0 < \bar z < z\}$ and the reverse difference
$m(y, z)\, m(\bar y, \bar z) - m(y, \bar z)\, m(\bar y, z)$ is bounded below by $\delta > 0$ on a
nonempty open product sub-box
$(a_1, b_1) \times (a_2, b_2) \times (c_1, d_1) \times (c_2, d_2)$ with $0 < a_2 < b_2 < a_1 < b_1$
and $0 < c_2 < d_2 < c_1 < d_1$, then $0 < \mathrm{cov}_{\mu_K}(f(X_i), g(X_j))$. -/
theorem covariance_comp_coord_pos_of_isUnconditional {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCenteredSymmetricConvexBody K)
    (hunc : IsUnconditional K) {i j : Fin n} (hij : i ≠ j) {f g : ℝ → ℝ}
    (hf_even : Function.Even f) (hg_even : Function.Even g)
    (hf_strict : StrictMonoOn f (Set.Ici 0)) (hg_strict : StrictMonoOn g (Set.Ici 0))
    (hmass : ∀ ⦃y yb z zb : ℝ⦄, 0 < yb → yb < y → 0 < zb → zb < z →
      crossSectionMass K i j y zb * crossSectionMass K i j yb z ≤
        crossSectionMass K i j y z * crossSectionMass K i j yb zb)
    {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ δ : ℝ}
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (hcd₁ : c₁ < d₁) (hcd₂ : c₂ < d₂) (hδ : 0 < δ)
    (ha₂ : 0 < a₂) (hba : b₂ < a₁) (hc₂ : 0 < c₂) (hdc : d₂ < c₁)
    (hbox : ∀ ⦃y yb z zb : ℝ⦄, y ∈ Set.Ioo a₁ b₁ → yb ∈ Set.Ioo a₂ b₂ →
      z ∈ Set.Ioo c₁ d₁ → zb ∈ Set.Ioo c₂ d₂ →
      δ ≤ crossSectionMass K i j y z * crossSectionMass K i j yb zb -
        crossSectionMass K i j y zb * crossSectionMass K i j yb z) :
    0 < ProbabilityTheory.covariance (fun x ↦ f (x i)) (fun x ↦ g (x j))
      (uniformBodyMeasure K) := by
  have hbody : IsConvexBody K := isConvexBody_of_isCenteredSymmetricConvexBody hK
  have hprob : IsProbabilityMeasure (uniformBodyMeasure K) :=
    isProbabilityMeasure_uniformBodyMeasure hbody.volume_ne_zero hbody.volume_ne_top
  have hf_mono : MonotoneOn f (Set.Ici 0) := hf_strict.monotoneOn
  have hg_mono : MonotoneOn g (Set.Ici 0) := hg_strict.monotoneOn
  have hf_lp :=
    memLp_two_comp_coord_of_even_monotoneOn hbody.measurableSet hK.isBounded i hf_even hf_mono
  have hg_lp :=
    memLp_two_comp_coord_of_even_monotoneOn hbody.measurableSet hK.isBounded j hg_even hg_mono
  have hcov_int : Integrable (covIntegrand K i j f g) volume :=
    integrable_crossSectionMass_covIntegrand hbody.measurableSet hbody.volumeReal_pos
      hbody.volume_ne_top hij (hf_lp.integrable one_le_two) (hg_lp.integrable one_le_two)
      (hf_lp.integrable_mul hg_lp)
  rw [covariance_comp_coord_eq_sixteen_div_volume_sq_mul_integral_pos hK hunc hij
    hf_even hg_even hf_lp hg_lp]
  let P₄ : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {p | 0 < p.1.2 ∧ p.1.2 < p.1.1 ∧ 0 < p.2.2 ∧ p.2.2 < p.2.1}
  let B : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂) ×ˢ (Set.Ioo c₁ d₁ ×ˢ Set.Ioo c₂ d₂)
  have hB_meas : MeasurableSet B :=
    (measurableSet_Ioo.prod measurableSet_Ioo).prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have hB_sub : B ⊆ P₄ := by
    rintro ⟨⟨y, yb⟩, ⟨z, zb⟩⟩ ⟨⟨hy, hyb⟩, ⟨hz, hzb⟩⟩
    exact ⟨ha₂.trans hyb.1, (hyb.2.trans hba).trans hy.1,
      hc₂.trans hzb.1, (hzb.2.trans hdc).trans hz.1⟩
  have hB_vol : volume B =
      (ENNReal.ofReal (b₁ - a₁) * ENNReal.ofReal (b₂ - a₂)) *
        (ENNReal.ofReal (d₁ - c₁) * ENNReal.ofReal (d₂ - c₂)) := by
    change ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))) B = _
    rw [Measure.prod_prod]
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) *
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) (Ioo c₁ d₁ ×ˢ Ioo c₂ d₂) = _
    rw [Measure.prod_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      Real.volume_Ioo, Real.volume_Ioo]
  have hB_fin : volume B ≠ ⊤ := by
    rw [hB_vol]
    exact (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne
  have hB_pos : 0 < volume.real B := by
    rw [measureReal_def, hB_vol, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_pos.mpr hab₁).le, ENNReal.toReal_ofReal (sub_pos.mpr hab₂).le,
      ENNReal.toReal_ofReal (sub_pos.mpr hcd₁).le, ENNReal.toReal_ofReal (sub_pos.mpr hcd₂).le]
    exact mul_pos (mul_pos (sub_pos.mpr hab₁) (sub_pos.mpr hab₂))
      (mul_pos (sub_pos.mpr hcd₁) (sub_pos.mpr hcd₂))
  let c₀ : ℝ := δ * (f a₁ - f b₂) * (g c₁ - g d₂)
  have hfa_pos : 0 < f a₁ - f b₂ :=
    sub_pos.mpr (hf_strict (ha₂.trans hab₂).le ((ha₂.trans hab₂).trans hba).le hba)
  have hgc_pos : 0 < g c₁ - g d₂ :=
    sub_pos.mpr (hg_strict (hc₂.trans hcd₂).le ((hc₂.trans hcd₂).trans hdc).le hdc)
  have hc₀_pos : 0 < c₀ := mul_pos (mul_pos hδ hfa_pos) hgc_pos
  have hlo_box : ∀ p ∈ B, c₀ ≤ covIntegrand K i j f g p := by
    rintro ⟨⟨y, yb⟩, ⟨z, zb⟩⟩ ⟨⟨hy, hyb⟩, ⟨hz, hzb⟩⟩
    have ha₁0 : (0 : ℝ) ≤ a₁ := ((ha₂.trans hab₂).trans hba).le
    have hc₁0 : (0 : ℝ) ≤ c₁ := ((hc₂.trans hcd₂).trans hdc).le
    have hf_gap : f a₁ - f b₂ ≤ f y - f yb :=
      sub_le_sub (hf_mono ha₁0 (ha₁0.trans hy.1.le) hy.1.le)
        (hf_mono (ha₂.trans hyb.1).le (ha₂.trans hab₂).le hyb.2.le)
    have hg_gap : g c₁ - g d₂ ≤ g z - g zb :=
      sub_le_sub (hg_mono hc₁0 (hc₁0.trans hz.1.le) hz.1.le)
        (hg_mono (hc₂.trans hzb.1).le (hc₂.trans hcd₂).le hzb.2.le)
    have hm_gap : δ ≤
        crossSectionMass K i j y z * crossSectionMass K i j yb zb -
          crossSectionMass K i j y zb * crossSectionMass K i j yb z :=
      hbox hy hyb hz hzb
    exact mul_le_mul (mul_le_mul hm_gap hf_gap hfa_pos.le (hδ.le.trans hm_gap))
      hg_gap hgc_pos.le
      (mul_nonneg (hδ.le.trans hm_gap) (hfa_pos.le.trans hf_gap))
  have hint_pos : 0 < ∫ p in P₄, covIntegrand K i j f g p := by
    calc 0 < volume.real B * c₀ := mul_pos hB_pos hc₀_pos
      _ = ∫ _ in B, c₀ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ p in B, covIntegrand K i j f g p :=
          setIntegral_mono_on (integrableOn_const hB_fin) hcov_int.integrableOn hB_meas hlo_box
      _ ≤ ∫ p in P₄, covIntegrand K i j f g p :=
          setIntegral_mono_set hcov_int.integrableOn
            ((ae_restrict_mem measurableSet_posConeFourCoords).mono fun _ hp ↦
              covIntegrand_nonneg_on_posCone hf_mono hg_mono hmass hp)
            hB_sub.eventuallySubset
  have hvolK_pos : 0 < volume.real K := hbody.volumeReal_pos
  exact mul_pos (by positivity) hint_pos

end Papers.arxiv_0803_0433

end
