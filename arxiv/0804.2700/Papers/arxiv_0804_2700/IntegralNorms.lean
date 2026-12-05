module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Rufty, "Four Properties of Reproducing
   Kernel Hilbert Spaces", arXiv:0804.2700v1, https://arxiv.org/abs/0804.2700. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_0804_2700.ReproducingProperties
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniqueness of Norms for a Reproducing Kernel, Fubini Derivation, and Operator Transformations

This module formalizes Property (4) of reproducing kernel Hilbert spaces, its explicit weighted
integral rearrangement proof via Fubini's theorem, its extension to weighted Dirichlet inner
products with intrinsic gradient terms, and the transformation of norms and symmetric reproducing
kernels under coercive self-adjoint linear operators from Alan Rufty, *Four Properties of
Reproducing Kernel Hilbert Spaces* (`arXiv:0804.2700v1`,
`main.tex`, Section 2), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-0804.2700».rkhsKernel_eq_of_same_reproducingKernel`,
  `Papers.«arxiv-0804.2700».equivOfSameReproducingKernel`,
  `Papers.«arxiv-0804.2700».existsUnique_linearIsometryEquiv_of_same_reproducingKernel`: two
  complete scalar real `RKHS`s over $\Omega$ sharing the same reproducing kernel have identical
  operator-valued kernels and admit a unique function-preserving linear isometric equivalence.
- `Papers.«arxiv-0804.2700».same_admissible_functions_of_same_reproducingKernel`,
  `Papers.«arxiv-0804.2700».norm_eq_of_same_reproducingKernel`,
  `Papers.«arxiv-0804.2700».inner_eq_of_same_reproducingKernel`,
  `Papers.«arxiv-0804.2700».ne_reproducingKernel_of_ne_norm`: sharing a reproducing kernel forces
  identical admissible functions, norms, and inner products; contrapositively, distinct norms
  cannot share the same reproducing kernel.
- `Papers.«arxiv-0804.2700».exists_inner_ne_of_exists_norm_ne`,
  `Papers.«arxiv-0804.2700».not_ae_eq_weight_of_exists_inner_ne`,
  `Papers.«arxiv-0804.2700».ne_weight_of_exists_norm_ne`,
  `Papers.«arxiv-0804.2700».weightedIntegralInner_eq_of_same_reproducingKernel`,
  `Papers.«arxiv-0804.2700».ne_reproducingKernel_of_ne_weightedIntegralInner`: norm distinctness on
  weighted $L^2$ spaces implies inner-product distinctness and weight distinctness $\mu_A \ne
  \mu_B$ (even almost everywhere), and forces distinct reproducing kernels.
- `Papers.«arxiv-0804.2700».weightedIntegralInner_left_expand`,
  `Papers.«arxiv-0804.2700».weightedIntegralInner_fubini_swap`,
  `Papers.«arxiv-0804.2700».weightedIntegralInner_right_collapse`,
  `Papers.«arxiv-0804.2700».weightedIntegralInner_eq_via_fubini`,
  `Papers.«arxiv-0804.2700».norm_eq_via_fubini`,
  `Papers.«arxiv-0804.2700».integrable_prod_kernel_of_diag_integrable`: the paper's explicit
  integral-rearrangement derivation of inner-product and norm equality via Fubini's theorem
  without completeness or separable-basis assumptions, together with diagonal-integrability
  criteria ensuring product integrability.
- `Papers.«arxiv-0804.2700».weightedDirichletInner_eq_of_same_reproducingKernel`,
  `Papers.«arxiv-0804.2700».ne_reproducingKernel_of_ne_weightedDirichletInner`: extension of
  kernel-determines-inner-product to weighted Dirichlet spaces with gradient terms.
- `Papers.«arxiv-0804.2700».OperatorTransformedSpace`,
  `Papers.«arxiv-0804.2700».isReproducingKernel_operatorTransformedSpace`,
  `Papers.«arxiv-0804.2700».ne_operatorTransformedKernel_of_ne_refl`,
  `Papers.«arxiv-0804.2700».scaleEquiv`,
  `Papers.«arxiv-0804.2700».subspaceScaleEquiv`: transformation of an `RKHS` norm by a coercive
  self-adjoint continuous linear equivalence $A : H \simeq_L H$ to form $\langle f, g\rangle_A =
  \langle A f, g\rangle_H$ with transformed symmetric reproducing kernel $(P, Q) \mapsto
  (A^{-1} K(P, \cdot))(Q)$, instantiated for positive scalar rescalings and anisotropic orthogonal
  subspace scalings.

## Source correspondence

- `main.tex`, Section 2 (lines 101 and 118, Property (4) for
  general Hilbert quadratic-form inner products): `rkhsKernel_eq_of_same_reproducingKernel`,
  `equivOfSameReproducingKernel`, `existsUnique_linearIsometryEquiv_of_same_reproducingKernel`,
  `same_admissible_functions_of_same_reproducingKernel`, `norm_eq_of_same_reproducingKernel`,
  `inner_eq_of_same_reproducingKernel`, `ne_reproducingKernel_of_ne_norm`.
- `main.tex`, Section 2 (lines 101 and 110–114, weighted
  integral inner products, weight distinctness, and Fubini integral-rearrangement proof):
  `exists_inner_ne_of_exists_norm_ne`, `not_ae_eq_weight_of_exists_inner_ne`,
  `ne_weight_of_exists_norm_ne`, `weightedIntegralInner_eq_of_same_reproducingKernel`,
  `ne_reproducingKernel_of_ne_weightedIntegralInner`, `weightedIntegralInner_left_expand`,
  `weightedIntegralInner_fubini_swap`, `weightedIntegralInner_right_collapse`,
  `weightedIntegralInner_eq_via_fubini`, `norm_eq_via_fubini`,
  `integrable_prod_kernel_of_diag_integrable`.
- `main.tex`, Section 2 (line 115, generalization to weighted
  Dirichlet inner products with gradient terms):
  `weightedDirichletInner_eq_of_same_reproducingKernel`,
  `ne_reproducingKernel_of_ne_weightedDirichletInner`,
  `not_ae_eq_weights_of_exists_dirichlet_inner_ne`.
- `main.tex`, Section 2 (line 118, positive-definite linear
  operator / Moritz representer transformation of norms and symmetric reproducing kernels):
  `OperatorTransformedSpace`, `isReproducingKernel_operatorTransformedSpace`,
  `operatorTransformedKernel_symm`, `ne_operatorTransformedKernel_of_ne_refl`, `scaleEquiv`,
  `isReproducingKernel_scaleEquiv`, `ne_scaledReproducingKernel_of_ne_one`, `subspaceScaleEquiv`.
-/

public noncomputable section

open InnerProductSpace MeasureTheory

namespace Papers.arxiv_0804_2700

/-! ### 1. General Hilbert uniqueness of admissible functions, inner product, and norm -/

section GeneralHilbertUniqueness

variable {Ω H_A H_B : Type*}
  [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [CompleteSpace H_A] [RKHS ℝ H_A Ω ℝ]
  [NormedAddCommGroup H_B] [InnerProductSpace ℝ H_B] [CompleteSpace H_B] [RKHS ℝ H_B Ω ℝ]

/-- Two complete scalar real reproducing kernel Hilbert spaces over $\Omega$ that admit the same
scalar reproducing kernel $K$ have identical operator-valued kernels `RKHS.kernel`. -/
theorem rkhsKernel_eq_of_same_reproducingKernel {K : Ω → Ω → ℝ}
    (hA : IsReproducingKernel H_A K) (hB : IsReproducingKernel H_B K) :
    RKHS.kernel H_A = RKHS.kernel H_B := by
  have hKA := isReproducingKernel_iff_eq_rkhsKernel.mp hA
  have hKB := isReproducingKernel_iff_eq_rkhsKernel.mp hB
  refine Matrix.ext fun P Q ↦ ContinuousLinearMap.ext_ring ?_
  exact (congr_fun₂ hKA P Q).symm.trans (congr_fun₂ hKB P Q)

/-- Canonical function-preserving linear isometric equivalence between two complete scalar real
reproducing kernel Hilbert spaces sharing the same reproducing kernel $K$. -/
def equivOfSameReproducingKernel {K : Ω → Ω → ℝ}
    (hA : IsReproducingKernel H_A K) (hB : IsReproducingKernel H_B K) :
    H_A ≃ₗᵢ[ℝ] H_B :=
  RKHS.equiv (rkhsKernel_eq_of_same_reproducingKernel hA hB)

/-- Definitional unfolding of `equivOfSameReproducingKernel`. -/
theorem equivOfSameReproducingKernel_def {K : Ω → Ω → ℝ}
    (hA : IsReproducingKernel H_A K) (hB : IsReproducingKernel H_B K) :
    equivOfSameReproducingKernel hA hB =
      RKHS.equiv (rkhsKernel_eq_of_same_reproducingKernel hA hB) := by
  rfl

/-- Applying `equivOfSameReproducingKernel` preserves the underlying function on $\Omega$. -/
@[simp, grind =]
theorem coe_equivOfSameReproducingKernel {K : Ω → Ω → ℝ}
    (hA : IsReproducingKernel H_A K) (hB : IsReproducingKernel H_B K) (f : H_A) :
    ⇑(equivOfSameReproducingKernel hA hB f) = ⇑f :=
  RKHS.coe_equiv (rkhsKernel_eq_of_same_reproducingKernel hA hB) f

/-- There exists a unique linear isometric equivalence $H_A \simeq_{l i} H_B$ preserving underlying
functions on $\Omega$ whenever $H_A$ and $H_B$ share the same reproducing kernel. -/
theorem existsUnique_linearIsometryEquiv_of_same_reproducingKernel {K : Ω → Ω → ℝ}
    (hA : IsReproducingKernel H_A K) (hB : IsReproducingKernel H_B K) :
    ∃! e : H_A ≃ₗᵢ[ℝ] H_B, ∀ f : H_A, ⇑(e f) = ⇑f := by
  refine ⟨equivOfSameReproducingKernel hA hB, coe_equivOfSameReproducingKernel hA hB, ?_⟩
  intro e' he'
  refine LinearIsometryEquiv.ext fun f ↦ DFunLike.coe_injective ?_
  rw [he' f, coe_equivOfSameReproducingKernel]

/-- Two complete scalar real reproducing kernel Hilbert spaces over $\Omega$ with the same
reproducing kernel consist of the exact same admissible functions $g : \Omega \to \mathbb{R}$. -/
theorem same_admissible_functions_of_same_reproducingKernel {K : Ω → Ω → ℝ}
    (hA : IsReproducingKernel H_A K) (hB : IsReproducingKernel H_B K) (g : Ω → ℝ) :
    (∃ fA : H_A, ⇑fA = g) ↔ (∃ fB : H_B, ⇑fB = g) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨fA, rfl⟩
    exact ⟨equivOfSameReproducingKernel hA hB fA, coe_equivOfSameReproducingKernel hA hB fA⟩
  · rintro ⟨fB, rfl⟩
    exact ⟨equivOfSameReproducingKernel hB hA fB, coe_equivOfSameReproducingKernel hB hA fB⟩

/-- Elements representing the same function in two complete scalar real reproducing kernel Hilbert
spaces with a shared reproducing kernel have equal norms. -/
theorem norm_eq_of_same_reproducingKernel {K : Ω → Ω → ℝ}
    (hA : IsReproducingKernel H_A K) (hB : IsReproducingKernel H_B K)
    {fA : H_A} {fB : H_B} (hf : ⇑fA = ⇑fB) :
    ‖fA‖ = ‖fB‖ := by
  have hfB : equivOfSameReproducingKernel hA hB fA = fB :=
    DFunLike.coe_injective ((coe_equivOfSameReproducingKernel hA hB fA).trans hf)
  rw [← hfB, LinearIsometryEquiv.norm_map]

/-- Pairs of elements representing the same functions in two complete scalar real reproducing
kernel Hilbert spaces with a shared reproducing kernel have equal inner products. -/
theorem inner_eq_of_same_reproducingKernel {K : Ω → Ω → ℝ}
    (hA : IsReproducingKernel H_A K) (hB : IsReproducingKernel H_B K)
    {fA gA : H_A} {fB gB : H_B} (hf : ⇑fA = ⇑fB) (hg : ⇑gA = ⇑gB) :
    ⟪fA, gA⟫_ℝ = ⟪fB, gB⟫_ℝ := by
  have hfB : equivOfSameReproducingKernel hA hB fA = fB :=
    DFunLike.coe_injective ((coe_equivOfSameReproducingKernel hA hB fA).trans hf)
  have hgB : equivOfSameReproducingKernel hA hB gA = gB :=
    DFunLike.coe_injective ((coe_equivOfSameReproducingKernel hA hB gA).trans hg)
  rw [← hfB, ← hgB, LinearIsometryEquiv.inner_map_map]

/-- Two complete scalar real reproducing kernel Hilbert spaces that assign different norms to some
common underlying function cannot share the same reproducing kernel. -/
theorem ne_reproducingKernel_of_ne_norm {K_A K_B : Ω → Ω → ℝ}
    (hA : IsReproducingKernel H_A K_A) (hB : IsReproducingKernel H_B K_B)
    (hne : ∃ (fA : H_A) (fB : H_B), ⇑fA = ⇑fB ∧ ‖fA‖ ≠ ‖fB‖) :
    K_A ≠ K_B := by
  rintro rfl
  rcases hne with ⟨fA, fB, hf, hnorm⟩
  exact hnorm (norm_eq_of_same_reproducingKernel hA hB hf)

/-- Two complete scalar real reproducing kernel Hilbert spaces that assign different inner products
to some pair of common underlying functions cannot share the same reproducing kernel. -/
theorem ne_reproducingKernel_of_ne_inner {K_A K_B : Ω → Ω → ℝ}
    (hA : IsReproducingKernel H_A K_A) (hB : IsReproducingKernel H_B K_B)
    (hne : ∃ (fA gA : H_A) (fB gB : H_B), ⇑fA = ⇑fB ∧ ⇑gA = ⇑gB ∧ ⟪fA, gA⟫_ℝ ≠ ⟪fB, gB⟫_ℝ) :
    K_A ≠ K_B := by
  rintro rfl
  rcases hne with ⟨fA, gA, fB, gB, hf, hg, hinner⟩
  exact hinner (inner_eq_of_same_reproducingKernel hA hB hf hg)

end GeneralHilbertUniqueness

/-! ### 2. Weighted $L^2$ integral norms, weight distinctness, and Fubini derivation -/

section WeightedIntegralNorms

/-- If two real inner product spaces of functions on $\Omega$ assign different norms to some common
function, then they assign different inner products to some pair of common functions. -/
theorem exists_inner_ne_of_exists_norm_ne
    {Ω H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [FunLike H_A Ω ℝ]
    [NormedAddCommGroup H_B] [InnerProductSpace ℝ H_B] [FunLike H_B Ω ℝ]
    (hne : ∃ (fA : H_A) (fB : H_B), ⇑fA = ⇑fB ∧ ‖fA‖ ≠ ‖fB‖) :
    ∃ (fA gA : H_A) (fB gB : H_B), ⇑fA = ⇑fB ∧ ⇑gA = ⇑gB ∧ ⟪fA, gA⟫_ℝ ≠ ⟪fB, gB⟫_ℝ := by
  rcases hne with ⟨fA, fB, hf, hnorm⟩
  refine ⟨fA, fA, fB, fB, hf, hf, fun hinner ↦ hnorm ?_⟩
  refine (sq_eq_sq₀ (norm_nonneg fA) (norm_nonneg fB)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner]

/-- Almost-everywhere equal weight functions define identical weighted integral pairings. -/
theorem weightedIntegralInner_congr_ae
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {μ_A μ_B : Ω → ℝ}
    (hμ : μ_A =ᵐ[MeasureTheory.volume] μ_B) (f g : Ω → ℝ) :
    weightedIntegralInner Ω μ_A f g = weightedIntegralInner Ω μ_B f g := by
  rw [weightedIntegralInner_def, weightedIntegralInner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hμ] with x hx
  rw [hx]

/-- If two weighted integral inner product spaces over the same region $\Omega \subseteq
\mathbb{R}^3$ assign distinct inner products to some pair of common functions, then their weight
functions are not almost-everywhere equal. -/
theorem not_ae_eq_weight_of_exists_inner_ne
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [FunLike H_A Ω ℝ]
    [NormedAddCommGroup H_B] [InnerProductSpace ℝ H_B] [FunLike H_B Ω ℝ]
    {μ_A μ_B : Ω → ℝ}
    (hIntA : IsWeightedIntegralInner Ω H_A μ_A)
    (hIntB : IsWeightedIntegralInner Ω H_B μ_B)
    (hne : ∃ (fA gA : H_A) (fB gB : H_B), ⇑fA = ⇑fB ∧ ⇑gA = ⇑gB ∧ ⟪fA, gA⟫_ℝ ≠ ⟪fB, gB⟫_ℝ) :
    ¬ (μ_A =ᵐ[MeasureTheory.volume] μ_B) := by
  intro hμ
  rcases hne with ⟨fA, gA, fB, gB, hf, hg, hinner⟩
  apply hinner
  rw [(isWeightedIntegralInner_iff.mp hIntA).2 fA gA,
    (isWeightedIntegralInner_iff.mp hIntB).2 fB gB, hf, hg]
  exact weightedIntegralInner_congr_ae hμ fB gB

/-- If two weighted integral inner product spaces over the same region $\Omega \subseteq
\mathbb{R}^3$ assign distinct norms to some common function, then their weight functions are not
almost-everywhere equal. -/
theorem not_ae_eq_weight_of_exists_norm_ne
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [FunLike H_A Ω ℝ]
    [NormedAddCommGroup H_B] [InnerProductSpace ℝ H_B] [FunLike H_B Ω ℝ]
    {μ_A μ_B : Ω → ℝ}
    (hIntA : IsWeightedIntegralInner Ω H_A μ_A)
    (hIntB : IsWeightedIntegralInner Ω H_B μ_B)
    (hne : ∃ (fA : H_A) (fB : H_B), ⇑fA = ⇑fB ∧ ‖fA‖ ≠ ‖fB‖) :
    ¬ (μ_A =ᵐ[MeasureTheory.volume] μ_B) :=
  not_ae_eq_weight_of_exists_inner_ne hIntA hIntB (exists_inner_ne_of_exists_norm_ne hne)

/-- If two weighted integral inner product spaces over $\Omega \subseteq \mathbb{R}^3$ assign
distinct norms to some common function, then their weight functions are distinct ($\mu_A \ne
\mu_B$). -/
theorem ne_weight_of_exists_norm_ne
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [FunLike H_A Ω ℝ]
    [NormedAddCommGroup H_B] [InnerProductSpace ℝ H_B] [FunLike H_B Ω ℝ]
    {μ_A μ_B : Ω → ℝ}
    (hIntA : IsWeightedIntegralInner Ω H_A μ_A)
    (hIntB : IsWeightedIntegralInner Ω H_B μ_B)
    (hne : ∃ (fA : H_A) (fB : H_B), ⇑fA = ⇑fB ∧ ‖fA‖ ≠ ‖fB‖) :
    μ_A ≠ μ_B := by
  rintro rfl
  exact not_ae_eq_weight_of_exists_norm_ne hIntA hIntB hne Filter.EventuallyEq.rfl

/-- For complete scalar real reproducing kernel Hilbert spaces over $\Omega \subseteq \mathbb{R}^3$
whose inner products are given by weighted integrals with weights $\mu_A$ and $\mu_B$, sharing a
reproducing kernel forces equality of the weighted integral pairings on all common functions. -/
theorem weightedIntegralInner_eq_of_same_reproducingKernel
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [CompleteSpace H_A] [RKHS ℝ H_A Ω ℝ]
    [NormedAddCommGroup H_B] [InnerProductSpace ℝ H_B] [CompleteSpace H_B] [RKHS ℝ H_B Ω ℝ]
    {μ_A μ_B : Ω → ℝ} {K : Ω → Ω → ℝ}
    (hIntA : IsWeightedIntegralInner Ω H_A μ_A)
    (hIntB : IsWeightedIntegralInner Ω H_B μ_B)
    (hKA : IsReproducingKernel H_A K) (hKB : IsReproducingKernel H_B K)
    {fA gA : H_A} {fB gB : H_B} (hf : ⇑fA = ⇑fB) (hg : ⇑gA = ⇑gB) :
    weightedIntegralInner Ω μ_A fA gA = weightedIntegralInner Ω μ_B fB gB := by
  rw [← (isWeightedIntegralInner_iff.mp hIntA).2 fA gA,
    ← (isWeightedIntegralInner_iff.mp hIntB).2 fB gB]
  exact inner_eq_of_same_reproducingKernel hKA hKB hf hg

/-- Complete weighted-$L^2$ reproducing kernel Hilbert spaces over $\Omega \subseteq \mathbb{R}^3$
whose weighted integral pairings differ on some pair of common functions cannot share the same
reproducing kernel. -/
theorem ne_reproducingKernel_of_ne_weightedIntegralInner
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [CompleteSpace H_A] [RKHS ℝ H_A Ω ℝ]
    [NormedAddCommGroup H_B] [InnerProductSpace ℝ H_B] [CompleteSpace H_B] [RKHS ℝ H_B Ω ℝ]
    {μ_A μ_B : Ω → ℝ} {K_A K_B : Ω → Ω → ℝ}
    (hIntA : IsWeightedIntegralInner Ω H_A μ_A)
    (hIntB : IsWeightedIntegralInner Ω H_B μ_B)
    (hKA : IsReproducingKernel H_A K_A) (hKB : IsReproducingKernel H_B K_B)
    (hne : ∃ (fA gA : H_A) (fB gB : H_B),
      ⇑fA = ⇑fB ∧ ⇑gA = ⇑gB ∧
      weightedIntegralInner Ω μ_A fA gA ≠ weightedIntegralInner Ω μ_B fB gB) :
    K_A ≠ K_B := by
  rintro rfl
  rcases hne with ⟨fA, gA, fB, gB, hf, hg, hneq⟩
  exact hneq (weightedIntegralInner_eq_of_same_reproducingKernel hIntA hIntB hKA hKB hf hg)

private instance sigmaFinite_subtype_volume (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    SigmaFinite (MeasureTheory.volume : MeasureTheory.Measure Ω) := by
  let s : ℕ → Set Ω := fun n ↦ Subtype.val ⁻¹' MeasureTheory.spanningSets MeasureTheory.volume n
  refine ⟨⟨{
    set := s
    set_mem := fun _ ↦ Set.mem_univ _
    finite := fun n ↦ ?_
    spanning := ?_ }⟩⟩
  · have hs_meas : MeasurableSet (s n) :=
      measurable_subtype_coe (MeasureTheory.measurableSet_spanningSets MeasureTheory.volume n)
    calc
      (MeasureTheory.volume : MeasureTheory.Measure Ω) (s n)
        = MeasureTheory.volume.comap Subtype.val (s n) := rfl
      _ ≤ MeasureTheory.volume (Subtype.val '' s n) :=
        MeasureTheory.Measure.comap_apply_le Subtype.val MeasureTheory.volume
          hs_meas.nullMeasurableSet
      _ ≤ MeasureTheory.volume (MeasureTheory.spanningSets MeasureTheory.volume n) :=
        MeasureTheory.measure_mono (Set.image_preimage_subset _ _)
      _ < ⊤ := MeasureTheory.measure_spanningSets_lt_top MeasureTheory.volume n
  · rw [← Set.preimage_iUnion, MeasureTheory.iUnion_spanningSets, Set.preimage_univ]

/-- Left expansion in the integral-rearrangement argument: using the reproducing identity of $K$ in
$H_B$ and symmetry of $K$, the $H_A$-inner product $\langle f_A, g_A\rangle_A$ expands as the
iterated integral $\int_\Omega \bigl(\int_\Omega K(P, X)\,f_B(P)\,\mu_B(P)\,dP\bigr)\,g_A(X)\,
\mu_A(X)\,dX$. -/
theorem weightedIntegralInner_left_expand
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [FunLike H_A Ω ℝ]
    [NormedAddCommGroup H_B] [InnerProductSpace ℝ H_B] [FunLike H_B Ω ℝ]
    {μ_A μ_B : Ω → ℝ} {K : Ω → Ω → ℝ}
    (hIntA : IsWeightedIntegralInner Ω H_A μ_A)
    (hIntB : IsWeightedIntegralInner Ω H_B μ_B)
    (hKB : IsReproducingKernel H_B K)
    {fA : H_A} (gA : H_A) {fB : H_B} (hf : ⇑fA = ⇑fB) :
    ⟪fA, gA⟫_ℝ = ∫ X : Ω, (∫ P : Ω, K P X * fB P * μ_B P) * gA X * μ_A X := by
  rw [(isWeightedIntegralInner_iff.mp hIntA).2 fA gA, weightedIntegralInner_def]
  congr 1
  ext X
  have hfX : fA X = ∫ P : Ω, K P X * fB P * μ_B P := by
    rw [congr_fun hf X, ← inner_reproducingSlice_left hKB X fB,
      (isWeightedIntegralInner_iff.mp hIntB).2 (reproducingSlice hKB X) fB,
      weightedIntegralInner_def]
    congr 1
    ext P
    rw [reproducingSlice_apply hKB X P, reproducingKernel_symm hKB X P]
  rw [hfX]

/-- Fubini interchange step in the integral-rearrangement argument: when the joint kernel-weighted
product is integrable on $\Omega \times \Omega$, the order of integration over $X$ and $P$ can be
swapped. -/
theorem weightedIntegralInner_fubini_swap
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {μ_A μ_B fB gA : Ω → ℝ} {K : Ω → Ω → ℝ}
    (hprod : MeasureTheory.Integrable
      (fun px : Ω × Ω ↦ K px.1 px.2 * fB px.1 * μ_B px.1 * gA px.2 * μ_A px.2)) :
    (∫ X : Ω, (∫ P : Ω, K P X * fB P * μ_B P) * gA X * μ_A X) =
      ∫ P : Ω, (∫ X : Ω, K P X * gA X * μ_A X) * fB P * μ_B P := by
  have hL : (∫ X : Ω, (∫ P : Ω, K P X * fB P * μ_B P) * gA X * μ_A X) =
      ∫ X : Ω, ∫ P : Ω, K P X * fB P * μ_B P * gA X * μ_A X := by
    congr 1
    ext X
    rw [← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_mul_const]
  have hR : (∫ P : Ω, (∫ X : Ω, K P X * gA X * μ_A X) * fB P * μ_B P) =
      ∫ P : Ω, ∫ X : Ω, K P X * fB P * μ_B P * gA X * μ_A X := by
    congr 1
    ext P
    rw [← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_mul_const]
    congr 1
    ext X
    ring
  rw [hL, hR]
  exact (MeasureTheory.integral_integral_swap hprod).symm

/-- Right collapse in the integral-rearrangement argument: using the reproducing identity of $K$ in
$H_A$ and symmetry of the real inner product in $H_B$, the swapped iterated integral collapses to
$\langle f_B, g_B\rangle_B$. -/
theorem weightedIntegralInner_right_collapse
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [FunLike H_A Ω ℝ]
    [NormedAddCommGroup H_B] [InnerProductSpace ℝ H_B] [FunLike H_B Ω ℝ]
    {μ_A μ_B : Ω → ℝ} {K : Ω → Ω → ℝ}
    (hIntA : IsWeightedIntegralInner Ω H_A μ_A)
    (hIntB : IsWeightedIntegralInner Ω H_B μ_B)
    (hKA : IsReproducingKernel H_A K)
    {gA : H_A} (fB : H_B) {gB : H_B} (hg : ⇑gA = ⇑gB) :
    (∫ P : Ω, (∫ X : Ω, K P X * gA X * μ_A X) * fB P * μ_B P) = ⟪fB, gB⟫_ℝ := by
  have hcollapse : (∫ P : Ω, (∫ X : Ω, K P X * gA X * μ_A X) * fB P * μ_B P) =
      ∫ P : Ω, gB P * fB P * μ_B P := by
    congr 1
    ext P
    have hgP : (∫ X : Ω, K P X * gA X * μ_A X) = gB P := by
      have hslice : (∫ X : Ω, K P X * gA X * μ_A X) =
          weightedIntegralInner Ω μ_A ⇑(reproducingSlice hKA P) ⇑gA := by
        rw [weightedIntegralInner_def]
        congr 1
        ext X
        rw [reproducingSlice_apply hKA P X]
      rw [hslice, ← (isWeightedIntegralInner_iff.mp hIntA).2 (reproducingSlice hKA P) gA,
        inner_reproducingSlice_left hKA P gA, congr_fun hg P]
    rw [hgP]
  rw [hcollapse, ← weightedIntegralInner_def,
    ← (isWeightedIntegralInner_iff.mp hIntB).2 gB fB, real_inner_comm]

/-- Complete Fubini integral-rearrangement derivation of inner-product equality for weighted
integral inner product spaces sharing a reproducing kernel $K$, without requiring completeness or a
countable basis. -/
theorem weightedIntegralInner_eq_via_fubini
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [FunLike H_A Ω ℝ]
    [NormedAddCommGroup H_B] [InnerProductSpace ℝ H_B] [FunLike H_B Ω ℝ]
    {μ_A μ_B : Ω → ℝ} {K : Ω → Ω → ℝ}
    (hIntA : IsWeightedIntegralInner Ω H_A μ_A)
    (hIntB : IsWeightedIntegralInner Ω H_B μ_B)
    (hKA : IsReproducingKernel H_A K)
    (hKB : IsReproducingKernel H_B K)
    {fA gA : H_A} {fB gB : H_B} (hf : ⇑fA = ⇑fB) (hg : ⇑gA = ⇑gB)
    (hprod : MeasureTheory.Integrable
      (fun px : Ω × Ω ↦ K px.1 px.2 * fB px.1 * μ_B px.1 * gA px.2 * μ_A px.2)) :
    ⟪fA, gA⟫_ℝ = ⟪fB, gB⟫_ℝ :=
  (weightedIntegralInner_left_expand hIntA hIntB hKB gA hf).trans
    ((weightedIntegralInner_fubini_swap hprod).trans
      (weightedIntegralInner_right_collapse hIntA hIntB hKA fB hg))

/-- Norm equality via the Fubini integral-rearrangement derivation for pre-Hilbert weighted
integral function spaces sharing a reproducing kernel $K$. -/
theorem norm_eq_via_fubini
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [FunLike H_A Ω ℝ]
    [NormedAddCommGroup H_B] [InnerProductSpace ℝ H_B] [FunLike H_B Ω ℝ]
    {μ_A μ_B : Ω → ℝ} {K : Ω → Ω → ℝ}
    (hIntA : IsWeightedIntegralInner Ω H_A μ_A)
    (hIntB : IsWeightedIntegralInner Ω H_B μ_B)
    (hKA : IsReproducingKernel H_A K)
    (hKB : IsReproducingKernel H_B K)
    {fA : H_A} {fB : H_B} (hf : ⇑fA = ⇑fB)
    (hprod : MeasureTheory.Integrable
      (fun px : Ω × Ω ↦ K px.1 px.2 * fB px.1 * μ_B px.1 * fA px.2 * μ_A px.2)) :
    ‖fA‖ = ‖fB‖ := by
  have hinner := weightedIntegralInner_eq_via_fubini hIntA hIntB hKA hKB hf hf hprod
  refine (sq_eq_sq₀ (norm_nonneg fA) (norm_nonneg fB)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner]

/-- Diagonal integrability criterion for the Fubini product integrand: if $K$ is jointly measurable,
$\mu_A, \mu_B \ge 0$ are measurable, and the weighted kernel diagonals $P \mapsto K(P, P)\,\mu_B(P)$
and $X \mapsto K(X, X)\,\mu_A(X)$ are integrable over $\Omega$, then for every measurable $f_B \in
H_B$ and $g_A \in H_A$, $(P, X) \mapsto K(P, X)\,f_B(P)\,\mu_B(P)\,g_A(X)\,\mu_A(X)$ is integrable
on $\Omega \times \Omega$. -/
theorem integrable_prod_kernel_of_diag_integrable
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [FunLike H_A Ω ℝ]
    [NormedAddCommGroup H_B] [InnerProductSpace ℝ H_B] [FunLike H_B Ω ℝ]
    {μ_A μ_B : Ω → ℝ} {K : Ω → Ω → ℝ}
    (hIntA : IsWeightedIntegralInner Ω H_A μ_A)
    (hIntB : IsWeightedIntegralInner Ω H_B μ_B)
    (hKA : IsReproducingKernel H_A K)
    (hK_meas : MeasureTheory.AEStronglyMeasurable
      (fun px : Ω × Ω ↦ K px.1 px.2) (MeasureTheory.volume.prod MeasureTheory.volume))
    (hμA_meas : MeasureTheory.AEStronglyMeasurable μ_A MeasureTheory.volume)
    (hμB_meas : MeasureTheory.AEStronglyMeasurable μ_B MeasureTheory.volume)
    (hμA : ∀ x, 0 ≤ μ_A x) (hμB : ∀ x, 0 ≤ μ_B x)
    (hdiagB : MeasureTheory.Integrable (fun P : Ω ↦ K P P * μ_B P))
    (hdiagA : MeasureTheory.Integrable (fun X : Ω ↦ K X X * μ_A X))
    {fB : H_B} {gA : H_A}
    (hfB_meas : MeasureTheory.AEStronglyMeasurable fB MeasureTheory.volume)
    (hgA_meas : MeasureTheory.AEStronglyMeasurable gA MeasureTheory.volume) :
    MeasureTheory.Integrable
      (fun px : Ω × Ω ↦ K px.1 px.2 * fB px.1 * μ_B px.1 * gA px.2 * μ_A px.2) := by
  let FB : Ω → ℝ := fun P ↦ (K P P * μ_B P + fB P * fB P * μ_B P) / 2
  let GA : Ω → ℝ := fun X ↦ (K X X * μ_A X + gA X * gA X * μ_A X) / 2
  have hFB_int : MeasureTheory.Integrable FB :=
    (hdiagB.add ((isWeightedIntegralInner_iff.mp hIntB).1 fB fB)).div_const 2
  have hGA_int : MeasureTheory.Integrable GA :=
    (hdiagA.add ((isWeightedIntegralInner_iff.mp hIntA).1 gA gA)).div_const 2
  have hprod_bound : MeasureTheory.Integrable (fun px : Ω × Ω ↦ FB px.1 * GA px.2) :=
    hFB_int.mul_prod hGA_int
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun px : Ω × Ω ↦ K px.1 px.2 * fB px.1 * μ_B px.1 * gA px.2 * μ_A px.2)
      MeasureTheory.volume :=
    (((hK_meas.mul hfB_meas.comp_fst).mul hμB_meas.comp_fst).mul hgA_meas.comp_snd).mul
      hμA_meas.comp_snd
  refine hprod_bound.mono' hmeas (Filter.Eventually.of_forall fun ⟨P, X⟩ ↦ ?_)
  have hKPP_nn : 0 ≤ K P P := reproducingKernel_diag_nonneg hKA P
  have hKXX_nn : 0 ≤ K X X := reproducingKernel_diag_nonneg hKA X
  have hμBP_nn : 0 ≤ μ_B P := hμB P
  have hμAX_nn : 0 ≤ μ_A X := hμA X
  have hB_amgm : √(K P P) * |fB P| * μ_B P ≤ FB P := by
    have hsq : 2 * (√(K P P) * |fB P|) ≤ K P P + fB P * fB P := by
      have h0 : 0 ≤ (√(K P P) - |fB P|) ^ 2 := sq_nonneg _
      have h1 : (√(K P P)) ^ 2 = K P P := Real.sq_sqrt hKPP_nn
      have h2 : |fB P| ^ 2 = fB P * fB P := by rw [sq_abs, sq]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hsq hμBP_nn
    dsimp only [FB]
    linarith
  have hA_amgm : √(K X X) * |gA X| * μ_A X ≤ GA X := by
    have hsq : 2 * (√(K X X) * |gA X|) ≤ K X X + gA X * gA X := by
      have h0 : 0 ≤ (√(K X X) - |gA X|) ^ 2 := sq_nonneg _
      have h1 : (√(K X X)) ^ 2 = K X X := Real.sq_sqrt hKXX_nn
      have h2 : |gA X| ^ 2 = gA X * gA X := by rw [sq_abs, sq]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hsq hμAX_nn
    dsimp only [GA]
    linarith
  have hKPX : |K P X| ≤ √(K P P) * √(K X X) :=
    abs_reproducingKernel_le_sqrt_diag_mul_sqrt_diag hKA P X
  calc
    ‖K P X * fB P * μ_B P * gA X * μ_A X‖
      = |K P X| * |fB P| * |μ_B P| * |gA X| * |μ_A X| := by
        simp only [Real.norm_eq_abs, abs_mul]
    _ = |K P X| * (|fB P| * μ_B P * |gA X| * μ_A X) := by
        rw [abs_of_nonneg hμBP_nn, abs_of_nonneg hμAX_nn]
        ring
    _ ≤ (√(K P P) * √(K X X)) * (|fB P| * μ_B P * |gA X| * μ_A X) :=
        mul_le_mul_of_nonneg_right hKPX (by positivity)
    _ = (√(K P P) * |fB P| * μ_B P) * (√(K X X) * |gA X| * μ_A X) := by ring
    _ ≤ FB P * GA X := by
        have hFB_nn : 0 ≤ FB P := (by positivity : 0 ≤ √(K P P) * |fB P| * μ_B P).trans hB_amgm
        exact mul_le_mul hB_amgm hA_amgm (by positivity) hFB_nn

end WeightedIntegralNorms

/-! ### 3. Weighted Dirichlet and gradient integral norms -/

section WeightedDirichletNorms

/-- Almost-everywhere equal zeroth- and first-order weight pairs define identical weighted
Dirichlet integral pairings. -/
theorem weightedDirichletInner_congr_ae
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {μA₀ μA₁ μB₀ μB₁ : Ω → ℝ}
    (hμ₀ : μA₀ =ᵐ[MeasureTheory.volume] μB₀)
    (hμ₁ : μA₁ =ᵐ[MeasureTheory.volume] μB₁)
    (f g : Ω → ℝ) :
    weightedDirichletInner Ω μA₀ μA₁ f g = weightedDirichletInner Ω μB₀ μB₁ f g := by
  rw [weightedDirichletInner_def, weightedDirichletInner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hμ₀, hμ₁] with x hx₀ hx₁
  rw [hx₀, hx₁]

/-- If two weighted Dirichlet inner product spaces over $\Omega \subseteq \mathbb{R}^3$ assign
distinct inner products to some pair of common functions, then their weight pairs $(\mu_0, \mu_1)$
cannot agree almost everywhere. -/
theorem not_ae_eq_weights_of_exists_dirichlet_inner_ne
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [FunLike H_A Ω ℝ]
    [NormedAddCommGroup H_B] [InnerProductSpace ℝ H_B] [FunLike H_B Ω ℝ]
    {μA₀ μA₁ μB₀ μB₁ : Ω → ℝ}
    (hDirA : IsWeightedDirichletInner Ω H_A μA₀ μA₁)
    (hDirB : IsWeightedDirichletInner Ω H_B μB₀ μB₁)
    (hne : ∃ (fA gA : H_A) (fB gB : H_B), ⇑fA = ⇑fB ∧ ⇑gA = ⇑gB ∧ ⟪fA, gA⟫_ℝ ≠ ⟪fB, gB⟫_ℝ) :
    ¬ (μA₀ =ᵐ[MeasureTheory.volume] μB₀ ∧ μA₁ =ᵐ[MeasureTheory.volume] μB₁) := by
  rintro ⟨hμ₀, hμ₁⟩
  rcases hne with ⟨fA, gA, fB, gB, hf, hg, hinner⟩
  apply hinner
  rw [(isWeightedDirichletInner_iff.mp hDirA).2.2 fA gA,
    (isWeightedDirichletInner_iff.mp hDirB).2.2 fB gB, hf, hg]
  exact weightedDirichletInner_congr_ae hμ₀ hμ₁ fB gB

/-- For complete scalar real reproducing kernel Hilbert spaces over $\Omega \subseteq \mathbb{R}^3$
whose inner products are given by weighted Dirichlet integrals, sharing a reproducing kernel forces
equality of the weighted Dirichlet pairings on all common functions. -/
theorem weightedDirichletInner_eq_of_same_reproducingKernel
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [CompleteSpace H_A] [RKHS ℝ H_A Ω ℝ]
    [NormedAddCommGroup H_B] [InnerProductSpace ℝ H_B] [CompleteSpace H_B] [RKHS ℝ H_B Ω ℝ]
    {μA₀ μA₁ μB₀ μB₁ : Ω → ℝ} {K : Ω → Ω → ℝ}
    (hDirA : IsWeightedDirichletInner Ω H_A μA₀ μA₁)
    (hDirB : IsWeightedDirichletInner Ω H_B μB₀ μB₁)
    (hKA : IsReproducingKernel H_A K) (hKB : IsReproducingKernel H_B K)
    {fA gA : H_A} {fB gB : H_B} (hf : ⇑fA = ⇑fB) (hg : ⇑gA = ⇑gB) :
    weightedDirichletInner Ω μA₀ μA₁ fA gA = weightedDirichletInner Ω μB₀ μB₁ fB gB := by
  rw [← (isWeightedDirichletInner_iff.mp hDirA).2.2 fA gA,
    ← (isWeightedDirichletInner_iff.mp hDirB).2.2 fB gB]
  exact inner_eq_of_same_reproducingKernel hKA hKB hf hg

/-- Complete weighted Dirichlet reproducing kernel Hilbert spaces over $\Omega \subseteq
\mathbb{R}^3$ whose weighted Dirichlet pairings differ on some pair of common functions cannot
share the same reproducing kernel. -/
theorem ne_reproducingKernel_of_ne_weightedDirichletInner
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [CompleteSpace H_A] [RKHS ℝ H_A Ω ℝ]
    [NormedAddCommGroup H_B] [InnerProductSpace ℝ H_B] [CompleteSpace H_B] [RKHS ℝ H_B Ω ℝ]
    {μA₀ μA₁ μB₀ μB₁ : Ω → ℝ} {K_A K_B : Ω → Ω → ℝ}
    (hDirA : IsWeightedDirichletInner Ω H_A μA₀ μA₁)
    (hDirB : IsWeightedDirichletInner Ω H_B μB₀ μB₁)
    (hKA : IsReproducingKernel H_A K_A) (hKB : IsReproducingKernel H_B K_B)
    (hne : ∃ (fA gA : H_A) (fB gB : H_B),
      ⇑fA = ⇑fB ∧ ⇑gA = ⇑gB ∧
      weightedDirichletInner Ω μA₀ μA₁ fA gA ≠ weightedDirichletInner Ω μB₀ μB₁ fB gB) :
    K_A ≠ K_B := by
  rintro rfl
  rcases hne with ⟨fA, gA, fB, gB, hf, hg, hneq⟩
  exact hneq (weightedDirichletInner_eq_of_same_reproducingKernel hDirA hDirB hKA hKB hf hg)

end WeightedDirichletNorms

/-! ### 4. Coercive self-adjoint operator transformation of RKHS norms and reproducing kernels -/

section OperatorTransformation

/-- Copy of a real Hilbert space $H$ carrying the operator-transformed inner product
$\langle f, g\rangle_A = \langle A f, g\rangle_H$ induced by a continuous linear equivalence
$A : H \simeq_L H$. -/
@[ext]
structure OperatorTransformedSpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H ≃L[ℝ] H) where
  /-- Construct an element of `OperatorTransformedSpace H A` from an element of $H$. -/
  ofBase ::
  /-- Underlying element of the base Hilbert space $H$. -/
  toBase : H

namespace OperatorTransformedSpace

section Algebraic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : H ≃L[ℝ] H}

@[simp]
theorem toBase_ofBase (f : H) : (ofBase (A := A) f).toBase = f := by
  rfl

@[simp]
theorem ofBase_toBase (f : OperatorTransformedSpace H A) : ofBase f.toBase = f := by
  rfl

/-- The projection `toBase` to the underlying Hilbert space $H$ is injective. -/
theorem toBase_injective : Function.Injective (toBase (H := H) (A := A)) :=
  fun _ _ ↦ OperatorTransformedSpace.ext

instance instZero : Zero (OperatorTransformedSpace H A) := ⟨ofBase 0⟩
instance instAdd : Add (OperatorTransformedSpace H A) := ⟨fun f g ↦ ofBase (f.toBase + g.toBase)⟩
instance instNeg : Neg (OperatorTransformedSpace H A) := ⟨fun f ↦ ofBase (-f.toBase)⟩
instance instSub : Sub (OperatorTransformedSpace H A) := ⟨fun f g ↦ ofBase (f.toBase - g.toBase)⟩
instance instSMulNat : SMul ℕ (OperatorTransformedSpace H A) := ⟨fun n f ↦ ofBase (n • f.toBase)⟩
instance instSMulInt : SMul ℤ (OperatorTransformedSpace H A) := ⟨fun n f ↦ ofBase (n • f.toBase)⟩
instance instSMulReal : SMul ℝ (OperatorTransformedSpace H A) := ⟨fun c f ↦ ofBase (c • f.toBase)⟩

instance instAddCommGroup : AddCommGroup (OperatorTransformedSpace H A) :=
  toBase_injective.addCommGroup toBase (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

instance instModule : Module ℝ (OperatorTransformedSpace H A) :=
  toBase_injective.module ℝ
    { toFun := toBase
      map_zero' := by rfl
      map_add' := fun _ _ ↦ by rfl }
    fun _ _ ↦ by rfl

@[simp, grind =]
theorem toBase_zero : (0 : OperatorTransformedSpace H A).toBase = 0 := by rfl

@[simp, grind =]
theorem toBase_add (f g : OperatorTransformedSpace H A) : (f + g).toBase = f.toBase + g.toBase := by
  rfl

@[simp, grind =]
theorem toBase_neg (f : OperatorTransformedSpace H A) : (-f).toBase = -f.toBase := by rfl

@[simp, grind =]
theorem toBase_sub (f g : OperatorTransformedSpace H A) : (f - g).toBase = f.toBase - g.toBase := by
  rfl

@[simp, grind =]
theorem toBase_smul (c : ℝ) (f : OperatorTransformedSpace H A) : (c • f).toBase = c • f.toBase := by
  rfl

/-- Linear equivalence between `OperatorTransformedSpace H A` and the base space $H$. -/
def toBaseLinearEquiv : OperatorTransformedSpace H A ≃ₗ[ℝ] H where
  toFun := toBase
  invFun := ofBase
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp]
theorem toBaseLinearEquiv_apply (f : OperatorTransformedSpace H A) :
    toBaseLinearEquiv f = f.toBase := by
  rfl

@[simp]
theorem toBaseLinearEquiv_symm_apply (x : H) :
    (toBaseLinearEquiv (A := A)).symm x = ofBase x := by
  rfl

end Algebraic

section HilbertAndRKHS

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {A : H ≃L[ℝ] H}
  [hSA : Fact (IsSelfAdjoint (A : H →L[ℝ] H))]
  [hpos : Fact (∃ m : ℝ, 0 < m ∧ ∀ f : H, m * ‖f‖ ^ 2 ≤ ⟪A f, f⟫_ℝ)]

instance instInnerProductSpaceCore : InnerProductSpace.Core ℝ (OperatorTransformedSpace H A) where
  inner f g := ⟪A f.toBase, g.toBase⟫_ℝ
  conj_inner_symm f g := by
    have hsym : ⟪A g.toBase, f.toBase⟫_ℝ = ⟪g.toBase, A f.toBase⟫_ℝ :=
      hSA.out.isSymmetric g.toBase f.toBase
    simp [hsym, real_inner_comm]
  re_inner_nonneg f := by
    obtain ⟨m, hm, hcoer⟩ := hpos.out
    change 0 ≤ ⟪A f.toBase, f.toBase⟫_ℝ
    exact (mul_nonneg hm.le (sq_nonneg ‖f.toBase‖)).trans (hcoer f.toBase)
  add_left f g h := by
    change ⟪A (f + g).toBase, h.toBase⟫_ℝ =
      ⟪A f.toBase, h.toBase⟫_ℝ + ⟪A g.toBase, h.toBase⟫_ℝ
    rw [toBase_add, map_add, inner_add_left]
  smul_left f g r := by
    change ⟪A (r • f).toBase, g.toBase⟫_ℝ = starRingEnd ℝ r * ⟪A f.toBase, g.toBase⟫_ℝ
    rw [toBase_smul, map_smul, real_inner_smul_left, RCLike.conj_to_real]
  definite f hf := by
    change ⟪A f.toBase, f.toBase⟫_ℝ = 0 at hf
    obtain ⟨m, hm, hcoer⟩ := hpos.out
    have hle : m * ‖f.toBase‖ ^ 2 ≤ 0 := hf ▸ hcoer f.toBase
    have hsq_nonpos : ‖f.toBase‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hm
    have hnorm_zero : ‖f.toBase‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq_nonpos (sq_nonneg _))
    exact OperatorTransformedSpace.ext ((norm_eq_zero.mp hnorm_zero).trans toBase_zero.symm)

instance instNormedAddCommGroup : NormedAddCommGroup (OperatorTransformedSpace H A) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance instInnerProductSpace : InnerProductSpace ℝ (OperatorTransformedSpace H A) :=
  InnerProductSpace.ofCore (F := OperatorTransformedSpace H A) inferInstance

/-- Inner product in `OperatorTransformedSpace H A` equals $\langle A f, g\rangle_H$. -/
@[simp, grind =]
theorem inner_def (f g : OperatorTransformedSpace H A) :
    ⟪f, g⟫_ℝ = ⟪A f.toBase, g.toBase⟫_ℝ := by
  rfl

/-- Squared norm in `OperatorTransformedSpace H A` equals $\langle A f, f\rangle_H$. -/
theorem norm_sq_eq (f : OperatorTransformedSpace H A) :
    ‖f‖ ^ 2 = ⟪A f.toBase, f.toBase⟫_ℝ :=
  (real_inner_self_eq_norm_sq f).symm

/-- Upper norm bound $\|f\|_A^2 \le \|A\|\,\|f\|_H^2$. -/
theorem norm_sq_le (f : OperatorTransformedSpace H A) :
    ‖f‖ ^ 2 ≤ ‖(A : H →L[ℝ] H)‖ * ‖f.toBase‖ ^ 2 := by
  rw [norm_sq_eq]
  calc
    ⟪(A : H →L[ℝ] H) f.toBase, f.toBase⟫_ℝ
      ≤ ‖(A : H →L[ℝ] H) f.toBase‖ * ‖f.toBase‖ := real_inner_le_norm _ _
    _ ≤ (‖(A : H →L[ℝ] H)‖ * ‖f.toBase‖) * ‖f.toBase‖ :=
        mul_le_mul_of_nonneg_right ((A : H →L[ℝ] H).le_opNorm f.toBase) (norm_nonneg _)
    _ = ‖(A : H →L[ℝ] H)‖ * ‖f.toBase‖ ^ 2 := by ring

private def toBaseCLM : OperatorTransformedSpace H A →L[ℝ] H :=
  (toBaseLinearEquiv (H := H) (A := A)).toLinearMap.mkContinuous √(hpos.out.choose⁻¹) fun f ↦ by
    have hm : 0 < hpos.out.choose := hpos.out.choose_spec.1
    have hcoer : hpos.out.choose * ‖f.toBase‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [norm_sq_eq]
      exact hpos.out.choose_spec.2 f.toBase
    have hdiv : ‖f.toBase‖ ^ 2 ≤ hpos.out.choose⁻¹ * ‖f‖ ^ 2 := by
      rw [inv_mul_eq_div, le_div_iff₀' hm]
      exact hcoer
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    rw [LinearEquiv.coe_coe, toBaseLinearEquiv_apply, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hm.le)]
    exact hdiv

private def ofBaseCLM : H →L[ℝ] OperatorTransformedSpace H A :=
  (toBaseLinearEquiv (H := H) (A := A)).symm.toLinearMap.mkContinuous √‖(A : H →L[ℝ] H)‖ fun x ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    rw [LinearEquiv.coe_coe, toBaseLinearEquiv_symm_apply, mul_pow,
      Real.sq_sqrt (norm_nonneg _)]
    exact norm_sq_le (ofBase x)

/-- Continuous linear equivalence between `OperatorTransformedSpace H A` and the base space $H$. -/
def toBaseCLE : OperatorTransformedSpace H A ≃L[ℝ] H :=
  ContinuousLinearEquiv.equivOfInverse toBaseCLM ofBaseCLM (fun _ ↦ by rfl) (fun _ ↦ by rfl)

@[simp]
theorem toBaseCLE_apply (f : OperatorTransformedSpace H A) :
    toBaseCLE f = f.toBase := by
  rfl

@[simp]
theorem toBaseCLE_symm_apply (x : H) :
    (toBaseCLE (H := H) (A := A)).symm x = ofBase x := by
  rfl

instance instCompleteSpace : CompleteSpace (OperatorTransformedSpace H A) :=
  (completeSpace_congr (e := (toBaseCLE (H := H) (A := A)).toEquiv)
    (toBaseCLE (H := H) (A := A)).isUniformEmbedding).mpr inferInstance

instance instRKHS [RKHS ℝ H Ω ℝ] : RKHS ℝ (OperatorTransformedSpace H A) Ω ℝ where
  coeCLM := (RKHS.coeCLM ℝ (H := H)).comp (toBaseCLE (H := H) (A := A) :
    OperatorTransformedSpace H A →L[ℝ] H)
  coeCLM_injective := RKHS.coeCLM_injective.comp (toBaseCLE (H := H) (A := A)).injective

@[simp, grind =]
theorem coe_eq_toBase [RKHS ℝ H Ω ℝ] (f : OperatorTransformedSpace H A) :
    (⇑f : Ω → ℝ) = ⇑f.toBase := by
  rfl

end HilbertAndRKHS

end OperatorTransformedSpace

section TransformedKernelTheorems

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H Ω ℝ]

/-- Transforming an `RKHS` inner product by a coercive self-adjoint continuous linear equivalence
$A : H \simeq_L H$ yields a complete `RKHS` whose reproducing kernel is
$(P, Q) \mapsto (A^{-1} K(P, \cdot))(Q)$. -/
theorem isReproducingKernel_operatorTransformedSpace
    (A : H ≃L[ℝ] H)
    [Fact (IsSelfAdjoint (A : H →L[ℝ] H))]
    [Fact (∃ m : ℝ, 0 < m ∧ ∀ f : H, m * ‖f‖ ^ 2 ≤ ⟪A f, f⟫_ℝ)]
    {K : Ω → Ω → ℝ} (hK : IsReproducingKernel H K) :
    IsReproducingKernel (OperatorTransformedSpace H A)
      (fun P Q ↦ A.symm (reproducingSlice hK P) Q) := by
  refine isReproducingKernel_iff_left.mpr ⟨fun P ↦ ?_, fun P f kP hkP ↦ ?_⟩
  · exact ⟨OperatorTransformedSpace.ofBase (A.symm (reproducingSlice hK P)), by rfl⟩
  · have hkP_eq : kP.toBase = A.symm (reproducingSlice hK P) := by
      apply DFunLike.coe_injective
      rwa [← OperatorTransformedSpace.coe_eq_toBase (Ω := Ω)]
    rw [OperatorTransformedSpace.inner_def, hkP_eq, A.apply_symm_apply,
      inner_reproducingSlice_left hK P f.toBase, ← OperatorTransformedSpace.coe_eq_toBase (Ω := Ω)]

/-- The operator-transformed kernel $(P, Q) \mapsto (A^{-1} K(P, \cdot))(Q)$ induced by a coercive
self-adjoint continuous linear equivalence $A : H \simeq_L H$ is symmetric. -/
theorem operatorTransformedKernel_symm
    (A : H ≃L[ℝ] H)
    [Fact (IsSelfAdjoint (A : H →L[ℝ] H))]
    [Fact (∃ m : ℝ, 0 < m ∧ ∀ f : H, m * ‖f‖ ^ 2 ≤ ⟪A f, f⟫_ℝ)]
    {K : Ω → Ω → ℝ} (hK : IsReproducingKernel H K) (P Q : Ω) :
    A.symm (reproducingSlice hK P) Q = A.symm (reproducingSlice hK Q) P :=
  reproducingKernel_symm (isReproducingKernel_operatorTransformedSpace A hK) P Q

/-- Every non-identity coercive self-adjoint continuous linear equivalence $A : H \simeq_L H$
strictly changes the norm of at least one element of $H$. -/
theorem exists_norm_operatorTransformedSpace_ne_of_ne_refl
    (A : H ≃L[ℝ] H)
    [hSA : Fact (IsSelfAdjoint (A : H →L[ℝ] H))]
    [Fact (∃ m : ℝ, 0 < m ∧ ∀ f : H, m * ‖f‖ ^ 2 ≤ ⟪A f, f⟫_ℝ)]
    (hne : (A : H →L[ℝ] H) ≠ ContinuousLinearMap.id ℝ H) :
    ∃ f : OperatorTransformedSpace H A, ‖f‖ ≠ ‖f.toBase‖ := by
  by_contra! hall
  apply hne
  let T : H →L[ℝ] H := (A : H →L[ℝ] H) - ContinuousLinearMap.id ℝ H
  have hTsym : (T : H →ₗ[ℝ] H).IsSymmetric :=
    hSA.out.isSymmetric.sub LinearMap.IsSymmetric.id
  have hTzero : (T : H →ₗ[ℝ] H) = 0 := by
    refine hTsym.inner_map_self_eq_zero.mp fun x ↦ ?_
    have hnx : ‖OperatorTransformedSpace.ofBase (A := A) x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hall (OperatorTransformedSpace.ofBase (A := A) x)]
    rw [OperatorTransformedSpace.norm_sq_eq, ← real_inner_self_eq_norm_sq x] at hnx
    change ⟪(A : H →L[ℝ] H) x - x, x⟫_ℝ = 0
    rw [inner_sub_left, sub_eq_zero]
    exact hnx
  have hTclm : T = 0 := ContinuousLinearMap.coe_inj.mp hTzero
  exact sub_eq_zero.mp hTclm

/-- Every non-identity coercive self-adjoint continuous linear equivalence $A : H \simeq_L H$
produces a transformed symmetric reproducing kernel strictly distinct from $K$. -/
theorem ne_operatorTransformedKernel_of_ne_refl
    (A : H ≃L[ℝ] H)
    [Fact (IsSelfAdjoint (A : H →L[ℝ] H))]
    [Fact (∃ m : ℝ, 0 < m ∧ ∀ f : H, m * ‖f‖ ^ 2 ≤ ⟪A f, f⟫_ℝ)]
    {K : Ω → Ω → ℝ} (hK : IsReproducingKernel H K)
    (hne : (A : H →L[ℝ] H) ≠ ContinuousLinearMap.id ℝ H) :
    (fun P Q ↦ A.symm (reproducingSlice hK P) Q) ≠ K := by
  obtain ⟨f, hf⟩ := exists_norm_operatorTransformedSpace_ne_of_ne_refl A hne
  exact ne_reproducingKernel_of_ne_norm
    (isReproducingKernel_operatorTransformedSpace A hK) hK
    ⟨f, f.toBase, OperatorTransformedSpace.coe_eq_toBase f, hf⟩

end TransformedKernelTheorems

section ConcreteOperatorExamples

/-- Positive scalar rescaling $f \mapsto c \cdot f$ as a continuous linear equivalence on a real
inner product space $H$ for $c > 0$. -/
def scaleEquiv (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c : ℝ} (hc : 0 < c) : H ≃L[ℝ] H :=
  Units.mk0 c hc.ne' • ContinuousLinearEquiv.refl ℝ H

@[simp, grind =]
theorem scaleEquiv_apply (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c : ℝ} (hc : 0 < c) (f : H) :
    scaleEquiv H hc f = c • f := by
  rfl

@[simp, grind =]
theorem scaleEquiv_symm_apply (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c : ℝ} (hc : 0 < c) (f : H) :
    (scaleEquiv H hc).symm f = c⁻¹ • f := by
  change ((Units.mk0 c hc.ne')⁻¹ • ContinuousLinearEquiv.refl ℝ H) f = c⁻¹ • f
  rfl

/-- Positive scalar rescaling `scaleEquiv H hc` is self-adjoint on any complete real Hilbert space
$H$. -/
theorem isSelfAdjoint_scaleEquiv (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {c : ℝ} (hc : 0 < c) :
    IsSelfAdjoint (scaleEquiv H hc : H →L[ℝ] H) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_
  change ⟪scaleEquiv H hc x, y⟫_ℝ = ⟪x, scaleEquiv H hc y⟫_ℝ
  rw [scaleEquiv_apply, scaleEquiv_apply, real_inner_smul_left, real_inner_smul_right]

/-- Positive scalar rescaling `scaleEquiv H hc` is coercive with constant $c > 0$. -/
theorem coercive_scaleEquiv (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c : ℝ} (hc : 0 < c) :
    ∃ m : ℝ, 0 < m ∧ ∀ f : H, m * ‖f‖ ^ 2 ≤ ⟪scaleEquiv H hc f, f⟫_ℝ :=
  ⟨c, hc, fun f ↦ by
    rw [scaleEquiv_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]⟩

instance instFactIsSelfAdjointScaleEquiv (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {c : ℝ} (hc : 0 < c) :
    Fact (IsSelfAdjoint (scaleEquiv H hc : H →L[ℝ] H)) :=
  ⟨isSelfAdjoint_scaleEquiv H hc⟩

instance instFactCoerciveScaleEquiv (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {c : ℝ} (hc : 0 < c) :
    Fact (∃ m : ℝ, 0 < m ∧ ∀ f : H, m * ‖f‖ ^ 2 ≤ ⟪scaleEquiv H hc f, f⟫_ℝ) :=
  ⟨coercive_scaleEquiv H hc⟩

/-- Rescaling the inner product of an `RKHS` by $c > 0$ transforms its reproducing kernel $K$ into
the rescaled symmetric reproducing kernel $(P, Q) \mapsto c^{-1} K(P, Q)$. -/
theorem isReproducingKernel_scaleEquiv
    {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
    {c : ℝ} (hc : 0 < c) {K : Ω → Ω → ℝ} (hK : IsReproducingKernel H K) :
    IsReproducingKernel (OperatorTransformedSpace H (scaleEquiv H hc))
      (fun P Q ↦ c⁻¹ * K P Q) := by
  have htrans := isReproducingKernel_operatorTransformedSpace (scaleEquiv H hc) hK
  convert htrans using 1
  ext P Q
  rw [scaleEquiv_symm_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, reproducingSlice_apply]

/-- On any nontrivial complete `RKHS`, rescaling the inner product by $c > 0$ with $c \ne 1$ yields
a symmetric reproducing kernel $(P, Q) \mapsto c^{-1} K(P, Q)$ strictly distinct from $K$. -/
theorem ne_scaledReproducingKernel_of_ne_one
    {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
    [Nontrivial H] {c : ℝ} (hc : 0 < c) (hc1 : c ≠ 1)
    {K : Ω → Ω → ℝ} (hK : IsReproducingKernel H K) :
    (fun P Q ↦ c⁻¹ * K P Q) ≠ K := by
  have hne : (scaleEquiv H hc : H →L[ℝ] H) ≠ ContinuousLinearMap.id ℝ H := by
    intro heq
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hv_eq : c • v = (1 : ℝ) • v := by
      simpa [one_smul] using DFunLike.congr_fun heq v
    have hsub : (c - 1) • v = 0 := by
      rw [sub_smul, hv_eq, sub_self]
    exact hc1 (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv))
  have htrans_ne := ne_operatorTransformedKernel_of_ne_refl (scaleEquiv H hc) hK hne
  convert htrans_ne using 1
  ext P Q
  rw [scaleEquiv_symm_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, reproducingSlice_apply]

/-- Anisotropic operator equivalence on a real inner product space $H$ scaling a complete subspace
$U \le H$ by $c > 0$ while fixing its orthogonal complement $U^\perp$. -/
def subspaceScaleEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Submodule ℝ H) [CompleteSpace U] {c : ℝ} (hc : 0 < c) : H ≃L[ℝ] H :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.id ℝ H + (c - 1) • U.starProjection)
    (ContinuousLinearMap.id ℝ H + (c⁻¹ - 1) • U.starProjection)
    (fun x ↦ by
      have hP : U.starProjection (U.starProjection x) = U.starProjection x :=
        U.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem x)
      change (x + (c - 1) • U.starProjection x) +
        (c⁻¹ - 1) • U.starProjection (x + (c - 1) • U.starProjection x) = x
      rw [map_add, map_smul, hP, smul_add, smul_smul]
      have hcoef : (c - 1) + ((c⁻¹ - 1) + (c⁻¹ - 1) * (c - 1)) = 0 := by
        field_simp [hc.ne']
        ring
      rw [add_assoc x, ← add_smul, ← add_smul, hcoef, zero_smul, add_zero])
    (fun x ↦ by
      have hP : U.starProjection (U.starProjection x) = U.starProjection x :=
        U.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem x)
      change (x + (c⁻¹ - 1) • U.starProjection x) +
        (c - 1) • U.starProjection (x + (c⁻¹ - 1) • U.starProjection x) = x
      rw [map_add, map_smul, hP, smul_add, smul_smul]
      have hcoef : (c⁻¹ - 1) + ((c - 1) + (c - 1) * (c⁻¹ - 1)) = 0 := by
        field_simp [hc.ne']
        ring
      rw [add_assoc x, ← add_smul, ← add_smul, hcoef, zero_smul, add_zero])

@[simp]
theorem subspaceScaleEquiv_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Submodule ℝ H) [CompleteSpace U] {c : ℝ} (hc : 0 < c) (x : H) :
    subspaceScaleEquiv U hc x = x + (c - 1) • U.starProjection x := by
  rfl

@[simp]
theorem subspaceScaleEquiv_symm_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Submodule ℝ H) [CompleteSpace U] {c : ℝ} (hc : 0 < c) (x : H) :
    (subspaceScaleEquiv U hc).symm x = x + (c⁻¹ - 1) • U.starProjection x := by
  rfl

/-- The anisotropic subspace scaling `subspaceScaleEquiv U hc` is self-adjoint. -/
theorem isSelfAdjoint_subspaceScaleEquiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (U : Submodule ℝ H) [CompleteSpace U]
    {c : ℝ} (hc : 0 < c) :
    IsSelfAdjoint (subspaceScaleEquiv U hc : H →L[ℝ] H) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_
  change ⟪subspaceScaleEquiv U hc x, y⟫_ℝ = ⟪x, subspaceScaleEquiv U hc y⟫_ℝ
  have hP : ⟪U.starProjection x, y⟫_ℝ = ⟪x, U.starProjection y⟫_ℝ :=
    U.starProjection_isSymmetric x y
  rw [subspaceScaleEquiv_apply, subspaceScaleEquiv_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hP]

/-- The anisotropic subspace scaling `subspaceScaleEquiv U hc` is coercive with constant
$\min(c, 1) > 0$. -/
theorem coercive_subspaceScaleEquiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (U : Submodule ℝ H) [CompleteSpace U]
    {c : ℝ} (hc : 0 < c) :
    ∃ m : ℝ, 0 < m ∧ ∀ f : H, m * ‖f‖ ^ 2 ≤ ⟪subspaceScaleEquiv U hc f, f⟫_ℝ := by
  refine ⟨min c 1, lt_min hc zero_lt_one, fun f ↦ ?_⟩
  let u : H := U.starProjection f
  let v : H := f - u
  have horth : ⟪u, v⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (U.starProjection_apply_mem f)
      (U.sub_starProjection_mem_orthogonal f)
  have horth' : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  have hf_decomp : f = u + v := (add_sub_cancel u f).symm
  have hnorm_sq : ‖f‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [hf_decomp, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right, horth,
      horth', add_zero, zero_add]
  have hA_decomp : subspaceScaleEquiv U hc f = c • u + v := by
    rw [subspaceScaleEquiv_apply]
    change f + (c - 1) • u = c • u + (f - u)
    rw [sub_smul, one_smul]
    abel
  have hinner : ⟪subspaceScaleEquiv U hc f, f⟫_ℝ = c * ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [hA_decomp]
    conv_rhs => rw [← real_inner_self_eq_norm_sq u, ← real_inner_self_eq_norm_sq v]
    conv_lhs => rw [hf_decomp]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, horth, horth', mul_zero, add_zero, zero_add]
  rw [hnorm_sq, hinner, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (min_le_left c 1) (sq_nonneg ‖u‖))
    ((mul_le_mul_of_nonneg_right (min_le_right c 1) (sq_nonneg ‖v‖)).trans_eq (one_mul _))

instance instFactIsSelfAdjointSubspaceScaleEquiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (U : Submodule ℝ H) [CompleteSpace U]
    {c : ℝ} (hc : 0 < c) :
    Fact (IsSelfAdjoint (subspaceScaleEquiv U hc : H →L[ℝ] H)) :=
  ⟨isSelfAdjoint_subspaceScaleEquiv U hc⟩

instance instFactCoerciveSubspaceScaleEquiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (U : Submodule ℝ H) [CompleteSpace U]
    {c : ℝ} (hc : 0 < c) :
    Fact (∃ m : ℝ, 0 < m ∧ ∀ f : H, m * ‖f‖ ^ 2 ≤ ⟪subspaceScaleEquiv U hc f, f⟫_ℝ) :=
  ⟨coercive_subspaceScaleEquiv U hc⟩

/-- On any complete `RKHS` containing a nonzero closed subspace $U \ne \bot$, scaling $U$ by
$c > 0$ with $c \ne 1$ via `subspaceScaleEquiv U hc` yields a symmetric reproducing kernel strictly
distinct from $K$. -/
theorem ne_subspaceScaledReproducingKernel_of_ne_one
    {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
    (U : Submodule ℝ H) [CompleteSpace U] (hU : U ≠ ⊥)
    {c : ℝ} (hc : 0 < c) (hc1 : c ≠ 1)
    {K : Ω → Ω → ℝ} (hK : IsReproducingKernel H K) :
    (fun P Q ↦ (subspaceScaleEquiv U hc).symm (reproducingSlice hK P) Q) ≠ K := by
  refine ne_operatorTransformedKernel_of_ne_refl (subspaceScaleEquiv U hc) hK ?_
  intro heq
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  have happ : subspaceScaleEquiv U hc u = u := DFunLike.congr_fun heq u
  rw [subspaceScaleEquiv_apply, U.starProjection_eq_self_iff.mpr huU] at happ
  have hsmul : (c - 1) • u = 0 := add_eq_left.mp happ
  exact hc1 (sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_right hu0))

end ConcreteOperatorExamples

end OperatorTransformation

end Papers.arxiv_0804_2700
