module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Rufty, "Four Properties of Reproducing
   Kernel Hilbert Spaces", arXiv:0804.2700v1, https://arxiv.org/abs/0804.2700. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Reproducing Kernel Characterization and Properties (1)–(3)

This module formalizes the foundational characterization of real reproducing kernels and the first
three structural properties from Alan Rufty, *Four Properties of Reproducing Kernel Hilbert Spaces*
(`arXiv:0804.2700v1`, `main.tex`, Section 2), under standard Lean
axioms, together with canonical definitions and algebraic/analytic APIs for weighted integral and
weighted Dirichlet inner products over regions in $\mathbb{R}^3$.

## Main declarations

- `Papers.«arxiv-0804.2700».IsReproducingKernel`,
  `Papers.«arxiv-0804.2700».reproducingSlice`: the two-requirement slice-membership and
  reproducing-identity characterization of a real kernel $K : \Omega \times \Omega \to \mathbb{R}$,
  together with the unique left slice $K(P, \cdot) \in \mathscr{H}$ and Cauchy–Schwarz evaluation
  bound `Papers.«arxiv-0804.2700».norm_eval_le_norm_reproducingSlice_mul`.
- `Papers.«arxiv-0804.2700».isReproducingKernel_rkhsKernel`,
  `Papers.«arxiv-0804.2700».reproducingSlice_rkhsKernel`,
  `Papers.«arxiv-0804.2700».rkhsOfIsReproducingKernel`: two-way equivalence between
  `IsReproducingKernel` and Mathlib's `RKHS ℝ H Ω ℝ`.
- `Papers.«arxiv-0804.2700».dirac_integral_eval`,
  `Papers.«arxiv-0804.2700».not_exists_memLp_two_reproducing_at_of_isOpen`: the Dirac measure
  satisfies point evaluation $\int f\,d\delta_P = f(P)$, whereas no $L^2(\Omega)$ function on an
  open set $\Omega \subseteq \mathbb{R}^3$ reproduces point evaluation at $P \in \Omega$ even on
  smooth compactly supported test functions.
- `Papers.«arxiv-0804.2700».reproducingKernel_symm`,
  `Papers.«arxiv-0804.2700».symmetric_reproducingKernel`,
  `Papers.«arxiv-0804.2700».reproducingSlice_right`,
  `Papers.«arxiv-0804.2700».isReproducingKernel_iff_left`: symmetry $K(P, Q) = K(Q, P)$ of every
  real reproducing kernel and equivalence with left-slice membership plus reproduction.
- `Papers.«arxiv-0804.2700».norm_reproducingSlice_sq_eq_diag`,
  `Papers.«arxiv-0804.2700».abs_reproducingKernel_le_norm_mul_norm`,
  `Papers.«arxiv-0804.2700».abs_reproducingKernel_le_sqrt_diag_mul_sqrt_diag`,
  `Papers.«arxiv-0804.2700».reproducingKernel_sq_le_diag_mul_diag`,
  `Papers.«arxiv-0804.2700».exists_abs_reproducingKernel_le_iff_exists_diag_le`,
  `Papers.«arxiv-0804.2700».exists_abs_reproducingKernel_le_iff_exists_norm_slice_le`: diagonal
  norm identity $\|K(P, \cdot)\|^2 = K(P, P)$, pointwise Cauchy–Schwarz bounds, and sharp
  iff characterizations of uniform boundedness $\sup_{P, Q} |K(P, Q)| < \infty$.
- `Papers.«arxiv-0804.2700».reproducingKernel_unique`,
  `Papers.«arxiv-0804.2700».isReproducingKernel_iff_eq_rkhsKernel`,
  `Papers.«arxiv-0804.2700».inner_eq_of_same_norm_add`,
  `Papers.«arxiv-0804.2700».reproducingKernel_unique_of_same_norm_add`,
  `Papers.«arxiv-0804.2700».reproducingKernel_unique_of_same_norm`,
  `Papers.«arxiv-0804.2700».rkhsKernel_eq_of_same_norm`: uniqueness of the reproducing kernel for a
  given Hilbert space and across spaces sharing the same underlying functions and norm.
- `Papers.«arxiv-0804.2700».weightedIntegralInner`,
  `Papers.«arxiv-0804.2700».IsWeightedIntegralInner`,
  `Papers.«arxiv-0804.2700».extZero`,
  `Papers.«arxiv-0804.2700».regionGrad`,
  `Papers.«arxiv-0804.2700».weightedDirichletInner`,
  `Papers.«arxiv-0804.2700».IsWeightedDirichletInner`: canonical definitions and `@[simp]` APIs for
  weighted $L^2$ and weighted Dirichlet integral inner products on $\Omega \subseteq \mathbb{R}^3$.

## Source correspondence

- `main.tex`, Section 2 (lines 78–86, Requirements (I)–(II)):
  `IsReproducingKernel`, `reproducingSlice`, `isReproducingKernel_rkhsKernel`,
  `rkhsOfIsReproducingKernel`.
- `main.tex`, Section 2 (line 87, Dirac delta remark):
  `dirac_integral_eval`, `not_exists_memLp_two_reproducing_at_of_isOpen`.
- `main.tex`, Section 2 (lines 95 and 108, Property (1)):
  `reproducingKernel_symm`, `symmetric_reproducingKernel`, `reproducingSlice_right`,
  `isReproducingKernel_iff_left`.
- `main.tex`, Section 2 (lines 97 and 108, Property (2)):
  `inner_reproducingSlice_self_eq_diag`, `norm_reproducingSlice_sq_eq_diag`,
  `reproducingKernel_le_norm_mul_norm`, `abs_reproducingKernel_le_norm_mul_norm`,
  `abs_reproducingKernel_le_sqrt_diag_mul_sqrt_diag`, `reproducingKernel_sq_le_diag_mul_diag`,
  `exists_abs_reproducingKernel_le_iff_exists_diag_le`,
  `exists_abs_reproducingKernel_le_iff_exists_norm_slice_le`.
- `main.tex`, Section 2 (lines 99 and 108, Property (3)):
  `reproducingKernel_unique`, `isReproducingKernel_iff_eq_rkhsKernel`,
  `inner_eq_of_same_norm_add`, `reproducingKernel_unique_of_same_norm_add`,
  `reproducingKernel_unique_of_same_norm`, `rkhsKernel_eq_of_same_norm`.
- `main.tex`, Section 2 (lines 110–116, weighted integral and
  weighted Dirichlet inner products): `weightedIntegralInner`, `IsWeightedIntegralInner`,
  `extZero`, `regionGrad`, `weightedDirichletInner`, `IsWeightedDirichletInner`.

## Formalization notes

In `arXiv:0804.2700v1`, Section 2 (lines 97 and 108), Property (2) states that
$K(\vec{P}, \vec{Q})$ is bounded because $\|f\| < \infty$ for each $f \in \mathscr{H}$ gives
$\|K(\vec{P}, \cdot)\|^2 = K(\vec{P}, \vec{P}) < \infty$ and
$K(\vec{P}, \vec{Q}) \le \|K(\vec{P}, \cdot)\|\,\|K(\vec{Q}, \cdot)\|$. Pointwise finiteness holds
for each fixed pair $(\vec{P}, \vec{Q})$, and the Cauchy–Schwarz estimates
`|K P Q| ≤ ‖reproducingSlice hK P‖ * ‖reproducingSlice hK Q‖ = √(K P P) * √(K Q Q)` hold
unconditionally; however, uniform boundedness
$\sup_{\vec{P}, \vec{Q} \in \Omega} |K(\vec{P}, \vec{Q})| < \infty$ holds if and only if the
diagonal $K(\vec{P}, \vec{P})$ (equivalently $\|K(\vec{P}, \cdot)\|$) is uniformly bounded over
$\Omega$, formalized sharply in `exists_abs_reproducingKernel_le_iff_exists_diag_le` and
`exists_abs_reproducingKernel_le_iff_exists_norm_slice_le` (with a concrete unbounded smooth $L^2$
RKHS counterexample over the open unit ball in $\mathbb{R}^3$ constructed in
`Papers/arxiv-0804.2700/UnitBallExamples.lean`).
-/

public noncomputable section

open Filter InnerProductSpace MeasureTheory
open scoped Topology

namespace Papers.arxiv_0804_2700

attribute [scoped instance] MeasureTheory.Measure.Subtype.measureSpace

/-! ### 1. Reproducing kernel characterization and two-way `RKHS` bridge -/

section ReproducingCharacterization

variable {Ω : Type*}

/-- Two-requirement characterization of a real reproducing kernel $K : \Omega \times \Omega \to
\mathbb{R}$ associated with an inner product space $H$ of real-valued functions on $\Omega$:
every left slice $X \mapsto K(P, X)$ and right slice $X \mapsto K(X, Q)$ belongs to $H$, and taking
the inner product with any element representing $X \mapsto K(P, X)$ evaluates $f \in H$ at $P$. -/
def IsReproducingKernel (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FunLike H Ω ℝ] (K : Ω → Ω → ℝ) : Prop :=
  (∀ P : Ω, ∃ kP : H, ⇑kP = fun X ↦ K P X) ∧
  (∀ Q : Ω, ∃ kQ : H, ⇑kQ = fun X ↦ K X Q) ∧
  (∀ (P : Ω) (f : H) (kP : H), ⇑kP = (fun X ↦ K P X) → ⟪kP, f⟫_ℝ = f P)

/-- Definitional unfolding of `IsReproducingKernel`. -/
theorem isReproducingKernel_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FunLike H Ω ℝ] (K : Ω → Ω → ℝ) :
    IsReproducingKernel H K =
      ((∀ P : Ω, ∃ kP : H, ⇑kP = fun X ↦ K P X) ∧
       (∀ Q : Ω, ∃ kQ : H, ⇑kQ = fun X ↦ K X Q) ∧
       (∀ (P : Ω) (f : H) (kP : H), ⇑kP = (fun X ↦ K P X) → ⟪kP, f⟫_ℝ = f P)) := by
  rfl

@[simp, grind =]
theorem isReproducingKernel_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FunLike H Ω ℝ] {K : Ω → Ω → ℝ} :
    IsReproducingKernel H K ↔
      (∀ P : Ω, ∃ kP : H, ⇑kP = fun X ↦ K P X) ∧
      (∀ Q : Ω, ∃ kQ : H, ⇑kQ = fun X ↦ K X Q) ∧
      (∀ (P : Ω) (f : H) (kP : H), ⇑kP = (fun X ↦ K P X) → ⟪kP, f⟫_ℝ = f P) := by
  rfl

section SliceAPI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FunLike H Ω ℝ]
  {K : Ω → Ω → ℝ}

/-- The unique element of $H$ representing the left kernel slice $X \mapsto K(P, X)$ at $P \in
\Omega$. -/
def reproducingSlice (hK : IsReproducingKernel H K) (P : Ω) : H :=
  (hK.1 P).choose

/-- Coercion of `reproducingSlice hK P` to a function on $\Omega$ equals $X \mapsto K(P, X)$. -/
theorem reproducingSlice_spec (hK : IsReproducingKernel H K) (P : Ω) :
    ⇑(reproducingSlice hK P) = fun X ↦ K P X :=
  (hK.1 P).choose_spec

@[simp, grind =]
theorem reproducingSlice_apply (hK : IsReproducingKernel H K) (P X : Ω) :
    reproducingSlice hK P X = K P X :=
  congr_fun (reproducingSlice_spec hK P) X

/-- Any element $g \in H$ whose underlying function is $X \mapsto K(P, X)$ coincides with
`reproducingSlice hK P`. -/
theorem reproducingSlice_unique (hK : IsReproducingKernel H K) {P : Ω} {g : H}
    (hg : ⇑g = fun X ↦ K P X) :
    g = reproducingSlice hK P :=
  DFunLike.coe_injective (hg.trans (reproducingSlice_spec hK P).symm)

@[simp, grind =]
theorem inner_reproducingSlice_left (hK : IsReproducingKernel H K) (P : Ω) (f : H) :
    ⟪reproducingSlice hK P, f⟫_ℝ = f P :=
  hK.2.2 P f (reproducingSlice hK P) (reproducingSlice_spec hK P)

@[simp, grind =]
theorem inner_reproducingSlice_right (hK : IsReproducingKernel H K) (f : H) (P : Ω) :
    ⟪f, reproducingSlice hK P⟫_ℝ = f P := by
  rw [real_inner_comm, inner_reproducingSlice_left]

/-- Pointwise evaluation at $P$ is bounded in absolute value by $\|K(P, \cdot)\| \cdot \|f\|$. -/
theorem norm_eval_le_norm_reproducingSlice_mul (hK : IsReproducingKernel H K) (P : Ω) (f : H) :
    |f P| ≤ ‖reproducingSlice hK P‖ * ‖f‖ := by
  rw [← inner_reproducingSlice_left hK P f]
  exact abs_real_inner_le_norm (reproducingSlice hK P) f

/-- Construct a real `RKHS` structure on $H$ from a reproducing kernel $K$ when function coercion
respects addition and scalar multiplication. -/
@[instance_reducible]
def rkhsOfIsReproducingKernel
    (hadd : ∀ f g : H, ⇑(f + g) = ⇑f + ⇑g)
    (hsmul : ∀ (c : ℝ) (f : H), ⇑(c • f) = c • ⇑f)
    (hK : IsReproducingKernel H K) : RKHS ℝ H Ω ℝ where
  coeCLM :=
    { toLinearMap :=
        { toFun := fun f ↦ ⇑f
          map_add' := hadd
          map_smul' := hsmul }
      cont := continuous_pi fun P ↦ by
        have hP : (fun f : H ↦ f P) = ⇑(innerSL ℝ (reproducingSlice hK P)) := by
          ext f
          exact (inner_reproducingSlice_left hK P f).symm
        rw [hP]
        exact (innerSL ℝ (reproducingSlice hK P)).continuous }
  coeCLM_injective := DFunLike.coe_injective

@[simp]
theorem rkhsOfIsReproducingKernel_coeCLM_apply
    (hadd : ∀ f g : H, ⇑(f + g) = ⇑f + ⇑g)
    (hsmul : ∀ (c : ℝ) (f : H), ⇑(c • f) = c • ⇑f)
    (hK : IsReproducingKernel H K) (f : H) :
    (rkhsOfIsReproducingKernel hadd hsmul hK).coeCLM f = ⇑f := by
  rfl

end SliceAPI

section RKHSBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H Ω ℝ]

private lemma rkhs_kernel_one_symm (P Q : Ω) :
    RKHS.kernel H P Q 1 = RKHS.kernel H Q P 1 := by
  have h3 : ⟪RKHS.kernel H P Q 1, (1 : ℝ)⟫_ℝ = ⟪RKHS.kernel H Q P 1, (1 : ℝ)⟫_ℝ :=
    (RKHS.kernel_inner H P Q 1 1).trans
      ((real_inner_comm (RKHS.kerFun H P 1) (RKHS.kerFun H Q 1)).trans
        (RKHS.kernel_inner H Q P 1 1).symm)
  simpa using h3

/-- In any complete scalar real `RKHS`, the scalar kernel $(P, Q) \mapsto K_H(P, Q)(1)$ satisfies
`IsReproducingKernel`. -/
theorem isReproducingKernel_rkhsKernel :
    IsReproducingKernel H (fun P Q ↦ RKHS.kernel H P Q 1) := by
  refine ⟨fun P ↦ ⟨RKHS.kerFun H P 1, ?_⟩, fun Q ↦ ⟨RKHS.kerFun H Q 1, ?_⟩, ?_⟩
  · ext X
    rw [RKHS.kerFun_apply, rkhs_kernel_one_symm]
  · ext X
    exact RKHS.kerFun_apply H Q 1 X
  · intro P f kP hkP
    have hkP_eq : kP = RKHS.kerFun H P 1 := by
      apply DFunLike.coe_injective
      ext X
      rw [congr_fun hkP X, RKHS.kerFun_apply, rkhs_kernel_one_symm]
    rw [hkP_eq, RKHS.kerFun_inner]
    simp

@[simp]
theorem reproducingSlice_rkhsKernel (P : Ω) :
    reproducingSlice (isReproducingKernel_rkhsKernel (H := H)) P = RKHS.kerFun H P 1 := by
  symm
  apply reproducingSlice_unique
  ext X
  rw [RKHS.kerFun_apply, rkhs_kernel_one_symm]

end RKHSBridge

end ReproducingCharacterization

/-! ### 2. Dirac delta evaluation vs non-existence of an $L^2(\Omega)$ reproducing kernel -/

section DiracVsL2

/-- Integrating any real-valued function on $\mathbb{R}^3$ against the Dirac measure at $P$
evaluates the function at $P$. -/
theorem dirac_integral_eval (P : EuclideanSpace ℝ (Fin 3)) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∫ x, f x ∂(MeasureTheory.Measure.dirac P) = f P :=
  MeasureTheory.integral_dirac f P

/-- On any open subset $\Omega \subseteq \mathbb{R}^3$ containing $P$, no function $k \in
L^2(\Omega)$ reproduces point evaluation $f \mapsto f(P)$ even across smooth compactly supported
functions whose support is contained in $\Omega$. -/
theorem not_exists_memLp_two_reproducing_at_of_isOpen
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω)
    {P : EuclideanSpace ℝ (Fin 3)} (hP : P ∈ Ω) :
    ¬ ∃ k : EuclideanSpace ℝ (Fin 3) → ℝ,
        MeasureTheory.MemLp k 2 (MeasureTheory.volume.restrict Ω) ∧
        ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → Function.support f ⊆ Ω →
            ∫ x in Ω, k x * f x = f P := by
  rintro ⟨k, hk, hrep⟩
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hΩ P hP
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball P r₀
  let hB_fin : Fact (volume B < ⊤) := ⟨measure_ball_lt_top⟩
  have hkB : MemLp k 2 (volume.restrict B) :=
    hk.mono_measure (Measure.restrict_mono hball le_rfl)
  have hk_int : Integrable k (volume.restrict B) := hkB.integrable one_le_two
  let r : ℕ → ℝ := fun n ↦ r₀ / ((n : ℝ) + 2)
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by positivity
  have hr_lt : ∀ n : ℕ, r n < r₀ := fun n ↦
    div_lt_self hr₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let b : ∀ n : ℕ, ContDiffBump P := fun n ↦
    ⟨r n / 2, r n, half_pos (hr_pos n), half_lt_self (hr_pos n)⟩
  have hb_supp : ∀ n : ℕ, Function.support (b n) ⊆ B := fun n ↦ by
    rw [(b n).support_eq]
    exact Metric.ball_subset_ball (hr_lt n).le
  have hb_int_eq_one : ∀ n : ℕ, ∫ x in B, k x * b n x = 1 := fun n ↦ by
    have h1 : ∫ x in Ω, k x * b n x = 1 := by
      rw [hrep (b n) (b n).contDiff (b n).hasCompactSupport ((hb_supp n).trans hball)]
      exact (b n).one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos (hr_pos n)).le)
    have hind : B.indicator (fun x ↦ k x * b n x) = Ω.indicator (fun x ↦ k x * b n x) := by
      ext x
      by_cases hxB : x ∈ B
      · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem (hball hxB)]
      · have hzero : b n x = 0 := Function.notMem_support.mp fun hxs ↦ hxB (hb_supp n hxs)
        rw [Set.indicator_of_notMem hxB, Set.indicator_apply_eq_zero.mpr fun _ ↦ by simp [hzero]]
    rw [← MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet, hind,
      MeasureTheory.integral_indicator hΩ.measurableSet, h1]
  have hr_tendsto : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hne : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), x ≠ P :=
    compl_mem_ae_iff.mpr (measure_singleton P)
  have hlim_ae : ∀ᵐ x ∂(volume.restrict B),
      Tendsto (fun n : ℕ ↦ k x * b n x) atTop (𝓝 ((0 : EuclideanSpace ℝ (Fin 3) → ℝ) x)) := by
    filter_upwards [ae_restrict_of_ae hne] with x hxP
    have hdist : 0 < dist x P := dist_pos.mpr hxP
    have hev : (fun n : ℕ ↦ k x * b n x) =ᶠ[atTop] fun _ ↦ 0 := by
      filter_upwards [hr_tendsto.eventually (ge_mem_nhds hdist)] with n hn
      rw [(b n).zero_of_le_dist hn, mul_zero]
    exact tendsto_const_nhds.congr' hev.symm
  have htendsto_zero : Tendsto (fun n : ℕ ↦ ∫ x in B, k x * b n x) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (F := fun n x ↦ k x * b n x)
      (fun x ↦ ‖k x‖)
      (fun n ↦ hk_int.aestronglyMeasurable.mul (b n).continuous.aestronglyMeasurable)
      hk_int.norm
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_of_nonneg (b n).nonneg]
        exact mul_le_of_le_one_right (norm_nonneg _) (b n).le_one)
      hlim_ae
  have htendsto_one : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [hb_int_eq_one] using htendsto_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htendsto_one)

end DiracVsL2

/-! ### 3. Property (1): Symmetry of real reproducing kernels -/

section Symmetry

variable {Ω : Type*}

section FixedSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FunLike H Ω ℝ]
  {K : Ω → Ω → ℝ}

/-- Every real reproducing kernel is symmetric: $K(P, Q) = K(Q, P)$ for all $P, Q \in \Omega$. -/
theorem reproducingKernel_symm (hK : IsReproducingKernel H K) (P Q : Ω) :
    K P Q = K Q P := by
  have hPQ : ⟪reproducingSlice hK P, reproducingSlice hK Q⟫_ℝ = K Q P := by
    rw [inner_reproducingSlice_left, reproducingSlice_apply]
  have hQP : ⟪reproducingSlice hK Q, reproducingSlice hK P⟫_ℝ = K P Q := by
    rw [inner_reproducingSlice_left, reproducingSlice_apply]
  rw [← hQP, real_inner_comm, hPQ]

/-- The kernel matrix `Matrix.of K` of a real reproducing kernel is symmetric. -/
theorem symmetric_reproducingKernel (hK : IsReproducingKernel H K) :
    (Matrix.of K).IsSymm :=
  Matrix.IsSymm.ext fun P Q ↦ reproducingKernel_symm hK Q P

/-- Swapping the two arguments of a real reproducing kernel $K$ leaves $K$ unchanged. -/
theorem swap_reproducingKernel (hK : IsReproducingKernel H K) :
    Function.swap K = K := by
  ext P Q
  exact reproducingKernel_symm hK Q P

/-- Because $K$ is symmetric, the left slice `reproducingSlice hK Q` also represents the right slice
$X \mapsto K(X, Q)$. -/
theorem reproducingSlice_right (hK : IsReproducingKernel H K) (Q : Ω) :
    ⇑(reproducingSlice hK Q) = fun X ↦ K X Q := by
  ext X
  rw [reproducingSlice_apply, reproducingKernel_symm hK]

end FixedSpace

/-- Right-slice membership is redundant in `IsReproducingKernel`: left-slice membership together
with the reproducing identity automatically implies symmetry and hence right-slice membership. -/
theorem isReproducingKernel_iff_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FunLike H Ω ℝ] {K : Ω → Ω → ℝ} :
    IsReproducingKernel H K ↔
      (∀ P : Ω, ∃ kP : H, ⇑kP = fun X ↦ K P X) ∧
      (∀ (P : Ω) (f : H) (kP : H), ⇑kP = (fun X ↦ K P X) → ⟪kP, f⟫_ℝ = f P) := by
  refine ⟨fun hK ↦ ⟨hK.1, hK.2.2⟩, fun ⟨hleft, hrep⟩ ↦ ⟨hleft, fun Q ↦ ?_, hrep⟩⟩
  obtain ⟨kQ, hkQ⟩ := hleft Q
  refine ⟨kQ, ?_⟩
  ext X
  obtain ⟨kX, hkX⟩ := hleft X
  have hXQ : ⟪kX, kQ⟫_ℝ = K Q X := by
    rw [hrep X kQ kX hkX, congr_fun hkQ X]
  have hQX : ⟪kQ, kX⟫_ℝ = K X Q := by
    rw [hrep Q kX kQ hkQ, congr_fun hkX Q]
  rw [congr_fun hkQ X, ← hXQ, real_inner_comm, hQX]

end Symmetry

/-! ### 4. Property (2): Diagonal norm identity, Cauchy–Schwarz bounds, and uniform boundedness -/

section Bounds

variable {Ω : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FunLike H Ω ℝ]
  {K : Ω → Ω → ℝ}

/-- Self-inner-product identity for a reproducing slice: $\langle K(P, \cdot), K(P, \cdot)\rangle =
K(P, P)$. -/
theorem inner_reproducingSlice_self_eq_diag (hK : IsReproducingKernel H K) (P : Ω) :
    ⟪reproducingSlice hK P, reproducingSlice hK P⟫_ℝ = K P P := by
  rw [inner_reproducingSlice_left, reproducingSlice_apply]

/-- Squared norm identity for a reproducing slice: $\|K(P, \cdot)\|^2 = K(P, P)$. -/
theorem norm_reproducingSlice_sq_eq_diag (hK : IsReproducingKernel H K) (P : Ω) :
    ‖reproducingSlice hK P‖ ^ 2 = K P P := by
  rw [← real_inner_self_eq_norm_sq, inner_reproducingSlice_self_eq_diag]

/-- Diagonal entries of a real reproducing kernel are nonnegative: $0 \le K(P, P)$. -/
theorem reproducingKernel_diag_nonneg (hK : IsReproducingKernel H K) (P : Ω) :
    0 ≤ K P P := by
  rw [← norm_reproducingSlice_sq_eq_diag hK P]
  positivity

/-- Norm of the reproducing slice in terms of the diagonal kernel value:
$\|K(P, \cdot)\| = \sqrt{K(P, P)}$. -/
theorem norm_reproducingSlice_eq_sqrt_diag (hK : IsReproducingKernel H K) (P : Ω) :
    ‖reproducingSlice hK P‖ = √(K P P) := by
  rw [← norm_reproducingSlice_sq_eq_diag hK P, Real.sqrt_sq (norm_nonneg _)]

/-- Inner product of two reproducing slices equals the kernel value:
$\langle K(P, \cdot), K(Q, \cdot)\rangle = K(P, Q)$. -/
theorem inner_reproducingSlice_eq_kernel (hK : IsReproducingKernel H K) (P Q : Ω) :
    ⟪reproducingSlice hK P, reproducingSlice hK Q⟫_ℝ = K P Q := by
  rw [inner_reproducingSlice_left, reproducingSlice_apply, reproducingKernel_symm hK]

/-- One-sided Cauchy–Schwarz bound $K(P, Q) \le \|K(P, \cdot)\|\,\|K(Q, \cdot)\|$. -/
theorem reproducingKernel_le_norm_mul_norm (hK : IsReproducingKernel H K) (P Q : Ω) :
    K P Q ≤ ‖reproducingSlice hK P‖ * ‖reproducingSlice hK Q‖ := by
  rw [← inner_reproducingSlice_eq_kernel hK P Q]
  exact real_inner_le_norm (reproducingSlice hK P) (reproducingSlice hK Q)

/-- Two-sided Cauchy–Schwarz bound $|K(P, Q)| \le \|K(P, \cdot)\|\,\|K(Q, \cdot)\|$. -/
theorem abs_reproducingKernel_le_norm_mul_norm (hK : IsReproducingKernel H K) (P Q : Ω) :
    |K P Q| ≤ ‖reproducingSlice hK P‖ * ‖reproducingSlice hK Q‖ := by
  rw [← inner_reproducingSlice_eq_kernel hK P Q]
  exact abs_real_inner_le_norm (reproducingSlice hK P) (reproducingSlice hK Q)

/-- Diagonal Cauchy–Schwarz bound $|K(P, Q)| \le \sqrt{K(P, P)}\,\sqrt{K(Q, Q)}$. -/
theorem abs_reproducingKernel_le_sqrt_diag_mul_sqrt_diag (hK : IsReproducingKernel H K)
    (P Q : Ω) :
    |K P Q| ≤ √(K P P) * √(K Q Q) := by
  rw [← norm_reproducingSlice_eq_sqrt_diag hK P, ← norm_reproducingSlice_eq_sqrt_diag hK Q]
  exact abs_reproducingKernel_le_norm_mul_norm hK P Q

/-- Quadratic diagonal Cauchy–Schwarz inequality $K(P, Q)^2 \le K(P, P)\,K(Q, Q)$. -/
theorem reproducingKernel_sq_le_diag_mul_diag (hK : IsReproducingKernel H K) (P Q : Ω) :
    (K P Q) ^ 2 ≤ K P P * K Q Q := by
  calc
    (K P Q) ^ 2 = |K P Q| ^ 2 := (sq_abs (K P Q)).symm
    _ ≤ (‖reproducingSlice hK P‖ * ‖reproducingSlice hK Q‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_reproducingKernel_le_norm_mul_norm hK P Q) 2
    _ = ‖reproducingSlice hK P‖ ^ 2 * ‖reproducingSlice hK Q‖ ^ 2 := mul_pow _ _ 2
    _ = K P P * K Q Q := by
      rw [norm_reproducingSlice_sq_eq_diag, norm_reproducingSlice_sq_eq_diag]

/-- Uniform boundedness of $|K(P, Q)|$ over $\Omega \times \Omega$ holds if and only if the diagonal
$K(P, P)$ is uniformly bounded above over $\Omega$. -/
theorem exists_abs_reproducingKernel_le_iff_exists_diag_le (hK : IsReproducingKernel H K) :
    (∃ M : ℝ, ∀ P Q : Ω, |K P Q| ≤ M) ↔ (∃ C : ℝ, ∀ P : Ω, K P P ≤ C) := by
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun P ↦ (le_abs_self (K P P)).trans (hM P P)⟩, fun ⟨C, hC⟩ ↦ ?_⟩
  refine ⟨max C 0, fun P Q ↦ ?_⟩
  have hP : √(K P P) ≤ √(max C 0) := Real.sqrt_le_sqrt ((hC P).trans (le_max_left C 0))
  have hQ : √(K Q Q) ≤ √(max C 0) := Real.sqrt_le_sqrt ((hC Q).trans (le_max_left C 0))
  calc
    |K P Q| ≤ √(K P P) * √(K Q Q) := abs_reproducingKernel_le_sqrt_diag_mul_sqrt_diag hK P Q
    _ ≤ √(max C 0) * √(max C 0) :=
      mul_le_mul hP hQ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = max C 0 := Real.mul_self_sqrt (le_max_right C 0)

/-- Uniform boundedness of $|K(P, Q)|$ over $\Omega \times \Omega$ holds if and only if the slice
norms $\|K(P, \cdot)\|$ are uniformly bounded over $\Omega$. -/
theorem exists_abs_reproducingKernel_le_iff_exists_norm_slice_le (hK : IsReproducingKernel H K) :
    (∃ M : ℝ, ∀ P Q : Ω, |K P Q| ≤ M) ↔ (∃ B : ℝ, ∀ P : Ω, ‖reproducingSlice hK P‖ ≤ B) := by
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨√(max M 0), fun P ↦ ?_⟩, fun ⟨B, hB⟩ ↦ ?_⟩
  · rw [norm_reproducingSlice_eq_sqrt_diag hK P]
    exact Real.sqrt_le_sqrt (((le_abs_self (K P P)).trans (hM P P)).trans (le_max_left M 0))
  · refine ⟨max B 0 * max B 0, fun P Q ↦ ?_⟩
    exact (abs_reproducingKernel_le_norm_mul_norm hK P Q).trans
      (mul_le_mul ((hB P).trans (le_max_left B 0)) ((hB Q).trans (le_max_left B 0))
        (norm_nonneg _) (le_max_right B 0))

end Bounds

/-! ### 5. Property (3): Uniqueness of the reproducing kernel for a given space or norm -/

section Uniqueness

variable {Ω : Type*}

/-- Any inner product space of real-valued functions on $\Omega$ admits at most one reproducing
kernel. -/
theorem reproducingKernel_unique {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FunLike H Ω ℝ] {K_A K_B : Ω → Ω → ℝ}
    (hA : IsReproducingKernel H K_A) (hB : IsReproducingKernel H K_B) :
    K_A = K_B := by
  ext P Q
  obtain ⟨kBQ, hkBQ⟩ := hB.2.1 Q
  have h1 : ⟪reproducingSlice hA P, kBQ⟫_ℝ = K_B P Q := by
    rw [inner_reproducingSlice_left, congr_fun hkBQ P]
  have hkBQ_eq : ⇑kBQ = fun X ↦ K_B Q X := by
    ext X
    rw [congr_fun hkBQ X, reproducingKernel_symm hB]
  have h2 : ⟪reproducingSlice hA P, kBQ⟫_ℝ = K_A P Q := by
    rw [real_inner_comm, hB.2.2 Q (reproducingSlice hA P) kBQ hkBQ_eq, reproducingSlice_apply]
  exact h2.symm.trans h1

/-- In a complete scalar real `RKHS`, a kernel $K$ satisfies `IsReproducingKernel H K` if and only
if $K(P, Q) = K_H(P, Q)(1)$ for all $P, Q \in \Omega$. -/
theorem isReproducingKernel_iff_eq_rkhsKernel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ] {K : Ω → Ω → ℝ} :
    IsReproducingKernel H K ↔ K = fun P Q ↦ RKHS.kernel H P Q 1 :=
  ⟨fun hK ↦ reproducingKernel_unique hK isReproducingKernel_rkhsKernel,
   fun h ↦ h ▸ isReproducingKernel_rkhsKernel⟩

/-- Real polarization across two inner product spaces of functions on $\Omega$: if addition and
subtraction agree pointwise with function operations and elements with identical underlying
functions have equal norms, then elements with identical underlying functions have equal inner
products. -/
theorem inner_eq_of_same_norm_add
    {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [FunLike H_A Ω ℝ]
    [NormedAddCommGroup H_B] [InnerProductSpace ℝ H_B] [FunLike H_B Ω ℝ]
    (haddA : ∀ f g : H_A, ⇑(f + g) = ⇑f + ⇑g)
    (hsubA : ∀ f g : H_A, ⇑(f - g) = ⇑f - ⇑g)
    (haddB : ∀ f g : H_B, ⇑(f + g) = ⇑f + ⇑g)
    (hsubB : ∀ f g : H_B, ⇑(f - g) = ⇑f - ⇑g)
    (hnorm : ∀ (fA : H_A) (fB : H_B), ⇑fA = ⇑fB → ‖fA‖ = ‖fB‖)
    {fA gA : H_A} {fB gB : H_B}
    (hf : ⇑fA = ⇑fB) (hg : ⇑gA = ⇑gB) :
    ⟪fA, gA⟫_ℝ = ⟪fB, gB⟫_ℝ := by
  have hnorm_add : ‖fA + gA‖ = ‖fB + gB‖ :=
    hnorm (fA + gA) (fB + gB) (by rw [haddA, haddB, hf, hg])
  have hnorm_sub : ‖fA - gA‖ = ‖fB - gB‖ :=
    hnorm (fA - gA) (fB - gB) (by rw [hsubA, hsubB, hf, hg])
  rw [inner_eq_sum_norm_sq_div_four fA gA, inner_eq_sum_norm_sq_div_four fB gB]
  simp only [RCLike.I_to_real, mul_zero, add_zero, hnorm_add, hnorm_sub]

/-- Two inner product spaces of real-valued functions on $\Omega$ containing the same underlying
functions and assigning the same norm to every function cannot have distinct reproducing kernels. -/
theorem reproducingKernel_unique_of_same_norm_add
    {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [FunLike H_A Ω ℝ]
    [NormedAddCommGroup H_B] [InnerProductSpace ℝ H_B] [FunLike H_B Ω ℝ]
    (haddA : ∀ f g : H_A, ⇑(f + g) = ⇑f + ⇑g)
    (hsubA : ∀ f g : H_A, ⇑(f - g) = ⇑f - ⇑g)
    (haddB : ∀ f g : H_B, ⇑(f + g) = ⇑f + ⇑g)
    (hsubB : ∀ f g : H_B, ⇑(f - g) = ⇑f - ⇑g)
    (hfun : ∀ g : Ω → ℝ, (∃ f : H_A, ⇑f = g) ↔ (∃ f : H_B, ⇑f = g))
    (hnorm : ∀ (fA : H_A) (fB : H_B), ⇑fA = ⇑fB → ‖fA‖ = ‖fB‖)
    {K_A K_B : Ω → Ω → ℝ}
    (hKA : IsReproducingKernel H_A K_A) (hKB : IsReproducingKernel H_B K_B) :
    K_A = K_B := by
  have hKA_B : IsReproducingKernel H_B K_A := by
    refine ⟨fun P ↦ (hfun (fun X ↦ K_A P X)).mp (hKA.1 P),
      fun Q ↦ (hfun (fun X ↦ K_A X Q)).mp (hKA.2.1 Q), ?_⟩
    intro P fB kPB hkPB
    obtain ⟨fA, hfA⟩ := (hfun ⇑fB).mpr ⟨fB, rfl⟩
    have hinner := inner_eq_of_same_norm_add haddA hsubA haddB hsubB hnorm
      ((reproducingSlice_spec hKA P).trans hkPB.symm) hfA
    rw [← hinner, inner_reproducingSlice_left, congr_fun hfA P]
  exact reproducingKernel_unique hKA_B hKB

/-- Two `RKHS` structures on spaces of real-valued functions over $\Omega$ with the same underlying
function set and the same norm have identical reproducing kernels. -/
theorem reproducingKernel_unique_of_same_norm
    {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [RKHS ℝ H_A Ω ℝ]
    [NormedAddCommGroup H_B] [InnerProductSpace ℝ H_B] [RKHS ℝ H_B Ω ℝ]
    (hfun : ∀ g : Ω → ℝ, (∃ f : H_A, ⇑f = g) ↔ (∃ f : H_B, ⇑f = g))
    (hnorm : ∀ (fA : H_A) (fB : H_B), ⇑fA = ⇑fB → ‖fA‖ = ‖fB‖)
    {K_A K_B : Ω → Ω → ℝ}
    (hKA : IsReproducingKernel H_A K_A) (hKB : IsReproducingKernel H_B K_B) :
    K_A = K_B :=
  reproducingKernel_unique_of_same_norm_add
    RKHS.coe_add RKHS.coe_sub RKHS.coe_add RKHS.coe_sub hfun hnorm hKA hKB

/-- Complete scalar real `RKHS`s over $\Omega$ with the same underlying functions and norm have
equal canonical reproducing kernels `RKHS.kernel · · 1`. -/
theorem rkhsKernel_eq_of_same_norm
    {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A] [CompleteSpace H_A] [RKHS ℝ H_A Ω ℝ]
    [NormedAddCommGroup H_B] [InnerProductSpace ℝ H_B] [CompleteSpace H_B] [RKHS ℝ H_B Ω ℝ]
    (hfun : ∀ g : Ω → ℝ, (∃ f : H_A, ⇑f = g) ↔ (∃ f : H_B, ⇑f = g))
    (hnorm : ∀ (fA : H_A) (fB : H_B), ⇑fA = ⇑fB → ‖fA‖ = ‖fB‖) :
    (fun P Q ↦ RKHS.kernel H_A P Q 1) = (fun P Q ↦ RKHS.kernel H_B P Q 1) :=
  reproducingKernel_unique_of_same_norm hfun hnorm
    isReproducingKernel_rkhsKernel isReproducingKernel_rkhsKernel

end Uniqueness

/-! ### 6. Weighted $L^2$ and Dirichlet inner products on $\Omega \subseteq \mathbb{R}^3$ -/

section IntegralInnerProducts

/-- Weighted $L^2$ integral pairing $\int_\Omega f(x)\,g(x)\,\mu(x)\,dx$ over a subset
$\Omega \subseteq \mathbb{R}^3$. -/
def weightedIntegralInner (Ω : Set (EuclideanSpace ℝ (Fin 3))) (μ : Ω → ℝ) (f g : Ω → ℝ) : ℝ :=
  ∫ x : Ω, f x * g x * μ x

/-- Definitional unfolding of `weightedIntegralInner`. -/
theorem weightedIntegralInner_def (Ω : Set (EuclideanSpace ℝ (Fin 3))) (μ : Ω → ℝ)
    (f g : Ω → ℝ) :
    weightedIntegralInner Ω μ f g = ∫ x : Ω, f x * g x * μ x := by
  rfl

/-- Symmetry of the weighted integral pairing in `f` and `g`. -/
theorem weightedIntegralInner_comm (Ω : Set (EuclideanSpace ℝ (Fin 3))) (μ : Ω → ℝ)
    (f g : Ω → ℝ) :
    weightedIntegralInner Ω μ f g = weightedIntegralInner Ω μ g f := by
  simp only [weightedIntegralInner]
  congr 1
  ext x
  ring

@[simp, grind =]
theorem weightedIntegralInner_zero_left (Ω : Set (EuclideanSpace ℝ (Fin 3))) (μ : Ω → ℝ)
    (g : Ω → ℝ) :
    weightedIntegralInner Ω μ 0 g = 0 := by
  simp [weightedIntegralInner]

@[simp, grind =]
theorem weightedIntegralInner_zero_right (Ω : Set (EuclideanSpace ℝ (Fin 3))) (μ : Ω → ℝ)
    (f : Ω → ℝ) :
    weightedIntegralInner Ω μ f 0 = 0 := by
  simp [weightedIntegralInner]

/-- On a measurable set $\Omega \subseteq \mathbb{R}^3$, `weightedIntegralInner` of
domain-restricted ambient functions agrees with $\int_{x \in \Omega} F(x)\,G(x)\,M(x)\,dx$. -/
theorem weightedIntegralInner_restrict_eq_setIntegral
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    (M F G : EuclideanSpace ℝ (Fin 3) → ℝ) :
    weightedIntegralInner Ω (Ω.domRestrict M) (Ω.domRestrict F) (Ω.domRestrict G) =
      ∫ x in Ω, F x * G x * M x := by
  rw [weightedIntegralInner]
  exact MeasureTheory.integral_subtype hΩ (fun x ↦ F x * G x * M x)

/-- Predicate stating that the inner product on $H$ is given by the integrable weighted integral
pairing $\int_\Omega f(x)\,g(x)\,\mu(x)\,dx$. -/
def IsWeightedIntegralInner (Ω : Set (EuclideanSpace ℝ (Fin 3))) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FunLike H Ω ℝ] (μ : Ω → ℝ) : Prop :=
  (∀ f g : H, MeasureTheory.Integrable (fun x : Ω ↦ f x * g x * μ x)) ∧
  (∀ f g : H, ⟪f, g⟫_ℝ = weightedIntegralInner Ω μ f g)

/-- Definitional unfolding of `IsWeightedIntegralInner`. -/
theorem isWeightedIntegralInner_def (Ω : Set (EuclideanSpace ℝ (Fin 3))) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FunLike H Ω ℝ] (μ : Ω → ℝ) :
    IsWeightedIntegralInner Ω H μ =
      ((∀ f g : H, MeasureTheory.Integrable (fun x : Ω ↦ f x * g x * μ x)) ∧
       (∀ f g : H, ⟪f, g⟫_ℝ = weightedIntegralInner Ω μ f g)) := by
  rfl

@[simp, grind =]
theorem isWeightedIntegralInner_iff {Ω : Set (EuclideanSpace ℝ (Fin 3))} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FunLike H Ω ℝ] {μ : Ω → ℝ} :
    IsWeightedIntegralInner Ω H μ ↔
      (∀ f g : H, MeasureTheory.Integrable (fun x : Ω ↦ f x * g x * μ x)) ∧
      (∀ f g : H, ⟪f, g⟫_ℝ = weightedIntegralInner Ω μ f g) := by
  rfl

/-- Extension by zero of a function $f : \Omega \to \mathbb{R}$ to all of $\mathbb{R}^3$. -/
def extZero (Ω : Set (EuclideanSpace ℝ (Fin 3))) (f : Ω → ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  Function.extend Subtype.val f 0

/-- Definitional unfolding of `extZero`. -/
theorem extZero_def (Ω : Set (EuclideanSpace ℝ (Fin 3))) (f : Ω → ℝ) :
    extZero Ω f = Function.extend Subtype.val f 0 := by
  rfl

@[simp, grind =]
theorem extZero_coe (Ω : Set (EuclideanSpace ℝ (Fin 3))) (f : Ω → ℝ) (x : Ω) :
    extZero Ω f x.1 = f x :=
  Subtype.coe_injective.extend_apply f 0 x

/-- Outside $\Omega$, `extZero Ω f` evaluates to $0$. -/
theorem extZero_of_notMem {Ω : Set (EuclideanSpace ℝ (Fin 3))} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ Ω) (f : Ω → ℝ) :
    extZero Ω f x = 0 :=
  Function.extend_apply' (f := (Subtype.val : Ω → EuclideanSpace ℝ (Fin 3))) f
    (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x (by rintro ⟨y, rfl⟩; exact hx y.2)

@[simp]
theorem extZero_zero (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    extZero Ω 0 = 0 := by
  ext x
  by_cases hx : x ∈ Ω
  · exact extZero_coe Ω 0 ⟨x, hx⟩
  · exact extZero_of_notMem hx 0

/-- Differentiability within $\Omega$ of `extZero Ω (Ω.domRestrict F)` is equivalent to
differentiability within $\Omega$ of the ambient function $F$. -/
theorem differentiableOn_extZero_restrict_iff
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {F : EuclideanSpace ℝ (Fin 3) → ℝ} :
    DifferentiableOn ℝ (extZero Ω (Ω.domRestrict F)) Ω ↔ DifferentiableOn ℝ F Ω :=
  differentiableOn_congr fun x hx ↦ extZero_coe Ω (Ω.domRestrict F) ⟨x, hx⟩

/-- Intrinsic gradient within $\Omega \subseteq \mathbb{R}^3$ of a function $f : \Omega \to
\mathbb{R}$ at $x \in \Omega$, defined via `gradientWithin` of its zero extension. -/
def regionGrad (Ω : Set (EuclideanSpace ℝ (Fin 3))) (f : Ω → ℝ) (x : Ω) :
    EuclideanSpace ℝ (Fin 3) :=
  gradientWithin (extZero Ω f) Ω x.1

/-- Definitional unfolding of `regionGrad`. -/
theorem regionGrad_def (Ω : Set (EuclideanSpace ℝ (Fin 3))) (f : Ω → ℝ) (x : Ω) :
    regionGrad Ω f x = gradientWithin (extZero Ω f) Ω x.1 := by
  rfl

@[simp]
theorem regionGrad_zero (Ω : Set (EuclideanSpace ℝ (Fin 3))) (x : Ω) :
    regionGrad Ω 0 x = 0 := by
  rw [regionGrad, extZero_zero, gradientWithin, fderivWithin_zero, Pi.zero_apply, map_zero]

/-- On an open set $\Omega \subseteq \mathbb{R}^3$, the region gradient of the domain restriction
`Ω.domRestrict F` coincides with the ambient gradient `gradient F` at every $x \in \Omega$. -/
theorem regionGrad_restrict_eq_gradient {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω)
    (F : EuclideanSpace ℝ (Fin 3) → ℝ) (x : Ω) :
    regionGrad Ω (Ω.domRestrict F) x = gradient F x.1 := by
  have heq : extZero Ω (Ω.domRestrict F) =ᶠ[𝓝 x.1] F :=
    Filter.eventually_of_mem (hΩ.mem_nhds x.2) fun y hy ↦ extZero_coe Ω (Ω.domRestrict F) ⟨y, hy⟩
  rw [regionGrad, gradientWithin, fderivWithin_of_isOpen hΩ x.2, heq.fderiv_eq, gradient]

/-- Weighted Dirichlet integral pairing
$\int_\Omega \bigl(f(x)\,g(x)\,\mu_0(x) + \langle \nabla_\Omega f(x), \nabla_\Omega g(x)\rangle\,
\mu_1(x)\bigr)\,dx$ over $\Omega \subseteq \mathbb{R}^3$. -/
def weightedDirichletInner (Ω : Set (EuclideanSpace ℝ (Fin 3))) (μ₀ μ₁ : Ω → ℝ)
    (f g : Ω → ℝ) : ℝ :=
  ∫ x : Ω, (f x * g x * μ₀ x + ⟪regionGrad Ω f x, regionGrad Ω g x⟫_ℝ * μ₁ x)

/-- Definitional unfolding of `weightedDirichletInner`. -/
theorem weightedDirichletInner_def (Ω : Set (EuclideanSpace ℝ (Fin 3))) (μ₀ μ₁ : Ω → ℝ)
    (f g : Ω → ℝ) :
    weightedDirichletInner Ω μ₀ μ₁ f g =
      ∫ x : Ω, (f x * g x * μ₀ x + ⟪regionGrad Ω f x, regionGrad Ω g x⟫_ℝ * μ₁ x) := by
  rfl

/-- Symmetry of the weighted Dirichlet pairing in `f` and `g`. -/
theorem weightedDirichletInner_comm (Ω : Set (EuclideanSpace ℝ (Fin 3))) (μ₀ μ₁ : Ω → ℝ)
    (f g : Ω → ℝ) :
    weightedDirichletInner Ω μ₀ μ₁ f g = weightedDirichletInner Ω μ₀ μ₁ g f := by
  simp only [weightedDirichletInner]
  congr 1
  ext x
  rw [mul_comm (f x) (g x), real_inner_comm]

@[simp]
theorem weightedDirichletInner_zero_weight_right (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (μ₀ : Ω → ℝ) (f g : Ω → ℝ) :
    weightedDirichletInner Ω μ₀ 0 f g = weightedIntegralInner Ω μ₀ f g := by
  simp [weightedDirichletInner, weightedIntegralInner]

@[simp]
theorem weightedDirichletInner_zero_left (Ω : Set (EuclideanSpace ℝ (Fin 3))) (μ₀ μ₁ : Ω → ℝ)
    (g : Ω → ℝ) :
    weightedDirichletInner Ω μ₀ μ₁ 0 g = 0 := by
  simp [weightedDirichletInner]

@[simp]
theorem weightedDirichletInner_zero_right (Ω : Set (EuclideanSpace ℝ (Fin 3))) (μ₀ μ₁ : Ω → ℝ)
    (f : Ω → ℝ) :
    weightedDirichletInner Ω μ₀ μ₁ f 0 = 0 := by
  simp [weightedDirichletInner]

/-- On an open set $\Omega \subseteq \mathbb{R}^3$, `weightedDirichletInner` of domain-restricted
ambient functions agrees with the ambient set integral involving `gradient`. -/
theorem weightedDirichletInner_restrict_eq_setIntegral
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω)
    (M₀ M₁ F G : EuclideanSpace ℝ (Fin 3) → ℝ) :
    weightedDirichletInner Ω (Ω.domRestrict M₀) (Ω.domRestrict M₁)
      (Ω.domRestrict F) (Ω.domRestrict G) =
      ∫ x in Ω, (F x * G x * M₀ x + ⟪gradient F x, gradient G x⟫_ℝ * M₁ x) := by
  simp only [weightedDirichletInner, regionGrad_restrict_eq_gradient hΩ, Set.domRestrict_apply]
  exact MeasureTheory.integral_subtype hΩ.measurableSet
    (fun x ↦ F x * G x * M₀ x + ⟪gradient F x, gradient G x⟫_ℝ * M₁ x)

/-- Predicate stating that every $f \in H$ is differentiable within $\Omega$ and the inner product
on $H$ is represented by the integrable weighted Dirichlet pairing `weightedDirichletInner`. -/
def IsWeightedDirichletInner (Ω : Set (EuclideanSpace ℝ (Fin 3))) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FunLike H Ω ℝ]
    (μ₀ μ₁ : Ω → ℝ) : Prop :=
  (∀ f : H, DifferentiableOn ℝ (extZero Ω f) Ω) ∧
  (∀ f g : H, MeasureTheory.Integrable
    (fun x : Ω ↦ f x * g x * μ₀ x + ⟪regionGrad Ω f x, regionGrad Ω g x⟫_ℝ * μ₁ x)) ∧
  (∀ f g : H, ⟪f, g⟫_ℝ = weightedDirichletInner Ω μ₀ μ₁ f g)

/-- Definitional unfolding of `IsWeightedDirichletInner`. -/
theorem isWeightedDirichletInner_def (Ω : Set (EuclideanSpace ℝ (Fin 3))) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FunLike H Ω ℝ]
    (μ₀ μ₁ : Ω → ℝ) :
    IsWeightedDirichletInner Ω H μ₀ μ₁ =
      ((∀ f : H, DifferentiableOn ℝ (extZero Ω f) Ω) ∧
       (∀ f g : H, MeasureTheory.Integrable
         (fun x : Ω ↦ f x * g x * μ₀ x + ⟪regionGrad Ω f x, regionGrad Ω g x⟫_ℝ * μ₁ x)) ∧
       (∀ f g : H, ⟪f, g⟫_ℝ = weightedDirichletInner Ω μ₀ μ₁ f g)) := by
  rfl

@[simp, grind =]
theorem isWeightedDirichletInner_iff {Ω : Set (EuclideanSpace ℝ (Fin 3))} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FunLike H Ω ℝ] {μ₀ μ₁ : Ω → ℝ} :
    IsWeightedDirichletInner Ω H μ₀ μ₁ ↔
      (∀ f : H, DifferentiableOn ℝ (extZero Ω f) Ω) ∧
      (∀ f g : H, MeasureTheory.Integrable
        (fun x : Ω ↦ f x * g x * μ₀ x + ⟪regionGrad Ω f x, regionGrad Ω g x⟫_ℝ * μ₁ x)) ∧
      (∀ f g : H, ⟪f, g⟫_ℝ = weightedDirichletInner Ω μ₀ μ₁ f g) := by
  rfl

/-- When the gradient weight $\mu_1$ vanishes identically, `IsWeightedDirichletInner` is equivalent
to differentiability within $\Omega$ together with `IsWeightedIntegralInner`. -/
theorem isWeightedDirichletInner_zero_right_iff {Ω : Set (EuclideanSpace ℝ (Fin 3))} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FunLike H Ω ℝ] {μ₀ : Ω → ℝ} :
    IsWeightedDirichletInner Ω H μ₀ 0 ↔
      (∀ f : H, DifferentiableOn ℝ (extZero Ω f) Ω) ∧ IsWeightedIntegralInner Ω H μ₀ := by
  simp

/-- Any weighted Dirichlet inner product space with vanishing gradient weight $\mu_1 = 0$ satisfies
`IsWeightedIntegralInner`. -/
theorem IsWeightedDirichletInner.isWeightedIntegralInner_of_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FunLike H Ω ℝ] {μ₀ : Ω → ℝ}
    (h : IsWeightedDirichletInner Ω H μ₀ 0) :
    IsWeightedIntegralInner Ω H μ₀ :=
  (isWeightedDirichletInner_zero_right_iff.mp h).2

end IntegralInnerProducts

end Papers.arxiv_0804_2700
