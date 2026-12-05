module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Rufty, "Four Properties of Reproducing
   Kernel Hilbert Spaces", arXiv:0804.2700v1, https://arxiv.org/abs/0804.2700. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_0804_2700.ReproducingProperties
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Smooth RKHS Constructions and Counterexample on the Open Unit Ball in $\mathbb{R}^3$

Infinite-dimensional reproducing kernel Hilbert spaces of smooth real-valued functions on the
connected open unit ball `unitBall3` in $\mathbb{R}^3$, under standard Lean axioms, providing
analytic witnesses and counterexamples for Alan Rufty, *Four Properties of Reproducing Kernel
Hilbert Spaces* (`arXiv:0804.2700v1`, `main.tex`, Section 2).

## Main declarations

- `Papers.«arxiv-0804.2700».unitBall3`, `Papers.«arxiv-0804.2700».isOpen_unitBall3`,
  `Papers.«arxiv-0804.2700».isConnected_unitBall3`: the open connected unit ball in $\mathbb{R}^3$.
- `Papers.«arxiv-0804.2700».ballCenter`, `Papers.«arxiv-0804.2700».ballRadius`,
  `Papers.«arxiv-0804.2700».unitBallBump`: disjoint smooth bump modes inside `unitBall3`.
- `Papers.«arxiv-0804.2700».bumpModeEnergy`, `Papers.«arxiv-0804.2700».normBumpMode`,
  `Papers.«arxiv-0804.2700».UnitBallBumpRKHS`, `Papers.«arxiv-0804.2700».unitBallBumpKernel`:
  infinite-dimensional smooth RKHS realizing `IsWeightedDirichletInner` and
  `IsWeightedIntegralInner`, with its symmetric reproducing kernel.
- `Papers.«arxiv-0804.2700».not_exists_abs_unitBallL2Kernel_le`,
  `Papers.«arxiv-0804.2700».exists_smooth_l2_rkhs_unbounded_reproducingKernel`,
  `Papers.«arxiv-0804.2700».exists_abs_unitBallBoundedKernel_le`: unbounded unweighted-$L^2$ kernel
  counterexample and uniformly bounded weighted-$L^2$ witness.
- `Papers.«arxiv-0804.2700».weightL2`, `Papers.«arxiv-0804.2700».weightGrad`,
  `Papers.«arxiv-0804.2700».same_admissible_functions_weightL2RKHS`,
  `Papers.«arxiv-0804.2700».same_admissible_functions_weightDirichletRKHS`,
  `Papers.«arxiv-0804.2700».injective_weightL2Kernel_nat`,
  `Papers.«arxiv-0804.2700».injective_weightDirichletKernel_nat`: infinite families of distinct
  symmetric reproducing kernels sharing the same admissible smooth functions on `unitBall3`.

## Source correspondence

- `main.tex`, Section 2 (lines 97, 108, 110–118).

## Formalization notes

In `arXiv:0804.2700v1`, Section 2 (lines 97 and 108), Property (2) asserts that finiteness of
$\|f\|$ on $L^2(\Omega)$ implies boundedness of $K(\vec{P}, \vec{P})$ and $K(\vec{P}, \vec{Q})$.
Pointwise finiteness holds at each pair of points, whereas uniform boundedness over
$\Omega \times \Omega$ fails for `UnitBallBumpRKHS 1 0` (`not_exists_abs_unitBallL2Kernel_le`) and
is restored under boundary weight $(1 - \|x\|)^{-4}$ (`exists_abs_unitBallBoundedKernel_le`).
-/

public noncomputable section

open Cardinal Filter InnerProductSpace MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_0804_2700

/-! ### 1. Connected open unit ball in $\mathbb{R}^3$ -/

/-- The open unit ball $\{x \in \mathbb{R}^3 : \|x\| < 1\}$ in three-dimensional Euclidean space. -/
def unitBall3 : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
/-- Definitional unfolding of `unitBall3`. -/
theorem unitBall3_def : unitBall3 = Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by rfl
@[simp, grind =] theorem mem_unitBall3_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ unitBall3 ↔ ‖x‖ < 1 := by simp [unitBall3]
/-- The open unit ball `unitBall3` is an open subset of $\mathbb{R}^3$. -/
theorem isOpen_unitBall3 : IsOpen unitBall3 := Metric.isOpen_ball
/-- The open unit ball `unitBall3` is Borel measurable in $\mathbb{R}^3$. -/
theorem measurableSet_unitBall3 : MeasurableSet unitBall3 := isOpen_unitBall3.measurableSet
/-- The open unit ball `unitBall3` is nonempty, as it contains the origin. -/
theorem nonempty_unitBall3 : unitBall3.Nonempty := ⟨0, by simp⟩
/-- The open unit ball `unitBall3` is convex over $\mathbb{R}$. -/
theorem convex_unitBall3 : Convex ℝ unitBall3 := convex_ball 0 1
/-- The open unit ball `unitBall3` is a connected subset of $\mathbb{R}^3$. -/
theorem isConnected_unitBall3 : IsConnected unitBall3 :=
  ⟨nonempty_unitBall3, convex_unitBall3.isPreconnected⟩

private lemma volume_real_unitBall3_pos : 0 < MeasureTheory.volume.real unitBall3 := by
  rw [measureReal_def, unitBall3_def]
  exact ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 3)) zero_lt_one).ne'
    measure_ball_lt_top.ne
private instance : IsFiniteMeasure (MeasureTheory.volume : Measure unitBall3) := by
  refine ⟨?_⟩
  rw [Measure.Subtype.volume_univ measurableSet_unitBall3.nullMeasurableSet, unitBall3_def]
  exact measure_ball_lt_top

/-! ### 2. Disjoint smooth bump functions in `unitBall3` -/

/-- Center $(1 - 2^{-(n + 1)})\,e_0$ of the $n$-th bump ball inside `unitBall3`. -/
def ballCenter (n : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 (1 - (1 / 2 : ℝ) ^ (n + 1))
/-- Definitional unfolding of `ballCenter`. -/
theorem ballCenter_def (n : ℕ) :
    ballCenter n = EuclideanSpace.single 0 (1 - (1 / 2 : ℝ) ^ (n + 1)) := by rfl
/-- Outer radius $2^{-(n + 3)}$ of the $n$-th bump ball inside `unitBall3`. -/
def ballRadius (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 3)
/-- Definitional unfolding of `ballRadius`. -/
theorem ballRadius_def (n : ℕ) : ballRadius n = (1 / 2 : ℝ) ^ (n + 3) := by rfl
/-- Every outer bump radius `ballRadius n` is strictly positive. -/
theorem ballRadius_pos (n : ℕ) : 0 < ballRadius n := by rw [ballRadius_def]; positivity

private lemma single_zero_eq_smul (a : ℝ) :
    EuclideanSpace.single (0 : Fin 3) a = a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  ext i; simp only [PiLp.single_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> simp
private lemma sub_single_zero (a b : ℝ) :
    EuclideanSpace.single (0 : Fin 3) a - EuclideanSpace.single (0 : Fin 3) b =
      EuclideanSpace.single (0 : Fin 3) (a - b) := by ext i; by_cases hi : i = 0 <;> simp [hi]
private lemma norm_single_zero (a : ℝ) : ‖EuclideanSpace.single (0 : Fin 3) a‖ = |a| := by
  rw [single_zero_eq_smul, norm_smul, Real.norm_eq_abs,
    EuclideanSpace.orthonormal_single.1 (0 : Fin 3), mul_one]
private lemma norm_ballCenter (n : ℕ) : ‖ballCenter n‖ = 1 - (1 / 2 : ℝ) ^ (n + 1) := by
  rw [ballCenter_def, norm_single_zero, abs_of_nonneg]
  linarith [pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by positivity) (by norm_num)
    (by omega : 1 ≤ n + 1)]
private lemma half_pow_succ_eq_four_mul_ballRadius (n : ℕ) :
    (1 / 2 : ℝ) ^ (n + 1) = 4 * ballRadius n := by rw [ballRadius_def]; ring

/-- The closed ball of radius `ballRadius n` around `ballCenter n` is contained in `unitBall3`. -/
theorem closedBall_subset_unitBall3 (n : ℕ) :
    Metric.closedBall (ballCenter n) (ballRadius n) ⊆ unitBall3 := by
  intro x hx; rw [mem_unitBall3_iff]
  have hdist : ‖x - ballCenter n‖ ≤ ballRadius n := by
    simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
  have hnorm : ‖x‖ ≤ ‖x - ballCenter n‖ + ‖ballCenter n‖ := norm_le_norm_sub_add x (ballCenter n)
  rw [norm_ballCenter, half_pow_succ_eq_four_mul_ballRadius] at hnorm; linarith [ballRadius_pos n]
/-- The inner closed ball of radius `ballRadius n / 2` around `ballCenter n` lies in `unitBall3`. -/
theorem closedBall_half_subset_unitBall3 (n : ℕ) :
    Metric.closedBall (ballCenter n) (ballRadius n / 2) ⊆ unitBall3 :=
  (Metric.closedBall_subset_closedBall (half_le_self (ballRadius_pos n).le)).trans
    (closedBall_subset_unitBall3 n)
/-- Every center `ballCenter n` belongs to `unitBall3`. -/
theorem ballCenter_mem_unitBall3 (n : ℕ) : ballCenter n ∈ unitBall3 :=
  closedBall_subset_unitBall3 n (Metric.mem_closedBall_self (ballRadius_pos n).le)

private lemma disjoint_closedBall_of_lt {m n : ℕ} (hmn : m < n) :
    Disjoint (Metric.closedBall (ballCenter m) (ballRadius m))
      (Metric.closedBall (ballCenter n) (ballRadius n)) := by
  rw [Set.disjoint_left]; intro x hxm hxn
  have htri := dist_triangle_left (ballCenter n) (ballCenter m) x
  have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have hcdist : dist (ballCenter n) (ballCenter m) =
      (1 / 2 : ℝ) ^ (m + 1) - (1 / 2 : ℝ) ^ (n + 1) := by
    rw [dist_eq_norm, ballCenter_def, ballCenter_def, sub_single_zero, norm_single_zero,
      show (1 - (1 / 2 : ℝ) ^ (n + 1)) - (1 - (1 / 2 : ℝ) ^ (m + 1)) =
        (1 / 2 : ℝ) ^ (m + 1) - (1 / 2 : ℝ) ^ (n + 1) by ring,
      abs_of_nonneg (sub_nonneg.mpr hpow)]
  have hn_pow : (1 / 2 : ℝ) ^ (n + 1) ≤ 2 * ballRadius m :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : m + 2 ≤ n + 1)).trans_eq
      (by rw [ballRadius_def]; ring)
  have hn_rad : ballRadius n ≤ (1 / 2 : ℝ) * ballRadius m :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : m + 4 ≤ n + 3)).trans_eq
      (by rw [ballRadius_def]; ring)
  linarith [Metric.mem_closedBall.mp hxm, Metric.mem_closedBall.mp hxn, ballRadius_pos m,
    half_pow_succ_eq_four_mul_ballRadius m]

/-- The closed balls `Metric.closedBall (ballCenter n) (ballRadius n)` are pairwise disjoint. -/
theorem pairwise_disjoint_closedBall :
    Pairwise fun m n ↦ Disjoint (Metric.closedBall (ballCenter m) (ballRadius m))
      (Metric.closedBall (ballCenter n) (ballRadius n)) := by
  intro m n hmn; rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact disjoint_closedBall_of_lt hlt
  · exact (hmn rfl).elim
  · exact (disjoint_closedBall_of_lt hgt).symm

private lemma exists_cutoff_of_mem_unitBall3 {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ unitBall3) :
    ∃ N : ℕ, ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) ((1 + ‖x‖) / 2),
      ∀ n : ℕ, N ≤ n → y ∉ Metric.closedBall (ballCenter n) (ballRadius n) := by
  have hx_norm : ‖x‖ < 1 := mem_unitBall3_iff.mp hx
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < (1 - (1 + ‖x‖) / 2) / 5 by linarith)
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun y hy n hn hy_mem ↦ ?_⟩
  have hy_norm : ‖y‖ < (1 + ‖x‖) / 2 := by simpa using hy
  have hy_dist : ‖ballCenter n - y‖ ≤ ballRadius n := by
    rw [norm_sub_rev]; exact Metric.mem_closedBall.mp hy_mem
  have htri : ‖ballCenter n‖ ≤ ‖ballCenter n - y‖ + ‖y‖ := norm_le_norm_sub_add (ballCenter n) y
  have hpow : ballRadius n ≤ (1 / 2 : ℝ) ^ N :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  rw [norm_ballCenter, half_pow_succ_eq_four_mul_ballRadius] at htri; linarith

/-- Smooth bump function centered at `ballCenter n` with radii `ballRadius n / 2` and
`ballRadius n`. -/
def unitBallBump (n : ℕ) : ContDiffBump (ballCenter n) where
  rIn := ballRadius n / 2; rOut := ballRadius n
  rIn_pos := half_pos (ballRadius_pos n); rIn_lt_rOut := half_lt_self (ballRadius_pos n)
/-- Definitional unfolding of `unitBallBump`. -/
theorem unitBallBump_def (n : ℕ) :
    unitBallBump n = ⟨ballRadius n / 2, ballRadius n, half_pos (ballRadius_pos n),
      half_lt_self (ballRadius_pos n)⟩ := by rfl
/-- Every `unitBallBump n` is $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_unitBallBump (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (unitBallBump n) :=
  (unitBallBump n).contDiff
/-- The open support of `unitBallBump n` is `Metric.ball (ballCenter n) (ballRadius n)`. -/
@[simp] theorem support_unitBallBump (n : ℕ) :
    Function.support (unitBallBump n) = Metric.ball (ballCenter n) (ballRadius n) :=
  (unitBallBump n).support_eq
/-- Every `unitBallBump n` takes value $1$ at its center `ballCenter n`. -/
@[simp] theorem unitBallBump_ballCenter (n : ℕ) : unitBallBump n (ballCenter n) = 1 :=
  (unitBallBump n).one_of_mem_closedBall
    (Metric.mem_closedBall_self (half_pos (ballRadius_pos n)).le)
/-- Every `unitBallBump n` is nonnegative everywhere on $\mathbb{R}^3$. -/
theorem unitBallBump_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ unitBallBump n x :=
  (unitBallBump n).nonneg
/-- Every `unitBallBump n` is bounded above by $1$ everywhere on $\mathbb{R}^3$. -/
theorem unitBallBump_le_one (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : unitBallBump n x ≤ 1 :=
  (unitBallBump n).le_one

private lemma unitBallBump_eq_zero_of_notMem_closedBall {n : ℕ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ Metric.closedBall (ballCenter n) (ballRadius n)) : unitBallBump n x = 0 := by
  apply Function.notMem_support.mp; rw [support_unitBallBump]
  exact fun hmem ↦ hx (Metric.ball_subset_closedBall hmem)
private lemma gradient_unitBallBump_eq_zero_of_notMem_closedBall {n : ℕ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ Metric.closedBall (ballCenter n) (ballRadius n)) :
    gradient (unitBallBump n) x = 0 := by
  have hev : (unitBallBump n : EuclideanSpace ℝ (Fin 3) → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx)
      fun _ hy ↦ unitBallBump_eq_zero_of_notMem_closedBall hy
  rw [hev.gradient_eq, gradient_fun_const]
private lemma continuous_gradient_unitBallBump (n : ℕ) : Continuous (gradient (unitBallBump n)) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
    ((contDiff_unitBallBump n).continuous_fderiv (by simp))

/-- The domain restrictions of `unitBallBump n` to `unitBall3` are linearly independent over
$\mathbb{R}$. -/
theorem linearIndependent_unitBallBump_restrict :
    LinearIndependent ℝ (fun n : ℕ ↦ unitBall3.domRestrict (unitBallBump n)) := by
  rw [linearIndependent_iff']; intro s c hsum i hi
  have heval := congr_fun hsum ⟨ballCenter i, ballCenter_mem_unitBall3 i⟩
  simp only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul,
    Pi.zero_apply] at heval
  rw [Finset.sum_eq_single i] at heval
  · simpa [unitBallBump_ballCenter] using heval
  · intro j _ hji
    have hnot : ballCenter i ∉ Metric.closedBall (ballCenter j) (ballRadius j) :=
      Set.disjoint_left.mp (pairwise_disjoint_closedBall hji.symm)
        (Metric.mem_closedBall_self (ballRadius_pos i).le)
    rw [unitBallBump_eq_zero_of_notMem_closedBall hnot, mul_zero]
  · exact fun his ↦ (his hi).elim

/-! ### 3. Parameterized infinite-dimensional smooth RKHS on `unitBall3` -/

/-- Weighted energy $\int_{\mathrm{unitBall3}} \bigl(b_n(x)^2\,M_0(x) +
\|\nabla b_n(x)\|^2\,M_1(x)\bigr)\,dx$ of the $n$-th smooth bump mode on `unitBall3`. -/
def bumpModeEnergy (M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (n : ℕ) : ℝ :=
  ∫ x : unitBall3,
    ((unitBallBump n x.1) ^ 2 * M₀ x.1 + ‖gradient (unitBallBump n) x.1‖ ^ 2 * M₁ x.1)
/-- Definitional unfolding of `bumpModeEnergy`. -/
theorem bumpModeEnergy_def (M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (n : ℕ) :
    bumpModeEnergy M₀ M₁ n = ∫ x : unitBall3,
      ((unitBallBump n x.1) ^ 2 * M₀ x.1 + ‖gradient (unitBallBump n) x.1‖ ^ 2 * M₁ x.1) := by rfl

private def rawModeDensity (M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (unitBallBump n x) ^ 2 * M₀ x + ‖gradient (unitBallBump n) x‖ ^ 2 * M₁ x
private lemma rawModeDensity_eq_zero_of_notMem_closedBall {M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {n : ℕ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ Metric.closedBall (ballCenter n) (ballRadius n)) : rawModeDensity M₀ M₁ n x = 0 := by
  simp [rawModeDensity, unitBallBump_eq_zero_of_notMem_closedBall hx,
    gradient_unitBallBump_eq_zero_of_notMem_closedBall hx]
private lemma continuous_rawModeDensity {M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hM₀ : ContinuousOn M₀ unitBall3) (hM₁ : ContinuousOn M₁ unitBall3) (n : ℕ) :
    Continuous (rawModeDensity M₀ M₁ n) := by
  rw [continuous_iff_continuousAt]; intro x; by_cases hx : x ∈ unitBall3
  · exact (((unitBallBump n).continuous.pow 2).continuousAt.mul
        (hM₀.continuousAt (isOpen_unitBall3.mem_nhds hx))).add
      (((continuous_gradient_unitBallBump n).norm.pow 2).continuousAt.mul
        (hM₁.continuousAt (isOpen_unitBall3.mem_nhds hx)))
  · have hx_not : x ∉ Metric.closedBall (ballCenter n) (ballRadius n) :=
      fun hmem ↦ hx (closedBall_subset_unitBall3 n hmem)
    have hev : rawModeDensity M₀ M₁ n =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx_not)
        fun _ hy ↦ rawModeDensity_eq_zero_of_notMem_closedBall hy
    exact continuousAt_const.congr hev.symm
private lemma integrable_rawModeDensity {M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hM₀ : ContinuousOn M₀ unitBall3) (hM₁ : ContinuousOn M₁ unitBall3) (n : ℕ) :
    Integrable (rawModeDensity M₀ M₁ n) MeasureTheory.volume :=
  (continuous_rawModeDensity hM₀ hM₁ n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (ballCenter n) (ballRadius n))
      fun _ hx ↦ by_contra fun hnot ↦ hx (rawModeDensity_eq_zero_of_notMem_closedBall hnot))
private lemma integrable_rawModeDensity_subtype {M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hM₀ : ContinuousOn M₀ unitBall3) (hM₁ : ContinuousOn M₁ unitBall3) (n : ℕ) :
    Integrable (fun x : unitBall3 ↦ rawModeDensity M₀ M₁ n x.1) MeasureTheory.volume := by
  have hcont := continuous_rawModeDensity hM₀ hM₁ n
  obtain ⟨C, hC⟩ := (isCompact_closedBall (ballCenter n) (ballRadius n))
    |>.exists_bound_of_continuousOn hcont.continuousOn
  refine Integrable.of_bound (hcont.comp continuous_subtype_val).aestronglyMeasurable (max C 0)
    (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x.1 ∈ Metric.closedBall (ballCenter n) (ballRadius n)
  · exact (hC x.1 hx).trans (le_max_left C 0)
  · simp [rawModeDensity_eq_zero_of_notMem_closedBall hx, le_max_right C 0]
private lemma bumpModeEnergy_eq_setIntegral (M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (n : ℕ) :
    bumpModeEnergy M₀ M₁ n = ∫ x in unitBall3, rawModeDensity M₀ M₁ n x :=
  MeasureTheory.integral_subtype measurableSet_unitBall3 (rawModeDensity M₀ M₁ n)
private lemma bumpModeEnergy_ge_of_inner_ball_lower_bound {M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hM₀_cont : ContinuousOn M₀ unitBall3) (hM₁_cont : ContinuousOn M₁ unitBall3)
    (hM₀_nonneg : ∀ x ∈ unitBall3, 0 ≤ M₀ x) (hM₁_nonneg : ∀ x ∈ unitBall3, 0 ≤ M₁ x)
    {n : ℕ} {m : ℝ} (hm_le : ∀ x ∈ Metric.ball (ballCenter n) (ballRadius n / 2), m ≤ M₀ x) :
    m * MeasureTheory.volume.real (Metric.ball (ballCenter n) (ballRadius n / 2)) ≤
      bumpModeEnergy M₀ M₁ n := by
  let B := Metric.ball (ballCenter n) (ballRadius n / 2)
  have hB_sub : B ⊆ unitBall3 :=
    Metric.ball_subset_closedBall.trans (closedBall_half_subset_unitBall3 n)
  have hInt : IntegrableOn (rawModeDensity M₀ M₁ n) unitBall3 MeasureTheory.volume :=
    (integrable_rawModeDensity hM₀_cont hM₁_cont n).integrableOn
  have hlow_B : m * volume.real B ≤ ∫ x in B, rawModeDensity M₀ M₁ n x := by
    refine setIntegral_ge_of_const_le_real Metric.isOpen_ball.measurableSet measure_ball_lt_top.ne
      (fun x hxB ↦ ?_) (hInt.mono_set hB_sub)
    have hb1 : unitBallBump n x = 1 :=
      (unitBallBump n).one_of_mem_closedBall (Metric.ball_subset_closedBall hxB)
    dsimp [rawModeDensity]; rw [hb1, one_pow, one_mul]
    linarith [hm_le x hxB, mul_nonneg (sq_nonneg ‖gradient (unitBallBump n) x‖)
      (hM₁_nonneg x (hB_sub hxB))]
  have hmono : ∫ x in B, rawModeDensity M₀ M₁ n x ≤ ∫ x in unitBall3, rawModeDensity M₀ M₁ n x := by
    refine setIntegral_mono_set hInt ?_ (Eventually.of_forall hB_sub)
    rw [EventuallyLE, ae_restrict_iff' measurableSet_unitBall3]
    exact Eventually.of_forall fun x hx ↦ add_nonneg (mul_nonneg (sq_nonneg _) (hM₀_nonneg x hx))
      (mul_nonneg (sq_nonneg _) (hM₁_nonneg x hx))
  rw [bumpModeEnergy_eq_setIntegral]; exact hlow_B.trans hmono

/-- When $M_0, M_1$ are continuous on `unitBall3`, $M_0$ has a positive uniform lower bound on
`unitBall3`, and $M_1 \ge 0$ on `unitBall3`, every `bumpModeEnergy M₀ M₁ n` is positive. -/
theorem bumpModeEnergy_pos {M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hM₀_cont : ContinuousOn M₀ unitBall3) (hM₁_cont : ContinuousOn M₁ unitBall3)
    (hM₀_pos : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ unitBall3, c ≤ M₀ x)
    (hM₁_nonneg : ∀ x ∈ unitBall3, 0 ≤ M₁ x) (n : ℕ) : 0 < bumpModeEnergy M₀ M₁ n := by
  obtain ⟨c, hc_pos, hc_le⟩ := hM₀_pos
  have hB_pos : 0 < volume.real (Metric.ball (ballCenter n) (ballRadius n / 2)) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (ballCenter n) (half_pos (ballRadius_pos n))).ne'
      measure_ball_lt_top.ne
  exact (mul_pos hc_pos hB_pos).trans_le <| bumpModeEnergy_ge_of_inner_ball_lower_bound hM₀_cont
    hM₁_cont (fun x hx ↦ hc_pos.le.trans (hc_le x hx)) hM₁_nonneg
    (fun x hx ↦ hc_le x (closedBall_half_subset_unitBall3 n (Metric.ball_subset_closedBall hx)))

/-- Normalized $n$-th smooth bump mode `(√(bumpModeEnergy M₀ M₁ n))⁻¹ * unitBallBump n x`. -/
def normBumpMode (M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ := (√(bumpModeEnergy M₀ M₁ n))⁻¹ * unitBallBump n x
/-- Definitional unfolding of `normBumpMode`. -/
theorem normBumpMode_def (M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (n : ℕ) :
    normBumpMode M₀ M₁ n = fun x ↦ (√(bumpModeEnergy M₀ M₁ n))⁻¹ * unitBallBump n x := by rfl
@[simp, grind =] theorem normBumpMode_apply (M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    normBumpMode M₀ M₁ n x = (√(bumpModeEnergy M₀ M₁ n))⁻¹ * unitBallBump n x := by rfl
/-- Every normalized bump mode `normBumpMode M₀ M₁ n` is $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_normBumpMode (M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (normBumpMode M₀ M₁ n) := contDiff_const.mul (contDiff_unitBallBump n)
private lemma normBumpMode_eq_zero_of_notMem_closedBall (M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    {n : ℕ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ Metric.closedBall (ballCenter n) (ballRadius n)) : normBumpMode M₀ M₁ n x = 0 := by
  rw [normBumpMode_apply, unitBallBump_eq_zero_of_notMem_closedBall hx, mul_zero]

/-- Infinite-dimensional Hilbert space of smooth functions on `unitBall3` parameterized by their
$\ell^2(\mathbb{N})$ expansion coefficients along `normBumpMode M₀ M₁ n`. -/
@[ext] structure UnitBallBumpRKHS (M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ) where
  /-- Construct an element of `UnitBallBumpRKHS M₀ M₁` from its $\ell^2(\mathbb{N})$ sequence. -/
  ofSeq ::
  /-- The $\ell^2(\mathbb{N})$ sequence of mode coefficients. -/
  coeff : lp (fun _ : ℕ ↦ ℝ) 2

section HilbertStructure
variable {M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ}

instance : NormedAddCommGroup (UnitBallBumpRKHS M₀ M₁) where
  zero := ⟨0⟩; add f g := ⟨f.coeff + g.coeff⟩; neg f := ⟨-f.coeff⟩; sub f g := ⟨f.coeff - g.coeff⟩
  nsmul n f := ⟨n • f.coeff⟩; zsmul z f := ⟨z • f.coeff⟩
  norm f := ‖f.coeff‖; dist f g := dist f.coeff g.coeff
  add_assoc f g h := by exact UnitBallBumpRKHS.ext (add_assoc f.coeff g.coeff h.coeff)
  zero_add f := by exact UnitBallBumpRKHS.ext (zero_add f.coeff)
  add_zero f := by exact UnitBallBumpRKHS.ext (add_zero f.coeff)
  nsmul_zero f := by exact UnitBallBumpRKHS.ext (zero_smul ℕ f.coeff)
  nsmul_succ n f := by exact UnitBallBumpRKHS.ext (succ_nsmul f.coeff n)
  sub_eq_add_neg f g := by exact UnitBallBumpRKHS.ext (sub_eq_add_neg f.coeff g.coeff)
  zsmul_zero' f := by exact UnitBallBumpRKHS.ext (zero_smul ℤ f.coeff)
  zsmul_succ' n f := by exact UnitBallBumpRKHS.ext (SubNegMonoid.zsmul_succ' n f.coeff)
  zsmul_neg' n f := by exact UnitBallBumpRKHS.ext (SubNegMonoid.zsmul_neg' n f.coeff)
  neg_add_cancel f := by exact UnitBallBumpRKHS.ext (neg_add_cancel f.coeff)
  add_comm f g := by exact UnitBallBumpRKHS.ext (add_comm f.coeff g.coeff)
  dist_self f := by exact dist_self f.coeff
  dist_comm f g := by exact dist_comm f.coeff g.coeff
  dist_triangle f g h := by exact dist_triangle f.coeff g.coeff h.coeff
  dist_eq f g := by exact SeminormedAddGroup.dist_eq f.coeff g.coeff
  eq_of_dist_eq_zero h := by exact UnitBallBumpRKHS.ext (eq_of_dist_eq_zero h)

instance : InnerProductSpace ℝ (UnitBallBumpRKHS M₀ M₁) where
  smul c f := ⟨c • f.coeff⟩; inner f g := ⟪f.coeff, g.coeff⟫_ℝ
  one_smul f := by exact UnitBallBumpRKHS.ext (one_smul ℝ f.coeff)
  mul_smul a b f := by exact UnitBallBumpRKHS.ext (mul_smul a b f.coeff)
  smul_zero a := by exact UnitBallBumpRKHS.ext (smul_zero a)
  smul_add a f g := by exact UnitBallBumpRKHS.ext (smul_add a f.coeff g.coeff)
  add_smul a b f := by exact UnitBallBumpRKHS.ext (add_smul a b f.coeff)
  zero_smul f := by exact UnitBallBumpRKHS.ext (zero_smul ℝ f.coeff)
  norm_smul_le a f := by exact norm_smul_le a f.coeff
  norm_sq_eq_re_inner f := by exact InnerProductSpace.norm_sq_eq_re_inner f.coeff
  conj_inner_symm f g := by exact InnerProductSpace.conj_inner_symm f.coeff g.coeff
  add_left f g h := by exact InnerProductSpace.add_left f.coeff g.coeff h.coeff
  smul_left f g r := by exact InnerProductSpace.smul_left f.coeff g.coeff r

@[simp] theorem UnitBallBumpRKHS.coeff_zero : (0 : UnitBallBumpRKHS M₀ M₁).coeff = 0 := by rfl
@[simp] theorem UnitBallBumpRKHS.coeff_add (f g : UnitBallBumpRKHS M₀ M₁) :
    (f + g).coeff = f.coeff + g.coeff := by rfl
@[simp] theorem UnitBallBumpRKHS.coeff_smul (c : ℝ) (f : UnitBallBumpRKHS M₀ M₁) :
    (c • f).coeff = c • f.coeff := by rfl
@[simp] theorem UnitBallBumpRKHS.norm_eq_coeff (f : UnitBallBumpRKHS M₀ M₁) : ‖f‖ = ‖f.coeff‖ := by
  rfl
@[simp] theorem UnitBallBumpRKHS.inner_eq_coeff (f g : UnitBallBumpRKHS M₀ M₁) :
    ⟪f, g⟫_ℝ = ⟪f.coeff, g.coeff⟫_ℝ := by rfl

instance : CompleteSpace (UnitBallBumpRKHS M₀ M₁) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete
      (show CauchySeq (fun n ↦ (u n).coeff) by rw [Metric.cauchySeq_iff] at hu ⊢; exact hu)
    exact ⟨⟨c⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ Metric.tendsto_atTop.mp hc ε hε⟩

/-- The $n$-th standard orthonormal basis element of `UnitBallBumpRKHS M₀ M₁`. -/
def basisMode (M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (n : ℕ) : UnitBallBumpRKHS M₀ M₁ :=
  ⟨lp.single 2 n (1 : ℝ)⟩
/-- Definitional unfolding of `basisMode`. -/
theorem basisMode_def (M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (n : ℕ) :
    basisMode M₀ M₁ n = ⟨lp.single 2 n (1 : ℝ)⟩ := by rfl
/-- The sequence `basisMode M₀ M₁` is orthonormal in `UnitBallBumpRKHS M₀ M₁`. -/
theorem orthonormal_basisMode : Orthonormal ℝ (basisMode M₀ M₁) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [basisMode_def, basisMode_def, UnitBallBumpRKHS.inner_eq_coeff, lp.inner_single_left,
    lp.single_apply, Pi.single_apply]; simp
/-- The sequence `basisMode M₀ M₁` is linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_basisMode : LinearIndependent ℝ (basisMode M₀ M₁) :=
  orthonormal_basisMode.linearIndependent
/-- Every space `UnitBallBumpRKHS M₀ M₁` is infinite-dimensional over $\mathbb{R}$. -/
theorem not_finiteDimensional_unitBallBumpRKHS :
    ¬ FiniteDimensional ℝ (UnitBallBumpRKHS M₀ M₁) := by
  intro hfin
  have hlt := (linearIndependent_basisMode (M₀ := M₀) (M₁ := M₁)).lt_aleph0_of_finiteDimensional
  rw [Cardinal.mk_nat] at hlt; exact lt_irrefl ℵ₀ hlt
end HilbertStructure

section RKHSAndDirichlet
variable {M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ}

private def evalSeries (M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (f : UnitBallBumpRKHS M₀ M₁)
    (x : unitBall3) : ℝ := ∑' n : ℕ, f.coeff n * normBumpMode M₀ M₁ n x.1
private lemma evalSeries_eq_single_of_mem_closedBall (f : UnitBallBumpRKHS M₀ M₁)
    {x : unitBall3} {k : ℕ} (hx : x.1 ∈ Metric.closedBall (ballCenter k) (ballRadius k)) :
    evalSeries M₀ M₁ f x = f.coeff k * normBumpMode M₀ M₁ k x.1 := by
  rw [evalSeries, tsum_eq_single k]; intro n hnk
  rw [normBumpMode_eq_zero_of_notMem_closedBall M₀ M₁
    (Set.disjoint_left.mp (pairwise_disjoint_closedBall hnk.symm) hx), mul_zero]
private lemma evalSeries_eq_zero_of_forall_notMem_closedBall (f : UnitBallBumpRKHS M₀ M₁)
    {x : unitBall3} (hx : ∀ n : ℕ, x.1 ∉ Metric.closedBall (ballCenter n) (ballRadius n)) :
    evalSeries M₀ M₁ f x = 0 := by
  rw [evalSeries, tsum_congr fun n ↦ by
    rw [normBumpMode_eq_zero_of_notMem_closedBall M₀ M₁ (hx n), mul_zero], tsum_zero]
private lemma evalSeries_add (f g : UnitBallBumpRKHS M₀ M₁) (x : unitBall3) :
    evalSeries M₀ M₁ (f + g) x = evalSeries M₀ M₁ f x + evalSeries M₀ M₁ g x := by
  by_cases h : ∃ k : ℕ, x.1 ∈ Metric.closedBall (ballCenter k) (ballRadius k)
  · obtain ⟨k, hk⟩ := h; rw [evalSeries_eq_single_of_mem_closedBall (f + g) hk,
      evalSeries_eq_single_of_mem_closedBall f hk, evalSeries_eq_single_of_mem_closedBall g hk]
    simp [add_mul]
  · push Not at h; simp [evalSeries_eq_zero_of_forall_notMem_closedBall _ h]
private lemma evalSeries_smul (c : ℝ) (f : UnitBallBumpRKHS M₀ M₁) (x : unitBall3) :
    evalSeries M₀ M₁ (c • f) x = c * evalSeries M₀ M₁ f x := by
  by_cases h : ∃ k : ℕ, x.1 ∈ Metric.closedBall (ballCenter k) (ballRadius k)
  · obtain ⟨k, hk⟩ := h; rw [evalSeries_eq_single_of_mem_closedBall (c • f) hk,
      evalSeries_eq_single_of_mem_closedBall f hk]; simp [mul_assoc]
  · push Not at h; simp [evalSeries_eq_zero_of_forall_notMem_closedBall _ h]
private lemma continuous_evalSeries_at (x : unitBall3) :
    Continuous (fun f : UnitBallBumpRKHS M₀ M₁ ↦ evalSeries M₀ M₁ f x) := by
  by_cases h : ∃ k : ℕ, x.1 ∈ Metric.closedBall (ballCenter k) (ballRadius k)
  · obtain ⟨k, hk⟩ := h
    rw [show (fun f : UnitBallBumpRKHS M₀ M₁ ↦ evalSeries M₀ M₁ f x) =
        fun f ↦ f.coeff k * normBumpMode M₀ M₁ k x.1 from
      funext fun f ↦ evalSeries_eq_single_of_mem_closedBall f hk]
    exact ((lp.lipschitzWith_one_eval 2 k).continuous.comp
      (LipschitzWith.mk_one (f := UnitBallBumpRKHS.coeff) fun _ _ ↦ le_rfl).continuous).mul
      continuous_const
  · push Not at h
    rw [show (fun f : UnitBallBumpRKHS M₀ M₁ ↦ evalSeries M₀ M₁ f x) = fun _ ↦ 0 from
      funext fun f ↦ evalSeries_eq_zero_of_forall_notMem_closedBall f h]; exact continuous_const

/-- Continuous linear evaluation map sending an element of `UnitBallBumpRKHS M₀ M₁` to its
underlying smooth function on `unitBall3`. -/
def unitBallEvalCLM (M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    UnitBallBumpRKHS M₀ M₁ →L[ℝ] unitBall3 → ℝ where
  toLinearMap :=
    { toFun := fun f x ↦ ∑' n : ℕ, f.coeff n * normBumpMode M₀ M₁ n x.1
      map_add' := by intro f g; exact funext (evalSeries_add f g)
      map_smul' := by intro c f; exact funext (evalSeries_smul c f) }
  cont := by exact continuous_pi continuous_evalSeries_at
@[simp] theorem unitBallEvalCLM_apply (M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (f : UnitBallBumpRKHS M₀ M₁) (x : unitBall3) :
    unitBallEvalCLM M₀ M₁ f x = ∑' n : ℕ, f.coeff n * normBumpMode M₀ M₁ n x.1 := by rfl

private lemma unitBallEvalCLM_injective [hpos : Fact (∀ n : ℕ, 0 < bumpModeEnergy M₀ M₁ n)] :
    Function.Injective (unitBallEvalCLM M₀ M₁) := by
  intro f g hfg; ext n; let Pn : unitBall3 := ⟨ballCenter n, ballCenter_mem_unitBall3 n⟩
  have heval := congr_fun hfg Pn; rw [unitBallEvalCLM_apply, unitBallEvalCLM_apply] at heval
  have hmem : Pn.1 ∈ Metric.closedBall (ballCenter n) (ballRadius n) :=
    Metric.mem_closedBall_self (ballRadius_pos n).le
  have hfPn := evalSeries_eq_single_of_mem_closedBall f (x := Pn) hmem
  have hgPn := evalSeries_eq_single_of_mem_closedBall g (x := Pn) hmem
  rw [evalSeries] at hfPn hgPn; rw [hfPn, hgPn, normBumpMode_apply] at heval
  change f.coeff n * ((√(bumpModeEnergy M₀ M₁ n))⁻¹ * unitBallBump n (ballCenter n)) =
    g.coeff n * ((√(bumpModeEnergy M₀ M₁ n))⁻¹ * unitBallBump n (ballCenter n)) at heval
  rw [unitBallBump_ballCenter, mul_one] at heval
  exact mul_right_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr (hpos.out n)).ne') heval

instance [Fact (∀ n : ℕ, 0 < bumpModeEnergy M₀ M₁ n)] :
    RKHS ℝ (UnitBallBumpRKHS M₀ M₁) unitBall3 ℝ where
  coeCLM := unitBallEvalCLM M₀ M₁
  coeCLM_injective := by exact unitBallEvalCLM_injective
private lemma coe_eq_evalSeries [Fact (∀ n : ℕ, 0 < bumpModeEnergy M₀ M₁ n)]
    (f : UnitBallBumpRKHS M₀ M₁) (x : unitBall3) : f x = evalSeries M₀ M₁ f x := by rfl
/-- Pointwise series expansion of an element of `UnitBallBumpRKHS M₀ M₁` on `unitBall3`. -/
theorem UnitBallBumpRKHS.apply_eq_tsum [Fact (∀ n : ℕ, 0 < bumpModeEnergy M₀ M₁ n)]
    (f : UnitBallBumpRKHS M₀ M₁) (x : unitBall3) :
    f x = ∑' n : ℕ, f.coeff n * normBumpMode M₀ M₁ n x.1 := by rfl
@[simp] theorem basisMode_apply [Fact (∀ n : ℕ, 0 < bumpModeEnergy M₀ M₁ n)] (n : ℕ)
    (x : unitBall3) : basisMode M₀ M₁ n x = normBumpMode M₀ M₁ n x.1 := by
  rw [UnitBallBumpRKHS.apply_eq_tsum, basisMode_def, tsum_eq_single n]
  · simp
  · intro m hmn; simp [lp.single_apply, Pi.single_eq_of_ne hmn]

private lemma exists_nhds_avoiding_other_balls {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ unitBall3)
    (avoid : Finset ℕ → Finset ℕ) (havoid : ∀ N : ℕ, ∀ m ∈ avoid (Finset.range N),
      x ∉ Metric.closedBall (ballCenter m) (ballRadius m)) :
    ∃ (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin 3))), IsOpen U ∧ x ∈ U ∧ U ⊆ unitBall3 ∧
      ∀ y ∈ U, (∀ n : ℕ, N ≤ n → y ∉ Metric.closedBall (ballCenter n) (ballRadius n)) ∧
        (∀ m ∈ avoid (Finset.range N), y ∉ Metric.closedBall (ballCenter m) (ballRadius m)) := by
  obtain ⟨N, hN⟩ := exists_cutoff_of_mem_unitBall3 hx
  let U : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 ((1 + ‖x‖) / 2) ∩
    ⋂ m ∈ avoid (Finset.range N), (Metric.closedBall (ballCenter m) (ballRadius m))ᶜ
  have hx_norm : ‖x‖ < 1 := mem_unitBall3_iff.mp hx
  have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) ((1 + ‖x‖) / 2) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  refine ⟨N, U, Metric.isOpen_ball.inter
      (isOpen_biInter_finset fun _ _ ↦ Metric.isClosed_closedBall.isOpen_compl),
    ⟨hx_ball, Set.mem_iInter₂.mpr (havoid N)⟩, fun y hy ↦ ?_,
    fun y hy ↦ ⟨hN y hy.1, fun m hm ↦ Set.mem_iInter₂.mp hy.2 m hm⟩⟩
  rw [mem_unitBall3_iff]; linarith [show ‖y‖ < (1 + ‖x‖) / 2 by simpa using hy.1]
private lemma extZero_eventuallyEq_single_of_mem_closedBall
    [Fact (∀ n : ℕ, 0 < bumpModeEnergy M₀ M₁ n)]
    (f : UnitBallBumpRKHS M₀ M₁) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ unitBall3) {k : ℕ}
    (hxk : x ∈ Metric.closedBall (ballCenter k) (ballRadius k)) :
    extZero unitBall3 f =ᶠ[𝓝 x] fun y ↦ f.coeff k * normBumpMode M₀ M₁ k y := by
  obtain ⟨N, U, hU_open, hxU, hU_sub, hU_avoid⟩ :=
    exists_nhds_avoiding_other_balls hx (fun s ↦ s.erase k) fun _ m hm ↦
      Set.disjoint_left.mp (pairwise_disjoint_closedBall (Finset.mem_erase.mp hm).1.symm) hxk
  refine Filter.eventually_of_mem (hU_open.mem_nhds hxU) fun y hy ↦ ?_
  change extZero unitBall3 f (⟨y, hU_sub hy⟩ : unitBall3).1 = _
  rw [extZero_coe, UnitBallBumpRKHS.apply_eq_tsum, tsum_eq_single k]; intro m hmk
  have hy_not : y ∉ Metric.closedBall (ballCenter m) (ballRadius m) :=
    if hmN : m < N then (hU_avoid y hy).2 m (Finset.mem_erase.mpr ⟨hmk, Finset.mem_range.mpr hmN⟩)
    else (hU_avoid y hy).1 m (not_lt.mp hmN)
  rw [normBumpMode_eq_zero_of_notMem_closedBall M₀ M₁ hy_not, mul_zero]
private lemma extZero_eventuallyEq_zero_of_forall_notMem_closedBall
    [Fact (∀ n : ℕ, 0 < bumpModeEnergy M₀ M₁ n)]
    (f : UnitBallBumpRKHS M₀ M₁) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ unitBall3)
    (hx_not : ∀ n : ℕ, x ∉ Metric.closedBall (ballCenter n) (ballRadius n)) :
    extZero unitBall3 f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
  obtain ⟨N, U, hU_open, hxU, hU_sub, hU_avoid⟩ :=
    exists_nhds_avoiding_other_balls hx id fun _ m _ ↦ hx_not m
  refine Filter.eventually_of_mem (hU_open.mem_nhds hxU) fun y hy ↦ ?_
  change extZero unitBall3 f (⟨y, hU_sub hy⟩ : unitBall3).1 = 0
  rw [extZero_coe, coe_eq_evalSeries]; refine evalSeries_eq_zero_of_forall_notMem_closedBall f ?_
  exact fun m ↦ if hmN : m < N then (hU_avoid y hy).2 m (Finset.mem_range.mpr hmN)
    else (hU_avoid y hy).1 m (not_lt.mp hmN)

/-- Every element of `UnitBallBumpRKHS M₀ M₁` has $C^\infty$ zero-extension on `unitBall3`. -/
theorem contDiffOn_extZero_unitBallBumpRKHS [Fact (∀ n : ℕ, 0 < bumpModeEnergy M₀ M₁ n)]
    (f : UnitBallBumpRKHS M₀ M₁) : ContDiffOn ℝ (⊤ : ℕ∞) (extZero unitBall3 f) unitBall3 := by
  intro x hx; by_cases h : ∃ k : ℕ, x ∈ Metric.closedBall (ballCenter k) (ballRadius k)
  · obtain ⟨k, hxk⟩ := h
    exact ((contDiff_const.mul (contDiff_normBumpMode M₀ M₁ k)).contDiffAt.congr_of_eventuallyEq
      (extZero_eventuallyEq_single_of_mem_closedBall f hx hxk)).contDiffWithinAt
  · push Not at h; exact (contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq
      (extZero_eventuallyEq_zero_of_forall_notMem_closedBall f hx h)).contDiffWithinAt
/-- Every element of `UnitBallBumpRKHS M₀ M₁` is differentiable within `unitBall3`. -/
theorem differentiableOn_extZero_unitBallBumpRKHS [Fact (∀ n : ℕ, 0 < bumpModeEnergy M₀ M₁ n)]
    (f : UnitBallBumpRKHS M₀ M₁) : DifferentiableOn ℝ (extZero unitBall3 f) unitBall3 :=
  (contDiffOn_extZero_unitBallBumpRKHS f).differentiableOn (by simp)

private lemma gradient_const_mul_of_differentiableAt (c : ℝ)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hg : DifferentiableAt ℝ g x) : gradient (fun y ↦ c * g y) x = c • gradient g x := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective
  rw [toDual_gradient, map_smul, toDual_gradient, (hg.hasFDerivAt.const_mul c).fderiv]
private lemma regionGrad_eq_single_of_mem_closedBall [Fact (∀ n : ℕ, 0 < bumpModeEnergy M₀ M₁ n)]
    (f : UnitBallBumpRKHS M₀ M₁) {x : unitBall3} {k : ℕ}
    (hxk : x.1 ∈ Metric.closedBall (ballCenter k) (ballRadius k)) :
    regionGrad unitBall3 f x =
      (f.coeff k * (√(bumpModeEnergy M₀ M₁ k))⁻¹) • gradient (unitBallBump k) x.1 := by
  rw [regionGrad_def, gradientWithin, fderivWithin_of_isOpen isOpen_unitBall3 x.2]
  change gradient (extZero unitBall3 f) x.1 = _
  rw [(extZero_eventuallyEq_single_of_mem_closedBall f x.2 hxk).gradient_eq,
    show (fun y ↦ f.coeff k * normBumpMode M₀ M₁ k y) =
      fun y ↦ (f.coeff k * (√(bumpModeEnergy M₀ M₁ k))⁻¹) * unitBallBump k y by
        ext y; simp [normBumpMode_apply, mul_assoc]]
  exact gradient_const_mul_of_differentiableAt _
    ((contDiff_unitBallBump k).differentiable (by simp) x.1)
private lemma regionGrad_eq_zero_of_forall_notMem_closedBall
    [Fact (∀ n : ℕ, 0 < bumpModeEnergy M₀ M₁ n)] (f : UnitBallBumpRKHS M₀ M₁) {x : unitBall3}
    (hx_not : ∀ n : ℕ, x.1 ∉ Metric.closedBall (ballCenter n) (ballRadius n)) :
    regionGrad unitBall3 f x = 0 := by
  rw [regionGrad_def, gradientWithin, fderivWithin_of_isOpen isOpen_unitBall3 x.2]
  change gradient (extZero unitBall3 f) x.1 = 0
  rw [(extZero_eventuallyEq_zero_of_forall_notMem_closedBall f x.2 hx_not).gradient_eq,
    gradient_fun_const]
private def unitModeDensity (M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (n : ℕ) (x : unitBall3) : ℝ :=
  (bumpModeEnergy M₀ M₁ n)⁻¹ * rawModeDensity M₀ M₁ n x.1
private lemma dirichlet_integrand_eq_tsum [hpos : Fact (∀ n : ℕ, 0 < bumpModeEnergy M₀ M₁ n)]
    (f g : UnitBallBumpRKHS M₀ M₁) (x : unitBall3) :
    f x * g x * M₀ x.1 + ⟪regionGrad unitBall3 f x, regionGrad unitBall3 g x⟫_ℝ * M₁ x.1 =
      ∑' n : ℕ, (f.coeff n * g.coeff n) * unitModeDensity M₀ M₁ n x := by
  by_cases h : ∃ k : ℕ, x.1 ∈ Metric.closedBall (ballCenter k) (ballRadius k)
  · obtain ⟨k, hxk⟩ := h
    rw [coe_eq_evalSeries f x, coe_eq_evalSeries g x,
      evalSeries_eq_single_of_mem_closedBall f hxk, evalSeries_eq_single_of_mem_closedBall g hxk,
      regionGrad_eq_single_of_mem_closedBall f hxk, regionGrad_eq_single_of_mem_closedBall g hxk,
      tsum_eq_single k]
    · have hsq : ((√(bumpModeEnergy M₀ M₁ k))⁻¹) ^ 2 = (bumpModeEnergy M₀ M₁ k)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (hpos.out k).le]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        normBumpMode_apply, unitModeDensity, rawModeDensity]
      linear_combination (f.coeff k * g.coeff k) *
        ((unitBallBump k x.1) ^ 2 * M₀ x.1 + ‖gradient (unitBallBump k) x.1‖ ^ 2 * M₁ x.1) * hsq
    · intro n hnk
      rw [unitModeDensity, rawModeDensity_eq_zero_of_notMem_closedBall
        (Set.disjoint_left.mp (pairwise_disjoint_closedBall hnk.symm) hxk), mul_zero, mul_zero]
  · push Not at h
    rw [coe_eq_evalSeries f x, coe_eq_evalSeries g x,
      evalSeries_eq_zero_of_forall_notMem_closedBall f h,
      evalSeries_eq_zero_of_forall_notMem_closedBall g h,
      regionGrad_eq_zero_of_forall_notMem_closedBall f h,
      regionGrad_eq_zero_of_forall_notMem_closedBall g h,
      tsum_congr fun n ↦ by
        rw [unitModeDensity, rawModeDensity_eq_zero_of_notMem_closedBall (h n), mul_zero, mul_zero],
      tsum_zero]; simp
private lemma integral_unitModeDensity [hpos : Fact (∀ n : ℕ, 0 < bumpModeEnergy M₀ M₁ n)] (n : ℕ) :
    ∫ x : unitBall3, unitModeDensity M₀ M₁ n x = 1 := by
  simp only [unitModeDensity]; rw [integral_const_mul]; exact inv_mul_cancel₀ (hpos.out n).ne'
private lemma unitModeDensity_nonneg [hpos : Fact (∀ n : ℕ, 0 < bumpModeEnergy M₀ M₁ n)]
    (hM₀_nonneg : ∀ x ∈ unitBall3, 0 ≤ M₀ x) (hM₁_nonneg : ∀ x ∈ unitBall3, 0 ≤ M₁ x)
    (n : ℕ) (x : unitBall3) : 0 ≤ unitModeDensity M₀ M₁ n x :=
  mul_nonneg (inv_nonneg.mpr (hpos.out n).le) (add_nonneg
    (mul_nonneg (sq_nonneg _) (hM₀_nonneg x.1 x.2)) (mul_nonneg (sq_nonneg _) (hM₁_nonneg x.1 x.2)))

/-- Under continuous nonnegative weights $(M_0, M_1)$ on `unitBall3` with positive bump mode
energies, the inner product on `UnitBallBumpRKHS M₀ M₁` is given by `weightedDirichletInner`. -/
theorem isWeightedDirichletInner_unitBallBumpRKHS [Fact (∀ n : ℕ, 0 < bumpModeEnergy M₀ M₁ n)]
    (hM₀_cont : ContinuousOn M₀ unitBall3) (hM₁_cont : ContinuousOn M₁ unitBall3)
    (hM₀_nonneg : ∀ x ∈ unitBall3, 0 ≤ M₀ x) (hM₁_nonneg : ∀ x ∈ unitBall3, 0 ≤ M₁ x) :
    IsWeightedDirichletInner unitBall3 (UnitBallBumpRKHS M₀ M₁)
      (unitBall3.domRestrict M₀) (unitBall3.domRestrict M₁) := by
  rw [isWeightedDirichletInner_iff]
  have hterm_int (f g : UnitBallBumpRKHS M₀ M₁) (n : ℕ) :
      Integrable (fun x : unitBall3 ↦ (f.coeff n * g.coeff n) * unitModeDensity M₀ M₁ n x) :=
    ((integrable_rawModeDensity_subtype hM₀_cont hM₁_cont n).const_mul _).const_mul _
  have hsum_abs (f g : UnitBallBumpRKHS M₀ M₁) :
      Summable (fun n : ℕ ↦ |f.coeff n * g.coeff n|) := by
    simpa [RCLike.inner_apply] using (lp.summable_inner (𝕜 := ℝ) g.coeff f.coeff).abs
  have hterm_norm_int (f g : UnitBallBumpRKHS M₀ M₁) (n : ℕ) :
      ∫ x : unitBall3, ‖(f.coeff n * g.coeff n) * unitModeDensity M₀ M₁ n x‖ =
        |f.coeff n * g.coeff n| := by
    rw [show (fun x : unitBall3 ↦ ‖(f.coeff n * g.coeff n) * unitModeDensity M₀ M₁ n x‖) =
        fun x ↦ |f.coeff n * g.coeff n| * unitModeDensity M₀ M₁ n x from funext fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (unitModeDensity_nonneg hM₀_nonneg hM₁_nonneg n x)],
      integral_const_mul, integral_unitModeDensity, mul_one]
  refine ⟨differentiableOn_extZero_unitBallBumpRKHS, fun f g ↦ ?_, fun f g ↦ ?_⟩
  · simp only [Set.domRestrict_apply, dirichlet_integrand_eq_tsum f g]
    let F : ℕ → unitBall3 → ℝ := fun n x ↦ (f.coeff n * g.coeff n) * unitModeDensity M₀ M₁ n x
    have hF_sum (x : unitBall3) : Summable (fun n : ℕ ↦ F n x) := by
      by_cases hx : ∃ k : ℕ, x.1 ∈ Metric.closedBall (ballCenter k) (ballRadius k)
      · obtain ⟨k, hxk⟩ := hx; refine summable_of_ne_finset_zero (s := {k}) fun n hn ↦ ?_
        dsimp [F]; rw [unitModeDensity, rawModeDensity_eq_zero_of_notMem_closedBall
          (Set.disjoint_left.mp (pairwise_disjoint_closedBall (Finset.notMem_singleton.mp hn).symm)
            hxk), mul_zero, mul_zero]
      · push Not at hx; refine summable_of_ne_finset_zero (s := ∅) fun n _ ↦ ?_
        dsimp [F]
        rw [unitModeDensity, rawModeDensity_eq_zero_of_notMem_closedBall (hx n), mul_zero, mul_zero]
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range k) fun n _ ↦
        (hterm_int f g n).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ (hF_sum x).hasSum.tendsto_sum_nat), ?_⟩
    rw [HasFiniteIntegral]; refine (lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm).trans_lt ?_
    rw [lintegral_tsum fun n ↦ (hterm_int f g n).aestronglyMeasurable.eNorm]
    have hl (n : ℕ) : ∫⁻ x : unitBall3, ‖F n x‖ₑ = ENNReal.ofReal |f.coeff n * g.coeff n| := by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hterm_int f g n), hterm_norm_int]
    rw [tsum_congr hl, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) (hsum_abs f g)]
    exact ENNReal.ofReal_lt_top
  · rw [weightedDirichletInner_def]; simp only [Set.domRestrict_apply, dirichlet_integrand_eq_tsum]
    rw [← integral_tsum_of_summable_integral_norm (hterm_int f g)
      ((hsum_abs f g).congr fun n ↦ (hterm_norm_int f g n).symm)]
    rw [tsum_congr fun n ↦ by
      rw [integral_const_mul, integral_unitModeDensity, mul_one],
      UnitBallBumpRKHS.inner_eq_coeff, lp.inner_eq_tsum]
    exact tsum_congr fun n ↦ by simp [RCLike.inner_apply, mul_comm]
/-- When $M_1 = 0$, the inner product on `UnitBallBumpRKHS M₀ 0` is given by
`weightedIntegralInner unitBall3 (unitBall3.domRestrict M₀)`. -/
theorem isWeightedIntegralInner_unitBallBumpRKHS [Fact (∀ n : ℕ, 0 < bumpModeEnergy M₀ 0 n)]
    (hM₀_cont : ContinuousOn M₀ unitBall3) (hM₀_nonneg : ∀ x ∈ unitBall3, 0 ≤ M₀ x) :
    IsWeightedIntegralInner unitBall3 (UnitBallBumpRKHS M₀ 0) (unitBall3.domRestrict M₀) :=
  (isWeightedDirichletInner_unitBallBumpRKHS (M₀ := M₀) (M₁ := 0)
    hM₀_cont continuousOn_const hM₀_nonneg (fun _ _ ↦ le_rfl)).isWeightedIntegralInner_of_zero
/-- Whenever $M_0$ has a positive uniform lower bound on `unitBall3` and $M_1 \ge 0$ on
`unitBall3`, every element of `UnitBallBumpRKHS M₀ M₁` belongs to $L^2(\mathrm{unitBall3})$. -/
theorem memLp_two_unitBallBumpRKHS [Fact (∀ n : ℕ, 0 < bumpModeEnergy M₀ M₁ n)]
    (hM₀_cont : ContinuousOn M₀ unitBall3) (hM₁_cont : ContinuousOn M₁ unitBall3)
    (hM₀_pos : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ unitBall3, c ≤ M₀ x)
    (hM₁_nonneg : ∀ x ∈ unitBall3, 0 ≤ M₁ x) (f : UnitBallBumpRKHS M₀ M₁) :
    MeasureTheory.MemLp (fun x : unitBall3 ↦ f x) 2 MeasureTheory.volume := by
  obtain ⟨c, hc_pos, hc_le⟩ := hM₀_pos
  have hcont_f : Continuous (fun x : unitBall3 ↦ f x) := by
    rw [show (fun x : unitBall3 ↦ f x) = unitBall3.domRestrict (extZero unitBall3 f) from
      funext fun x ↦ (extZero_coe unitBall3 f x).symm]
    exact continuousOn_iff_continuous_domRestrict.mp
      (contDiffOn_extZero_unitBallBumpRKHS f).continuousOn
  rw [memLp_two_iff_integrable_sq hcont_f.aestronglyMeasurable]
  have hdir := isWeightedDirichletInner_unitBallBumpRKHS hM₀_cont hM₁_cont
    (fun x hx ↦ hc_pos.le.trans (hc_le x hx)) hM₁_nonneg
  have hint_c : Integrable (fun x : unitBall3 ↦ (f x) ^ 2 * c) MeasureTheory.volume := by
    refine ((isWeightedDirichletInner_iff.mp hdir).2.1 f f).mono'
      ((hcont_f.pow 2).mul continuous_const).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hc_pos.le)]
    simp only [Set.domRestrict_apply, real_inner_self_eq_norm_sq]
    have h1 : (f x) ^ 2 * c ≤ f x * f x * M₀ x.1 := by
      rw [← sq]; exact mul_le_mul_of_nonneg_left (hc_le x.1 x.2) (sq_nonneg _)
    linarith [mul_nonneg (sq_nonneg ‖regionGrad unitBall3 f x‖) (hM₁_nonneg x.1 x.2)]
  rw [show (fun x : unitBall3 ↦ (f x) ^ 2) = fun x ↦ ((f x) ^ 2 * c) * c⁻¹ from
    funext fun x ↦ (mul_inv_cancel_right₀ hc_pos.ne' ((f x) ^ 2)).symm]
  exact hint_c.mul_const c⁻¹

/-- Explicit diagonal-mode series $\sum_{n=0}^\infty \phi_n(P)\,\phi_n(Q)$ for the reproducing
kernel of `UnitBallBumpRKHS M₀ M₁` on `unitBall3`. -/
def unitBallBumpKernel (M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (P Q : unitBall3) : ℝ :=
  ∑' n : ℕ, normBumpMode M₀ M₁ n P.1 * normBumpMode M₀ M₁ n Q.1
/-- Definitional unfolding of `unitBallBumpKernel`. -/
theorem unitBallBumpKernel_def (M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    unitBallBumpKernel M₀ M₁ =
      fun P Q : unitBall3 ↦ ∑' n : ℕ, normBumpMode M₀ M₁ n P.1 * normBumpMode M₀ M₁ n Q.1 := by rfl
@[simp, grind =] theorem unitBallBumpKernel_apply (M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (P Q : unitBall3) : unitBallBumpKernel M₀ M₁ P Q =
      ∑' n : ℕ, normBumpMode M₀ M₁ n P.1 * normBumpMode M₀ M₁ n Q.1 := by rfl
/-- Symmetry of `unitBallBumpKernel M₀ M₁` in its two spatial arguments. -/
theorem unitBallBumpKernel_symm (M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (P Q : unitBall3) :
    unitBallBumpKernel M₀ M₁ P Q = unitBallBumpKernel M₀ M₁ Q P := by
  simp only [unitBallBumpKernel_apply, mul_comm]

private lemma memℓp_normBumpMode_eval (M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (P : unitBall3) :
    Memℓp (fun n : ℕ ↦ normBumpMode M₀ M₁ n P.1) 2 := by
  apply memℓp_gen; by_cases h : ∃ k : ℕ, P.1 ∈ Metric.closedBall (ballCenter k) (ballRadius k)
  · obtain ⟨k, hPk⟩ := h; refine summable_of_ne_finset_zero (s := {k}) fun n hn ↦ ?_
    have hnot : P.1 ∉ Metric.closedBall (ballCenter n) (ballRadius n) := Set.disjoint_left.mp
      (pairwise_disjoint_closedBall (Finset.notMem_singleton.mp hn).symm) hPk
    rw [normBumpMode_eq_zero_of_notMem_closedBall M₀ M₁ hnot, norm_zero]; simp
  · push Not at h; refine summable_of_ne_finset_zero (s := ∅) fun n _ ↦ ?_
    rw [normBumpMode_eq_zero_of_notMem_closedBall M₀ M₁ (h n), norm_zero]; simp

/-- For any positive bump mode energies, `unitBallBumpKernel M₀ M₁` is the reproducing kernel of
`UnitBallBumpRKHS M₀ M₁`. -/
theorem isReproducingKernel_unitBallBumpKernel [Fact (∀ n : ℕ, 0 < bumpModeEnergy M₀ M₁ n)] :
    IsReproducingKernel (UnitBallBumpRKHS M₀ M₁) (unitBallBumpKernel M₀ M₁) := by
  rw [isReproducingKernel_iff]
  let sliceVec : unitBall3 → UnitBallBumpRKHS M₀ M₁ :=
    fun P ↦ ⟨⟨fun n ↦ normBumpMode M₀ M₁ n P.1, memℓp_normBumpMode_eval M₀ M₁ P⟩⟩
  have hslice_coe (P : unitBall3) : ⇑(sliceVec P) = fun X ↦ unitBallBumpKernel M₀ M₁ P X :=
    funext fun X ↦ by rw [UnitBallBumpRKHS.apply_eq_tsum, unitBallBumpKernel_apply]
  refine ⟨fun P ↦ ⟨sliceVec P, hslice_coe P⟩, fun Q ↦ ⟨sliceVec Q, ?_⟩, ?_⟩
  · ext X; rw [congr_fun (hslice_coe Q) X, unitBallBumpKernel_symm]
  · intro P f kP hkP
    have hkP_eq : kP = sliceVec P := DFunLike.coe_injective (hkP.trans (hslice_coe P).symm)
    rw [hkP_eq, UnitBallBumpRKHS.inner_eq_coeff, lp.inner_eq_tsum, UnitBallBumpRKHS.apply_eq_tsum]
    exact tsum_congr fun n ↦ by dsimp [sliceVec]; simp
/-- `unitBallBumpKernel M₀ M₁` agrees with Mathlib's canonical `RKHS.kernel`. -/
theorem unitBallBumpKernel_eq_rkhsKernel [Fact (∀ n : ℕ, 0 < bumpModeEnergy M₀ M₁ n)] :
    unitBallBumpKernel M₀ M₁ = fun P Q ↦ RKHS.kernel (UnitBallBumpRKHS M₀ M₁) P Q (1 : ℝ) :=
  isReproducingKernel_iff_eq_rkhsKernel.mp
    (isReproducingKernel_unitBallBumpKernel (M₀ := M₀) (M₁ := M₁))
/-- Every kernel matrix `Matrix.of (unitBallBumpKernel M₀ M₁)` is symmetric. -/
theorem symmetric_unitBallBumpKernel (M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    (Matrix.of (unitBallBumpKernel M₀ M₁)).IsSymm :=
  Matrix.IsSymm.ext fun P Q ↦ unitBallBumpKernel_symm M₀ M₁ Q P
/-- At `ballCenter n`, the diagonal of `unitBallBumpKernel M₀ M₁` equals
`(bumpModeEnergy M₀ M₁ n)⁻¹`. -/
theorem unitBallBumpKernel_ballCenter_diag
    [hpos : Fact (∀ n : ℕ, 0 < bumpModeEnergy M₀ M₁ n)] (n : ℕ) :
    unitBallBumpKernel M₀ M₁ ⟨ballCenter n, ballCenter_mem_unitBall3 n⟩
      ⟨ballCenter n, ballCenter_mem_unitBall3 n⟩ = (bumpModeEnergy M₀ M₁ n)⁻¹ := by
  rw [unitBallBumpKernel_apply, tsum_eq_single n]
  · rw [normBumpMode_apply, unitBallBump_ballCenter, mul_one, ← sq, inv_pow,
      Real.sq_sqrt (hpos.out n).le]
  · intro m hmn
    have hnot : ballCenter n ∉ Metric.closedBall (ballCenter m) (ballRadius m) :=
      Set.disjoint_left.mp (pairwise_disjoint_closedBall hmn.symm)
        (Metric.mem_closedBall_self (ballRadius_pos n).le)
    change normBumpMode M₀ M₁ m (ballCenter n) * normBumpMode M₀ M₁ m (ballCenter n) = 0
    rw [normBumpMode_eq_zero_of_notMem_closedBall M₀ M₁ hnot, mul_zero]
end RKHSAndDirichlet

/-! ### 4. Unbounded smooth $L^2(\mathrm{unitBall3})$ reproducing kernel counterexample -/

instance instFactPosBumpModeEnergyOne :
    Fact (∀ n : ℕ, 0 < bumpModeEnergy (1 : EuclideanSpace ℝ (Fin 3) → ℝ) 0 n) :=
  ⟨bumpModeEnergy_pos continuousOn_const continuousOn_const ⟨1, zero_lt_one, fun _ _ ↦ le_rfl⟩
    (fun _ _ ↦ le_rfl)⟩
/-- `UnitBallBumpRKHS 1 0` carries the unweighted $L^2(\mathrm{unitBall3})$ inner product. -/
theorem isWeightedIntegralInner_unitBallL2RKHS :
    IsWeightedIntegralInner unitBall3 (UnitBallBumpRKHS 1 0) 1 :=
  isWeightedIntegralInner_unitBallBumpRKHS continuousOn_const fun _ _ ↦ zero_le_one
/-- Every function in `UnitBallBumpRKHS 1 0` belongs to $L^2(\mathrm{unitBall3})$. -/
theorem memLp_two_unitBallL2RKHS (f : UnitBallBumpRKHS 1 0) :
    MeasureTheory.MemLp (fun x : unitBall3 ↦ f x) 2 MeasureTheory.volume :=
  memLp_two_unitBallBumpRKHS continuousOn_const continuousOn_const
    ⟨1, zero_lt_one, fun _ _ ↦ le_rfl⟩ (fun _ _ ↦ le_rfl) f

private lemma bumpModeEnergy_one_zero_le (n : ℕ) :
    bumpModeEnergy 1 0 n ≤ (ballRadius n) ^ 3 * MeasureTheory.volume.real unitBall3 := by
  let B := Metric.closedBall (ballCenter n) (ballRadius n)
  have hInt : IntegrableOn (rawModeDensity 1 0 n) unitBall3 volume :=
    (integrable_rawModeDensity continuousOn_const continuousOn_const n).integrableOn
  have heq : ∫ x in unitBall3, rawModeDensity 1 0 n x = ∫ x in B, rawModeDensity 1 0 n x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_unitBall3
      (closedBall_subset_unitBall3 n) fun _ hx ↦ rawModeDensity_eq_zero_of_notMem_closedBall hx.2
  have hle_B : ∫ x in B, rawModeDensity 1 0 n x ≤ ∫ _ in B, (1 : ℝ) := by
    refine setIntegral_mono_on (hInt.mono_set (closedBall_subset_unitBall3 n))
      (integrableOn_const measure_closedBall_lt_top.ne) Metric.isClosed_closedBall.measurableSet
      fun x _ ↦ ?_
    simp only [rawModeDensity, Pi.one_apply, mul_one, Pi.zero_apply, mul_zero, add_zero]
    exact pow_le_one₀ (unitBallBump_nonneg n x) (unitBallBump_le_one n x)
  rw [bumpModeEnergy_eq_setIntegral, heq]; refine hle_B.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_one,
    Measure.addHaar_real_closedBall volume (ballCenter n) (ballRadius_pos n).le,
    finrank_euclideanSpace_fin, ← unitBall3_def]

/-- For every real bound $M$, there exist $P, Q \in \mathrm{unitBall3}$ at which
`|unitBallBumpKernel 1 0 P Q|` strictly exceeds $M$. -/
theorem forall_exists_lt_abs_unitBallL2Kernel (M : ℝ) :
    ∃ P Q : unitBall3, M < |unitBallBumpKernel 1 0 P Q| := by
  have hvol_pos : 0 < volume.real unitBall3 := volume_real_unitBall3_pos
  have htarget_pos : 0 < max M 0 + 1 := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (inv_pos.mpr hvol_pos) htarget_pos)
    (by norm_num : (1 / 8 : ℝ) < 1)
  let Pn : unitBall3 := ⟨ballCenter n, ballCenter_mem_unitBall3 n⟩
  refine ⟨Pn, Pn, ?_⟩
  have hE_pos : 0 < bumpModeEnergy 1 0 n := instFactPosBumpModeEnergyOne.out n
  have hrad_pow : (ballRadius n) ^ 3 ≤ (1 / 8 : ℝ) ^ n := by
    calc (ballRadius n) ^ 3 = ((1 / 2 : ℝ) ^ 3) ^ (n + 3) := by
          rw [ballRadius_def, ← pow_mul, mul_comm, pow_mul]
      _ = (1 / 8 : ℝ) ^ (n + 3) := by norm_num
      _ ≤ (1 / 8 : ℝ) ^ n := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have hE_lt : bumpModeEnergy 1 0 n < (max M 0 + 1)⁻¹ := by
    calc bumpModeEnergy 1 0 n ≤ (ballRadius n) ^ 3 * volume.real unitBall3 :=
          bumpModeEnergy_one_zero_le n
      _ ≤ (1 / 8 : ℝ) ^ n * volume.real unitBall3 := mul_le_mul_of_nonneg_right hrad_pow hvol_pos.le
      _ < ((volume.real unitBall3)⁻¹ / (max M 0 + 1)) * volume.real unitBall3 :=
          mul_lt_mul_of_pos_right hn hvol_pos
      _ = (max M 0 + 1)⁻¹ := by field_simp [hvol_pos.ne']
  have hgt : max M 0 + 1 < (bumpModeEnergy 1 0 n)⁻¹ := (lt_inv_comm₀ htarget_pos hE_pos).mpr hE_lt
  have hM_lt : M < unitBallBumpKernel 1 0 Pn Pn := by
    rw [unitBallBumpKernel_ballCenter_diag n]; linarith [le_max_left M 0]
  exact hM_lt.trans_le (le_abs_self _)
/-- The reproducing kernel of the smooth unweighted $L^2$ space `UnitBallBumpRKHS 1 0` on
`unitBall3` is not uniformly bounded over `unitBall3 × unitBall3`. -/
theorem not_exists_abs_unitBallL2Kernel_le :
    ¬ ∃ M : ℝ, ∀ P Q : unitBall3, |unitBallBumpKernel (fun _ ↦ 1) 0 P Q| ≤ M := by
  rintro ⟨M, hM⟩; obtain ⟨P, Q, hPQ⟩ := forall_exists_lt_abs_unitBallL2Kernel M
  exact hPQ.not_ge (hM P Q)
/-- Counterexample on the connected open unit ball `unitBall3` in $\mathbb{R}^3$: there exists an
infinite-dimensional complete real RKHS of $C^\infty$ square-integrable functions equipped with the
unweighted $L^2(\mathrm{unitBall3})$ inner product whose unique reproducing kernel is unbounded. -/
theorem exists_smooth_l2_rkhs_unbounded_reproducingKernel :
    IsOpen unitBall3 ∧ IsConnected unitBall3 ∧ ¬ FiniteDimensional ℝ (UnitBallBumpRKHS 1 0) ∧
    IsWeightedIntegralInner unitBall3 (UnitBallBumpRKHS 1 0) 1 ∧
    (∀ f : UnitBallBumpRKHS 1 0, MeasureTheory.MemLp (fun x : unitBall3 ↦ f x) 2 volume) ∧
    (∀ f : UnitBallBumpRKHS 1 0, ContDiffOn ℝ (⊤ : ℕ∞) (extZero unitBall3 f) unitBall3) ∧
    IsReproducingKernel (UnitBallBumpRKHS 1 0) (unitBallBumpKernel 1 0) ∧
    ¬ ∃ M : ℝ, ∀ P Q : unitBall3, |unitBallBumpKernel 1 0 P Q| ≤ M :=
  ⟨isOpen_unitBall3, isConnected_unitBall3, not_finiteDimensional_unitBallBumpRKHS,
    isWeightedIntegralInner_unitBallL2RKHS, memLp_two_unitBallL2RKHS,
    contDiffOn_extZero_unitBallBumpRKHS, isReproducingKernel_unitBallBumpKernel,
    not_exists_abs_unitBallL2Kernel_le⟩

/-! ### 5. Uniformly bounded smooth weighted-$L^2$ RKHS witness on `unitBall3` -/

/-- Boundary-growing continuous positive weight $x \mapsto (1 - \|x\|)^{-4}$ on `unitBall3`. -/
def boundedBallWeight (x : EuclideanSpace ℝ (Fin 3)) : ℝ := ((1 - ‖x‖) ^ 4)⁻¹
/-- Definitional unfolding of `boundedBallWeight`. -/
theorem boundedBallWeight_def :
    boundedBallWeight = fun x : EuclideanSpace ℝ (Fin 3) ↦ ((1 - ‖x‖) ^ 4)⁻¹ := by rfl
@[simp, grind =] theorem boundedBallWeight_apply (x : EuclideanSpace ℝ (Fin 3)) :
    boundedBallWeight x = ((1 - ‖x‖) ^ 4)⁻¹ := by rfl

private lemma continuousOn_boundedBallWeight : ContinuousOn boundedBallWeight unitBall3 := by
  intro x hx
  have hpos : (1 - ‖x‖) ^ 4 ≠ 0 := pow_ne_zero 4 (sub_pos.mpr (mem_unitBall3_iff.mp hx)).ne'
  exact (((continuous_const.sub continuous_norm).pow 4).continuousAt.inv₀ hpos).continuousWithinAt
private lemma one_le_boundedBallWeight {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ unitBall3) :
    1 ≤ boundedBallWeight x := by
  have hsub_pos : 0 < 1 - ‖x‖ := sub_pos.mpr (mem_unitBall3_iff.mp hx)
  rw [boundedBallWeight_apply]; exact (one_le_inv₀ (pow_pos hsub_pos 4)).mpr
    (pow_le_one₀ hsub_pos.le (sub_le_self 1 (norm_nonneg x)))

instance instFactPosBumpModeEnergyBounded :
    Fact (∀ n : ℕ, 0 < bumpModeEnergy boundedBallWeight 0 n) :=
  ⟨bumpModeEnergy_pos continuousOn_boundedBallWeight continuousOn_const
    ⟨1, zero_lt_one, fun _ hx ↦ one_le_boundedBallWeight hx⟩ (fun _ _ ↦ le_rfl)⟩
/-- `UnitBallBumpRKHS boundedBallWeight 0` carries the weighted $L^2(\mathrm{unitBall3})$ inner
product with weight $x \mapsto (1 - \|x\|)^{-4}$. -/
theorem isWeightedIntegralInner_boundedBallRKHS :
    IsWeightedIntegralInner unitBall3 (UnitBallBumpRKHS boundedBallWeight 0)
      (unitBall3.domRestrict boundedBallWeight) :=
  isWeightedIntegralInner_unitBallBumpRKHS continuousOn_boundedBallWeight
    fun _ hx ↦ zero_le_one.trans (one_le_boundedBallWeight hx)
/-- Every function in `UnitBallBumpRKHS boundedBallWeight 0` belongs to
$L^2(\mathrm{unitBall3})$. -/
theorem memLp_two_boundedBallRKHS (f : UnitBallBumpRKHS boundedBallWeight 0) :
    MeasureTheory.MemLp (fun x : unitBall3 ↦ f x) 2 MeasureTheory.volume :=
  memLp_two_unitBallBumpRKHS continuousOn_boundedBallWeight continuousOn_const
    ⟨1, zero_lt_one, fun _ hx ↦ one_le_boundedBallWeight hx⟩ (fun _ _ ↦ le_rfl) f

private lemma bumpModeEnergy_boundedBallWeight_ge (n : ℕ) :
    ((9 : ℝ) ^ 4)⁻¹ * MeasureTheory.volume.real unitBall3 ≤
      bumpModeEnergy boundedBallWeight 0 n := by
  let r := ballRadius n / 2; have hr_pos : 0 < r := half_pos (ballRadius_pos n)
  have hr_le_one : r ≤ 1 := by
    change (1 / 2 : ℝ) ^ (n + 3) / 2 ≤ 1
    linarith [pow_le_one₀ (n := n + 3) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
  have hm_le : ∀ x ∈ Metric.ball (ballCenter n) r, ((9 * r) ^ 4)⁻¹ ≤ boundedBallWeight x := by
    intro x hx
    have hsub_pos : 0 < 1 - ‖x‖ := sub_pos.mpr <| mem_unitBall3_iff.mp <|
      closedBall_half_subset_unitBall3 n (Metric.ball_subset_closedBall hx)
    have hx_dist : ‖ballCenter n - x‖ < r := by rw [norm_sub_rev]; exact Metric.mem_ball.mp hx
    have htri : ‖ballCenter n‖ ≤ ‖ballCenter n - x‖ + ‖x‖ := norm_le_norm_sub_add (ballCenter n) x
    have hcenter : ‖ballCenter n‖ = 1 - 8 * r := by
      rw [norm_ballCenter, half_pow_succ_eq_four_mul_ballRadius]; dsimp [r]; ring
    rw [boundedBallWeight_apply]
    exact inv_anti₀ (pow_pos hsub_pos 4) (pow_le_pow_left₀ hsub_pos.le (by linarith) 4)
  have hlow := bumpModeEnergy_ge_of_inner_ball_lower_bound continuousOn_boundedBallWeight
    continuousOn_const (fun _ hx ↦ zero_le_one.trans (one_le_boundedBallWeight hx))
    (fun _ _ ↦ le_rfl) hm_le
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume (ballCenter n) r,
    Measure.addHaar_real_closedBall volume (ballCenter n) hr_pos.le,
    finrank_euclideanSpace_fin, ← unitBall3_def] at hlow
  have hr_pow : 1 ≤ (r ^ 4)⁻¹ * r ^ 3 := (le_inv_mul_iff₀ (pow_pos hr_pos 4)).mpr <| by
    simpa using pow_le_pow_of_le_one hr_pos.le hr_le_one (by omega : 3 ≤ 4)
  have hscale : ((9 : ℝ) ^ 4)⁻¹ * volume.real unitBall3 ≤
      ((9 * r) ^ 4)⁻¹ * (r ^ 3 * volume.real unitBall3) := by
    rw [show ((9 * r) ^ 4)⁻¹ * (r ^ 3 * volume.real unitBall3) =
      (((9 : ℝ) ^ 4)⁻¹ * volume.real unitBall3) * ((r ^ 4)⁻¹ * r ^ 3)
      by rw [mul_pow, mul_inv]; ring]
    exact le_mul_of_one_le_right (mul_nonneg (by positivity) volume_real_unitBall3_pos.le) hr_pow
  exact hscale.trans hlow

/-- The diagonal of `unitBallBumpKernel boundedBallWeight 0` is uniformly bounded over
`unitBall3`. -/
theorem exists_diag_boundedBallKernel_le :
    ∃ C : ℝ, ∀ P : unitBall3, unitBallBumpKernel boundedBallWeight 0 P P ≤ C := by
  refine ⟨(9 : ℝ) ^ 4 * (MeasureTheory.volume.real unitBall3)⁻¹, fun P ↦ ?_⟩
  have hvol_pos : 0 < volume.real unitBall3 := volume_real_unitBall3_pos
  by_cases h : ∃ k : ℕ, P.1 ∈ Metric.closedBall (ballCenter k) (ballRadius k)
  · obtain ⟨k, hPk⟩ := h; rw [unitBallBumpKernel_apply, tsum_eq_single k]
    · have hE_pos : 0 < bumpModeEnergy boundedBallWeight 0 k :=
        instFactPosBumpModeEnergyBounded.out k
      have hinv_le : (bumpModeEnergy boundedBallWeight 0 k)⁻¹ ≤
          (9 : ℝ) ^ 4 * (volume.real unitBall3)⁻¹ :=
        (inv_anti₀ (by positivity) (bumpModeEnergy_boundedBallWeight_ge k)).trans_eq
          (by rw [mul_inv, inv_inv])
      have hsq : ((√(bumpModeEnergy boundedBallWeight 0 k))⁻¹) ^ 2 =
          (bumpModeEnergy boundedBallWeight 0 k)⁻¹ := by rw [inv_pow, Real.sq_sqrt hE_pos.le]
      calc normBumpMode boundedBallWeight 0 k P.1 * normBumpMode boundedBallWeight 0 k P.1
          = (bumpModeEnergy boundedBallWeight 0 k)⁻¹ * (unitBallBump k P.1) ^ 2 := by
            rw [normBumpMode_apply]; linear_combination (unitBallBump k P.1) ^ 2 * hsq
        _ ≤ (bumpModeEnergy boundedBallWeight 0 k)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left
              (pow_le_one₀ (unitBallBump_nonneg k P.1) (unitBallBump_le_one k P.1))
              (inv_nonneg.mpr hE_pos.le)
        _ ≤ (9 : ℝ) ^ 4 * (volume.real unitBall3)⁻¹ := by rwa [mul_one]
    · intro n hnk
      have hnot : P.1 ∉ Metric.closedBall (ballCenter n) (ballRadius n) :=
        Set.disjoint_left.mp (pairwise_disjoint_closedBall hnk.symm) hPk
      rw [normBumpMode_eq_zero_of_notMem_closedBall boundedBallWeight 0 hnot, mul_zero]
  · push Not at h; rw [unitBallBumpKernel_apply]
    have h0 : ∀ n : ℕ, normBumpMode boundedBallWeight 0 n P.1 *
        normBumpMode boundedBallWeight 0 n P.1 = 0 := fun n ↦ by
      rw [normBumpMode_eq_zero_of_notMem_closedBall boundedBallWeight 0 (h n), mul_zero]
    rw [tsum_congr h0, tsum_zero]; positivity
/-- The reproducing kernel `unitBallBumpKernel boundedBallWeight 0` is uniformly bounded in
absolute value over `unitBall3 × unitBall3`. -/
theorem exists_abs_boundedBallKernel_le :
    ∃ M : ℝ, ∀ P Q : unitBall3, |unitBallBumpKernel boundedBallWeight 0 P Q| ≤ M :=
  (exists_abs_reproducingKernel_le_iff_exists_diag_le
    (isReproducingKernel_unitBallBumpKernel (M₀ := boundedBallWeight) (M₁ := 0))).mpr
    exists_diag_boundedBallKernel_le
/-- With boundary weight $x \mapsto (1 - \|x\|)^{-4}$, the infinite-dimensional smooth weighted
$L^2$ RKHS on `unitBall3` has a uniformly bounded reproducing kernel. -/
theorem exists_abs_unitBallBoundedKernel_le :
    ∃ M : ℝ, ∀ P Q : unitBall3,
      |unitBallBumpKernel (fun x ↦ ((1 - ‖x‖) ^ 4)⁻¹) 0 P Q| ≤ M :=
  exists_abs_boundedBallKernel_le

/-! ### 6. Infinite families of pairwise distinct symmetric reproducing kernels on `unitBall3` -/

/-- Position-dependent positive weight $\alpha\,(1 + \|x\|^2)$ on `unitBall3`. -/
def weightL2 (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ := α * (1 + ‖x‖ ^ 2)
/-- Definitional unfolding of `weightL2`. -/
theorem weightL2_def (α : ℝ) :
    weightL2 α = fun x : EuclideanSpace ℝ (Fin 3) ↦ α * (1 + ‖x‖ ^ 2) := by rfl
@[simp, grind =] theorem weightL2_apply (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    weightL2 α x = α * (1 + ‖x‖ ^ 2) := by rfl
/-- Position-dependent positive gradient weight $\alpha\,(2 + \|x\|^2)$ on `unitBall3`. -/
def weightGrad (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ := α * (2 + ‖x‖ ^ 2)
/-- Definitional unfolding of `weightGrad`. -/
theorem weightGrad_def (α : ℝ) :
    weightGrad α = fun x : EuclideanSpace ℝ (Fin 3) ↦ α * (2 + ‖x‖ ^ 2) := by rfl
@[simp, grind =] theorem weightGrad_apply (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    weightGrad α x = α * (2 + ‖x‖ ^ 2) := by rfl

private lemma continuous_weightL2 (α : ℝ) : Continuous (weightL2 α) :=
  continuous_const.mul (continuous_const.add (continuous_norm.pow 2))
private lemma continuous_weightGrad (α : ℝ) : Continuous (weightGrad α) :=
  continuous_const.mul (continuous_const.add (continuous_norm.pow 2))
private lemma le_weightL2 {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin 3)) :
    α ≤ weightL2 α x := by rw [weightL2_apply]; nlinarith [sq_nonneg ‖x‖]
private lemma weightGrad_nonneg {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ weightGrad α x := by rw [weightGrad_apply]; positivity

instance instFactPosBumpModeEnergyWeightL2 (α : ℝ) [hα : Fact (0 < α)] :
    Fact (∀ n : ℕ, 0 < bumpModeEnergy (weightL2 α) 0 n) :=
  ⟨bumpModeEnergy_pos (continuous_weightL2 α).continuousOn continuousOn_const
    ⟨α, hα.out, fun x _ ↦ le_weightL2 hα.out.le x⟩ (fun _ _ ↦ le_rfl)⟩
instance instFactPosBumpModeEnergyWeightDirichlet (α : ℝ) [hα : Fact (0 < α)] :
    Fact (∀ n : ℕ, 0 < bumpModeEnergy (weightL2 α) (weightGrad α) n) :=
  ⟨bumpModeEnergy_pos (continuous_weightL2 α).continuousOn (continuous_weightGrad α).continuousOn
    ⟨α, hα.out, fun x _ ↦ le_weightL2 hα.out.le x⟩ (fun x _ ↦ weightGrad_nonneg hα.out.le x)⟩

/-- For every $\alpha > 0$, `UnitBallBumpRKHS (weightL2 α) 0` carries the weighted $L^2$ inner
product with weight $x \mapsto \alpha\,(1 + \|x\|^2)$. -/
theorem isWeightedIntegralInner_weightL2RKHS (α : ℝ) [hα : Fact (0 < α)] :
    IsWeightedIntegralInner unitBall3 (UnitBallBumpRKHS (weightL2 α) 0)
      (fun x ↦ α * (1 + ‖x.1‖ ^ 2)) :=
  isWeightedIntegralInner_unitBallBumpRKHS (continuous_weightL2 α).continuousOn
    fun x _ ↦ hα.out.le.trans (le_weightL2 hα.out.le x)
/-- For every $\alpha > 0$, `UnitBallBumpRKHS (weightL2 α) (weightGrad α)` carries the weighted
Dirichlet inner product with weights $\alpha\,(1 + \|x\|^2)$ and $\alpha\,(2 + \|x\|^2)$. -/
theorem isWeightedDirichletInner_weightDirichletRKHS (α : ℝ) [hα : Fact (0 < α)] :
    IsWeightedDirichletInner unitBall3 (UnitBallBumpRKHS (weightL2 α) (weightGrad α))
      (fun x ↦ α * (1 + ‖x.1‖ ^ 2)) (fun x ↦ α * (2 + ‖x.1‖ ^ 2)) :=
  isWeightedDirichletInner_unitBallBumpRKHS (continuous_weightL2 α).continuousOn
    (continuous_weightGrad α).continuousOn (fun x _ ↦ hα.out.le.trans (le_weightL2 hα.out.le x))
    (fun x _ ↦ weightGrad_nonneg hα.out.le x)

private lemma bumpModeEnergy_const_mul (c : ℝ) (M₀ M₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (n : ℕ) :
    bumpModeEnergy (fun x ↦ c * M₀ x) (fun x ↦ c * M₁ x) n = c * bumpModeEnergy M₀ M₁ n := by
  rw [bumpModeEnergy_def, bumpModeEnergy_def, ← integral_const_mul]; congr 1; ext x; ring
private lemma bumpModeEnergy_weightL2_ratio {α : ℝ} (hα : α ≠ 0) (β : ℝ) (n : ℕ) :
    bumpModeEnergy (weightL2 β) 0 n = (β / α) * bumpModeEnergy (weightL2 α) 0 n := by
  have hL (γ : ℝ) : bumpModeEnergy (weightL2 γ) 0 n = γ * bumpModeEnergy (weightL2 1) 0 n := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 3) → ℝ) =
        fun _ ↦ γ * (0 : ℝ) := funext fun _ ↦ (mul_zero γ).symm
    have hw : weightL2 γ = fun x ↦ γ * weightL2 1 x := funext fun x ↦ by simp [weightL2_apply]
    conv_lhs => rw [hw, h0]
    exact bumpModeEnergy_const_mul γ (weightL2 1) 0 n
  rw [hL β, hL α]; field_simp [hα]
private lemma bumpModeEnergy_weightDirichlet_ratio {α : ℝ} (hα : α ≠ 0) (β : ℝ) (n : ℕ) :
    bumpModeEnergy (weightL2 β) (weightGrad β) n =
      (β / α) * bumpModeEnergy (weightL2 α) (weightGrad α) n := by
  have hD (γ : ℝ) : bumpModeEnergy (weightL2 γ) (weightGrad γ) n =
      γ * bumpModeEnergy (weightL2 1) (weightGrad 1) n := by
    have hw : weightL2 γ = fun x ↦ γ * weightL2 1 x := funext fun x ↦ by simp [weightL2_apply]
    have hg : weightGrad γ = fun x ↦ γ * weightGrad 1 x := funext fun x ↦ by simp [weightGrad_apply]
    conv_lhs => rw [hw, hg]
    exact bumpModeEnergy_const_mul γ (weightL2 1) (weightGrad 1) n
  rw [hD β, hD α]; field_simp [hα]

section HomogeneousFamily
private lemma rescale_coe_eq {A₀ A₁ B₀ B₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    [Fact (∀ n : ℕ, 0 < bumpModeEnergy A₀ A₁ n)] [Fact (∀ n : ℕ, 0 < bumpModeEnergy B₀ B₁ n)]
    {c : ℝ} (hc : 0 < c) (hscale : ∀ n : ℕ, bumpModeEnergy B₀ B₁ n = c * bumpModeEnergy A₀ A₁ n)
    (f : UnitBallBumpRKHS A₀ A₁) : ⇑(⟨√c • f.coeff⟩ : UnitBallBumpRKHS B₀ B₁) = ⇑f := by
  have hsqrt_ne : √c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  ext x; rw [UnitBallBumpRKHS.apply_eq_tsum, UnitBallBumpRKHS.apply_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, normBumpMode_apply, normBumpMode_apply,
    hscale n, Real.sqrt_mul hc.le, mul_inv]
  linear_combination (f.coeff n * ((√(bumpModeEnergy A₀ A₁ n))⁻¹ * unitBallBump n x.1)) *
    mul_inv_cancel₀ hsqrt_ne
private lemma same_functions_of_energy_ratio {A₀ A₁ B₀ B₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    [Fact (∀ n : ℕ, 0 < bumpModeEnergy A₀ A₁ n)] [Fact (∀ n : ℕ, 0 < bumpModeEnergy B₀ B₁ n)]
    {c : ℝ} (hc : 0 < c) (hscale : ∀ n : ℕ, bumpModeEnergy B₀ B₁ n = c * bumpModeEnergy A₀ A₁ n)
    (g : unitBall3 → ℝ) :
    (∃ f : UnitBallBumpRKHS A₀ A₁, ⇑f = g) ↔ (∃ f : UnitBallBumpRKHS B₀ B₁, ⇑f = g) := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨⟨√c • f.coeff⟩, (rescale_coe_eq hc hscale f).trans hf⟩, fun ⟨f, hf⟩ ↦ ?_⟩
  exact ⟨⟨√(c⁻¹) • f.coeff⟩, (rescale_coe_eq (inv_pos.mpr hc)
    (fun n ↦ by rw [hscale n, inv_mul_cancel_left₀ hc.ne']) f).trans hf⟩
private lemma exists_common_function_norm_ne_of_energy_ratio
    {A₀ A₁ B₀ B₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    [Fact (∀ n : ℕ, 0 < bumpModeEnergy A₀ A₁ n)] [Fact (∀ n : ℕ, 0 < bumpModeEnergy B₀ B₁ n)]
    {c : ℝ} (hc : 0 < c) (hc_ne : c ≠ 1)
    (hscale : ∀ n : ℕ, bumpModeEnergy B₀ B₁ n = c * bumpModeEnergy A₀ A₁ n) :
    ∃ (fA : UnitBallBumpRKHS A₀ A₁) (fB : UnitBallBumpRKHS B₀ B₁), ⇑fA = ⇑fB ∧ ‖fA‖ ≠ ‖fB‖ := by
  let fA : UnitBallBumpRKHS A₀ A₁ := basisMode A₀ A₁ 0
  let fB : UnitBallBumpRKHS B₀ B₁ := ⟨√c • fA.coeff⟩
  refine ⟨fA, fB, (rescale_coe_eq hc hscale fA).symm, ?_⟩
  have hfA_norm : ‖fA‖ = 1 := orthonormal_basisMode.1 0
  have hfB_norm : ‖fB‖ = √c := by
    rw [UnitBallBumpRKHS.norm_eq_coeff, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg c),
      ← UnitBallBumpRKHS.norm_eq_coeff (M₀ := A₀) (M₁ := A₁) fA, hfA_norm, mul_one]
  rw [hfA_norm, hfB_norm]; intro heq
  have hsq := congr_arg (· ^ 2) heq; rw [one_pow, Real.sq_sqrt hc.le] at hsq; exact hc_ne hsq.symm
private lemma kernel_ne_of_energy_ratio {A₀ A₁ B₀ B₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    [hA : Fact (∀ n : ℕ, 0 < bumpModeEnergy A₀ A₁ n)]
    [Fact (∀ n : ℕ, 0 < bumpModeEnergy B₀ B₁ n)] {c : ℝ} (hc_ne : c ≠ 1)
    (hscale : ∀ n : ℕ, bumpModeEnergy B₀ B₁ n = c * bumpModeEnergy A₀ A₁ n) :
    unitBallBumpKernel A₀ A₁ ≠ unitBallBumpKernel B₀ B₁ := by
  intro heq; let P₀ : unitBall3 := ⟨ballCenter 0, ballCenter_mem_unitBall3 0⟩
  have hdiag := congr_fun (congr_fun heq P₀) P₀
  rw [unitBallBumpKernel_ballCenter_diag 0, unitBallBumpKernel_ballCenter_diag 0,
    hscale 0, mul_inv] at hdiag
  exact hc_ne (inv_eq_one.mp
    (mul_right_cancel₀ (inv_ne_zero (hA.out 0).ne') (by rwa [one_mul])).symm)
end HomogeneousFamily

/-- Across all $\alpha, \beta > 0$, the weighted-$L^2$ RKHSs contain the exact same functions. -/
theorem same_admissible_functions_weightL2RKHS (α β : ℝ)
    [hα : Fact (0 < α)] [hβ : Fact (0 < β)] (g : unitBall3 → ℝ) :
    (∃ f : UnitBallBumpRKHS (weightL2 α) 0, ⇑f = g) ↔
      (∃ f : UnitBallBumpRKHS (weightL2 β) 0, ⇑f = g) :=
  same_functions_of_energy_ratio (div_pos hβ.out hα.out)
    (bumpModeEnergy_weightL2_ratio hα.out.ne' β) g
/-- Across all $\alpha, \beta > 0$, the weighted Dirichlet RKHSs contain the exact same
functions. -/
theorem same_admissible_functions_weightDirichletRKHS (α β : ℝ)
    [hα : Fact (0 < α)] [hβ : Fact (0 < β)] (g : unitBall3 → ℝ) :
    (∃ f : UnitBallBumpRKHS (weightL2 α) (weightGrad α), ⇑f = g) ↔
      (∃ f : UnitBallBumpRKHS (weightL2 β) (weightGrad β), ⇑f = g) :=
  same_functions_of_energy_ratio (div_pos hβ.out hα.out)
    (bumpModeEnergy_weightDirichlet_ratio hα.out.ne' β) g
/-- Distinct $\alpha \ne \beta$ assign different weighted-$L^2$ norms to a common smooth mode. -/
theorem exists_common_function_norm_ne_weightL2RKHS (α β : ℝ)
    [hα : Fact (0 < α)] [hβ : Fact (0 < β)] (hαβ : α ≠ β) :
    ∃ (fA : UnitBallBumpRKHS (weightL2 α) 0) (fB : UnitBallBumpRKHS (weightL2 β) 0),
      ⇑fA = ⇑fB ∧ ‖fA‖ ≠ ‖fB‖ :=
  exists_common_function_norm_ne_of_energy_ratio (div_pos hβ.out hα.out)
    (fun hdiv ↦ hαβ ((div_eq_one_iff_eq hα.out.ne').mp hdiv).symm)
    (bumpModeEnergy_weightL2_ratio hα.out.ne' β)
/-- Distinct $\alpha \ne \beta$ assign different Dirichlet norms to a common smooth mode. -/
theorem exists_common_function_norm_ne_weightDirichletRKHS (α β : ℝ)
    [hα : Fact (0 < α)] [hβ : Fact (0 < β)] (hαβ : α ≠ β) :
    ∃ (fA : UnitBallBumpRKHS (weightL2 α) (weightGrad α))
      (fB : UnitBallBumpRKHS (weightL2 β) (weightGrad β)), ⇑fA = ⇑fB ∧ ‖fA‖ ≠ ‖fB‖ :=
  exists_common_function_norm_ne_of_energy_ratio (div_pos hβ.out hα.out)
    (fun hdiv ↦ hαβ ((div_eq_one_iff_eq hα.out.ne').mp hdiv).symm)
    (bumpModeEnergy_weightDirichlet_ratio hα.out.ne' β)
/-- Distinct $\alpha, \beta > 0$ yield distinct reproducing kernels for the weighted-$L^2$
family. -/
theorem unitBallBumpKernel_weightL2_ne {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β) :
    unitBallBumpKernel (weightL2 α) 0 ≠ unitBallBumpKernel (weightL2 β) 0 := by
  let _ : Fact (0 < α) := ⟨hα⟩; let _ : Fact (0 < β) := ⟨hβ⟩
  exact kernel_ne_of_energy_ratio (fun hdiv ↦ hαβ ((div_eq_one_iff_eq hα.ne').mp hdiv).symm)
    (bumpModeEnergy_weightL2_ratio hα.ne' β)
/-- Distinct $\alpha, \beta > 0$ yield distinct kernels for the weighted Dirichlet family. -/
theorem unitBallBumpKernel_weightDirichlet_ne {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β) :
    unitBallBumpKernel (weightL2 α) (weightGrad α) ≠
      unitBallBumpKernel (weightL2 β) (weightGrad β) := by
  let _ : Fact (0 < α) := ⟨hα⟩; let _ : Fact (0 < β) := ⟨hβ⟩
  exact kernel_ne_of_energy_ratio (fun hdiv ↦ hαβ ((div_eq_one_iff_eq hα.ne').mp hdiv).symm)
    (bumpModeEnergy_weightDirichlet_ratio hα.ne' β)
/-- Uncountable `(0, \infty)`-indexed family of distinct weighted-$L^2$ kernels on `unitBall3`. -/
theorem injective_weightL2Kernel_ioi :
    Function.Injective (fun α : Set.Ioi (0 : ℝ) ↦ unitBallBumpKernel (weightL2 α.1) 0) := by
  intro α β hEq; ext; by_contra hne; exact unitBallBumpKernel_weightL2_ne α.2 β.2 hne hEq
/-- Countable $\mathbb{N}$-indexed family of distinct weighted-$L^2$ kernels on `unitBall3`. -/
theorem injective_weightL2Kernel_nat :
    Function.Injective (fun n : ℕ ↦ unitBallBumpKernel (weightL2 ((n : ℝ) + 1)) 0) := by
  intro m n hEq; by_contra hne; exact unitBallBumpKernel_weightL2_ne (by positivity) (by positivity)
    (fun h ↦ hne (Nat.cast_injective (add_right_cancel h))) hEq
/-- Uncountable `(0, \infty)`-indexed family of distinct Dirichlet kernels on `unitBall3`. -/
theorem injective_weightDirichletKernel_ioi :
    Function.Injective
      (fun α : Set.Ioi (0 : ℝ) ↦ unitBallBumpKernel (weightL2 α.1) (weightGrad α.1)) := by
  intro α β hEq; ext; by_contra hne; exact unitBallBumpKernel_weightDirichlet_ne α.2 β.2 hne hEq
/-- Countable $\mathbb{N}$-indexed family of distinct Dirichlet kernels on `unitBall3`. -/
theorem injective_weightDirichletKernel_nat :
    Function.Injective
      (fun n : ℕ ↦ unitBallBumpKernel (weightL2 ((n : ℝ) + 1)) (weightGrad ((n : ℝ) + 1))) := by
  intro m n hEq; by_contra hne
  exact unitBallBumpKernel_weightDirichlet_ne (by positivity) (by positivity)
    (fun h ↦ hne (Nat.cast_injective (add_right_cancel h))) hEq

end Papers.arxiv_0804_2700
