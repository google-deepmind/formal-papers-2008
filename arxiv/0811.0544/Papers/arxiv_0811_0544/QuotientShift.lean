module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Minh, "Asymptotic Behavior of
   Individual Orbits of Discrete Systems", arXiv:0811.0544 (v1),
   https://arxiv.org/abs/0811.0544. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Quotient Shift Operators and Resolvent Bounds

Setting and quotient-space operator preliminaries for Nguyen Van Minh, *Asymptotic Behavior of
Individual Orbits of Discrete Systems* (`arXiv:0811.0544v1`).

We work on the bounded sequence space `ℓ^∞(ℕ, X) = lp (fun _ : ℕ ↦ X) ∞` over a complex Banach
space `X`, define the closed submodule `c0Submodule X` of null sequences, the unilateral left shift
`shiftOp` (`S`) and right shift `rightShiftOp`, the bi-invariant admissible subspace predicate
`ConditionH M`, the induced quotient shift `shiftQuot M` (`\bar S`) as a surjective linear isometry
on `lp (fun _ : ℕ ↦ X) ∞ ⧸ M`, and the lifted operator `liftQuot M B` (`\bar B`).

## Main declarations

* `Papers.arxiv_0811_0544.c0Submodule`: the closed `ℂ`-submodule of null sequences in
  `ℓ^∞(ℕ, X)`.
* `Papers.arxiv_0811_0544.shiftOp`, `Papers.arxiv_0811_0544.rightShiftOp`: unilateral left and
  right shifts on `ℓ^∞(ℕ, X)`.
* `Papers.arxiv_0811_0544.ConditionH`: closed bi-invariant operator-invariant submodules
  containing `c0Submodule X`, with instance `conditionH_c0Submodule`.
* `Papers.arxiv_0811_0544.shiftQuot`, `Papers.arxiv_0811_0544.shiftQuotEquiv`: induced shift on
  the quotient Banach space `ℓ^∞(ℕ, X) ⧸ M`, proved to be a surjective linear isometry.
* `Papers.arxiv_0811_0544.spectrum_shiftQuot_subset_sphere`,
  `Papers.arxiv_0811_0544.norm_resolvent_shiftQuot_le`: spectral inclusion `σ(\bar S) ⊆ Γ` and
  the resolvent norm bound `‖R(λ, \bar S)‖ ≤ |‖λ‖ - 1|⁻¹` for `‖λ‖ ≠ 1`.
* `Papers.arxiv_0811_0544.liftQuot`, `Papers.arxiv_0811_0544.spectrum_liftQuot_subset`:
  induced operator `\bar B` on `ℓ^∞(ℕ, X) ⧸ M` with `σ(\bar B) ⊆ σ(B)`.
* `Papers.arxiv_0811_0544.IsDifferenceSol`: discrete inhomogeneous equation
  `x (n + 1) = B (x n) + y n`.
* `Papers.arxiv_0811_0544.analyticOnNhd_resolvent`: complex analyticity of the resolvent on the
  resolvent set of a bounded linear operator.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (lines 77–125): `c_0`, `l^\infty(\X)`, shift `S`, quotient `\Y`, surjective isometry
  `\bar S`, `\sigma(\bar S) \subset \Gamma`, Eq. (1.1), and resolvent estimate Eq. (1.2).
- Section 3 (lines 598–603): Condition H for closed subspaces `\mathcal{M} \subset l^\infty(\X)`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_0811_0544

section ResolventAnalytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The resolvent `λ ↦ resolvent T λ` of a bounded linear operator `T` on a complex
Banach space is complex-analytic on `resolventSet ℂ T`. -/
theorem analyticOnNhd_resolvent (T : E →L[ℂ] E) :
    AnalyticOnNhd ℂ (resolvent T) (resolventSet ℂ T) := by
  have hopen : IsOpen (resolventSet ℂ T) := spectrum.isOpen_resolventSet T
  have hPMap : AnalyticOnNhd ℂ ((T : E →ₗ[ℂ] E).toPMap ⊤).resolvent
      ((T : E →ₗ[ℂ] E).toPMap ⊤).resolventSet :=
    LinearPMap.analyticOnNhd_resolvent _
  intro z hz
  have hzP : z ∈ ((T : E →ₗ[ℂ] E).toPMap ⊤).resolventSet :=
    (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff T z).mpr hz
  refine (hPMap z hzP).congr ?_
  filter_upwards [hopen.mem_nhds hz] with w hw
  exact ContinuousLinearMap.resolvent_toPMap_top T hw

/-- For any vector `y : E`, `λ ↦ resolvent T λ y` is complex-analytic on
`resolventSet ℂ T`. -/
theorem analyticOnNhd_resolvent_apply (T : E →L[ℂ] E) (y : E) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ resolvent T z y) (resolventSet ℂ T) :=
  fun z hz ↦
    ((ContinuousLinearMap.apply ℂ E y).analyticAt (resolvent T z)).comp
      ((analyticOnNhd_resolvent T) z hz)

end ResolventAnalytic

section SequenceOperatorsExplicit

/-- The `ℂ`-submodule `c₀(X)` of bounded sequences converging to `0` in `ℓ^∞(ℕ, X)`. -/
def c0Submodule (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    Submodule ℂ (lp (fun _ : ℕ ↦ X) ∞) where
  carrier := {x | Tendsto (fun n : ℕ ↦ x n) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simpa [lp.coeFn_add, Pi.add_apply] using hx.add hy
  smul_mem' c {x} hx := by
    simpa [lp.coeFn_smul, smul_zero] using hx.const_smul c

@[simp]
theorem mem_c0Submodule_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : lp (fun _ : ℕ ↦ X) ∞} :
    x ∈ c0Submodule X ↔ Tendsto (fun n : ℕ ↦ x n) atTop (𝓝 0) :=
  Iff.rfl

/-- The null-sequence submodule `c₀(X)` is norm-closed in `ℓ^∞(ℕ, X)`. -/
theorem isClosed_c0Submodule (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    IsClosed (c0Submodule X : Set (lp (fun _ : ℕ ↦ X) ∞)) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  rw [SetLike.mem_coe, mem_c0Submodule_iff, Metric.tendsto_atTop]
  rw [Metric.mem_closure_iff] at hx
  intro ε hε
  obtain ⟨y, hy, hyx⟩ := hx (ε / 2) (half_pos hε)
  have hy_tend : Tendsto (fun n : ℕ ↦ y n) atTop (𝓝 0) := hy
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy_tend (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  simp only [dist_zero_right] at hN ⊢
  calc
    ‖x n‖ ≤ ‖x n - y n‖ + ‖y n‖ := norm_le_norm_sub_add (x n) (y n)
    _ ≤ ‖x - y‖ + ‖y n‖ := by
      gcongr
      simpa [lp.coeFn_sub] using lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) n
    _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_eq_norm] using hyx) (hN n hn)
    _ = ε := add_halves ε

/-- The unilateral left-shift operator `(S x) n = x (n + 1)` on `ℓ^∞(ℕ, X)`. -/
def shiftOp (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    lp (fun _ : ℕ ↦ X) ∞ →L[ℂ] lp (fun _ : ℕ ↦ X) ∞ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ x (n + 1), by
        obtain ⟨C, hC⟩ := (lp.memℓp x).bddAbove
        refine memℓp_infty ⟨C, ?_⟩
        rintro _ ⟨n, rfl⟩
        exact hC ⟨n + 1, rfl⟩⟩
      map_add' := fun x y ↦ by ext n; rfl
      map_smul' := fun c x ↦ by ext n; rfl }
    1
    (fun x ↦ by
      rw [one_mul]
      refine lp.norm_le_of_forall_le (norm_nonneg x) fun n ↦ ?_
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero x (n + 1))

@[simp]
theorem shiftOp_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x : lp (fun _ : ℕ ↦ X) ∞) (n : ℕ) : shiftOp X x n = x (n + 1) := by
  rw [shiftOp, LinearMap.mkContinuous_apply]
  rfl

theorem norm_shiftOp_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] :
    ‖shiftOp X‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem shiftOp_pow_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x : lp (fun _ : ℕ ↦ X) ∞) (k n : ℕ) :
    ((shiftOp X ^ k) x) n = x (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      shiftOp_apply, ih (n + 1), add_assoc, add_comm 1 k]

/-- The unilateral right-shift operator `(R x) 0 = 0`, `(R x) (n + 1) = x n` on `ℓ^∞(ℕ, X)`. -/
def rightShiftOp (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    lp (fun _ : ℕ ↦ X) ∞ →L[ℂ] lp (fun _ : ℕ ↦ X) ∞ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ match n with | 0 => 0 | n + 1 => x n, by
        refine memℓp_infty ⟨‖x‖, ?_⟩
        rintro _ ⟨n, rfl⟩
        cases n with
        | zero => simp
        | succ n => exact lp.norm_apply_le_norm ENNReal.top_ne_zero x n⟩
      map_add' := fun x y ↦ by
        ext n
        cases n with
        | zero => change (0 : X) = 0 + 0; exact (add_zero (0 : X)).symm
        | succ n => change (x + y) n = x n + y n; exact lp.coeFn_add x y ▸ rfl
      map_smul' := fun c x ↦ by
        ext n
        cases n with
        | zero => change (0 : X) = c • (0 : X); exact (smul_zero c).symm
        | succ n => change (c • x) n = c • x n; exact lp.coeFn_smul c x ▸ rfl }
    1
    (fun x ↦ by
      rw [one_mul]
      refine lp.norm_le_of_forall_le (norm_nonneg x) fun n ↦ ?_
      cases n with
      | zero => simp
      | succ n => exact lp.norm_apply_le_norm ENNReal.top_ne_zero x n)

end SequenceOperatorsExplicit

section SequenceOperators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

@[simp]
theorem rightShiftOp_apply_zero (x : lp (fun _ : ℕ ↦ X) ∞) : rightShiftOp X x 0 = 0 := by
  rw [rightShiftOp, LinearMap.mkContinuous_apply]
  rfl

@[simp]
theorem rightShiftOp_apply_succ (x : lp (fun _ : ℕ ↦ X) ∞) (n : ℕ) :
    rightShiftOp X x (n + 1) = x n := by
  rw [rightShiftOp, LinearMap.mkContinuous_apply]
  rfl

theorem norm_rightShiftOp_le : ‖rightShiftOp X‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp]
theorem shiftOp_comp_rightShiftOp : shiftOp X ∘L rightShiftOp X = ContinuousLinearMap.id ℂ _ := by
  ext x n
  simp

theorem rightShiftOp_shiftOp_sub_mem_c0 (x : lp (fun _ : ℕ ↦ X) ∞) :
    rightShiftOp X (shiftOp X x) - x ∈ c0Submodule X := by
  rw [mem_c0Submodule_iff]
  refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
  cases n with
  | zero => omega
  | succ k => simp

/-- Termwise application of a bounded linear operator `A : X →L[ℂ] X` on `ℓ^∞(ℕ, X)`. -/
def mapSeqCLM (A : X →L[ℂ] X) : lp (fun _ : ℕ ↦ X) ∞ →L[ℂ] lp (fun _ : ℕ ↦ X) ∞ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ A (x n), by
        refine memℓp_infty ⟨‖A‖ * ‖x‖, ?_⟩
        rintro _ ⟨n, rfl⟩
        exact (A.le_opNorm (x n)).trans <|
          mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero x n) (norm_nonneg A)⟩
      map_add' := fun x y ↦ by ext n; exact A.map_add (x n) (y n)
      map_smul' := fun c x ↦ by ext n; exact A.map_smul c (x n) }
    ‖A‖
    (fun x ↦ by
      refine lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg A) (norm_nonneg x)) fun n ↦ ?_
      exact (A.le_opNorm (x n)).trans <|
        mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero x n) (norm_nonneg A))

@[simp]
theorem mapSeqCLM_apply (A : X →L[ℂ] X) (x : lp (fun _ : ℕ ↦ X) ∞) (n : ℕ) :
    mapSeqCLM A x n = A (x n) := by
  rw [mapSeqCLM, LinearMap.mkContinuous_apply]
  rfl

theorem norm_mapSeqCLM_le (A : X →L[ℂ] X) : ‖mapSeqCLM A‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _

@[simp]
theorem mapSeqCLM_id :
    mapSeqCLM (ContinuousLinearMap.id ℂ X) = ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ X) ∞) := by
  ext x n; simp

theorem mapSeqCLM_comp (A B : X →L[ℂ] X) :
    mapSeqCLM (A ∘L B) = mapSeqCLM A ∘L mapSeqCLM B := by
  ext x n; simp

theorem mapSeqCLM_add (A B : X →L[ℂ] X) :
    mapSeqCLM (A + B) = mapSeqCLM A + mapSeqCLM B := by
  ext x n; simp

theorem mapSeqCLM_sub (A B : X →L[ℂ] X) :
    mapSeqCLM (A - B) = mapSeqCLM A - mapSeqCLM B := by
  ext x n; simp

theorem mapSeqCLM_smul (c : ℂ) (A : X →L[ℂ] X) :
    mapSeqCLM (c • A) = c • mapSeqCLM A := by
  ext x n; simp

theorem shiftOp_comp_mapSeqCLM (A : X →L[ℂ] X) :
    shiftOp X ∘L mapSeqCLM A = mapSeqCLM A ∘L shiftOp X := by
  ext x n; simp

theorem mapSeqCLM_mem_c0 {A : X →L[ℂ] X} {x : lp (fun _ : ℕ ↦ X) ∞} (hx : x ∈ c0Submodule X) :
    mapSeqCLM A x ∈ c0Submodule X := by
  rw [mem_c0Submodule_iff] at hx ⊢
  have h : Tendsto (fun n : ℕ ↦ A (x n)) atTop (𝓝 (A 0)) :=
    (A.continuous.tendsto 0).comp hx
  simpa only [mapSeqCLM_apply, map_zero] using h

end SequenceOperators

section ConditionHDef

/-- **Condition H** (Section 3 of the paper) for a closed subspace `M` of `ℓ^∞(ℕ, X)`:
1. `M` is closed in `ℓ^∞(ℕ, X)`;
2. `M` is bi-invariant under the shift `S`: `x ∈ M ↔ S x ∈ M`;
3. `M` is invariant under termwise bounded linear maps `A ∈ L(X)`;
4. `c₀(X) ⊆ M`. -/
class ConditionH {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : Submodule ℂ (lp (fun _ : ℕ ↦ X) ∞)) : Prop where
  isClosed : IsClosed (M : Set (lp (fun _ : ℕ ↦ X) ∞))
  biInvariant_shift : ∀ x : lp (fun _ : ℕ ↦ X) ∞, x ∈ M ↔ shiftOp X x ∈ M
  mapCLM_mem : ∀ (A : X →L[ℂ] X) (x : lp (fun _ : ℕ ↦ X) ∞), x ∈ M → mapSeqCLM A x ∈ M
  c0_le : c0Submodule X ≤ M

/-- The null-sequence submodule `c₀(X)` satisfies Condition H. -/
instance conditionH_c0Submodule (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    ConditionH (c0Submodule X) where
  isClosed := isClosed_c0Submodule X
  biInvariant_shift x := by
    simp only [mem_c0Submodule_iff, shiftOp_apply]
    exact (tendsto_add_atTop_iff_nat 1).symm
  mapCLM_mem _ _ hx := mapSeqCLM_mem_c0 hx
  c0_le := le_rfl

/-- Scoped `IsClosed` instance derived from `ConditionH` so `Submodule.Quotient` carries
`NormedAddCommGroup`. -/
scoped instance instIsClosedOfConditionH {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {M : Submodule ℂ (lp (fun _ : ℕ ↦ X) ∞)} [hM : ConditionH M] :
    IsClosed (M : Set (lp (fun _ : ℕ ↦ X) ∞)) :=
  hM.isClosed

end ConditionHDef

section QuotientOperators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable (M : Submodule ℂ (lp (fun _ : ℕ ↦ X) ∞)) [hM : ConditionH M]

private def liftQuotHelperLM (T : lp (fun _ : ℕ ↦ X) ∞ →L[ℂ] lp (fun _ : ℕ ↦ X) ∞)
    (hT : ∀ x ∈ M, T x ∈ M) :
    (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) →ₗ[ℂ] (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) :=
  M.liftQ (M.mkQ.comp T.toLinearMap) (by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact hT x hx)

omit hM in
private theorem liftQuotHelperLM_mk (T : lp (fun _ : ℕ ↦ X) ∞ →L[ℂ] lp (fun _ : ℕ ↦ X) ∞)
    (hT : ∀ x ∈ M, T x ∈ M) (x : lp (fun _ : ℕ ↦ X) ∞) :
    liftQuotHelperLM M T hT (Submodule.Quotient.mk x) = Submodule.Quotient.mk (T x) := by
  rw [liftQuotHelperLM, Submodule.liftQ_apply]
  rfl

private theorem liftQuotHelperLM_bound (T : lp (fun _ : ℕ ↦ X) ∞ →L[ℂ] lp (fun _ : ℕ ↦ X) ∞)
    (hT : ∀ x ∈ M, T x ∈ M) (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) :
    ‖liftQuotHelperLM M T hT q‖ ≤ ‖T‖ * ‖q‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hT0 : ‖T‖ = 0
  · obtain ⟨x, rfl, _⟩ := Submodule.Quotient.norm_mk_lt q hε
    have hTx : T x = 0 := by
      have : ‖T x‖ ≤ 0 := by simpa [hT0] using T.le_opNorm x
      exact norm_eq_zero.mp (le_antisymm this (norm_nonneg _))
    rw [liftQuotHelperLM_mk, hT0, hTx]
    simp [hε.le]
  · have hTpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0)
    obtain ⟨x, rfl, hx⟩ := Submodule.Quotient.norm_mk_lt q (div_pos hε hTpos)
    rw [liftQuotHelperLM_mk]
    calc
      ‖Submodule.Quotient.mk (p := M) (T x)‖ ≤ ‖T x‖ := Submodule.Quotient.norm_mk_le M (T x)
      _ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      _ ≤ ‖T‖ * (‖Submodule.Quotient.mk (p := M) x‖ + ε / ‖T‖) :=
        mul_le_mul_of_nonneg_left hx.le hTpos.le
      _ = ‖T‖ * ‖Submodule.Quotient.mk (p := M) x‖ + ε := by
        rw [mul_add, mul_div_cancel₀ _ hT0]

/-- Helper lifting an `M`-preserving bounded linear operator on `ℓ^∞(ℕ, X)` to `ℓ^∞(ℕ, X) ⧸ M`. -/
private def liftQuotHelper (T : lp (fun _ : ℕ ↦ X) ∞ →L[ℂ] lp (fun _ : ℕ ↦ X) ∞)
    (hT : ∀ x ∈ M, T x ∈ M) :
    (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) →L[ℂ] (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) :=
  LinearMap.mkContinuous (liftQuotHelperLM M T hT) ‖T‖ (liftQuotHelperLM_bound M T hT)

private theorem liftQuotHelper_mk (T : lp (fun _ : ℕ ↦ X) ∞ →L[ℂ] lp (fun _ : ℕ ↦ X) ∞)
    (hT : ∀ x ∈ M, T x ∈ M) (x : lp (fun _ : ℕ ↦ X) ∞) :
    liftQuotHelper M T hT (Submodule.Quotient.mk x) = Submodule.Quotient.mk (T x) := by
  rw [liftQuotHelper, LinearMap.mkContinuous_apply, liftQuotHelperLM_mk]

private theorem norm_liftQuotHelper_le (T : lp (fun _ : ℕ ↦ X) ∞ →L[ℂ] lp (fun _ : ℕ ↦ X) ∞)
    (hT : ∀ x ∈ M, T x ∈ M) :
    ‖liftQuotHelper M T hT‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) (liftQuotHelperLM_bound M T hT)

/-- The quotient shift operator `\bar S` induced by `shiftOp` on `ℓ^∞(ℕ, X) ⧸ M`. -/
def shiftQuot : (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) →L[ℂ] (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) :=
  liftQuotHelper M (shiftOp X) fun x hx ↦ (hM.biInvariant_shift x).mp hx

@[simp]
theorem shiftQuot_mk (x : lp (fun _ : ℕ ↦ X) ∞) :
    shiftQuot M (Submodule.Quotient.mk x) = Submodule.Quotient.mk (shiftOp X x) := by
  rw [shiftQuot, liftQuotHelper_mk]

theorem norm_shiftQuot_le : ‖shiftQuot M‖ ≤ 1 := by
  rw [shiftQuot]
  exact (norm_liftQuotHelper_le M _ _).trans norm_shiftOp_le

/-- The quotient right-shift operator `\bar R` induced by `rightShiftOp` on `ℓ^∞(ℕ, X) ⧸ M`. -/
def rightShiftQuot : (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) →L[ℂ] (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) :=
  liftQuotHelper M (rightShiftOp X) fun x hx ↦ by
    rw [hM.biInvariant_shift]
    have hcomp : shiftOp X (rightShiftOp X x) = x :=
      DFunLike.congr_fun (shiftOp_comp_rightShiftOp (X := X)) x
    rwa [hcomp]

@[simp]
theorem rightShiftQuot_mk (x : lp (fun _ : ℕ ↦ X) ∞) :
    rightShiftQuot M (Submodule.Quotient.mk x) = Submodule.Quotient.mk (rightShiftOp X x) := by
  rw [rightShiftQuot, liftQuotHelper_mk]

theorem norm_rightShiftQuot_le : ‖rightShiftQuot M‖ ≤ 1 := by
  rw [rightShiftQuot]
  exact (norm_liftQuotHelper_le M _ _).trans norm_rightShiftOp_le

@[simp]
theorem shiftQuot_comp_rightShiftQuot :
    shiftQuot M ∘L rightShiftQuot M = ContinuousLinearMap.id ℂ _ := by
  apply ContinuousLinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  change shiftQuot M (rightShiftQuot M (Submodule.Quotient.mk x)) = Submodule.Quotient.mk x
  rw [rightShiftQuot_mk, shiftQuot_mk]
  have hcomp : shiftOp X (rightShiftOp X x) = x :=
    DFunLike.congr_fun (shiftOp_comp_rightShiftOp (X := X)) x
  rw [hcomp]

@[simp]
theorem rightShiftQuot_comp_shiftQuot :
    rightShiftQuot M ∘L shiftQuot M = ContinuousLinearMap.id ℂ _ := by
  apply ContinuousLinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  change rightShiftQuot M (shiftQuot M (Submodule.Quotient.mk x)) = Submodule.Quotient.mk x
  rw [shiftQuot_mk, rightShiftQuot_mk, Submodule.Quotient.eq]
  exact hM.c0_le (rightShiftOp_shiftOp_sub_mem_c0 x)

/-- `\bar S` as a surjective linear isometry equivalence on `ℓ^∞(ℕ, X) ⧸ M`. -/
def shiftQuotEquiv : (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) ≃ₗᵢ[ℂ] (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) where
  toLinearMap := (shiftQuot M).toLinearMap
  invFun := rightShiftQuot M
  left_inv q := DFunLike.congr_fun (rightShiftQuot_comp_shiftQuot M) q
  right_inv q := DFunLike.congr_fun (shiftQuot_comp_rightShiftQuot M) q
  norm_map' q := by
    refine le_antisymm ?_ ?_
    · exact ((shiftQuot M).le_opNorm q).trans
        (mul_le_of_le_one_left (norm_nonneg q) (norm_shiftQuot_le M))
    · have hq : q = rightShiftQuot M (shiftQuot M q) :=
        (DFunLike.congr_fun (rightShiftQuot_comp_shiftQuot M) q).symm
      conv_lhs => rw [hq]
      exact ((rightShiftQuot M).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_rightShiftQuot_le M))

@[simp]
theorem shiftQuotEquiv_apply (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) :
    shiftQuotEquiv M q = shiftQuot M q := by
  rw [shiftQuotEquiv]
  rfl

@[simp]
theorem shiftQuotEquiv_symm_apply (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) :
    (shiftQuotEquiv M).symm q = rightShiftQuot M q := by
  rw [shiftQuotEquiv]
  rfl

theorem shiftQuotEquiv_toContinuousLinearMap :
    ((shiftQuotEquiv M : (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) ≃L[ℂ]
      (lp (fun _ : ℕ ↦ X) ∞ ⧸ M)) :
      (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) →L[ℂ] (lp (fun _ : ℕ ↦ X) ∞ ⧸ M)) = shiftQuot M := by
  ext q
  exact shiftQuotEquiv_apply M q

theorem isometry_shiftQuot : Isometry (shiftQuot M) :=
  (shiftQuotEquiv M).isometry

theorem shiftQuot_pow_mk (k : ℕ) (x : lp (fun _ : ℕ ↦ X) ∞) :
    (shiftQuot M ^ k) (Submodule.Quotient.mk x) = Submodule.Quotient.mk ((shiftOp X ^ k) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, shiftQuot_mk,
      pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

theorem norm_shiftQuot_pow_le (k : ℕ) : ‖shiftQuot M ^ k‖ ≤ 1 := by
  cases k with
  | zero =>
    rw [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k =>
    calc
      ‖shiftQuot M ^ (k + 1)‖ ≤ ‖shiftQuot M‖ ^ (k + 1) := norm_pow_le' _ (Nat.succ_pos k)
      _ ≤ 1 ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) (norm_shiftQuot_le M) _
      _ = 1 := one_pow _

theorem norm_rightShiftQuot_pow_le (k : ℕ) : ‖rightShiftQuot M ^ k‖ ≤ 1 := by
  cases k with
  | zero =>
    rw [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k =>
    calc
      ‖rightShiftQuot M ^ (k + 1)‖ ≤ ‖rightShiftQuot M‖ ^ (k + 1) :=
        norm_pow_le' _ (Nat.succ_pos k)
      _ ≤ 1 ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) (norm_rightShiftQuot_le M) _
      _ = 1 := one_pow _

section CompleteQuotient

variable [CompleteSpace X]

private theorem norm_inverse_one_sub_le {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    (hnorm1 : ‖(1 : R)‖ ≤ 1) {t : R} (ht : ‖t‖ < 1) :
    ‖Ring.inverse (1 - t)‖ ≤ (1 - ‖t‖)⁻¹ := by
  have h1t : IsUnit (1 - t) := isUnit_one_sub_of_norm_lt_one ht
  have hmul : (1 - t) * Ring.inverse (1 - t) = 1 := Ring.mul_inverse_cancel _ h1t
  have heq : Ring.inverse (1 - t) = 1 + t * Ring.inverse (1 - t) := by
    have hsub : Ring.inverse (1 - t) - t * Ring.inverse (1 - t) = 1 := by
      simpa [sub_mul] using hmul
    exact eq_add_of_sub_eq hsub
  have hle : ‖Ring.inverse (1 - t)‖ ≤ 1 + ‖t‖ * ‖Ring.inverse (1 - t)‖ := by
    calc
      ‖Ring.inverse (1 - t)‖ = ‖1 + t * Ring.inverse (1 - t)‖ := congrArg norm heq
      _ ≤ ‖(1 : R)‖ + ‖t * Ring.inverse (1 - t)‖ := norm_add_le _ _
      _ ≤ 1 + ‖t‖ * ‖Ring.inverse (1 - t)‖ := add_le_add hnorm1 (norm_mul_le _ _)
  have hpos : 0 < 1 - ‖t‖ := sub_pos.mpr ht
  rw [← one_div, le_div_iff₀ hpos]
  linarith

/-- For `‖λ‖ > 1`, `λ` lies in `resolventSet ℂ (shiftQuot M)` with Neumann series bound
`‖R(λ, \bar S)‖ ≤ (‖λ‖ - 1)⁻¹`. -/
theorem mem_resolventSet_shiftQuot_of_one_lt {z : ℂ} (hz : 1 < ‖z‖) :
    z ∈ resolventSet ℂ (shiftQuot M) ∧
      ‖resolvent (shiftQuot M) z‖ ≤ (‖z‖ - 1)⁻¹ := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have hlt : ‖z⁻¹ • shiftQuot M‖ < 1 := by
    rw [norm_smul, norm_inv]
    calc
      ‖z‖⁻¹ * ‖shiftQuot M‖ ≤ ‖z‖⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (norm_shiftQuot_le M) (by positivity)
      _ < 1 := by rw [mul_one]; exact inv_lt_one_of_one_lt₀ hz
  have h1 : IsUnit (1 - z⁻¹ • shiftQuot M) := isUnit_one_sub_of_norm_lt_one hlt
  let v := z⁻¹ • Ring.inverse (1 - z⁻¹ • shiftQuot M)
  have hright : (algebraMap ℂ _ z - shiftQuot M) * v = 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    have h2 : z • (1 - z⁻¹ • shiftQuot M) = z • (1 : _ →L[ℂ] _) - shiftQuot M := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hz0, one_smul]
    calc
      (z • (1 : _ →L[ℂ] _) - shiftQuot M) * v
        = (z • (1 - z⁻¹ • shiftQuot M)) * (z⁻¹ • Ring.inverse (1 - z⁻¹ • shiftQuot M)) := by
            rw [h2]
      _ = (z * z⁻¹) • ((1 - z⁻¹ • shiftQuot M) * Ring.inverse (1 - z⁻¹ • shiftQuot M)) := by
            rw [smul_mul_smul_comm]
      _ = 1 := by rw [mul_inv_cancel₀ hz0, Ring.mul_inverse_cancel _ h1, one_smul]
  have hleft : v * (algebraMap ℂ _ z - shiftQuot M) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    have h2 : z • (1 - z⁻¹ • shiftQuot M) = z • (1 : _ →L[ℂ] _) - shiftQuot M := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hz0, one_smul]
    calc
      v * (z • (1 : _ →L[ℂ] _) - shiftQuot M)
        = (z⁻¹ • Ring.inverse (1 - z⁻¹ • shiftQuot M)) * (z • (1 - z⁻¹ • shiftQuot M)) := by
            rw [h2]
      _ = (z⁻¹ * z) • (Ring.inverse (1 - z⁻¹ • shiftQuot M) * (1 - z⁻¹ • shiftQuot M)) := by
            rw [smul_mul_smul_comm]
      _ = 1 := by rw [inv_mul_cancel₀ hz0, Ring.inverse_mul_cancel _ h1, one_smul]
  have hmem : z ∈ resolventSet ℂ (shiftQuot M) :=
    spectrum.mem_resolventSet_of_left_right_inverse hright hleft
  have hres : resolvent (shiftQuot M) z = v := by
    rw [spectrum.resolvent_eq hmem]
    apply Units.inv_eq_of_mul_eq_one_right
    simpa [hmem.unit_spec] using hright
  have hnorm_sum : ‖Ring.inverse (1 - z⁻¹ • shiftQuot M)‖ ≤ (1 - ‖z‖⁻¹)⁻¹ := by
    have hle := norm_inverse_one_sub_le ContinuousLinearMap.norm_id_le hlt
    have hpos : 0 < 1 - ‖z‖⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hz)
    refine hle.trans ?_
    refine inv_anti₀ hpos ?_
    refine sub_le_sub_left ?_ 1
    rw [norm_smul, norm_inv]
    exact mul_le_of_le_one_right (by positivity) (norm_shiftQuot_le M)
  refine ⟨hmem, ?_⟩
  rw [hres]
  change ‖z⁻¹ • Ring.inverse (1 - z⁻¹ • shiftQuot M)‖ ≤ (‖z‖ - 1)⁻¹
  rw [norm_smul, norm_inv]
  calc
    ‖z‖⁻¹ * ‖Ring.inverse (1 - z⁻¹ • shiftQuot M)‖ ≤ ‖z‖⁻¹ * (1 - ‖z‖⁻¹)⁻¹ :=
      mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
    _ = (‖z‖ - 1)⁻¹ := by
      have hne1 : ‖z‖ - 1 ≠ 0 := sub_ne_zero.mpr hz.ne'
      have hne2 : ‖z‖ ≠ 0 := (zero_lt_one.trans hz).ne'
      field_simp

/-- For `‖λ‖ < 1`, `λ` lies in `resolventSet ℂ (shiftQuot M)` with Neumann series bound
`‖R(λ, \bar S)‖ ≤ (1 - ‖λ‖)⁻¹`. -/
theorem mem_resolventSet_shiftQuot_of_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    z ∈ resolventSet ℂ (shiftQuot M) ∧
      ‖resolvent (shiftQuot M) z‖ ≤ (1 - ‖z‖)⁻¹ := by
  have hlt : ‖z • rightShiftQuot M‖ < 1 := by
    rw [norm_smul]
    calc
      ‖z‖ * ‖rightShiftQuot M‖ ≤ ‖z‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_rightShiftQuot_le M) (norm_nonneg z)
      _ < 1 := by rwa [mul_one]
  have hinv_comm : shiftQuot M * rightShiftQuot M = 1 :=
    shiftQuot_comp_rightShiftQuot M
  have hcomm_inv : rightShiftQuot M * shiftQuot M = 1 :=
    rightShiftQuot_comp_shiftQuot M
  have hfactor : z • (1 : _ →L[ℂ] _) - shiftQuot M =
      -(shiftQuot M * (1 - z • rightShiftQuot M)) := by
    rw [mul_sub, mul_one, mul_smul_comm, hinv_comm, neg_sub]
  have h1unit : IsUnit (1 - z • rightShiftQuot M) := isUnit_one_sub_of_norm_lt_one hlt
  let v := -(Ring.inverse (1 - z • rightShiftQuot M) * rightShiftQuot M)
  have hright : (algebraMap ℂ _ z - shiftQuot M) * v = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, hfactor]
    calc
      -(shiftQuot M * (1 - z • rightShiftQuot M)) *
          -(Ring.inverse (1 - z • rightShiftQuot M) * rightShiftQuot M)
        = shiftQuot M * (((1 - z • rightShiftQuot M) *
            Ring.inverse (1 - z • rightShiftQuot M)) * rightShiftQuot M) := by
          simp only [neg_mul_neg, mul_assoc]
      _ = shiftQuot M * (1 * rightShiftQuot M) := by rw [Ring.mul_inverse_cancel _ h1unit]
      _ = 1 := by rw [one_mul, hinv_comm]
  have hleft : v * (algebraMap ℂ _ z - shiftQuot M) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, hfactor]
    calc
      -(Ring.inverse (1 - z • rightShiftQuot M) * rightShiftQuot M) *
          -(shiftQuot M * (1 - z • rightShiftQuot M))
        = Ring.inverse (1 - z • rightShiftQuot M) *
            ((rightShiftQuot M * shiftQuot M) * (1 - z • rightShiftQuot M)) := by
          simp only [neg_mul_neg, mul_assoc]
      _ = Ring.inverse (1 - z • rightShiftQuot M) * (1 - z • rightShiftQuot M) := by
          rw [hcomm_inv, one_mul]
      _ = 1 := Ring.inverse_mul_cancel _ h1unit
  have hmem : z ∈ resolventSet ℂ (shiftQuot M) :=
    spectrum.mem_resolventSet_of_left_right_inverse hright hleft
  have hres : resolvent (shiftQuot M) z = v := by
    rw [spectrum.resolvent_eq hmem]
    apply Units.inv_eq_of_mul_eq_one_right
    simpa [hmem.unit_spec] using hright
  refine ⟨hmem, ?_⟩
  rw [hres]
  change ‖-(Ring.inverse (1 - z • rightShiftQuot M) * rightShiftQuot M)‖ ≤ (1 - ‖z‖)⁻¹
  rw [norm_neg]
  calc
    ‖Ring.inverse (1 - z • rightShiftQuot M) * rightShiftQuot M‖
      ≤ ‖Ring.inverse (1 - z • rightShiftQuot M)‖ * ‖rightShiftQuot M‖ := norm_mul_le _ _
    _ ≤ (1 - ‖z • rightShiftQuot M‖)⁻¹ * 1 :=
      mul_le_mul (norm_inverse_one_sub_le ContinuousLinearMap.norm_id_le hlt)
        (norm_rightShiftQuot_le M) (norm_nonneg _) (by positivity)
    _ ≤ (1 - ‖z‖)⁻¹ := by
      rw [mul_one]
      refine inv_anti₀ (sub_pos.mpr hz) ?_
      refine sub_le_sub_left ?_ 1
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg z) (norm_rightShiftQuot_le M)

/-- The spectrum of `\bar S` is contained in the unit circle `Γ = Metric.sphere (0 : ℂ) 1`. -/
theorem spectrum_shiftQuot_subset_sphere :
    spectrum ℂ (shiftQuot M) ⊆ Metric.sphere (0 : ℂ) 1 := by
  intro z hz
  rw [Metric.mem_sphere, dist_zero_right]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hz (mem_resolventSet_shiftQuot_of_lt_one M hlt).1
  · exact hz (mem_resolventSet_shiftQuot_of_one_lt M hgt).1

/-- Resolvent bound (Eq. (1.2) of `arXiv:0811.0544v1`): for all `|λ| ≠ 1`,
`‖R(λ, \bar S)‖ ≤ |‖λ‖ - 1|⁻¹`. -/
theorem norm_resolvent_shiftQuot_le {z : ℂ} (hz : ‖z‖ ≠ 1) :
    ‖resolvent (shiftQuot M) z‖ ≤ |‖z‖ - 1|⁻¹ := by
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    exact (mem_resolventSet_shiftQuot_of_lt_one M hlt).2
  · rw [abs_of_pos (sub_pos.mpr hgt)]
    exact (mem_resolventSet_shiftQuot_of_one_lt M hgt).2

/-- Resolvent bound applied to a quotient vector `q : ℓ^∞(ℕ, X) ⧸ M`. -/
theorem norm_resolvent_shiftQuot_apply_le {z : ℂ} (hz : ‖z‖ ≠ 1)
    (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) :
    ‖resolvent (shiftQuot M) z q‖ ≤ |‖z‖ - 1|⁻¹ * ‖q‖ :=
  ((resolvent (shiftQuot M) z).le_opNorm q).trans
    (mul_le_mul_of_nonneg_right (norm_resolvent_shiftQuot_le M hz) (norm_nonneg q))

end CompleteQuotient

/-- The operator `\bar B` induced on `ℓ^∞(ℕ, X) ⧸ M` by `B : X →L[ℂ] X`. -/
def liftQuot (B : X →L[ℂ] X) :
    (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) →L[ℂ] (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) :=
  liftQuotHelper M (mapSeqCLM B) (hM.mapCLM_mem B)

@[simp]
theorem liftQuot_mk (B : X →L[ℂ] X) (x : lp (fun _ : ℕ ↦ X) ∞) :
    liftQuot M B (Submodule.Quotient.mk x) = Submodule.Quotient.mk (mapSeqCLM B x) := by
  rw [liftQuot, liftQuotHelper_mk]

theorem norm_liftQuot_le (B : X →L[ℂ] X) : ‖liftQuot M B‖ ≤ ‖B‖ := by
  rw [liftQuot]
  exact (norm_liftQuotHelper_le M _ _).trans (norm_mapSeqCLM_le B)

@[simp]
theorem liftQuot_id :
    liftQuot M (ContinuousLinearMap.id ℂ X) =
      ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) := by
  apply ContinuousLinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [liftQuot_mk, mapSeqCLM_id]
  rfl

@[simp]
theorem liftQuot_one :
    liftQuot M (1 : X →L[ℂ] X) = 1 :=
  liftQuot_id M

theorem liftQuot_comp (A B : X →L[ℂ] X) :
    liftQuot M (A ∘L B) = liftQuot M A ∘L liftQuot M B := by
  apply ContinuousLinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [ContinuousLinearMap.comp_apply, liftQuot_mk, liftQuot_mk, liftQuot_mk, mapSeqCLM_comp,
    ContinuousLinearMap.comp_apply]

theorem liftQuot_sub (A B : X →L[ℂ] X) :
    liftQuot M (A - B) = liftQuot M A - liftQuot M B := by
  apply ContinuousLinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [liftQuot_mk, mapSeqCLM_sub, sub_apply]
  change Submodule.Quotient.mk (mapSeqCLM A x - mapSeqCLM B x) =
    liftQuot M A (Submodule.Quotient.mk x) - liftQuot M B (Submodule.Quotient.mk x)
  rw [Submodule.Quotient.mk_sub, liftQuot_mk, liftQuot_mk]

theorem liftQuot_smul (c : ℂ) (B : X →L[ℂ] X) :
    liftQuot M (c • B) = c • liftQuot M B := by
  apply ContinuousLinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [liftQuot_mk, mapSeqCLM_smul, smul_apply]
  change Submodule.Quotient.mk (c • mapSeqCLM B x) =
    c • liftQuot M B (Submodule.Quotient.mk x)
  rw [Submodule.Quotient.mk_smul, liftQuot_mk]

theorem shiftQuot_comp_liftQuot (B : X →L[ℂ] X) :
    shiftQuot M ∘L liftQuot M B = liftQuot M B ∘L shiftQuot M := by
  apply ContinuousLinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change shiftQuot M (liftQuot M B (Submodule.Quotient.mk x)) =
    liftQuot M B (shiftQuot M (Submodule.Quotient.mk x))
  rw [liftQuot_mk, shiftQuot_mk, shiftQuot_mk, liftQuot_mk]
  have hcomp : shiftOp X (mapSeqCLM B x) = mapSeqCLM B (shiftOp X x) :=
    DFunLike.congr_fun (shiftOp_comp_mapSeqCLM B) x
  rw [hcomp]

/-- For every `B : X →L[ℂ] X`, the resolvent set of `B` is contained in the resolvent set of
`\bar B` on `ℓ^∞(ℕ, X) ⧸ M`. -/
theorem resolventSet_subset_resolventSet_liftQuot (B : X →L[ℂ] X) :
    resolventSet ℂ B ⊆ resolventSet ℂ (liftQuot M B) := by
  intro z hz
  rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one] at hz
  obtain ⟨u, hu⟩ := hz
  have hu' : (u : X →L[ℂ] X) = z • ContinuousLinearMap.id ℂ X - B := hu
  have hu1 : (z • ContinuousLinearMap.id ℂ X - B) * (u⁻¹ : (X →L[ℂ] X)ˣ) = 1 := by
    rw [← hu']; exact u.mul_inv
  have hu2 : (u⁻¹ : (X →L[ℂ] X)ˣ) * (z • ContinuousLinearMap.id ℂ X - B) = 1 := by
    rw [← hu']; exact u.inv_mul
  have hId : (algebraMap ℂ ((lp (fun _ : ℕ ↦ X) ∞ ⧸ M) →L[ℂ]
      (lp (fun _ : ℕ ↦ X) ∞ ⧸ M))) z - liftQuot M B =
      liftQuot M (z • ContinuousLinearMap.id ℂ X - B) := by
    rw [Algebra.algebraMap_eq_smul_one, liftQuot_sub, liftQuot_smul, liftQuot_id]
    rfl
  refine spectrum.mem_resolventSet_of_left_right_inverse (a := liftQuot M B)
    (b := liftQuot M ((u⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X))
    (c := liftQuot M ((u⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X)) ?_ ?_
  · rw [hId, ContinuousLinearMap.mul_def, ← liftQuot_comp]
    change liftQuot M ((z • ContinuousLinearMap.id ℂ X - B) * (u⁻¹ : (X →L[ℂ] X)ˣ)) = 1
    rw [hu1, liftQuot_one]
  · rw [hId, ContinuousLinearMap.mul_def, ← liftQuot_comp]
    change liftQuot M ((u⁻¹ : (X →L[ℂ] X)ˣ) * (z • ContinuousLinearMap.id ℂ X - B)) = 1
    rw [hu2, liftQuot_one]

/-- Spectral inclusion `σ(\bar B) ⊆ σ(B)` on `ℓ^∞(ℕ, X) ⧸ M`. -/
theorem spectrum_liftQuot_subset (B : X →L[ℂ] X) :
    spectrum ℂ (liftQuot M B) ⊆ spectrum ℂ B := by
  intro z hz
  exact fun h ↦ hz (resolventSet_subset_resolventSet_liftQuot M B h)

theorem resolvent_liftQuot_eq_liftQuot_resolvent (B : X →L[ℂ] X) {z : ℂ}
    (hz : z ∈ resolventSet ℂ B) :
    resolvent (liftQuot M B) z = liftQuot M (resolvent B z) := by
  have hz' : z ∈ resolventSet ℂ (liftQuot M B) :=
    resolventSet_subset_resolventSet_liftQuot M B hz
  rw [spectrum.resolvent_eq hz, spectrum.resolvent_eq hz']
  refine Units.inv_eq_of_mul_eq_one_left (a := liftQuot M ((hz.unit⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X))
    (u := hz'.unit) ?_
  have hId : (hz'.unit : (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) →L[ℂ] (lp (fun _ : ℕ ↦ X) ∞ ⧸ M)) =
      liftQuot M (hz.unit : X →L[ℂ] X) := by
    rw [hz'.unit_spec, hz.unit_spec, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, liftQuot_sub, liftQuot_smul, liftQuot_one]
  rw [hId, ContinuousLinearMap.mul_def, ← liftQuot_comp]
  change liftQuot M ((hz.unit⁻¹ : (X →L[ℂ] X)ˣ) * hz.unit : X →L[ℂ] X) = 1
  rw [Units.inv_mul, liftQuot_one]

/-- For `M = c₀(X)`, `X` embeds isometrically into `ℓ^∞(ℕ, X) ⧸ c₀(X)` via constant sequences,
yielding `σ(\bar B) = σ(B)`. -/
theorem spectrum_liftQuot_c0_eq [CompleteSpace X] (B : X →L[ℂ] X) :
    spectrum ℂ (liftQuot (c0Submodule X) B) = spectrum ℂ B := by
  refine Subset.antisymm (spectrum_liftQuot_subset (c0Submodule X) B) ?_
  intro z hz
  by_contra hres
  apply hz
  have hres' : z ∈ resolventSet ℂ (liftQuot (c0Submodule X) B) := not_not.mp hres
  rw [spectrum.mem_resolventSet_iff] at hres' ⊢
  rw [ContinuousLinearMap.isUnit_iff_bijective] at hres' ⊢
  let cseq (v : X) : lp (fun _ : ℕ ↦ X) ∞ :=
    ⟨fun _ ↦ v, memℓp_infty ⟨‖v‖, by rintro _ ⟨_, rfl⟩; rfl⟩⟩
  have hcseq_norm : ∀ v : X,
      ‖Submodule.Quotient.mk (p := c0Submodule X) (cseq v)‖ = ‖v‖ := by
    intro v
    refine le_antisymm ?_ ?_
    · refine (Submodule.Quotient.norm_mk_le _ _).trans ?_
      exact lp.norm_le_of_forall_le (norm_nonneg v) fun _ ↦ le_rfl
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨w, hw, hw_lt⟩ := Submodule.Quotient.norm_mk_lt
        (Submodule.Quotient.mk (p := c0Submodule X) (cseq v)) (half_pos hε)
      have hsub : ∃ u ∈ c0Submodule X, w = cseq v + u := by
        refine ⟨w - cseq v, ?_, by abel⟩
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hw, sub_self]
      obtain ⟨u, hu, rfl⟩ := hsub
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (mem_c0Submodule_iff.mp hu) (ε / 2) (half_pos hε)
      simp only [dist_zero_right] at hN
      have hN' : ‖u N‖ < ε / 2 := hN N le_rfl
      have hnormN : ‖v + u N‖ ≤ ‖cseq v + u‖ := by
        have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (cseq v + u) N
        rw [lp.coeFn_add, Pi.add_apply] at h
        have h0 : (cseq v : ℕ → X) N = v := rfl
        rwa [h0] at h
      have hv_le : ‖v‖ ≤ ‖v + u N‖ + ‖u N‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (v + u N) (u N)
      linarith [hw_lt, hN', hnormN, hv_le]
  set T : X →L[ℂ] X := algebraMap ℂ (X →L[ℂ] X) z - B
  have hTdef : T = z • ContinuousLinearMap.id ℂ X - B := by
    change algebraMap ℂ (X →L[ℂ] X) z - B = z • ContinuousLinearMap.id ℂ X - B
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  have hTbar : algebraMap ℂ ((lp (fun _ : ℕ ↦ X) ∞ ⧸ c0Submodule X) →L[ℂ]
      (lp (fun _ : ℕ ↦ X) ∞ ⧸ c0Submodule X)) z - liftQuot (c0Submodule X) B =
      liftQuot (c0Submodule X) T := by
    rw [hTdef, Algebra.algebraMap_eq_smul_one, liftQuot_sub, liftQuot_smul, liftQuot_id]
    rfl
  rw [hTbar] at hres'
  have hinv_eq : ∃ C > 0, ∀ v : X, ‖v‖ ≤ C * ‖T v‖ := by
    let e := ContinuousLinearEquiv.ofBijective (liftQuot (c0Submodule X) T)
      (LinearMap.ker_eq_bot.mpr hres'.1) (LinearMap.range_eq_top.mpr hres'.2)
    refine ⟨max ‖e.symm.toContinuousLinearMap‖ 1, by positivity, fun v ↦ ?_⟩
    calc
      ‖v‖ = ‖Submodule.Quotient.mk (p := c0Submodule X) (cseq v)‖ := (hcseq_norm v).symm
      _ = ‖e.symm (e (Submodule.Quotient.mk (p := c0Submodule X) (cseq v)))‖ := by
        rw [e.symm_apply_apply]
      _ ≤ ‖e.symm.toContinuousLinearMap‖ *
          ‖liftQuot (c0Submodule X) T (Submodule.Quotient.mk (p := c0Submodule X) (cseq v))‖ :=
        e.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ max ‖e.symm.toContinuousLinearMap‖ 1 *
          ‖Submodule.Quotient.mk (p := c0Submodule X) (cseq (T v))‖ := by
        gcongr
        · exact le_max_left _ _
        · rw [liftQuot_mk]
          have heq : mapSeqCLM T (cseq v) = cseq (T v) := by ext n; simp [cseq]
          rw [heq]
      _ = max ‖e.symm.toContinuousLinearMap‖ 1 * ‖T v‖ := by rw [hcseq_norm (T v)]
  obtain ⟨C, hCpos, hC⟩ := hinv_eq
  have hinj : Function.Injective T := fun u v huv ↦ sub_eq_zero.mp <| by
    have := hC (u - v)
    rw [map_sub, huv, sub_self, norm_zero, mul_zero] at this
    exact norm_eq_zero.mp (le_antisymm this (norm_nonneg _))
  refine ⟨hinj, fun w ↦ ?_⟩
  have hdense : Dense (Set.range T) := by
    intro v
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hq⟩ := hres'.2 (Submodule.Quotient.mk (cseq v))
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hdiff : Submodule.Quotient.mk (p := c0Submodule X) (mapSeqCLM T x - cseq v) = 0 := by
      rw [Submodule.Quotient.mk_sub, ← liftQuot_mk, hq, sub_self]
    rw [Submodule.Quotient.mk_eq_zero, mem_c0Submodule_iff] at hdiff
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiff ε hε
    simp only [dist_zero_right] at hN
    have hN' : ‖v - T (x N)‖ < ε := by
      have h := hN N le_rfl
      rw [lp.coeFn_sub, Pi.sub_apply, mapSeqCLM_apply] at h
      have hsub : (cseq v : ℕ → X) N = v := rfl
      rw [hsub, norm_sub_rev] at h
      exact h
    exact ⟨T (x N), ⟨x N, rfl⟩, by simpa [dist_eq_norm] using hN'⟩
  have hant : AntilipschitzWith ⟨C, hCpos.le⟩ T :=
    ContinuousLinearMap.antilipschitz_of_bound T fun v ↦ hC v
  have hclosed : IsClosed (Set.range T) := by
    have hcl := ContinuousLinearMap.closed_range_of_antilipschitz hant
    have hset : Set.range T = ((T : X →ₗ[ℂ] X).range : Set X) := by
      ext y; simp
    rw [hset, ← closure_eq_iff_isClosed]
    have hcoe := congrArg (fun S : Submodule ℂ X ↦ (S : Set X)) hcl
    simpa [Submodule.topologicalClosure_coe] using hcoe
  have huniv : Set.range T = Set.univ := by
    rw [← hclosed.closure_eq, hdense.closure_eq]
  exact Set.mem_range.mp (huniv ▸ Set.mem_univ w)

end QuotientOperators

section DifferenceEquation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Discrete inhomogeneous difference equation `x (n + 1) = B (x n) + y n` (Eq. (1.1)). -/
def IsDifferenceSol (B : X →L[ℂ] X) (x y : ℕ → X) : Prop :=
  ∀ n : ℕ, x (n + 1) = B (x n) + y n

theorem isDifferenceSol_iff (B : X →L[ℂ] X) (x y : ℕ → X) :
    IsDifferenceSol B x y ↔ ∀ n : ℕ, x (n + 1) = B (x n) + y n :=
  Iff.rfl

theorem shiftOp_eq_mapSeqCLM_add_of_isDifferenceSol (B : X →L[ℂ] X)
    {x y : lp (fun _ : ℕ ↦ X) ∞} (hsol : IsDifferenceSol B x y) :
    shiftOp X x = mapSeqCLM B x + y := by
  ext n
  simp [shiftOp_apply, mapSeqCLM_apply, hsol n]

theorem isDifferenceSol_shift_sub_self (B : X →L[ℂ] X) (x y : lp (fun _ : ℕ ↦ X) ∞)
    (hsol : IsDifferenceSol B x y) :
    IsDifferenceSol B (shiftOp X x - x) (shiftOp X y - y) := by
  intro n
  simp only [Pi.sub_apply, shiftOp_apply]
  rw [hsol (n + 1), hsol n, map_sub]
  abel

end DifferenceEquation

end Papers.arxiv_0811_0544
