module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorit Aharonov, Michael Ben-Or, Fernando G.
   S. L. Brandao, Or Sattath, "The Pursuit of Uniqueness: Extending Valiant-Vazirani Theorem to
   the Probabilistic and Quantum Settings", arXiv:0810.4840, https://arxiv.org/abs/0810.4840,
   DOI: https://doi.org/10.22331/q-2022-03-17-668. Original paper copyright (c) 2008 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0810_4840.HamiltonianHardnessClock
public import Papers.arxiv_0810_4840.HamiltonianHardnessSchedule

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Propagation Quadratic Forms, Positivity, and Local Transition Bridges

Computes the exact nonnegative quadratic forms of `propT1Term`–`propT6Term`, proves positive
semidefiniteness of `evalHProp + evalHWidth`, and establishes the transition step `clkNext`,
step unitary `clkStepEquiv`, and legal-configuration transition bridges.

## Main definitions

- `baseConfigs`, `clkNext`, `clkStepEquiv`, `qubitsCast`.

## Main results

- `re_inner_propT1Term`–`re_inner_propT6Term`, `isPositive_evalHProp_add_evalHWidth`,
  `eq_zero_of_isPositive_re_inner_eq_zero`.
- `t1_updatePair_encode`, `t6_updatePair_encode`, `id_trans_encode`, `isClkLegal_trans_iff`.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Quantum Finset
open scoped BigOperators InnerProductSpace Matrix


section PropQuadraticForm

/-- Base configurations fixing sites `j` and `j + 1` to `stO` (parameterizing all other sites). -/
@[expose] def baseConfigs (n j : ℕ) (hj : j + 1 < n) : Finset (Fin n → Fin 12) :=
  Finset.univ.filter fun s => s ⟨j, by omega⟩ = stO ∧ s ⟨j + 1, hj⟩ = stO

private theorem sum_pair_eq_sum_base {n : ℕ} (j : ℕ) (hj : j + 1 < n) (a b : Fin 12)
    (g : (Fin n → Fin 12) → ℝ) :
    (∑ y : Fin n → Fin 12, if y ⟨j, by omega⟩ = a ∧ y ⟨j + 1, hj⟩ = b then g y else 0) =
    ∑ s ∈ baseConfigs n j hj, g (updatePair j hj s a b) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun y _ => updatePair j hj y stO stO) ?_ ?_ ?_ ?_
  · intro y _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, updatePair_left .., updatePair_right ..⟩
  · intro y₁ hy₁ y₂ hy₂ heq
    rcases (Finset.mem_filter.mp hy₁).2 with ⟨h1a, h1b⟩
    rcases (Finset.mem_filter.mp hy₂).2 with ⟨h2a, h2b⟩
    funext k
    by_cases hk1 : k.val = j
    · have hk : k = ⟨j, by omega⟩ := Fin.ext hk1; rw [hk, h1a, h2a]
    · by_cases hk2 : k.val = j + 1
      · have hk : k = ⟨j + 1, hj⟩ := Fin.ext hk2; rw [hk, h1b, h2b]
      · have := congrFun heq k
        simpa [updatePair_other j hj _ _ _ hk1 hk2] using this
  · intro s hs
    rcases (Finset.mem_filter.mp hs).2 with ⟨hs1, hs2⟩
    refine ⟨updatePair j hj s a b,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, updatePair_left .., updatePair_right ..⟩, ?_⟩
    rw [updatePair_idem]
    exact (congrArg₂ (updatePair j hj s) hs1.symm hs2.symm).trans (updatePair_self j hj s)
  · intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨h1, h2⟩
    rw [updatePair_idem]
    exact congrArg g
      ((congrArg₂ (updatePair j hj y) h1.symm h2.symm).trans (updatePair_self j hj y)).symm

private theorem re_inner_diagProj_base {n : ℕ} (j : ℕ) (hj : j + 1 < n) (w : ℚ)
    (a b : Fin 12) (ψ : Qudits n 12) :
    RCLike.re ⟪ψ, evalTwoSiteEntry j hj (diagProj w a b) ψ⟫_ℂ =
      ∑ s ∈ baseConfigs n j hj, (w : ℝ) * ‖ψ.ofLp (updatePair j hj s a b)‖ ^ 2 := by
  rw [re_inner_evalTwoSiteEntry_diagProj, sum_pair_eq_sum_base j hj a b (fun y => ‖ψ.ofLp y‖ ^ 2),
    Finset.mul_sum]

private theorem re_inner_entry_base {n : ℕ} (j : ℕ) (hj : j + 1 < n)
    (r₁ r₂ c₁ c₂ : Fin 12) (z : QSqrt2I) (ψ : Qudits n 12) :
    RCLike.re ⟪ψ, evalTwoSiteEntry j hj ((r₁, r₂), (c₁, c₂), z) ψ⟫_ℂ =
      ∑ s ∈ baseConfigs n j hj,
        2 * (evalQSqrt2I z * ψ.ofLp (updatePair j hj s c₁ c₂) *
          star (ψ.ofLp (updatePair j hj s r₁ r₂))).re := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    evalTwoSiteEntry_apply, add_mul, Finset.sum_add_distrib, RCLike.re_to_complex,
    Complex.add_re, Complex.re_sum]
  have h1 : (∑ y : Fin n → Fin 12,
        ((if y ⟨j, by omega⟩ = r₁ ∧ y ⟨j + 1, hj⟩ = r₂ then
            evalQSqrt2I z * ψ.ofLp (updatePair j hj y c₁ c₂) else 0) * star (ψ.ofLp y)).re) =
      ∑ s ∈ baseConfigs n j hj,
        (evalQSqrt2I z * ψ.ofLp (updatePair j hj s c₁ c₂) *
          star (ψ.ofLp (updatePair j hj s r₁ r₂))).re := by
    have hite : ∀ y : Fin n → Fin 12,
        ((if y ⟨j, by omega⟩ = r₁ ∧ y ⟨j + 1, hj⟩ = r₂ then
            evalQSqrt2I z * ψ.ofLp (updatePair j hj y c₁ c₂) else 0) * star (ψ.ofLp y)).re =
        if y ⟨j, by omega⟩ = r₁ ∧ y ⟨j + 1, hj⟩ = r₂ then
          (evalQSqrt2I z * ψ.ofLp (updatePair j hj y c₁ c₂) * star (ψ.ofLp y)).re else 0 := by
      intro y; split_ifs <;> simp
    simp_rw [hite]
    rw [sum_pair_eq_sum_base j hj r₁ r₂]
    refine Finset.sum_congr rfl fun s _ => by rw [updatePair_idem]
  have h2 : (∑ y : Fin n → Fin 12,
        ((if y ⟨j, by omega⟩ = c₁ ∧ y ⟨j + 1, hj⟩ = c₂ then
            star (evalQSqrt2I z) * ψ.ofLp (updatePair j hj y r₁ r₂) else 0) *
          star (ψ.ofLp y)).re) =
      ∑ s ∈ baseConfigs n j hj,
        (evalQSqrt2I z * ψ.ofLp (updatePair j hj s c₁ c₂) *
          star (ψ.ofLp (updatePair j hj s r₁ r₂))).re := by
    have hite : ∀ y : Fin n → Fin 12,
        ((if y ⟨j, by omega⟩ = c₁ ∧ y ⟨j + 1, hj⟩ = c₂ then
            star (evalQSqrt2I z) * ψ.ofLp (updatePair j hj y r₁ r₂) else 0) *
          star (ψ.ofLp y)).re =
        if y ⟨j, by omega⟩ = c₁ ∧ y ⟨j + 1, hj⟩ = c₂ then
          (star (evalQSqrt2I z) * ψ.ofLp (updatePair j hj y r₁ r₂) * star (ψ.ofLp y)).re
        else 0 := by
      intro y; split_ifs <;> simp
    simp_rw [hite]
    rw [sum_pair_eq_sum_base j hj c₁ c₂]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [updatePair_idem]
    have hconj : star (evalQSqrt2I z * ψ.ofLp (updatePair j hj s c₁ c₂) *
        star (ψ.ofLp (updatePair j hj s r₁ r₂))) =
        star (evalQSqrt2I z) * ψ.ofLp (updatePair j hj s r₁ r₂) *
          star (ψ.ofLp (updatePair j hj s c₁ c₂)) := by
      simp only [star_mul', star_star]; ring
    rw [← hconj, Complex.star_def, Complex.conj_re]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => by ring

private theorem norm_sq_sub_complex (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a * star b).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
  have h1 : (a * star b).re = a.re * b.re + a.im * b.im := by simp [Complex.mul_re]
  have h2 : (a * (starRingEnd ℂ) b).re = a.re * b.re + a.im * b.im := by simp [Complex.mul_re]
  linarith

private theorem unitary_mulVec_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    ∑ r : ι, ‖∑ c : ι, U r c * v c‖ ^ 2 = ∑ c : ι, ‖v c‖ ^ 2 := by
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
  have hcomp : ∀ x : ℂ, ((‖x‖ ^ 2 : ℝ) : ℂ) = star x * x := fun x => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  suffices h : (∑ r : ι, ((‖∑ c : ι, U r c * v c‖ ^ 2 : ℝ) : ℂ)) =
      ∑ c : ι, ((‖v c‖ ^ 2 : ℝ) : ℂ) by
    exact_mod_cast (congrArg Complex.re h)
  simp_rw [hcomp, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ c₁ : ι, ∑ r : ι, ∑ c₂ : ι, star (U r c₁) * star (v c₁) * (U r c₂ * v c₂)
      = ∑ c₁ : ι, ∑ c₂ : ι, star (v c₁) * (∑ r : ι, star (U r c₁) * U r c₂) * v c₂ := by
          refine Finset.sum_congr rfl fun c₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₂ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ c₁ : ι, ∑ c₂ : ι, star (v c₁) * (if c₁ = c₂ then 1 else 0) * v c₂ := by
          refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
          have hij := congrFun (congrFun hUU c₁) c₂
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hij
          rw [hij]
    _ = ∑ c : ι, star (v c) * v c := by
          refine Finset.sum_congr rfl fun c₁ _ => ?_
          simp [Finset.sum_ite_eq]

private theorem re_ofReal_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem re_inner_propT1Term {n : ℕ} (j : ℕ) (hj : j + 1 < n) (u : Bond2Op) (ψ : Qudits n 12) :
    RCLike.re ⟪ψ, evalTwoSiteTerm j hj (propT1Term u) ψ⟫_ℂ =
      (1 / 2 : ℝ) * ∑ s ∈ baseConfigs n j hj, ∑ r : Bool × Bool,
        ‖(∑ c : Bool × Bool, u.toMatrix r c * ψ.ofLp (updatePair j hj s (stA c.1) (stQ c.2))) -
          ψ.ofLp (updatePair j hj s (stD r.1) (stA r.2))‖ ^ 2 := by
  rw [propT1Term_eq]
  simp only [LinearMap.add_apply, inner_add_right, map_add, boolPairs_eq,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append, evalTwoSiteTerm_eq_sum, List.sum_cons, List.sum_nil,
    add_zero, re_inner_diagProj_base, re_inner_entry_base, evalQSqrt2I_qzScale]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hU := unitary_mulVec_norm_sq u.toMatrix u.toMatrix_mem_unitaryGroup
    (fun c : Bool × Bool => ψ.ofLp (updatePair j hj s (stA c.1) (stQ c.2)))
  simp only [norm_sq_sub_complex, Finset.sum_sub_distrib, Finset.sum_add_distrib, hU,
    Finset.sum_mul, Complex.re_sum, ← Finset.mul_sum]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bond2Op.toMatrix_apply, mul_assoc,
    re_ofReal_mul, Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  ring

theorem re_inner_propT2Term {n : ℕ} (j : ℕ) (hj : j + 1 < n) (ψ : Qudits n 12) :
    RCLike.re ⟪ψ, evalTwoSiteTerm j hj propT2Term ψ⟫_ℂ =
      (1 / 2 : ℝ) * ∑ s ∈ baseConfigs n j hj, ∑ b : Bool,
        ‖ψ.ofLp (updatePair j hj s (stA b) stO) -
          ψ.ofLp (updatePair j hj s (stD b) stE)‖ ^ 2 := by
  rw [propT2Term_eq]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, evalTwoSiteTerm_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, LinearMap.add_apply, inner_add_right, map_add, re_inner_diagProj_base,
    re_inner_entry_base, evalQSqrt2I_qzScale, evalQSqrt2I_qzOne, mul_one]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Fintype.sum_bool, norm_sq_sub_complex, mul_assoc, re_ofReal_mul,
    Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  ring

theorem re_inner_propT3Term {n : ℕ} (j : ℕ) (hj : j + 1 < n) (ψ : Qudits n 12) :
    RCLike.re ⟪ψ, evalTwoSiteTerm j hj propT3Term ψ⟫_ℂ =
      (1 / 2 : ℝ) * ∑ s ∈ baseConfigs n j hj,
        ‖ψ.ofLp (updatePair j hj s stE stO) - ψ.ofLp (updatePair j hj s stL stO)‖ ^ 2 := by
  rw [propT3Term_eq]
  simp only [evalTwoSiteTerm_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, LinearMap.add_apply, inner_add_right, map_add, re_inner_diagProj_base,
    re_inner_entry_base, evalQSqrt2I_qzScale, evalQSqrt2I_qzOne, mul_one]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [norm_sq_sub_complex, mul_assoc, re_ofReal_mul,
    Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  ring

theorem re_inner_propT4Term {n : ℕ} (j : ℕ) (hj : j + 1 < n) (ψ : Qudits n 12) :
    RCLike.re ⟪ψ, evalTwoSiteTerm j hj propT4Term ψ⟫_ℂ =
      (1 / 2 : ℝ) * ∑ s ∈ baseConfigs n j hj, ∑ b : Bool,
        ‖ψ.ofLp (updatePair j hj s (stD b) stL) -
          ψ.ofLp (updatePair j hj s stL (stQ b))‖ ^ 2 := by
  rw [propT4Term_eq]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, evalTwoSiteTerm_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, LinearMap.add_apply, inner_add_right, map_add, re_inner_diagProj_base,
    re_inner_entry_base, evalQSqrt2I_qzScale, evalQSqrt2I_qzOne, mul_one]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Fintype.sum_bool, norm_sq_sub_complex, mul_assoc, re_ofReal_mul,
    Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  ring

theorem re_inner_propT5Term {n : ℕ} (j : ℕ) (hj : j + 1 < n) (ψ : Qudits n 12) :
    RCLike.re ⟪ψ, evalTwoSiteTerm j hj propT5Term ψ⟫_ℂ =
      (1 / 2 : ℝ) * ∑ s ∈ baseConfigs n j hj,
        ‖ψ.ofLp (updatePair j hj s stX stL) - ψ.ofLp (updatePair j hj s stX stW)‖ ^ 2 := by
  rw [propT5Term_eq]
  simp only [evalTwoSiteTerm_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, LinearMap.add_apply, inner_add_right, map_add, re_inner_diagProj_base,
    re_inner_entry_base, evalQSqrt2I_qzScale, evalQSqrt2I_qzOne, mul_one]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [norm_sq_sub_complex, mul_assoc, re_ofReal_mul,
    Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  ring

theorem re_inner_propT6Term {n : ℕ} (j : ℕ) (hj : j + 1 < n) (v : Gate1Op) (ψ : Qudits n 12) :
    RCLike.re ⟪ψ, evalTwoSiteTerm j hj (propT6Term v) ψ⟫_ℂ =
      (1 / 2 : ℝ) * ∑ s ∈ baseConfigs n j hj, ∑ r : Bool,
        ‖(∑ c : Bool, v.toMatrix r c * ψ.ofLp (updatePair j hj s stW (stQ c))) -
          ψ.ofLp (updatePair j hj s stX (stA r))‖ ^ 2 := by
  rw [propT6Term_eq]
  simp only [LinearMap.add_apply, inner_add_right, map_add,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append, evalTwoSiteTerm_eq_sum, List.sum_cons, List.sum_nil,
    add_zero, re_inner_diagProj_base, re_inner_entry_base, evalQSqrt2I_qzScale]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hV := unitary_mulVec_norm_sq v.toMatrix v.toMatrix_mem_unitaryGroup
    (fun c : Bool => ψ.ofLp (updatePair j hj s stW (stQ c)))
  simp only [norm_sq_sub_complex, Finset.sum_sub_distrib, Finset.sum_add_distrib, hV,
    Finset.sum_mul, Complex.re_sum, ← Finset.mul_sum]
  simp only [Fintype.sum_bool, Gate1Op.toMatrix_apply, mul_assoc, re_ofReal_mul,
    Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  ring

theorem re_inner_evalHProp_nonneg (N S : ℕ) (w0 : List Gate1Op) (bd : List Bond2Op)
    (ψ : Qudits (S + N + 2) 12) :
    0 ≤ RCLike.re ⟪evalHProp N S w0 bd ψ, ψ⟫_ℂ := by
  rw [isSymmetric_evalHProp N S w0 bd ψ ψ, evalHProp_eq_sum]
  simp only [LinearMap.sum_apply, inner_sum, map_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [propTerm_eq]
  simp only [evalTwoSiteTerm_append, LinearMap.add_apply, inner_add_right, map_add,
    re_inner_propT1Term, re_inner_propT3Term, re_inner_propT4Term, re_inner_propT5Term]
  have h2 : 0 ≤ RCLike.re ⟪ψ, evalTwoSiteTerm j.val (by omega)
      (if j.val < S + N + 2 - 2 then propT2Term else []) ψ⟫_ℂ := by
    split_ifs
    · rw [re_inner_propT2Term]; positivity
    · simp [evalTwoSiteTerm_eq_sum]
  have h6 : 0 ≤ RCLike.re ⟪ψ, evalTwoSiteTerm j.val (by omega)
      (if 1 ≤ j.val ∧ j.val < S then propT6Term (w0.getD j.val .id) else []) ψ⟫_ℂ := by
    split_ifs
    · rw [re_inner_propT6Term]; positivity
    · simp [evalTwoSiteTerm_eq_sum]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ∑ s ∈ baseConfigs (S + N + 2) j.val (by omega),
      ∑ r : Bool × Bool, ‖(∑ c : Bool × Bool, (bd.getD j.val .id).toMatrix r c *
        ψ.ofLp (updatePair j.val (by omega) s (stA c.1) (stQ c.2))) -
        ψ.ofLp (updatePair j.val (by omega) s (stD r.1) (stA r.2))‖ ^ 2 := by positivity
  have h3 : 0 ≤ (1 / 2 : ℝ) * ∑ s ∈ baseConfigs (S + N + 2) j.val (by omega),
      ‖ψ.ofLp (updatePair j.val (by omega) s stE stO) -
        ψ.ofLp (updatePair j.val (by omega) s stL stO)‖ ^ 2 := by positivity
  have h4 : 0 ≤ (1 / 2 : ℝ) * ∑ s ∈ baseConfigs (S + N + 2) j.val (by omega),
      ∑ b : Bool, ‖ψ.ofLp (updatePair j.val (by omega) s (stD b) stL) -
        ψ.ofLp (updatePair j.val (by omega) s stL (stQ b))‖ ^ 2 := by positivity
  have h5 : 0 ≤ (1 / 2 : ℝ) * ∑ s ∈ baseConfigs (S + N + 2) j.val (by omega),
      ‖ψ.ofLp (updatePair j.val (by omega) s stX stL) -
        ψ.ofLp (updatePair j.val (by omega) s stX stW)‖ ^ 2 := by positivity
  linarith

theorem isPositive_evalHProp_add_evalHWidth (N S : ℕ) (w0 : List Gate1Op) (bd : List Bond2Op) :
    (evalHProp N S w0 bd + evalHWidth N S).IsPositive := by
  refine ⟨(isSymmetric_evalHProp N S w0 bd).add (isSymmetric_evalHWidth N S), fun ψ => ?_⟩
  simp only [LinearMap.add_apply, inner_add_left, map_add]
  have hp := re_inner_evalHProp_nonneg N S w0 bd ψ
  have hw : 0 ≤ RCLike.re ⟪evalHWidth N S ψ, ψ⟫_ℂ := by
    rw [re_inner_evalHWidth]; positivity
  linarith

/-- Symmetric PSD operator kills any vector with zero quadratic form. -/
theorem eq_zero_of_isPositive_re_inner_eq_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {T : V →ₗ[ℂ] V}
    (hpos : T.IsPositive) {v : V} (hv : RCLike.re ⟪T v, v⟫_ℂ = 0) : T v = 0 := by
  let b := hpos.isSymmetric.eigenvectorBasis rfl
  let μ := hpos.isSymmetric.eigenvalues rfl
  have hTb (i : Fin (Module.finrank ℂ V)) : T (b i) = (μ i : ℂ) • b i :=
    hpos.isSymmetric.apply_eigenvectorBasis rfl i
  have hμ_nn (i : Fin (Module.finrank ℂ V)) : 0 ≤ μ i := by
    have h1 := hpos.2 (b i)
    rw [hTb i, inner_smul_left] at h1
    have horth : ⟪b i, b i⟫_ℂ = 1 := by
      rw [orthonormal_iff_ite.mp b.orthonormal i i, ite_eq_left rfl]
    rw [horth, mul_one, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
      RCLike.re_to_complex, Complex.ofReal_re] at h1
    exact h1
  have hv_exp : v = ∑ i, (b.repr v i) • b i := (b.sum_repr v).symm
  have hTv : T v = ∑ i, ((μ i : ℂ) * b.repr v i) • b i := by
    conv_lhs => rw [hv_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hTb i, smul_smul, mul_comm]
  have hsum : ∑ i : Fin (Module.finrank ℂ V), μ i * ‖b.repr v i‖ ^ 2 = 0 := by
    have hinner : ⟪T v, v⟫_ℂ =
        ⟪∑ i, ((μ i : ℂ) * b.repr v i) • b i, ∑ k, (b.repr v k) • b k⟫_ℂ :=
      congrArg₂ (inner ℂ) hTv hv_exp
    rw [← hv, hinner, sum_inner, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right]
      have horth : ⟪b i, b i⟫_ℂ = 1 := by
        rw [orthonormal_iff_ite.mp b.orthonormal i i, ite_eq_left rfl]
      rw [horth, mul_one, starRingEnd_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hsq : b.repr v i * (starRingEnd ℂ) (b.repr v i) = ((‖b.repr v i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hre : ((b.repr v i * ((starRingEnd ℂ) (b.repr v i) * (μ i : ℂ)))).re =
          μ i * ‖b.repr v i‖ ^ 2 := by
        calc (b.repr v i * ((starRingEnd ℂ) (b.repr v i) * (μ i : ℂ))).re
            = (((b.repr v i * (starRingEnd ℂ) (b.repr v i)) * (μ i : ℂ))).re := by ring_nf
          _ = (((‖b.repr v i‖ ^ 2 * μ i : ℝ) : ℂ)).re := by rw [hsq, Complex.ofReal_mul]
          _ = μ i * ‖b.repr v i‖ ^ 2 := by rw [Complex.ofReal_re, mul_comm]
      simpa only [RCLike.re_to_complex, mul_comm, mul_assoc] using hre.symm
    · intro k _ hki
      rw [inner_smul_left, inner_smul_right]
      have horth : ⟪b i, b k⟫_ℂ = 0 := by
        rw [orthonormal_iff_ite.mp b.orthonormal i k, ite_eq_right (Ne.symm hki)]
      simp [horth]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hzero (i : Fin (Module.finrank ℂ V)) : μ i * ‖b.repr v i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hμ_nn k) (sq_nonneg _)).mp hsum i
      (Finset.mem_univ i)
  rw [hTv]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases mul_eq_zero.mp (hzero i) with h1 | h2
  · rw [h1]; simp
  · have h3 : b.repr v i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
    rw [h3]; simp

/-- Single forward transition step on `ClkConfig M` induced by T1–T6. -/
@[expose] def clkNext {M : ℕ} (S : ℕ) (c : ClkConfig M) : Option (ClkConfig M) :=
  match hc : c.h with
  | .A =>
      if hm : 1 ≤ c.m then
        some ⟨c.a, c.k + 1, .A, c.m - 1, c.ha, (fun h => by cases h), (fun h => by cases h),
          by have := c.hbound; omega⟩
      else if hlt : c.a + c.k + 1 < M - 1 then
        some ⟨c.a, c.k + 1, .E, 0, c.ha, (fun h => by cases h), (fun _ => rfl), by omega⟩
      else none
  | .E =>
      some ⟨c.a, c.k, .L, 0, c.ha, (fun h => by cases h), (fun h => by cases h),
        by have := c.hbound; omega⟩
  | .L =>
      if hk : 1 ≤ c.k then
        some ⟨c.a, c.k - 1, .L, c.m + 1, c.ha, (fun h => by cases h), (fun h => by cases h),
          by have := c.hbound; omega⟩
      else
        some ⟨c.a, 0, .W, c.m, c.ha, (fun _ => rfl), (fun h => by cases h),
          by have := c.hbound; omega⟩
  | .W =>
      if hm : 1 ≤ c.m ∧ c.a < S then
        some ⟨c.a + 1, 0, .A, c.m - 1, by omega, (fun h => by cases h), (fun h => by cases h),
          by have := c.hbound; have := c.hW hc; omega⟩
      else none

theorem clkNext_q {M : ℕ} {S : ℕ} {c c' : ClkConfig M} (h : clkNext S c = some c') :
    c'.q = c.q := by
  rcases c with ⟨a, k, hk, m, ha, hW, hE, hb⟩
  unfold clkNext at h
  cases hk
  · dsimp only at h
    split_ifs at h with hm hlt
    · rw [← Option.some.inj h]; rw [ClkConfig.q_eq, ClkConfig.q_eq]; simp; omega
    · rw [← Option.some.inj h]; rw [ClkConfig.q_eq, ClkConfig.q_eq]; simp; omega
  · dsimp only at h
    rw [← Option.some.inj h]; rw [ClkConfig.q_eq, ClkConfig.q_eq]; simp [hE rfl]
  · dsimp only at h
    split_ifs at h with hk1
    · rw [← Option.some.inj h]; rw [ClkConfig.q_eq, ClkConfig.q_eq]; simp; omega
    · rw [← Option.some.inj h]; rw [ClkConfig.q_eq, ClkConfig.q_eq]; simp; omega
  · dsimp only at h
    split_ifs at h with hm
    rw [← Option.some.inj h]; rw [ClkConfig.q_eq, ClkConfig.q_eq]; simp [hW rfl]; omega

/-- `clkNext` on `.A` with `1 ≤ c.m` (T1). -/
theorem clkNext_eq_of_A_pos {M S : ℕ} (c : ClkConfig M) (hh : c.h = .A) (hm : 1 ≤ c.m) :
    clkNext S c = some ⟨c.a, c.k + 1, .A, c.m - 1, c.ha, (fun h => by cases h),
      (fun h => by cases h), by have := c.hbound; omega⟩ := by
  rcases c with ⟨a, k, h, m, ha, hW, hE, hb⟩
  dsimp only at hh hm; subst hh; unfold clkNext; dsimp only; rw [dite_eq_left hm]

/-- `clkNext` on `.A` with `c.m = 0` and room to bounce (T2). -/
theorem clkNext_eq_of_A_zero {M S : ℕ} (c : ClkConfig M) (hh : c.h = .A) (hm0 : c.m = 0)
    (hlt : c.a + c.k + 1 < M - 1) :
    clkNext S c = some ⟨c.a, c.k + 1, .E, 0, c.ha, (fun h => by cases h), (fun _ => rfl),
      by omega⟩ := by
  rcases c with ⟨a, k, h, m, ha, hW, hE, hb⟩
  dsimp only at hh hm0 hlt; subst hh; unfold clkNext; dsimp only
  rw [dite_eq_right (by omega : ¬(1 ≤ m)), dite_eq_left hlt]

/-- `clkNext` returns `none` on `.A` when `m = 0` at the right boundary. -/
theorem clkNext_eq_none_of_A {M S : ℕ} (c : ClkConfig M) (hh : c.h = .A)
    (hm : ¬(1 ≤ c.m)) (hlt : ¬(c.a + c.k + 1 < M - 1)) : clkNext S c = none := by
  rcases c with ⟨a, k, h, m, ha, hW, hE, hb⟩
  dsimp only at hh hm hlt; subst hh; unfold clkNext; dsimp only
  rw [dite_eq_right hm, dite_eq_right hlt]

/-- `clkNext` on `.E` (T3). -/
theorem clkNext_eq_of_E {M S : ℕ} (c : ClkConfig M) (hh : c.h = .E) :
    clkNext S c = some ⟨c.a, c.k, .L, 0, c.ha, (fun h => by cases h), (fun h => by cases h),
      by have := c.hbound; omega⟩ := by
  rcases c with ⟨a, k, h, m, ha, hW, hE, hb⟩
  dsimp only at hh; subst hh; rfl

/-- `clkNext` on `.L` with `1 ≤ c.k` (T4). -/
theorem clkNext_eq_of_L_pos {M S : ℕ} (c : ClkConfig M) (hh : c.h = .L) (hk1 : 1 ≤ c.k) :
    clkNext S c = some ⟨c.a, c.k - 1, .L, c.m + 1, c.ha, (fun h => by cases h),
      (fun h => by cases h), by have := c.hbound; omega⟩ := by
  rcases c with ⟨a, k, h, m, ha, hW, hE, hb⟩
  dsimp only at hh hk1; subst hh; unfold clkNext; dsimp only; rw [dite_eq_left hk1]

/-- `clkNext` on `.L` with `c.k = 0` (T5). -/
theorem clkNext_eq_of_L_zero {M S : ℕ} (c : ClkConfig M) (hh : c.h = .L) (hk0 : c.k = 0) :
    clkNext S c = some ⟨c.a, 0, .W, c.m, c.ha, (fun _ => rfl), (fun h => by cases h),
      by have := c.hbound; omega⟩ := by
  rcases c with ⟨a, k, h, m, ha, hW, hE, hb⟩
  dsimp only at hh hk0; subst hh; unfold clkNext; dsimp only
  rw [dite_eq_right (by omega : ¬(1 ≤ k))]

/-- `clkNext` on `.W` with `1 ≤ c.m` and `c.a < S` (T6). -/
theorem clkNext_eq_of_W_pos {M S : ℕ} (c : ClkConfig M) (hh : c.h = .W)
    (hm : 1 ≤ c.m) (haS : c.a < S) :
    clkNext S c = some ⟨c.a + 1, 0, .A, c.m - 1, by omega, (fun h => by cases h),
      (fun h => by cases h), by have := c.hbound; have := c.hW hh; omega⟩ := by
  rcases c with ⟨a, k, h, m, ha, hW, hE, hb⟩
  dsimp only at hh hm haS; subst hh; unfold clkNext; dsimp only; rw [dite_eq_left ⟨hm, haS⟩]

/-- `clkNext` returns `none` on `.W` when `¬(1 ≤ c.m ∧ c.a < S)`. -/
theorem clkNext_eq_none_of_W {M S : ℕ} (c : ClkConfig M) (hh : c.h = .W)
    (hm : ¬(1 ≤ c.m ∧ c.a < S)) : clkNext S c = none := by
  rcases c with ⟨a, k, h, m, ha, hW, hE, hb⟩
  dsimp only at hh hm; subst hh; unfold clkNext; dsimp only; rw [dite_eq_right hm]

/-- Evaluation of `encodeClkConfig` at the head site `c.a + c.k`. -/
theorem encodeClkConfig_head {M : ℕ} (c : ClkConfig M) (x : Fin c.q → Bool)
    (i : Fin M) (hi : i.val = c.a + c.k) :
    (∀ hA : c.h = .A,
      encodeClkConfig c x i = stA (x ⟨c.k, by rw [ClkConfig.q_eq]; simp [hA]⟩)) ∧
    (c.h = .E → encodeClkConfig c x i = stE) ∧
    (c.h = .L → encodeClkConfig c x i = stL) ∧
    (c.h = .W → encodeClkConfig c x i = stW) := by
  rcases c with ⟨a, k, h, m, ha, hW, hE, hb⟩
  rw [encodeClkConfig_apply]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hi]
  cases h <;> simp

/-- Step unitary `Qubits c.q ≃ₗᵢ[ℂ] Qubits c.q` attached to the unique outgoing step of `c`. -/
@[expose] noncomputable def clkStepEquiv {M : ℕ} (S : ℕ) (w0 : List Gate1Op) (bd : List Bond2Op)
    (c : ClkConfig M) : Qubits c.q ≃ₗᵢ[ℂ] Qubits c.q :=
  match hh : c.h with
  | .A =>
      if hm : 1 ≤ c.m then
        applyBond2 c.q c.k (by rw [ClkConfig.q_eq]; simp [hh]; omega) (bd.getD (c.a + c.k) .id)
      else LinearIsometryEquiv.refl ℂ _
  | .W =>
      if hm : 1 ≤ c.m ∧ c.a < S then
        applyWire c.q 0 (by rw [ClkConfig.q_eq]; simp [hh]; omega) (w0.getD c.a .id)
      else LinearIsometryEquiv.refl ℂ _
  | _ => LinearIsometryEquiv.refl ℂ _

/-- `clkStepEquiv` on `.A` with `1 ≤ c.m` (T1 bond gate). -/
theorem clkStepEquiv_eq_of_A_pos {M S : ℕ} (w0 : List Gate1Op) (bd : List Bond2Op)
    (c : ClkConfig M) (hh : c.h = .A) (hm : 1 ≤ c.m) :
    clkStepEquiv S w0 bd c =
      applyBond2 c.q c.k (by rw [ClkConfig.q_eq]; simp [hh]; omega) (bd.getD (c.a + c.k) .id) := by
  rcases c with ⟨a, k, h, m, ha, hW, hE, hb⟩
  dsimp only at hh hm; subst hh; unfold clkStepEquiv; dsimp only; rw [dite_eq_left hm]

/-- `clkStepEquiv` on `.A` with `c.m = 0` is the identity. -/
theorem clkStepEquiv_eq_of_A_zero {M S : ℕ} (w0 : List Gate1Op) (bd : List Bond2Op)
    (c : ClkConfig M) (hh : c.h = .A) (hm0 : c.m = 0) :
    clkStepEquiv S w0 bd c = LinearIsometryEquiv.refl ℂ _ := by
  rcases c with ⟨a, k, h, m, ha, hW, hE, hb⟩
  dsimp only at hh hm0; subst hh; unfold clkStepEquiv; dsimp only
  rw [dite_eq_right (by omega : ¬(1 ≤ m))]

/-- `clkStepEquiv` on `.E` is the identity. -/
theorem clkStepEquiv_eq_of_E {M S : ℕ} (w0 : List Gate1Op) (bd : List Bond2Op)
    (c : ClkConfig M) (hh : c.h = .E) :
    clkStepEquiv S w0 bd c = LinearIsometryEquiv.refl ℂ _ := by
  rcases c with ⟨a, k, h, m, ha, hW, hE, hb⟩
  dsimp only at hh; subst hh; rfl

/-- `clkStepEquiv` on `.L` is the identity. -/
theorem clkStepEquiv_eq_of_L {M S : ℕ} (w0 : List Gate1Op) (bd : List Bond2Op)
    (c : ClkConfig M) (hh : c.h = .L) :
    clkStepEquiv S w0 bd c = LinearIsometryEquiv.refl ℂ _ := by
  rcases c with ⟨a, k, h, m, ha, hW, hE, hb⟩
  dsimp only at hh; subst hh; rfl

/-- `clkStepEquiv` on `.W` with `1 ≤ c.m` and `c.a < S` (T6 single-qubit gate). -/
theorem clkStepEquiv_eq_of_W_pos {M S : ℕ} (w0 : List Gate1Op) (bd : List Bond2Op)
    (c : ClkConfig M) (hh : c.h = .W) (hm : 1 ≤ c.m) (haS : c.a < S) :
    clkStepEquiv S w0 bd c =
      applyWire c.q 0 (by rw [ClkConfig.q_eq]; simp [hh]; omega) (w0.getD c.a .id) := by
  rcases c with ⟨a, k, h, m, ha, hW, hE, hb⟩
  dsimp only at hh hm haS; subst hh; unfold clkStepEquiv; dsimp only; rw [dite_eq_left ⟨hm, haS⟩]

/-- Cast a `Qubits q₁` vector to `Qubits q₂` along `h : q₁ = q₂`. -/
@[expose] noncomputable def qubitsCast {q₁ q₂ : ℕ} (h : q₁ = q₂) : Qubits q₁ ≃ₗᵢ[ℂ] Qubits q₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Qubits q₁)

theorem qubitsCast_apply {q₁ q₂ : ℕ} (h : q₁ = q₂) (v : Qubits q₁) (x : Fin q₂ → Bool) :
    (qubitsCast h v).ofLp x = v.ofLp (fun i => x ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

/-- Exact bridge between a legal T1 base slice and `encodeClkConfig`. -/
theorem t1_updatePair_encode {M : ℕ} (c : ClkConfig M) (hh : c.h = .A) (hm : 1 ≤ c.m)
    (x : Fin c.q → Bool) :
    let j := c.a + c.k
    have hj : j + 1 < M := by have := c.hbound; omega
    let c' : ClkConfig M := ⟨c.a, c.k + 1, .A, c.m - 1, c.ha, (fun h => by cases h),
      (fun h => by cases h), by have := c.hbound; omega⟩
    have hq : c.q = c'.q := by rw [ClkConfig.q_eq, ClkConfig.q_eq]; simp [c', hh]; omega
    (encodeClkConfig c x ⟨j, by omega⟩ = stA (x ⟨c.k, by rw [ClkConfig.q_eq]; simp [hh]⟩) ∧
     encodeClkConfig c x ⟨j + 1, hj⟩ =
       stQ (x ⟨c.k + 1, by rw [ClkConfig.q_eq]; simp [hh]; omega⟩)) ∧
    (∀ r₁ r₂ : Bool,
      updatePair j hj (encodeClkConfig c x) (stA r₁) (stQ r₂) =
        encodeClkConfig c
          (Function.update (Function.update x ⟨c.k, by rw [ClkConfig.q_eq]; simp [hh]⟩ r₁)
            ⟨c.k + 1, by rw [ClkConfig.q_eq]; simp [hh]; omega⟩ r₂)) ∧
    (∀ r₁ r₂ : Bool,
      updatePair j hj (encodeClkConfig c x) (stD r₁) (stA r₂) =
        encodeClkConfig c'
          (fun i =>
            let i' : Fin c.q := ⟨i.val, by have := i.isLt; omega⟩
            Function.update (Function.update x ⟨c.k, by rw [ClkConfig.q_eq]; simp [hh]⟩ r₁)
              ⟨c.k + 1, by rw [ClkConfig.q_eq]; simp [hh]; omega⟩ r₂ i')) := by
  intro j hj c' hq
  refine ⟨⟨?_, ?_⟩, fun r₁ r₂ => ?_, fun r₁ r₂ => ?_⟩
  · exact (encodeClkConfig_head c x ⟨j, by omega⟩ rfl).1 hh
  · rw [encodeClkConfig_apply]; dsimp only
    rw [dite_eq_right (by dsimp only [j]; omega), dite_eq_right (by dsimp only [j]; omega),
      dite_eq_right (by dsimp only [j]; omega), dite_eq_left (by dsimp only [j]; omega)]
    congr 1; congr 1; apply Fin.ext; simp only [j, hh, ↓reduceIte]; omega
  · funext i
    by_cases hi1 : i.val = j
    · have hi : i = ⟨j, by omega⟩ := Fin.ext hi1; rw [hi, updatePair_left]
      rw [(encodeClkConfig_head c _ ⟨j, by omega⟩ rfl).1 hh]
      congr 1
      have hne : (⟨c.k, by rw [ClkConfig.q_eq]; simp [hh]⟩ : Fin c.q) ≠
          ⟨c.k + 1, by rw [ClkConfig.q_eq]; simp [hh]; omega⟩ := by simp [Fin.ext_iff]
      rw [Function.update_of_ne hne, Function.update_self]
    · by_cases hi2 : i.val = j + 1
      · have hi : i = ⟨j + 1, hj⟩ := Fin.ext hi2; rw [hi, updatePair_right]
        rw [encodeClkConfig_apply]; dsimp only
        rw [dite_eq_right (by dsimp only [j]; omega), dite_eq_right (by dsimp only [j]; omega),
          dite_eq_right (by dsimp only [j]; omega), dite_eq_left (by dsimp only [j]; omega)]
        congr 1
        have hidx : (⟨j + 1 - c.a - (if c.h = .A then 0 else 1), by
            rw [ClkConfig.q_eq]; simp [hh]; omega⟩ : Fin c.q) =
            ⟨c.k + 1, by rw [ClkConfig.q_eq]; simp [hh]; omega⟩ := by
          apply Fin.ext; simp only [j, hh, ↓reduceIte]; omega
        rw [hidx, Function.update_self]
      · rw [updatePair_other j hj _ _ _ hi1 hi2]
        rw [encodeClkConfig_apply, encodeClkConfig_apply]
        by_cases h1 : i.val < c.a
        · rw [dite_eq_left h1, dite_eq_left h1]
        · rw [dite_eq_right h1, dite_eq_right h1]
          by_cases h2 : i.val < c.a + c.k
          · rw [dite_eq_left h2, dite_eq_left h2]
            congr 1
            have hne1 : (⟨i.val - c.a, by rw [ClkConfig.q_eq]; omega⟩ : Fin c.q) ≠
                ⟨c.k + 1, by rw [ClkConfig.q_eq]; simp [hh]; omega⟩ := by simp [Fin.ext_iff]; omega
            have hne2 : (⟨i.val - c.a, by rw [ClkConfig.q_eq]; omega⟩ : Fin c.q) ≠
                ⟨c.k, by rw [ClkConfig.q_eq]; simp [hh]⟩ := by simp [Fin.ext_iff]; omega
            rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
          · rw [dite_eq_right h2, dite_eq_right h2,
              dite_eq_right (show i.val ≠ c.a + c.k from hi1),
              dite_eq_right (show i.val ≠ c.a + c.k from hi1)]
            by_cases h4 : i.val < c.a + c.k + 1 + c.m
            · rw [dite_eq_left h4, dite_eq_left h4]
              congr 1
              have hne1 : (⟨i.val - c.a - (if c.h = .A then 0 else 1), by
                  rw [ClkConfig.q_eq]; simp [hh]; omega⟩ : Fin c.q) ≠
                  ⟨c.k + 1, by rw [ClkConfig.q_eq]; simp [hh]; omega⟩ := by
                simp [Fin.ext_iff, hh]; dsimp only [j] at hi2; omega
              have hne2 : (⟨i.val - c.a - (if c.h = .A then 0 else 1), by
                  rw [ClkConfig.q_eq]; simp [hh]; omega⟩ : Fin c.q) ≠
                  ⟨c.k, by rw [ClkConfig.q_eq]; simp [hh]⟩ := by
                simp [Fin.ext_iff, hh]; dsimp only [j] at hi1; omega
              rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
            · rw [dite_eq_right h4, dite_eq_right h4]
  · funext i
    by_cases hi1 : i.val = j
    · have hi : i = ⟨j, by omega⟩ := Fin.ext hi1; rw [hi, updatePair_left]
      rw [encodeClkConfig_apply]; dsimp only [c']
      rw [dite_eq_right (by dsimp only [j]; omega), dite_eq_left (by dsimp only [j]; omega)]
      congr 1
      have hidx : (⟨j - c.a, by rw [ClkConfig.q_eq]; simp [hh]; dsimp only [j]; omega⟩ : Fin c.q) =
          ⟨c.k, by rw [ClkConfig.q_eq]; simp [hh]⟩ := Fin.ext (by dsimp only [j]; omega)
      have hne : (⟨c.k, by rw [ClkConfig.q_eq]; simp [hh]⟩ : Fin c.q) ≠
          ⟨c.k + 1, by rw [ClkConfig.q_eq]; simp [hh]; omega⟩ := by simp [Fin.ext_iff]
      rw [hidx, Function.update_of_ne hne, Function.update_self]
    · by_cases hi2 : i.val = j + 1
      · have hi : i = ⟨j + 1, hj⟩ := Fin.ext hi2; rw [hi, updatePair_right]
        rw [encodeClkConfig_apply]; dsimp only [c']
        rw [dite_eq_right (by dsimp only [j]; omega), dite_eq_right (by dsimp only [j]; omega),
          dite_eq_left (by dsimp only [j]; omega)]
        congr 1; simp
      · rw [updatePair_other j hj _ _ _ hi1 hi2]
        rw [encodeClkConfig_apply, encodeClkConfig_apply]; dsimp only [c']
        by_cases h1 : i.val < c.a
        · rw [dite_eq_left h1, dite_eq_left h1]
        · rw [dite_eq_right h1, dite_eq_right h1]
          by_cases h2 : i.val < c.a + c.k
          · rw [dite_eq_left h2, dite_eq_left (show i.val < c.a + (c.k + 1) by omega)]
            congr 1
            have hne1 : (⟨i.val - c.a, by rw [ClkConfig.q_eq]; omega⟩ : Fin c.q) ≠
                ⟨c.k + 1, by rw [ClkConfig.q_eq]; simp [hh]; omega⟩ := by simp [Fin.ext_iff]; omega
            have hne2 : (⟨i.val - c.a, by rw [ClkConfig.q_eq]; omega⟩ : Fin c.q) ≠
                ⟨c.k, by rw [ClkConfig.q_eq]; simp [hh]⟩ := by simp [Fin.ext_iff]; omega
            rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
          · have hi1' : i.val ≠ c.a + c.k := hi1
            have hi2' : i.val ≠ c.a + (c.k + 1) := by dsimp only [j] at hi2; omega
            have h2' : ¬(i.val < c.a + (c.k + 1)) := by omega
            rw [dite_eq_right h2, dite_eq_right hi1', dite_eq_right h2', dite_eq_right hi2']
            by_cases h4 : i.val < c.a + c.k + 1 + c.m
            · have h4' : i.val < c.a + (c.k + 1) + 1 + (c.m - 1) := by omega
              rw [dite_eq_left h4, dite_eq_left h4']
              congr 1
              have hne1 : (⟨i.val - c.a - 0, by rw [ClkConfig.q_eq]; simp [hh]; omega⟩ : Fin c.q) ≠
                  ⟨c.k + 1, by rw [ClkConfig.q_eq]; simp [hh]; omega⟩ := by
                simp [Fin.ext_iff]; omega
              have hne2 : (⟨i.val - c.a - 0, by rw [ClkConfig.q_eq]; simp [hh]; omega⟩ : Fin c.q) ≠
                  ⟨c.k, by rw [ClkConfig.q_eq]; simp [hh]⟩ := by simp [Fin.ext_iff]; omega
              simp only [↓reduceIte, hh]
              rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
            · have h4' : ¬(i.val < c.a + (c.k + 1) + 1 + (c.m - 1)) := by omega
              rw [dite_eq_right h4, dite_eq_right h4']

/-- Exact bridge between a legal T6 base slice and `encodeClkConfig`. -/
theorem t6_updatePair_encode {M : ℕ} (c : ClkConfig M) (hh : c.h = .W) (hm : 1 ≤ c.m)
    (x : Fin c.q → Bool) :
    let j := c.a
    have hj : j + 1 < M := by have := c.hbound; have := c.hW hh; omega
    let c' : ClkConfig M := ⟨c.a + 1, 0, .A, c.m - 1, by omega, (fun h => by cases h),
      (fun h => by cases h), by have := c.hbound; have := c.hW hh; omega⟩
    have hq : c.q = c'.q := by rw [ClkConfig.q_eq, ClkConfig.q_eq]; simp [c', hh, c.hW hh]; omega
    (encodeClkConfig c x ⟨j, by omega⟩ = stW ∧
     encodeClkConfig c x ⟨j + 1, hj⟩ = stQ (x ⟨0, by rw [ClkConfig.q_eq]; simp [hh]; omega⟩)) ∧
    (∀ r : Bool,
      updatePair j hj (encodeClkConfig c x) stW (stQ r) =
        encodeClkConfig c (Function.update x ⟨0, by rw [ClkConfig.q_eq]; simp [hh]; omega⟩ r)) ∧
    (∀ r : Bool,
      updatePair j hj (encodeClkConfig c x) stX (stA r) =
        encodeClkConfig c'
          (fun i =>
            Function.update x ⟨0, by rw [ClkConfig.q_eq]; simp [hh]; omega⟩ r
              ⟨i.val, by have := i.isLt; omega⟩))
    := by
  intro j hj c' hq
  have hk0 : c.k = 0 := c.hW hh
  refine ⟨⟨?_, ?_⟩, fun r => ?_, fun r => ?_⟩
  · exact (encodeClkConfig_head c x ⟨j, by omega⟩ (by dsimp only [j]; omega)).2.2.2 hh
  · rw [encodeClkConfig_apply]; dsimp only
    rw [dite_eq_right (by dsimp only [j]; omega), dite_eq_right (by dsimp only [j]; omega),
      dite_eq_right (by dsimp only [j]; omega), dite_eq_left (by dsimp only [j]; omega)]
    congr 1; congr 1; apply Fin.ext; simp only [j, hh, reduceCtorEq, ↓reduceIte]; omega
  · funext i
    by_cases hi1 : i.val = j
    · have hi : i = ⟨j, by omega⟩ := Fin.ext hi1; rw [hi, updatePair_left]
      exact ((encodeClkConfig_head c _ ⟨j, by omega⟩ (by dsimp only [j]; omega)).2.2.2 hh).symm
    · by_cases hi2 : i.val = j + 1
      · have hi : i = ⟨j + 1, hj⟩ := Fin.ext hi2; rw [hi, updatePair_right]
        rw [encodeClkConfig_apply]; dsimp only
        rw [dite_eq_right (by dsimp only [j]; omega), dite_eq_right (by dsimp only [j]; omega),
          dite_eq_right (by dsimp only [j]; omega), dite_eq_left (by dsimp only [j]; omega)]
        congr 1
        have hidx : (⟨j + 1 - c.a - (if c.h = .A then 0 else 1), by
            rw [ClkConfig.q_eq]; simp [hh]; omega⟩ : Fin c.q) =
            ⟨0, by rw [ClkConfig.q_eq]; simp [hh]; omega⟩ := by
          apply Fin.ext; simp only [j, hh, reduceCtorEq, ↓reduceIte]; omega
        rw [hidx, Function.update_self]
      · rw [updatePair_other j hj _ _ _ hi1 hi2]
        rw [encodeClkConfig_apply, encodeClkConfig_apply]
        by_cases h1 : i.val < c.a
        · rw [dite_eq_left h1, dite_eq_left h1]
        · have h2 : ¬(i.val < c.a + c.k) := by omega
          have h3 : i.val ≠ c.a + c.k := by dsimp only [j] at hi1; omega
          rw [dite_eq_right h1, dite_eq_right h1, dite_eq_right h2, dite_eq_right h2,
            dite_eq_right h3, dite_eq_right h3]
          by_cases h4 : i.val < c.a + c.k + 1 + c.m
          · rw [dite_eq_left h4, dite_eq_left h4]
            congr 1
            have hne : (⟨i.val - c.a - (if c.h = .A then 0 else 1), by
                rw [ClkConfig.q_eq]; simp [hh]; omega⟩ : Fin c.q) ≠
                ⟨0, by rw [ClkConfig.q_eq]; simp [hh]; omega⟩ := by
              simp [Fin.ext_iff, hh]; dsimp only [j] at hi1 hi2; omega
            rw [Function.update_of_ne hne]
          · rw [dite_eq_right h4, dite_eq_right h4]
  · funext i
    by_cases hi1 : i.val = j
    · have hi : i = ⟨j, by omega⟩ := Fin.ext hi1; rw [hi, updatePair_left]
      rw [encodeClkConfig_apply]; dsimp only [c']; rw [dite_eq_left (by dsimp only [j]; omega)]
    · by_cases hi2 : i.val = j + 1
      · have hi : i = ⟨j + 1, hj⟩ := Fin.ext hi2; rw [hi, updatePair_right]
        rw [encodeClkConfig_apply]; dsimp only [c']
        rw [dite_eq_right (show ¬(j + 1 < c.a + 1) by dsimp only [j]; omega),
          dite_eq_right (show ¬(j + 1 < c.a + 1 + 0) by dsimp only [j]; omega),
          dite_eq_left (show j + 1 = c.a + 1 + 0 from rfl)]
        congr 1
      · rw [updatePair_other j hj _ _ _ hi1 hi2]
        rw [encodeClkConfig_apply, encodeClkConfig_apply]; dsimp only [c']
        by_cases h1 : i.val < c.a
        · rw [dite_eq_left h1, dite_eq_left (show i.val < c.a + 1 by omega)]
        · have h1' : ¬(i.val < c.a + 1) := by dsimp only [j] at hi1; omega
          have h2 : ¬(i.val < c.a + c.k) := by omega
          have h3 : i.val ≠ c.a + c.k := by dsimp only [j] at hi1; omega
          have h2' : ¬(i.val < c.a + 1 + 0) := by dsimp only [j] at hi1; omega
          have h3' : i.val ≠ c.a + 1 + 0 := by dsimp only [j] at hi2; omega
          rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3,
            dite_eq_right h1', dite_eq_right h2', dite_eq_right h3']
          by_cases h4 : i.val < c.a + c.k + 1 + c.m
          · have h4' : i.val < c.a + 1 + 0 + 1 + (c.m - 1) := by omega
            rw [dite_eq_left h4, dite_eq_left h4']
            congr 1
            have hidx : (⟨i.val - (c.a + 1) - 0,
                  by rw [ClkConfig.q_eq]; simp [hh]; omega⟩ : Fin c.q) =
                ⟨i.val - c.a - (if c.h = .A then 0 else 1), by
                  rw [ClkConfig.q_eq]; simp [hh]; omega⟩ := by
              apply Fin.ext; simp only [hh, reduceCtorEq, ↓reduceIte]; omega
            have hne : (⟨i.val - (c.a + 1) - 0,
                  by rw [ClkConfig.q_eq]; simp [hh]; omega⟩ : Fin c.q) ≠
                ⟨0, by rw [ClkConfig.q_eq]; simp [hh]; omega⟩ := by
              simp [Fin.ext_iff]; dsimp only [j] at hi1 hi2; omega
            simp only [↓reduceIte]; rw [Function.update_of_ne hne, hidx]
          · have h4' : ¬(i.val < c.a + 1 + 0 + 1 + (c.m - 1)) := by omega
            rw [dite_eq_right h4, dite_eq_right h4']

/-- Exact bridge for identity transitions T2, T3, T4, T5. -/
theorem id_trans_encode {M : ℕ} {S : ℕ} (c c' : ClkConfig M)
    (hnext : clkNext S c = some c') (hnot1 : ¬(c.h = .A ∧ 1 ≤ c.m)) (hnot6 : c.h ≠ .W)
    (x : Fin c.q → Bool) :
    let hq : c.q = c'.q := (clkNext_q hnext).symm
    let x' : Fin c'.q → Bool := fun i => x ⟨i.val, by have := i.isLt; omega⟩
    (∀ hA : c.h = .A, c.m = 0 →
      let j := c.a + c.k
      have hj : j + 1 < M := by have := c.hbound; omega
      encodeClkConfig c x ⟨j, by omega⟩ = stA (x ⟨c.k, by rw [ClkConfig.q_eq]; simp [hA]⟩) ∧
      encodeClkConfig c x ⟨j + 1, hj⟩ = stO ∧
      updatePair j hj (encodeClkConfig c x)
          (stD (x ⟨c.k, by rw [ClkConfig.q_eq]; simp [hA]⟩)) stE =
        encodeClkConfig c' x') ∧
    (c.h = .E →
      let j := c.a + c.k
      have hj : j + 1 < M := by have := c.hbound; omega
      encodeClkConfig c x ⟨j, by omega⟩ = stE ∧
      encodeClkConfig c x ⟨j + 1, hj⟩ = stO ∧
      updatePair j hj (encodeClkConfig c x) stL stO = encodeClkConfig c' x') ∧
    (c.h = .L → ∀ hk1 : 1 ≤ c.k,
      let j := c.a + c.k - 1
      have hj : j + 1 < M := by have := c.hbound; omega
      encodeClkConfig c x ⟨j, by omega⟩ = stD (x ⟨c.k - 1, by rw [ClkConfig.q_eq]; omega⟩) ∧
      encodeClkConfig c x ⟨j + 1, hj⟩ = stL ∧
      updatePair j hj (encodeClkConfig c x) stL
          (stQ (x ⟨c.k - 1, by rw [ClkConfig.q_eq]; omega⟩)) =
        encodeClkConfig c' x') ∧
    (c.h = .L → c.k = 0 →
      let j := c.a - 1
      have hj : j + 1 < M := by have := c.ha; have := c.hbound; omega
      encodeClkConfig c x ⟨j, by omega⟩ = stX ∧
      encodeClkConfig c x ⟨j + 1, hj⟩ = stL ∧
      updatePair j hj (encodeClkConfig c x) stX stW = encodeClkConfig c' x') := by
  intro hq x'
  have hnext_A (hA : c.h = .A) (hm0 : c.m = 0) :
      c'.a = c.a ∧ c'.k = c.k + 1 ∧ c'.h = .E ∧ c'.m = 0 := by
    rcases c with ⟨a, k, h, m, ha, hW, hE, hb⟩; dsimp only at hA hm0; subst hA
    unfold clkNext at hnext; dsimp only at hnext
    rw [dite_eq_right (by omega : ¬(1 ≤ m))] at hnext
    split_ifs at hnext with hlt
    rw [← Option.some.inj hnext]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hnext_E (hE : c.h = .E) :
      c'.a = c.a ∧ c'.k = c.k ∧ c'.h = .L ∧ c'.m = 0 := by
    rcases c with ⟨a, k, h, m, ha, hW, hE', hb⟩; dsimp only at hE; subst hE
    unfold clkNext at hnext; dsimp only at hnext
    rw [← Option.some.inj hnext]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hnext_L1 (hL : c.h = .L) (hk1 : 1 ≤ c.k) :
      c'.a = c.a ∧ c'.k = c.k - 1 ∧ c'.h = .L ∧ c'.m = c.m + 1 := by
    rcases c with ⟨a, k, h, m, ha, hW, hE, hb⟩; dsimp only at hL hk1; subst hL
    unfold clkNext at hnext; dsimp only at hnext; rw [dite_eq_left hk1] at hnext
    rw [← Option.some.inj hnext]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hnext_L0 (hL : c.h = .L) (hk0 : c.k = 0) :
      c'.a = c.a ∧ c'.k = 0 ∧ c'.h = .W ∧ c'.m = c.m := by
    rcases c with ⟨a, k, h, m, ha, hW, hE, hb⟩; dsimp only at hL hk0; subst hL
    unfold clkNext at hnext; dsimp only at hnext; rw [dite_eq_right (by omega : ¬(1 ≤ k))] at hnext
    rw [← Option.some.inj hnext]; exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨fun hA hm0 => ?_, fun hE => ?_, fun hL hk1 => ?_, fun hL hk0 => ?_⟩
  · obtain ⟨hca, hck, hch, hcm⟩ := hnext_A hA hm0
    refine ⟨(encodeClkConfig_head c x ⟨c.a + c.k, by have := c.hbound; omega⟩ rfl).1 hA, ?_, ?_⟩
    · rw [encodeClkConfig_apply]; dsimp only
      rw [dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega)]
    · funext i; by_cases hi1 : i.val = c.a + c.k
      · have hi : i = ⟨c.a + c.k, by have := c.hbound; omega⟩ := Fin.ext hi1
        rw [hi, updatePair_left, encodeClkConfig_apply]; dsimp only
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        congr 1; simp only [x']; congr 1; apply Fin.ext; dsimp only; omega
      · by_cases hi2 : i.val = c.a + c.k + 1
        · have hi : i = ⟨c.a + c.k + 1, by have := c.hbound; omega⟩ := Fin.ext hi2
          rw [hi, updatePair_right]
          exact ((encodeClkConfig_head c' x' ⟨c.a + c.k + 1, by have := c.hbound; omega⟩
            (by dsimp only; omega)).2.1 hch).symm
        · rw [updatePair_other _ _ _ _ _ hi1 hi2, encodeClkConfig_apply, encodeClkConfig_apply]
          by_cases h1 : i.val < c.a
          · rw [dite_eq_left h1, dite_eq_left (show i.val < c'.a by omega)]
          · have h1' : ¬(i.val < c'.a) := by omega
            rw [dite_eq_right h1, dite_eq_right h1']
            by_cases h2 : i.val < c.a + c.k
            · rw [dite_eq_left h2, dite_eq_left (show i.val < c'.a + c'.k by omega)]
              congr 1; simp only [x']; congr 1; apply Fin.ext; dsimp only; omega
            · have h2' : ¬(i.val < c'.a + c'.k) := by omega
              have h3' : i.val ≠ c'.a + c'.k := by omega
              have h4 : ¬(i.val < c.a + c.k + 1 + c.m) := by omega
              have h4' : ¬(i.val < c'.a + c'.k + 1 + c'.m) := by omega
              rw [dite_eq_right h2, dite_eq_right hi1, dite_eq_right h4,
                dite_eq_right h2', dite_eq_right h3', dite_eq_right h4']
  · obtain ⟨hca, hck, hch, hcm⟩ := hnext_E hE
    have hm0 := c.hE hE
    refine ⟨(encodeClkConfig_head c x ⟨c.a + c.k, by have := c.hbound; omega⟩ rfl).2.1 hE, ?_, ?_⟩
    · rw [encodeClkConfig_apply]; dsimp only
      rw [dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega)]
    · funext i; by_cases hi1 : i.val = c.a + c.k
      · have hi : i = ⟨c.a + c.k, by have := c.hbound; omega⟩ := Fin.ext hi1
        rw [hi, updatePair_left]
        exact ((encodeClkConfig_head c' x' ⟨c.a + c.k, by have := c.hbound; omega⟩
          (by dsimp only; omega)).2.2.1 hch).symm
      · by_cases hi2 : i.val = c.a + c.k + 1
        · have hi : i = ⟨c.a + c.k + 1, by have := c.hbound; omega⟩ := Fin.ext hi2
          rw [hi, updatePair_right, encodeClkConfig_apply]; dsimp only
          rw [dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_right (by omega)]
        · rw [updatePair_other _ _ _ _ _ hi1 hi2, encodeClkConfig_apply, encodeClkConfig_apply]
          by_cases h1 : i.val < c.a
          · rw [dite_eq_left h1, dite_eq_left (show i.val < c'.a by omega)]
          · have h1' : ¬(i.val < c'.a) := by omega
            rw [dite_eq_right h1, dite_eq_right h1']
            by_cases h2 : i.val < c.a + c.k
            · rw [dite_eq_left h2, dite_eq_left (show i.val < c'.a + c'.k by omega)]
              congr 1; simp only [x']; congr 1; apply Fin.ext; dsimp only; omega
            · have h2' : ¬(i.val < c'.a + c'.k) := by omega
              have h3' : i.val ≠ c'.a + c'.k := by omega
              have h4 : ¬(i.val < c.a + c.k + 1 + c.m) := by omega
              have h4' : ¬(i.val < c'.a + c'.k + 1 + c'.m) := by omega
              rw [dite_eq_right h2, dite_eq_right hi1, dite_eq_right h4,
                dite_eq_right h2', dite_eq_right h3', dite_eq_right h4']
  · obtain ⟨hca, hck, hch, hcm⟩ := hnext_L1 hL hk1
    refine ⟨?_, (encodeClkConfig_head c x ⟨c.a + c.k - 1 + 1, by have := c.hbound; omega⟩
        (by dsimp only; omega)).2.2.1 hL, ?_⟩
    · rw [encodeClkConfig_apply]; dsimp only
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; congr 1; apply Fin.ext; dsimp only; omega
    · funext i; by_cases hi1 : i.val = c.a + c.k - 1
      · have hi : i = ⟨c.a + c.k - 1, by have := c.hbound; omega⟩ := Fin.ext hi1
        rw [hi, updatePair_left]
        exact ((encodeClkConfig_head c' x' ⟨c.a + c.k - 1, by have := c.hbound; omega⟩
          (by dsimp only; omega)).2.2.1 hch).symm
      · by_cases hi2 : i.val = c.a + c.k - 1 + 1
        · have hi : i = ⟨c.a + c.k - 1 + 1, by have := c.hbound; omega⟩ := Fin.ext hi2
          rw [hi, updatePair_right, encodeClkConfig_apply]; dsimp only
          rw [dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_left (by omega)]
          congr 1; simp only [x']; congr 1; apply Fin.ext; simp only [hch, reduceCtorEq, ↓reduceIte]
          omega
        · rw [updatePair_other _ _ _ _ _ hi1 hi2, encodeClkConfig_apply, encodeClkConfig_apply]
          by_cases h1 : i.val < c.a
          · rw [dite_eq_left h1, dite_eq_left (show i.val < c'.a by omega)]
          · have h1' : ¬(i.val < c'.a) := by omega
            rw [dite_eq_right h1, dite_eq_right h1']
            by_cases h2 : i.val < c.a + c.k - 1
            · rw [dite_eq_left (show i.val < c.a + c.k by omega),
                dite_eq_left (show i.val < c'.a + c'.k by omega)]
              congr 1; simp only [x']; congr 1; apply Fin.ext; dsimp only; omega
            · have h2c : ¬(i.val < c.a + c.k) := by omega
              have h3c : i.val ≠ c.a + c.k := by omega
              have h2' : ¬(i.val < c'.a + c'.k) := by omega
              have h3' : i.val ≠ c'.a + c'.k := by omega
              rw [dite_eq_right h2c, dite_eq_right h3c, dite_eq_right h2', dite_eq_right h3']
              by_cases h4 : i.val < c.a + c.k + 1 + c.m
              · have h4' : i.val < c'.a + c'.k + 1 + c'.m := by omega
                rw [dite_eq_left h4, dite_eq_left h4']
                congr 1; simp only [x']; congr 1; apply Fin.ext
                simp only [hL, hch, reduceCtorEq, ↓reduceIte]; omega
              · have h4' : ¬(i.val < c'.a + c'.k + 1 + c'.m) := by omega
                rw [dite_eq_right h4, dite_eq_right h4']
  · obtain ⟨hca, hck, hch, hcm⟩ := hnext_L0 hL hk0
    have ha := c.ha
    refine ⟨?_, (encodeClkConfig_head c x ⟨c.a - 1 + 1, by have := c.hbound; omega⟩
        (by dsimp only; omega)).2.2.1 hL, ?_⟩
    · rw [encodeClkConfig_apply]; dsimp only; rw [dite_eq_left (by omega)]
    · funext i; by_cases hi1 : i.val = c.a - 1
      · have hi : i = ⟨c.a - 1, by have := c.hbound; omega⟩ := Fin.ext hi1
        rw [hi, updatePair_left, encodeClkConfig_apply]; dsimp only; rw [dite_eq_left (by omega)]
      · by_cases hi2 : i.val = c.a - 1 + 1
        · have hi : i = ⟨c.a - 1 + 1, by have := c.hbound; omega⟩ := Fin.ext hi2
          rw [hi, updatePair_right]
          exact ((encodeClkConfig_head c' x' ⟨c.a - 1 + 1, by have := c.hbound; omega⟩
            (by dsimp only; omega)).2.2.2 hch).symm
        · rw [updatePair_other _ _ _ _ _ hi1 hi2, encodeClkConfig_apply, encodeClkConfig_apply]
          by_cases h1 : i.val < c.a
          · rw [dite_eq_left h1, dite_eq_left (show i.val < c'.a by omega)]
          · have h1' : ¬(i.val < c'.a) := by omega
            have h2c : ¬(i.val < c.a + c.k) := by omega
            have h3c : i.val ≠ c.a + c.k := by omega
            have h2' : ¬(i.val < c'.a + c'.k) := by omega
            have h3' : i.val ≠ c'.a + c'.k := by omega
            rw [dite_eq_right h1, dite_eq_right h2c, dite_eq_right h3c,
              dite_eq_right h1', dite_eq_right h2', dite_eq_right h3']
            by_cases h4 : i.val < c.a + c.k + 1 + c.m
            · have h4' : i.val < c'.a + c'.k + 1 + c'.m := by omega
              rw [dite_eq_left h4, dite_eq_left h4']
              congr 1; simp only [x']; congr 1; apply Fin.ext
              simp only [hL, hch, reduceCtorEq, ↓reduceIte]; omega
            · have h4' : ¬(i.val < c'.a + c'.k + 1 + c'.m) := by omega
              rw [dite_eq_right h4, dite_eq_right h4']

/-- Legal-preservation of every transition T1–T6 on both sides (so illegal base slices vanish
identically on `clkKernelSubspace N S`). -/
theorem isClkLegal_trans_iff {M : ℕ} (j : ℕ) (hj : j + 1 < M)
    (s : Fin M → Fin 12) (a₁ b₁ a₂ b₂ : Fin 12)
    (h1 : shapeAllowed (shapeOf a₁) (shapeOf b₁) = true)
    (h2 : shapeAllowed (shapeOf a₂) (shapeOf b₂) = true)
    (hdum : a₁ ≠ stDum ∧ b₁ ≠ stDum ∧ a₂ ≠ stDum ∧ b₂ ≠ stDum)
    (hleft : ∀ x : Fin 12, shapeAllowed (shapeOf x) (shapeOf a₁) =
      shapeAllowed (shapeOf x) (shapeOf a₂))
    (hright : ∀ x : Fin 12, shapeAllowed (shapeOf b₁) (shapeOf x) =
      shapeAllowed (shapeOf b₂) (shapeOf x))
    (h0 : j = 0 → ((a₁ == stX) = (a₂ == stX)))
    (hlast : j = M - 2 → ((b₁ == stO) = (b₂ == stO))) :
    IsClkLegal M (updatePair j hj s a₁ b₁) ↔ IsClkLegal M (updatePair j hj s a₂ b₂) := by
  have hbne (u : Fin 12) (hu : u ≠ stDum) : (u != stDum) = true := bne_iff_ne.mpr hu
  have heq (k : Fin (M - 1)) :
      clkBondAllowed M k.val
        (updatePair j hj s a₁ b₁ ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le M 1)⟩)
        (updatePair j hj s a₁ b₁ ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩) =
      clkBondAllowed M k.val
        (updatePair j hj s a₂ b₂ ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le M 1)⟩)
        (updatePair j hj s a₂ b₂ ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩) := by
    set i0 : Fin M := ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le M 1)⟩
    set i1 : Fin M := ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩
    by_cases hk : k.val = j
    · have hk1 : i0 = ⟨j, by omega⟩ := Fin.ext hk
      have hk2 : i1 = ⟨j + 1, hj⟩ := Fin.ext (by dsimp only [i1]; omega)
      rw [hk1, hk2, updatePair_left, updatePair_right, updatePair_left, updatePair_right]
      rw [clkBondAllowed_eq, clkBondAllowed_eq]
      rw [hbne _ hdum.1, hbne _ hdum.2.1, hbne _ hdum.2.2.1, hbne _ hdum.2.2.2, h1, h2]
      have h0' : (if (k.val == 0) = true then a₁ == stX else true) =
          (if (k.val == 0) = true then a₂ == stX else true) := by
        by_cases hz : k.val = 0
        · simp [hz, h0 (by omega)]
        · simp [hz]
      have hl' : (if (k.val == M - 2) = true then b₁ == stO else true) =
          (if (k.val == M - 2) = true then b₂ == stO else true) := by
        by_cases hl : k.val = M - 2
        · simp [hl, hlast (by omega)]
        · simp [hl]
      rw [h0', hl']
    · by_cases hkl : k.val + 1 = j
      · have hi0_1 : i0.val ≠ j := hk
        have hi0_2 : i0.val ≠ j + 1 := by dsimp only [i0]; omega
        have hk2 : i1 = ⟨j, by omega⟩ := Fin.ext hkl
        rw [updatePair_other (k := i0) j hj s a₁ b₁ hi0_1 hi0_2,
          updatePair_other (k := i0) j hj s a₂ b₂ hi0_1 hi0_2,
          hk2, updatePair_left, updatePair_left]
        rw [clkBondAllowed_eq, clkBondAllowed_eq]
        have hkl_ne : (k.val == M - 2) = false := by simp; omega
        rw [hbne _ hdum.1, hbne _ hdum.2.2.1, hkl_ne, hleft]
        simp only [Bool.false_eq_true, ↓reduceIte]
      · by_cases hkr : k.val = j + 1
        · have hk1 : i0 = ⟨j + 1, hj⟩ := Fin.ext hkr
          have hi1_1 : i1.val ≠ j := by dsimp only [i1]; omega
          have hi1_2 : i1.val ≠ j + 1 := by dsimp only [i1]; omega
          rw [hk1, updatePair_right, updatePair_right,
            updatePair_other (k := i1) j hj s a₁ b₁ hi1_1 hi1_2,
            updatePair_other (k := i1) j hj s a₂ b₂ hi1_1 hi1_2]
          rw [clkBondAllowed_eq, clkBondAllowed_eq]
          have hkr_ne : (k.val == 0) = false := by simp; omega
          rw [hbne _ hdum.2.1, hbne _ hdum.2.2.2, hkr_ne, hright]
          simp only [Bool.false_eq_true, ↓reduceIte]
        · have hi0_1 : i0.val ≠ j := hk
          have hi0_2 : i0.val ≠ j + 1 := hkr
          have hi1_1 : i1.val ≠ j := hkl
          have hi1_2 : i1.val ≠ j + 1 := by dsimp only [i1]; omega
          rw [updatePair_other (k := i0) j hj s a₁ b₁ hi0_1 hi0_2,
            updatePair_other (k := i1) j hj s a₁ b₁ hi1_1 hi1_2,
            updatePair_other (k := i0) j hj s a₂ b₂ hi0_1 hi0_2,
            updatePair_other (k := i1) j hj s a₂ b₂ hi1_1 hi1_2]
  rw [isClkLegal_iff, isClkLegal_iff]
  exact forall_congr' fun k => by rw [heq k]

/-- Bijection reindexing a sum over legal `(j, s)` base slices (for a fixed pair `(a₀, b₀)`) into a
sum over the corresponding filtered `(c, y)` clock configurations. -/
theorem sum_sigma_legalBase_eq {N S : ℕ}
    (J : Finset (Fin (S + N + 1))) (a₀ b₀ : Fin 12)
    (T : Finset (Σ c : ClkConfig (S + N + 2), Fin c.q → Bool))
    (f : (Σ _ : Fin (S + N + 1), (Fin (S + N + 2) → Fin 12)) → ℝ)
    (g : (Σ c : ClkConfig (S + N + 2), Fin c.q → Bool) → ℝ)
    (hmap : ∀ (j : Fin (S + N + 1)) (s : Fin (S + N + 2) → Fin 12)
      (c : ClkConfig (S + N + 2)) (y : Fin c.q → Bool),
      j ∈ J →
      encodeClkConfig c y = updatePair j.val (Nat.succ_lt_succ j.isLt) s a₀ b₀ → ⟨c, y⟩ ∈ T)
    (hinj : ∀ (j₁ j₂ : Fin (S + N + 1)) (s₁ s₂ : Fin (S + N + 2) → Fin 12)
      (c : ClkConfig (S + N + 2)) (y : Fin c.q → Bool),
      j₁ ∈ J → j₂ ∈ J →
      encodeClkConfig c y = updatePair j₁.val (Nat.succ_lt_succ j₁.isLt) s₁ a₀ b₀ →
      encodeClkConfig c y = updatePair j₂.val (Nat.succ_lt_succ j₂.isLt) s₂ a₀ b₀ → j₁ = j₂)
    (hsurj : ∀ (c : ClkConfig (S + N + 2)) (y : Fin c.q → Bool), ⟨c, y⟩ ∈ T →
      ∃ j : Fin (S + N + 1), j ∈ J ∧
        encodeClkConfig c y ⟨j.val, by omega⟩ = a₀ ∧
        encodeClkConfig c y ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = b₀)
    (hval : ∀ (j : Fin (S + N + 1)) (s : Fin (S + N + 2) → Fin 12)
      (c : ClkConfig (S + N + 2)) (y : Fin c.q → Bool),
      j ∈ J →
      encodeClkConfig c y = updatePair j.val (Nat.succ_lt_succ j.isLt) s a₀ b₀ →
      f ⟨j, s⟩ = g ⟨c, y⟩) :
    (∑ p ∈ J.sigma (fun j => (baseConfigs (S + N + 2) j.val (Nat.succ_lt_succ j.isLt)).filter
        (fun s => IsClkLegal (S + N + 2)
          (updatePair j.val (Nat.succ_lt_succ j.isLt) s a₀ b₀))), f p) =
      ∑ q ∈ T, g q := by
  have hM : 2 ≤ S + N + 2 := by omega
  refine Finset.sum_bij
    (fun p hp =>
      let hl := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      let ex := exists_encodeClkConfig_of_isClkLegal hM hl
      ⟨ex.choose, ex.choose_spec.choose⟩)
    ?_ ?_ ?_ ?_
  · intro ⟨j, s⟩ hp
    have hj := (Finset.mem_sigma.mp hp).1
    have hl := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    exact hmap j s _ _ hj (exists_encodeClkConfig_of_isClkLegal hM hl).choose_spec.choose_spec
  · intro ⟨j₁, s₁⟩ hp₁ ⟨j₂, s₂⟩ hp₂ hsig
    have hj₁ := (Finset.mem_sigma.mp hp₁).1
    have hj₂ := (Finset.mem_sigma.mp hp₂).1
    have hl₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2
    have hl₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
    have hb₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).1).2
    have hb₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).1).2
    dsimp only at hl₁ hl₂ hb₁ hb₂
    have heq₁ := (exists_encodeClkConfig_of_isClkLegal hM hl₁).choose_spec.choose_spec
    have heq₂ := (exists_encodeClkConfig_of_isClkLegal hM hl₂).choose_spec.choose_spec
    have hpair : updatePair j₁.val (Nat.succ_lt_succ j₁.isLt) s₁ a₀ b₀ =
        updatePair j₂.val (Nat.succ_lt_succ j₂.isLt) s₂ a₀ b₀ := by
      rw [← heq₁, ← heq₂]
      exact congrArg (fun q : Σ c : ClkConfig (S + N + 2), Fin c.q → Bool =>
        encodeClkConfig q.1 q.2) hsig
    have hj : j₁ = j₂ := hinj j₁ j₂ s₁ s₂ _ _ hj₁ hj₂ heq₁ (heq₁.trans hpair)
    subst hj
    congr 1; funext k
    by_cases hk1 : k.val = j₁.val
    · have hk : k = ⟨j₁.val, by omega⟩ := Fin.ext hk1; rw [hk, hb₁.1, hb₂.1]
    · by_cases hk2 : k.val = j₁.val + 1
      · have hk : k = ⟨j₁.val + 1, Nat.succ_lt_succ j₁.isLt⟩ := Fin.ext hk2; rw [hk, hb₁.2, hb₂.2]
      · have := congrFun hpair k; simpa [updatePair_other j₁.val _ _ _ _ hk1 hk2] using this
  · intro ⟨c, y⟩ hcy
    obtain ⟨j, hj, h1, h2⟩ := hsurj c y hcy
    let s := updatePair j.val (Nat.succ_lt_succ j.isLt) (encodeClkConfig c y) stO stO
    have hupd : updatePair j.val (Nat.succ_lt_succ j.isLt) s a₀ b₀ = encodeClkConfig c y := by
      rw [updatePair_idem, ← h1, ← h2, updatePair_self]
    have hl : IsClkLegal (S + N + 2) (updatePair j.val (Nat.succ_lt_succ j.isLt) s a₀ b₀) := by
      rw [hupd]; exact isClkLegal_encodeClkConfig c y
    refine ⟨⟨j, s⟩, Finset.mem_sigma.mpr ⟨hj, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, updatePair_left .., updatePair_right ..⟩, hl⟩⟩,
      encodeClkConfig_injective
        ((exists_encodeClkConfig_of_isClkLegal hM hl).choose_spec.choose_spec.trans hupd)⟩
  · intro ⟨j, s⟩ hp
    have hj := (Finset.mem_sigma.mp hp).1
    have hl := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    exact hval j s _ _ hj (exists_encodeClkConfig_of_isClkLegal hM hl).choose_spec.choose_spec


end PropQuadraticForm

end Papers.arxiv_0810_4840
