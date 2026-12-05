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

public import Papers.arxiv_0810_4840.HamiltonianDefs
public import Papers.arxiv_0810_4840.HamiltonianHardnessBase

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Clock Kernel (`H_clk`) and Legal Configuration Classification

Characterizes `clkKernelSubspace N S`, proves the spectral gap `Δ_1 = 1` of `evalHClk` on
`(clkKernelSubspace N S)ᗮ`, and constructs the canonical bijection between clock-legal 12-state
configurations and `(ClkConfig M, Fin c.q → Bool)`.

## Main definitions

- `IsClkLegal`, `clkKernelSubspace`: legal clock configurations and the kernel of `H_clk`.
- `HeadKind`, `ClkConfig`, `encodeClkConfig`, `clkSlice`, `clkWidthPenalty`.

## Main results

- `evalHClk_eq_zero_of_mem`, `re_inner_evalHClk_ge_of_mem_orthogonal`: kernel and gap `1` of
  `H_clk`.
- `isClkLegal_encodeClkConfig`, `encodeClkConfig_injective`, `exists_encodeClkConfig_of_isClkLegal`.
- `norm_sq_eq_sum_clkSlice`, `re_inner_evalHWidth_of_mem_clk`.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Quantum Finset
open scoped BigOperators InnerProductSpace

section ClockKernel

/-- A configuration `s : Fin M → Fin 12` is clock-legal iff every adjacent bond is allowed by
`clkBondAllowed`. -/
@[expose] def IsClkLegal (M : ℕ) (s : Fin M → Fin 12) : Prop :=
  ∀ j : Fin (M - 1),
    clkBondAllowed M j.val (s ⟨j.val, by omega⟩) (s ⟨j.val + 1, by omega⟩) = true

instance instDecidableIsClkLegal (M : ℕ) (s : Fin M → Fin 12) : Decidable (IsClkLegal M s) :=
  Fintype.decidableForallFintype

/-- Explicit bond-wise characterization of `IsClkLegal`. -/
theorem isClkLegal_iff (M : ℕ) (s : Fin M → Fin 12) :
    IsClkLegal M s ↔
      ∀ j : Fin (M - 1),
        clkBondAllowed M j.val (s ⟨j.val, by omega⟩) (s ⟨j.val + 1, by omega⟩) = true :=
  Iff.rfl

/-- Kernel subspace of `H_clk`: states supported exclusively on clock-legal configurations. -/
@[expose] noncomputable def clkKernelSubspace (N S : ℕ) : Submodule ℂ (Qudits (S + N + 2) 12) where
  carrier := {ψ | ∀ s : Fin (S + N + 2) → Fin 12, ¬IsClkLegal (S + N + 2) s → ψ.ofLp s = 0}
  add_mem' {u v} hu hv s hs := by simp [hu s hs, hv s hs]
  zero_mem' _ _ := rfl
  smul_mem' c {u} hu s hs := by simp [hu s hs]

private theorem allFin12Pairs_nodup : allFin12Pairs.Nodup := by
  rw [allFin12Pairs_eq]
  refine List.nodup_flatMap.mpr
    ⟨fun a _ => (List.nodup_finRange 12).map fun _ _ h => (Prod.mk.inj h).2,
     (List.nodup_finRange 12).imp fun hab p hp1 hp2 => by
       simp only [List.mem_map] at hp1 hp2
       obtain ⟨_, _, rfl⟩ := hp1
       obtain ⟨_, _, heq⟩ := hp2
       exact hab (Prod.mk.inj heq).1.symm⟩

private theorem mem_allFin12Pairs (q : Fin 12 × Fin 12) : q ∈ allFin12Pairs := by
  rcases q with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

private theorem evalTwoSiteTerm_map_diagProj_apply {n : ℕ} (j : ℕ) (hj : j + 1 < n)
    (L : List (Fin 12 × Fin 12)) (hnd : L.Nodup) (ψ : Qudits n 12) (y : Fin n → Fin 12) :
    (evalTwoSiteTerm j hj (L.map fun q => diagProj 1 q.1 q.2) ψ).ofLp y =
      if (y ⟨j, by omega⟩, y ⟨j + 1, hj⟩) ∈ L then ψ.ofLp y else 0 := by
  induction L with
  | nil => simp [evalTwoSiteTerm_eq_sum]
  | cons q qs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hqnot, hqs⟩
    simp only [List.map_cons, evalTwoSiteTerm_eq_sum, List.sum_cons, LinearMap.add_apply,
      WithLp.ofLp_add, Pi.add_apply] at ih ⊢
    rw [evalTwoSiteEntry_diagProj_apply, ih hqs, Rat.cast_one, Complex.ofReal_one, one_mul]
    by_cases hq : y ⟨j, by omega⟩ = q.1 ∧ y ⟨j + 1, hj⟩ = q.2
    · have hp : (y ⟨j, by omega⟩, y ⟨j + 1, hj⟩) = q := Prod.ext hq.1 hq.2
      rw [ite_eq_left hq, hp, ite_eq_right hqnot, add_zero, ite_eq_left (List.mem_cons_self ..)]
    · have hp : (y ⟨j, by omega⟩, y ⟨j + 1, hj⟩) ≠ q := fun h =>
        hq ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      simp only [ite_eq_right hq, zero_add, List.mem_cons, hp, false_or]

theorem evalTwoSiteTerm_filter_diagProj_apply {n : ℕ} (j : ℕ) (hj : j + 1 < n)
    (p : Fin 12 × Fin 12 → Bool) (ψ : Qudits n 12) (y : Fin n → Fin 12) :
    (evalTwoSiteTerm j hj ((allFin12Pairs.filter p).map fun q => diagProj 1 q.1 q.2) ψ).ofLp y =
      if p (y ⟨j, by omega⟩, y ⟨j + 1, hj⟩) then ψ.ofLp y else 0 := by
  rw [evalTwoSiteTerm_map_diagProj_apply j hj _ (allFin12Pairs_nodup.filter p)]
  simp only [List.mem_filter, mem_allFin12Pairs, true_and]

/-- Number of bonds of `y` violating `clkBondAllowed`. -/
@[expose] def clkPenaltyCount (N S : ℕ) (y : Fin (S + N + 2) → Fin 12) : ℕ :=
  (Finset.univ.filter fun j : Fin (S + N + 1) =>
    !clkBondAllowed (S + N + 2) j.val (y ⟨j.val, by omega⟩) (y ⟨j.val + 1, by omega⟩)).card

/-- Number of bonds of `y` penalized by `widthBondForbidden`. -/
@[expose] def widthPenaltyCount (N S : ℕ) (y : Fin (S + N + 2) → Fin 12) : ℕ :=
  (Finset.univ.filter fun j : Fin (S + N + 1) =>
    widthBondForbidden N S j.val (y ⟨j.val, by omega⟩) (y ⟨j.val + 1, by omega⟩)).card

/-- Explicit cardinality formula for `widthPenaltyCount`. -/
theorem widthPenaltyCount_eq (N S : ℕ) (y : Fin (S + N + 2) → Fin 12) :
    widthPenaltyCount N S y =
      (Finset.univ.filter fun j : Fin (S + N + 1) =>
        widthBondForbidden N S j.val (y ⟨j.val, by omega⟩) (y ⟨j.val + 1, by omega⟩)).card :=
  rfl

theorem clkPenaltyCount_eq_zero_iff (N S : ℕ) (y : Fin (S + N + 2) → Fin 12) :
    clkPenaltyCount N S y = 0 ↔ IsClkLegal (S + N + 2) y := by
  unfold clkPenaltyCount IsClkLegal
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h j
    have hj := h ⟨j.val, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    cases hc : clkBondAllowed (S + N + 2) j.val (y ⟨j.val, by omega⟩) (y ⟨j.val + 1, by omega⟩)
    · exfalso; exact hj (by simp [hc])
    · rfl
  · intro h j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hlj := h ⟨j.val, by omega⟩
    simp [hlj] at hj

theorem evalHClk_apply (N S : ℕ) (ψ : Qudits (S + N + 2) 12) (y : Fin (S + N + 2) → Fin 12) :
    (evalHClk N S ψ).ofLp y = (clkPenaltyCount N S y : ℂ) * ψ.ofLp y := by
  rw [evalHClk_eq_sum]
  unfold clkPenaltyCount
  simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, clkTerm_eq,
    evalTwoSiteTerm_filter_diagProj_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem evalHWidth_apply (N S : ℕ) (ψ : Qudits (S + N + 2) 12) (y : Fin (S + N + 2) → Fin 12) :
    (evalHWidth N S ψ).ofLp y = (widthPenaltyCount N S y : ℂ) * ψ.ofLp y := by
  rw [evalHWidth_eq_sum]
  unfold widthPenaltyCount
  simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, widthTerm_eq,
    evalTwoSiteTerm_filter_diagProj_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem re_inner_evalHClk (N S : ℕ) (ψ : Qudits (S + N + 2) 12) :
    RCLike.re ⟪evalHClk N S ψ, ψ⟫_ℂ =
      ∑ y : Fin (S + N + 2) → Fin 12, (clkPenaltyCount N S y : ℝ) * ‖ψ.ofLp y‖ ^ 2 := by
  rw [isSymmetric_evalHClk N S ψ ψ]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, evalHClk_apply,
    RCLike.re_to_complex, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : (clkPenaltyCount N S y : ℂ) * ψ.ofLp y * star (ψ.ofLp y) =
      (((clkPenaltyCount N S y : ℝ) * ‖ψ.ofLp y‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [h1, Complex.ofReal_re]

theorem re_inner_evalHWidth (N S : ℕ) (ψ : Qudits (S + N + 2) 12) :
    RCLike.re ⟪evalHWidth N S ψ, ψ⟫_ℂ =
      ∑ y : Fin (S + N + 2) → Fin 12, (widthPenaltyCount N S y : ℝ) * ‖ψ.ofLp y‖ ^ 2 := by
  rw [isSymmetric_evalHWidth N S ψ ψ]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, evalHWidth_apply,
    RCLike.re_to_complex, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : (widthPenaltyCount N S y : ℂ) * ψ.ofLp y * star (ψ.ofLp y) =
      (((widthPenaltyCount N S y : ℝ) * ‖ψ.ofLp y‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [h1, Complex.ofReal_re]

theorem evalHClk_eq_zero_of_mem {N S : ℕ} {ψ : Qudits (S + N + 2) 12}
    (hψ : ψ ∈ clkKernelSubspace N S) : evalHClk N S ψ = 0 := by
  ext y
  rw [evalHClk_apply]
  by_cases hl : IsClkLegal (S + N + 2) y
  · rw [(clkPenaltyCount_eq_zero_iff N S y).mpr hl]; simp
  · rw [hψ y hl]; simp

theorem quditKet_mem_clkKernelSubspace {N S : ℕ} {s : Fin (S + N + 2) → Fin 12}
    (hs : IsClkLegal (S + N + 2) s) : quditKet s ∈ clkKernelSubspace N S := by
  intro y hy
  have hne : y ≠ s := fun h => hy (h ▸ hs)
  simp [quditKet_apply, hne]

theorem mem_orthogonal_clkKernelSubspace_iff {N S : ℕ} (ψ : Qudits (S + N + 2) 12) :
    ψ ∈ (clkKernelSubspace N S)ᗮ ↔
      ∀ s : Fin (S + N + 2) → Fin 12, IsClkLegal (S + N + 2) s → ψ.ofLp s = 0 := by
  constructor
  · intro hψ s hs
    have h0 : ⟪quditKet s, ψ⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hψ _ (quditKet_mem_clkKernelSubspace hs)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single s] at h0
    · simpa [quditKet_apply] using h0
    · intro y _ hys; simp [quditKet_apply, hys]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro hψ
    rw [Submodule.mem_orthogonal]
    intro u hu
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hl : IsClkLegal (S + N + 2) y
    · rw [hψ y hl, zero_mul]
    · rw [hu y hl, star_zero, mul_zero]

/-- **Spectral gap of `H_clk` (`Δ_1 = 1`)**: every vector orthogonal to `clkKernelSubspace N S`
has `‖ψ‖² ≤ Re ⟪evalHClk N S ψ, ψ⟫`. -/
theorem re_inner_evalHClk_ge_of_mem_orthogonal {N S : ℕ} {ψ : Qudits (S + N + 2) 12}
    (hψ : ψ ∈ (clkKernelSubspace N S)ᗮ) :
    1 * ‖ψ‖ ^ 2 ≤ RCLike.re ⟪evalHClk N S ψ, ψ⟫_ℂ := by
  rw [one_mul, re_inner_evalHClk, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hl : IsClkLegal (S + N + 2) y
  · rw [(mem_orthogonal_clkKernelSubspace_iff ψ).mp hψ y hl]; simp
  · have hpos : 1 ≤ clkPenaltyCount N S y := by
      have hne : clkPenaltyCount N S y ≠ 0 :=
        fun h => hl ((clkPenaltyCount_eq_zero_iff N S y).mp h)
      omega
    have h1 : (1 : ℝ) ≤ (clkPenaltyCount N S y : ℝ) := by exact_mod_cast hpos
    nlinarith [sq_nonneg ‖ψ.ofLp y‖]

end ClockKernel

/-! ### Section 2: Exact Combinatorial Classification of Legal Clock Configurations -/

section ClockClassification

/-- The four active clock head types (`A`, `E`, `L`, `W`). -/
inductive HeadKind : Type
  | A | E | L | W
  deriving DecidableEq, Repr

/-- Map `HeadKind` to its underlying `ClkShape`. -/
@[expose] def HeadKind.toShape : HeadKind → ClkShape
  | .A => .A | .E => .E | .L => .L | .W => .W

/-- `HeadKind.toShape` on `.A`. -/
theorem HeadKind.toShape_A : HeadKind.A.toShape = .A := rfl
/-- `HeadKind.toShape` on `.E`. -/
theorem HeadKind.toShape_E : HeadKind.E.toShape = .E := rfl
/-- `HeadKind.toShape` on `.L`. -/
theorem HeadKind.toShape_L : HeadKind.L.toShape = .L := rfl
/-- `HeadKind.toShape` on `.W`. -/
theorem HeadKind.toShape_W : HeadKind.W.toShape = .W := rfl

/-- Canonical coordinate representation of a clock-legal shape on `M` sites:
`⊗^a D^k h Q^m ○^b` with `a ≥ 1`, `b = M - (a + k + 1 + m) ≥ 1`, `h = W → k = 0`, `h = E → m = 0`.
-/
@[ext] structure ClkConfig (M : ℕ) where
  /-- Number of leading `⊗` sites (`≥ 1`). -/
  a : ℕ
  /-- Number of `D` (done qubit) sites between `⊗^a` and the head. -/
  k : ℕ
  /-- Active clock head type at site `a + k`. -/
  h : HeadKind
  /-- Number of `Q` (ready qubit) sites between the head and `○^b`. -/
  m : ℕ
  ha : 1 ≤ a
  hW : h = .W → k = 0
  hE : h = .E → m = 0
  hbound : a + k + 1 + m < M
  deriving DecidableEq

/-- Number of data qubits carried by `c : ClkConfig M`. -/
@[expose] def ClkConfig.q {M : ℕ} (c : ClkConfig M) : ℕ :=
  c.k + c.m + (if c.h = .A then 1 else 0)

/-- Explicit formula for `ClkConfig.q`. -/
theorem ClkConfig.q_eq {M : ℕ} (c : ClkConfig M) :
    c.q = c.k + c.m + (if c.h = .A then 1 else 0) :=
  rfl

/-- Equivalence between `HeadKind` and `Fin 4`. -/
def headKindEquivFin4 : HeadKind ≃ Fin 4 where
  toFun | .A => 0 | .E => 1 | .L => 2 | .W => 3
  invFun | ⟨0, _⟩ => .A | ⟨1, _⟩ => .E | ⟨2, _⟩ => .L | ⟨_, _⟩ => .W
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

noncomputable instance instFintypeClkConfig (M : ℕ) : Fintype (ClkConfig M) :=
  Fintype.ofInjective
    (fun c : ClkConfig M =>
      ((⟨c.a, by have := c.hbound; omega⟩ : Fin M),
       (⟨c.k, by have := c.hbound; omega⟩ : Fin M),
       headKindEquivFin4 c.h,
       (⟨c.m, by have := c.hbound; omega⟩ : Fin M)))
    (fun c₁ c₂ heq => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
      rcases heq with ⟨ha, hk, hh, hm⟩
      exact ClkConfig.ext ha hk (headKindEquivFin4.injective hh) hm)

/-- Encode a `(ClkConfig M, Fin c.q → Bool)` pair into a 12-state chain configuration. -/
@[expose] def encodeClkConfig {M : ℕ} (c : ClkConfig M) (x : Fin c.q → Bool) (i : Fin M) :
    Fin 12 :=
  if _h1 : i.val < c.a then stX
  else if _h2 : i.val < c.a + c.k then stD (x ⟨i.val - c.a, by unfold ClkConfig.q; omega⟩)
  else if _h3 : i.val = c.a + c.k then
    match hh : c.h with
    | .A => stA (x ⟨c.k, by unfold ClkConfig.q; simp [hh]⟩)
    | .E => stE
    | .L => stL
    | .W => stW
  else if _h4 : i.val < c.a + c.k + 1 + c.m then
    stQ (x ⟨i.val - c.a - (if c.h = .A then 0 else 1), by
      unfold ClkConfig.q; split_ifs <;> omega⟩)
  else stO

/-- Explicit piecewise formula for `encodeClkConfig`. -/
theorem encodeClkConfig_apply {M : ℕ} (c : ClkConfig M) (x : Fin c.q → Bool) (i : Fin M) :
    encodeClkConfig c x i =
      if _h1 : i.val < c.a then stX
      else if _h2 : i.val < c.a + c.k then stD (x ⟨i.val - c.a, by unfold ClkConfig.q; omega⟩)
      else if _h3 : i.val = c.a + c.k then
        match hh : c.h with
        | .A => stA (x ⟨c.k, by unfold ClkConfig.q; simp [hh]⟩)
        | .E => stE
        | .L => stL
        | .W => stW
      else if _h4 : i.val < c.a + c.k + 1 + c.m then
        stQ (x ⟨i.val - c.a - (if c.h = .A then 0 else 1), by
          unfold ClkConfig.q; split_ifs <;> omega⟩)
      else stO :=
  rfl

/-- Site index in `Fin M` storing qubit `r : Fin c.q` in `encodeClkConfig c x`. -/
@[expose] def qubitSite {M : ℕ} (c : ClkConfig M) (r : Fin c.q) : Fin M :=
  if _h1 : r.val < c.k then ⟨c.a + r.val, by have := c.hbound; omega⟩
  else if h2 : c.h = .A then ⟨c.a + r.val, by
    have := c.hbound; have hr := r.isLt; unfold ClkConfig.q at hr; simp [h2] at hr; omega⟩
  else ⟨c.a + r.val + 1, by
    have := c.hbound; have hr := r.isLt; unfold ClkConfig.q at hr; simp [h2] at hr; omega⟩

theorem shapeOf_stQ (b : Bool) : shapeOf (stQ b) = .Q := by cases b <;> rfl
theorem shapeOf_stD (b : Bool) : shapeOf (stD b) = .D := by cases b <;> rfl
theorem shapeOf_stA (b : Bool) : shapeOf (stA b) = .A := by cases b <;> rfl
theorem bitOf_stQ (b : Bool) : bitOf (stQ b) = b := by cases b <;> rfl
theorem bitOf_stD (b : Bool) : bitOf (stD b) = b := by cases b <;> rfl
theorem bitOf_stA (b : Bool) : bitOf (stA b) = b := by cases b <;> rfl

theorem bitOf_encodeClkConfig_qubitSite {M : ℕ} (c : ClkConfig M) (x : Fin c.q → Bool)
    (r : Fin c.q) : bitOf (encodeClkConfig c x (qubitSite c r)) = x r := by
  unfold qubitSite encodeClkConfig
  by_cases hk : r.val < c.k
  · rw [dite_eq_left hk]
    dsimp only
    rw [dite_eq_right (by omega), dite_eq_left (by omega), bitOf_stD]
    congr 1; apply Fin.ext; dsimp only; omega
  · rw [dite_eq_right hk]
    by_cases hA : c.h = .A
    · rw [dite_eq_left hA]; dsimp only
      by_cases hkr : r.val = c.k
      · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        rcases c with ⟨a, k, h, m, ha, hW, hE, hb⟩
        dsimp only at *
        cases hA
        simp only [bitOf_stA]; congr 1; apply Fin.ext; dsimp only; omega
      · have hr := r.isLt; unfold ClkConfig.q at hr; simp [hA] at hr
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_left (by omega), bitOf_stQ]
        congr 1; apply Fin.ext; simp only [hA, ↓reduceIte]; omega
    · rw [dite_eq_right hA]; dsimp only
      have hr := r.isLt; unfold ClkConfig.q at hr; simp [hA] at hr
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_left (by omega), bitOf_stQ]
      congr 1; apply Fin.ext; simp only [hA, ↓reduceIte]; omega

theorem shapeOf_encodeClkConfig {M : ℕ} (c : ClkConfig M) (x : Fin c.q → Bool) (i : Fin M) :
    shapeOf (encodeClkConfig c x i) =
      if i.val < c.a then .X
      else if i.val < c.a + c.k then .D
      else if i.val = c.a + c.k then c.h.toShape
      else if i.val < c.a + c.k + 1 + c.m then .Q
      else .O := by
  unfold encodeClkConfig
  by_cases h1 : i.val < c.a
  · rw [dite_eq_left h1, ite_eq_left h1]; rfl
  · rw [dite_eq_right h1, ite_eq_right h1]
    by_cases h2 : i.val < c.a + c.k
    · rw [dite_eq_left h2, ite_eq_left h2]; exact shapeOf_stD _
    · rw [dite_eq_right h2, ite_eq_right h2]
      by_cases h3 : i.val = c.a + c.k
      · rw [dite_eq_left h3, ite_eq_left h3]
        rcases c with ⟨a, k, h, m, ha, hW, hE, hb⟩
        cases h
        · exact shapeOf_stA _
        · rfl
        · rfl
        · rfl
      · rw [dite_eq_right h3, ite_eq_right h3]
        by_cases h4 : i.val < c.a + c.k + 1 + c.m
        · rw [dite_eq_left h4, ite_eq_left h4]; exact shapeOf_stQ _
        · rw [dite_eq_right h4, ite_eq_right h4]; rfl

theorem isClkLegal_encodeClkConfig {M : ℕ} (c : ClkConfig M) (x : Fin c.q → Bool) :
    IsClkLegal M (encodeClkConfig c x) := by
  intro j
  have ha := c.ha; have hb := c.hbound; have hj := j.isLt
  rw [clkBondAllowed_eq]
  have hnodum (i : Fin M) : (encodeClkConfig c x i != stDum) = true := by
    have hsh := shapeOf_encodeClkConfig c x i
    have hne : shapeOf (encodeClkConfig c x i) ≠ .Dum := by
      rw [hsh]; split_ifs <;> try exact by decide
      cases c.h <;> decide
    rw [bne_iff_ne]; intro h; exact hne (h ▸ rfl)
  have h0 : encodeClkConfig c x ⟨0, by omega⟩ = stX := by
    unfold encodeClkConfig; dsimp only; rw [dite_eq_left (by omega)]
  have hlast : encodeClkConfig c x ⟨M - 1, by omega⟩ = stO := by
    unfold encodeClkConfig; dsimp only
    rw [dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_right (by omega)]
  have hleft : (if (j.val == 0) = true then encodeClkConfig c x ⟨j.val, by omega⟩ == stX
      else true) = true := by
    by_cases h : j.val = 0
    · simp only [h, beq_self_eq_true, ↓reduceIte, beq_iff_eq]; exact h0
    · simp [h]
  have hright : (if (j.val == M - 2) = true then encodeClkConfig c x ⟨j.val + 1, by omega⟩ == stO
      else true) = true := by
    by_cases h : j.val = M - 2
    · simp only [h, beq_self_eq_true, ↓reduceIte, beq_iff_eq]
      have hidx : (⟨M - 2 + 1, by omega⟩ : Fin M) = ⟨M - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]; exact hlast
    · simp [h]
  simp only [hnodum, hleft, hright, Bool.and_true, Bool.true_and, shapeOf_encodeClkConfig]
  by_cases h1 : j.val + 1 < c.a
  · rw [ite_eq_left (by omega), ite_eq_left h1]; rfl
  · by_cases h2 : j.val < c.a
    · rw [ite_eq_left h2, ite_eq_right h1]
      by_cases hk : c.k = 0
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; cases c.h <;> rfl
      · rw [ite_eq_left (by omega)]; rfl
    · by_cases h3 : j.val + 1 < c.a + c.k
      · rw [ite_eq_right h2, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h3]; rfl
      · by_cases h4 : j.val < c.a + c.k
        · rw [ite_eq_right h2, ite_eq_left h4, ite_eq_right (by omega), ite_eq_right h3,
            ite_eq_left (by omega)]
          cases hh : c.h
          · rfl
          · rfl
          · rfl
          · exfalso; have := c.hW hh; omega
        · by_cases h5 : j.val = c.a + c.k
          · rw [ite_eq_right h2, ite_eq_right h4, ite_eq_left h5, ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega)]
            by_cases hm : c.m = 0
            · rw [ite_eq_right (by omega)]; cases c.h <;> rfl
            · rw [ite_eq_left (by omega)]
              cases hh : c.h
              · rfl
              · exfalso; have := c.hE hh; omega
              · rfl
              · rfl
          · by_cases h6 : j.val + 1 < c.a + c.k + 1 + c.m
            · rw [ite_eq_right h2, ite_eq_right h4, ite_eq_right h5, ite_eq_left (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_left h6]; rfl
            · by_cases h7 : j.val < c.a + c.k + 1 + c.m
              · rw [ite_eq_right h2, ite_eq_right h4, ite_eq_right h5, ite_eq_left h7,
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right h6]; rfl
              · rw [ite_eq_right h2, ite_eq_right h4, ite_eq_right h5, ite_eq_right h7,
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right h6]; rfl

theorem encodeClkConfig_injective {M : ℕ} :
    Function.Injective (fun p : Σ c : ClkConfig M, Fin c.q → Bool =>
      encodeClkConfig p.1 p.2) := by
  rintro ⟨c₁, x₁⟩ ⟨c₂, x₂⟩ heq
  have hsh (i : Fin M) : shapeOf (encodeClkConfig c₁ x₁ i) = shapeOf (encodeClkConfig c₂ x₂ i) :=
    congrArg (fun f => shapeOf (f i)) heq
  have isHead (c : ClkConfig M) (x : Fin c.q → Bool) (i : Fin M) :
      (shapeOf (encodeClkConfig c x i) = .A ∨ shapeOf (encodeClkConfig c x i) = .E ∨
       shapeOf (encodeClkConfig c x i) = .L ∨ shapeOf (encodeClkConfig c x i) = .W) ↔
      i.val = c.a + c.k := by
    rw [shapeOf_encodeClkConfig]
    split_ifs with h1 h2 h3 h4
    · exact ⟨fun h => (by rcases h with h | h | h | h <;> cases h), fun h => by omega⟩
    · exact ⟨fun h => (by rcases h with h | h | h | h <;> cases h), fun h => by omega⟩
    · simp only [h3, iff_true]; cases c.h <;> simp [HeadKind.toShape]
    · exact ⟨fun h => (by rcases h with h | h | h | h <;> cases h), fun h => by omega⟩
    · exact ⟨fun h => (by rcases h with h | h | h | h <;> cases h), fun h => by omega⟩
  have hp : c₁.a + c₁.k = c₂.a + c₂.k := by
    have h1 := (isHead c₁ x₁ ⟨c₁.a + c₁.k, by have := c₁.hbound; omega⟩).mpr rfl
    have h2 : shapeOf (encodeClkConfig c₂ x₂ ⟨c₁.a + c₁.k, by have := c₁.hbound; omega⟩) = .A ∨
        shapeOf (encodeClkConfig c₂ x₂ ⟨c₁.a + c₁.k, by have := c₁.hbound; omega⟩) = .E ∨
        shapeOf (encodeClkConfig c₂ x₂ ⟨c₁.a + c₁.k, by have := c₁.hbound; omega⟩) = .L ∨
        shapeOf (encodeClkConfig c₂ x₂ ⟨c₁.a + c₁.k, by have := c₁.hbound; omega⟩) = .W := by
      simpa only [hsh] using h1
    exact (isHead c₂ x₂ ⟨c₁.a + c₁.k, by have := c₁.hbound; omega⟩).mp h2
  have hh : c₁.h = c₂.h := by
    have h := hsh ⟨c₁.a + c₁.k, by have := c₁.hbound; omega⟩
    rw [shapeOf_encodeClkConfig, shapeOf_encodeClkConfig] at h
    dsimp only at h
    have h1 : c₁.h.toShape = c₂.h.toShape := by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hp] at h
      exact h
    cases h1' : c₁.h <;> cases h2' : c₂.h <;> simp_all [HeadKind.toShape]
  have ha : c₁.a = c₂.a := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := hsh ⟨c₁.a, by have := c₁.hbound; omega⟩
      rw [shapeOf_encodeClkConfig, shapeOf_encodeClkConfig] at h
      dsimp only at h
      rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left hlt] at h
      by_cases hk0 : c₁.k = 0
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h
        cases hh1 : c₁.h <;> simp [hh1, HeadKind.toShape] at h
      · rw [ite_eq_left (by omega)] at h; cases h
    · have h := hsh ⟨c₂.a, by have := c₂.hbound; omega⟩
      rw [shapeOf_encodeClkConfig, shapeOf_encodeClkConfig] at h
      dsimp only at h
      rw [ite_eq_left hgt, ite_eq_right (Nat.lt_irrefl _)] at h
      by_cases hk0 : c₂.k = 0
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h
        cases hh2 : c₂.h <;> simp [hh2, HeadKind.toShape] at h
      · rw [ite_eq_left (by omega)] at h; cases h
  have hk : c₁.k = c₂.k := by omega
  have hm : c₁.m = c₂.m := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := hsh ⟨c₁.a + c₁.k + 1 + c₁.m, by have := c₁.hbound; omega⟩
      rw [shapeOf_encodeClkConfig, shapeOf_encodeClkConfig] at h
      dsimp only at h
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega)] at h
      cases h
    · have h := hsh ⟨c₂.a + c₂.k + 1 + c₂.m, by have := c₂.hbound; omega⟩
      rw [shapeOf_encodeClkConfig, shapeOf_encodeClkConfig] at h
      dsimp only at h
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)] at h
      cases h
  have hc : c₁ = c₂ := ClkConfig.ext ha hk hh hm
  subst hc
  congr 1
  funext r
  rw [← bitOf_encodeClkConfig_qubitSite c₁ x₁ r, ← bitOf_encodeClkConfig_qubitSite c₁ x₂ r]
  exact congrArg (fun f => bitOf (f (qubitSite c₁ r))) heq

private def zoneRank : ClkShape → ℕ
  | .X => 0 | .D => 1 | .A => 2 | .E => 2 | .L => 2 | .W => 2 | .Q => 3 | .O => 4 | .Dum => 5

private theorem zoneRank_step {s₁ s₂ : ClkShape} (h : shapeAllowed s₁ s₂ = true) :
    zoneRank s₁ ≤ zoneRank s₂ ∧
    (zoneRank s₁ = 2 → 3 ≤ zoneRank s₂) ∧
    (zoneRank s₁ ≤ 1 → zoneRank s₂ ≤ 2) := by
  cases s₁ <;> cases s₂ <;> revert h <;> decide

private theorem exists_first_ge {M : ℕ} (f : Fin M → ℕ) (k : ℕ) (hM : 0 < M)
    (h0 : f ⟨0, hM⟩ < k) (hhi : ∃ i : Fin M, k ≤ f i) :
    ∃ p : Fin M, 0 < p.val ∧ k ≤ f p ∧ ∀ i : Fin M, i.val < p.val → f i < k := by
  have hex : ∃ n : ℕ, ∃ hn : n < M, k ≤ f ⟨n, hn⟩ := by
    obtain ⟨i, hi⟩ := hhi; exact ⟨i.val, i.isLt, hi⟩
  let p := Nat.find hex
  obtain ⟨hpM, hpf⟩ := Nat.find_spec hex
  have hp0 : 0 < p := by
    by_contra h
    have hpz : p = 0 := by omega
    have hpf' : k ≤ f ⟨0, hM⟩ := by simpa [p, hpz] using hpf
    omega
  refine ⟨⟨p, hpM⟩, hp0, hpf, fun i hi => ?_⟩
  by_contra hge
  exact Nat.find_min hex hi ⟨i.isLt, by simpa using not_lt.mp hge⟩

private theorem eq_of_shapeOf_bitOf (u v : Fin 12) (hs_eq : shapeOf u = shapeOf v)
    (hnd : shapeOf v ≠ .Dum)
    (hb : (shapeOf v = .Q ∨ shapeOf v = .D ∨ shapeOf v = .A) → bitOf u = bitOf v) : u = v := by
  revert u v hs_eq hnd hb
  decide

private theorem shapeOf_ne_dum_of_ne_stDum (u : Fin 12) (h : u ≠ stDum) :
    shapeOf u ≠ .Dum := by
  revert u h
  decide

theorem exists_encodeClkConfig_of_isClkLegal {M : ℕ} (hM : 2 ≤ M)
    {s : Fin M → Fin 12} (hs : IsClkLegal M s) :
    ∃ (c : ClkConfig M) (x : Fin c.q → Bool), encodeClkConfig c x = s := by
  have hstep (j : ℕ) (hj : j + 1 < M) :
      shapeAllowed (shapeOf (s ⟨j, by omega⟩)) (shapeOf (s ⟨j + 1, hj⟩)) = true := by
    have h := hs ⟨j, by omega⟩
    rw [clkBondAllowed_eq] at h
    simp only [Bool.and_eq_true] at h
    exact h.2
  have hnodum (i : Fin M) : s i ≠ stDum := by
    by_cases h0 : i.val = 0
    · have h := hs ⟨0, by omega⟩
      rw [clkBondAllowed_eq] at h; simp only [Bool.and_eq_true, bne_iff_ne] at h
      have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi]; exact h.1.1.1.1
    · have h := hs ⟨i.val - 1, by omega⟩
      rw [clkBondAllowed_eq] at h; simp only [Bool.and_eq_true, bne_iff_ne] at h
      have hi : i = ⟨i.val - 1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hi]; exact h.1.1.1.2
  have hs0 : s ⟨0, by omega⟩ = stX := by
    have h := hs ⟨0, by omega⟩
    rw [clkBondAllowed_eq] at h; simp only [Bool.and_eq_true, beq_iff_eq, ↓reduceIte] at h
    exact h.1.1.2
  have hslast : s ⟨M - 1, by omega⟩ = stO := by
    have h := hs ⟨M - 2, by omega⟩
    rw [clkBondAllowed_eq] at h
    simp only [Bool.and_eq_true, beq_iff_eq, ↓reduceIte] at h
    have hi : (⟨M - 1, by omega⟩ : Fin M) = ⟨M - 2 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hi]; exact h.1.2
  have hmono : ∀ i j : Fin M, i.val ≤ j.val →
      zoneRank (shapeOf (s i)) ≤ zoneRank (shapeOf (s j)) := by
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    induction d generalizing j with
    | zero =>
      have : j = i := Fin.ext (by omega); subst this; exact le_rfl
    | succ d ih =>
      have hj1 : i.val + d < M := by omega
      have h1 := ih ⟨i.val + d, hj1⟩ (by dsimp only; omega) rfl
      have h2 := (zoneRank_step (hstep (i.val + d) (by omega))).1
      have hjeq : j = ⟨i.val + d + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hjeq]; exact h1.trans h2
  obtain ⟨p, hp0, hp2, hplt⟩ := exists_first_ge (fun i => zoneRank (shapeOf (s i))) 2 (by omega)
    (by simp [hs0, shapeOf_stX, zoneRank])
    ⟨⟨M - 1, by omega⟩, by simp [hslast, shapeOf_stO, zoneRank]⟩
  have hprev : zoneRank (shapeOf (s ⟨p.val - 1, by omega⟩)) ≤ 1 := by
    have := hplt ⟨p.val - 1, by omega⟩ (by dsimp only; omega); omega
  have hple2 : zoneRank (shapeOf (s p)) ≤ 2 := by
    have hst := (zoneRank_step (hstep (p.val - 1) (by omega))).2.2 hprev
    have hpeq : p = ⟨p.val - 1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hpeq]; exact hst
  have hpeq2 : zoneRank (shapeOf (s p)) = 2 := by omega
  have hp_lt_last : p.val < M - 1 := by
    by_contra h
    have hpeq : p = ⟨M - 1, by omega⟩ := Fin.ext (by have := p.isLt; dsimp only; omega)
    rw [hpeq, hslast] at hpeq2; cases hpeq2
  have hafter : ∀ i : Fin M, p.val < i.val → 3 ≤ zoneRank (shapeOf (s i)) := by
    intro i hi
    have h1 := (zoneRank_step (hstep p.val (by omega))).2.1 hpeq2
    exact h1.trans (hmono ⟨p.val + 1, by omega⟩ i (by dsimp only; omega))
  obtain ⟨aFin, ha0, ha1, halt⟩ := exists_first_ge (fun i => zoneRank (shapeOf (s i))) 1 (by omega)
    (by simp [hs0, shapeOf_stX, zoneRank]) ⟨p, by omega⟩
  have hap : aFin.val ≤ p.val := by
    by_contra h; have h1 := halt p (by omega); omega
  obtain ⟨rFin, hr0, hr4, hrlt⟩ := exists_first_ge (fun i => zoneRank (shapeOf (s i))) 4 (by omega)
    (by simp [hs0, shapeOf_stX, zoneRank])
    ⟨⟨M - 1, by omega⟩, by simp [hslast, shapeOf_stO, zoneRank]⟩
  have hpr : p.val + 1 ≤ rFin.val := by
    by_contra h
    have hle : rFin.val ≤ p.val := by omega
    have := hmono rFin p hle; omega
  have hhead : ∃ h : HeadKind, shapeOf (s p) = h.toShape := by
    match hsh : shapeOf (s p) with
    | .A => exact ⟨.A, rfl⟩
    | .E => exact ⟨.E, rfl⟩
    | .L => exact ⟨.L, rfl⟩
    | .W => exact ⟨.W, rfl⟩
    | .O | .X | .Dum | .Q | .D => rw [hsh] at hpeq2; cases hpeq2
  obtain ⟨h, hh⟩ := hhead
  have hW : h = .W → p.val - aFin.val = 0 := by
    intro hWeq
    by_contra hne
    have hD : zoneRank (shapeOf (s ⟨p.val - 1, by omega⟩)) = 1 := by
      have h1 := hmono aFin ⟨p.val - 1, by omega⟩ (by dsimp only; omega)
      omega
    have hshD : shapeOf (s ⟨p.val - 1, by omega⟩) = .D := by
      generalize hsh : shapeOf (s ⟨p.val - 1, by omega⟩) = sh at hD
      cases sh <;> simp [zoneRank] at hD; rfl
    have hst := hstep (p.val - 1) (by omega)
    have hpeq : p = ⟨p.val - 1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [← hpeq, hshD, hh, hWeq] at hst; cases hst
  have hE : h = .E → rFin.val - (p.val + 1) = 0 := by
    intro hEeq
    by_contra hne
    have hQ : zoneRank (shapeOf (s ⟨p.val + 1, by omega⟩)) = 3 := by
      have h1 := hafter ⟨p.val + 1, by omega⟩ (by dsimp only; omega)
      have h2 := hrlt ⟨p.val + 1, by omega⟩ (by dsimp only; omega)
      omega
    have hshQ : shapeOf (s ⟨p.val + 1, by omega⟩) = .Q := by
      generalize hsh : shapeOf (s ⟨p.val + 1, by omega⟩) = sh at hQ
      cases sh <;> simp [zoneRank] at hQ; rfl
    have hst := hstep p.val (by omega)
    rw [hh, hEeq, hshQ] at hst; cases hst
  let c : ClkConfig M :=
    { a := aFin.val, k := p.val - aFin.val, h := h, m := rFin.val - (p.val + 1),
      ha := ha0, hW := hW, hE := hE, hbound := by have := rFin.isLt; omega }
  let x : Fin c.q → Bool := fun r => bitOf (s (qubitSite c r))
  refine ⟨c, x, ?_⟩
  funext i
  have hsh_eq : shapeOf (encodeClkConfig c x i) = shapeOf (s i) := by
    rw [shapeOf_encodeClkConfig]
    by_cases h1 : i.val < c.a
    · rw [ite_eq_left h1]
      have hr := halt i h1
      generalize shapeOf (s i) = sh at hr; cases sh <;> simp [zoneRank] at hr; rfl
    · rw [ite_eq_right h1]
      by_cases h2 : i.val < c.a + c.k
      · rw [ite_eq_left h2]
        have hge := ha1.trans (hmono aFin i (by dsimp only [c] at h1; omega))
        have hlt := hplt i (by dsimp only [c] at h2; omega)
        generalize shapeOf (s i) = sh at hge hlt; cases sh <;> simp [zoneRank] at hge hlt; rfl
      · rw [ite_eq_right h2]
        by_cases h3 : i.val = c.a + c.k
        · rw [ite_eq_left h3]
          have hip : i = p := Fin.ext (by dsimp only [c] at h3; omega)
          rw [hip, hh]
        · rw [ite_eq_right h3]
          by_cases h4 : i.val < c.a + c.k + 1 + c.m
          · rw [ite_eq_left h4]
            have hge := hafter i (by dsimp only [c] at h2 h3; omega)
            have hlt := hrlt i (by dsimp only [c] at h4; omega)
            generalize shapeOf (s i) = sh at hge hlt; cases sh <;> simp [zoneRank] at hge hlt; rfl
          · rw [ite_eq_right h4]
            have hge := hr4.trans (hmono rFin i (by dsimp only [c] at h4; omega))
            have hsi : shapeOf (s i) ≠ .Dum := shapeOf_ne_dum_of_ne_stDum (s i) (hnodum i)
            generalize shapeOf (s i) = sh at hge hsi
            cases sh <;> simp [zoneRank] at hge hsi; rfl
  have hsi_nd : shapeOf (s i) ≠ .Dum := shapeOf_ne_dum_of_ne_stDum (s i) (hnodum i)
  refine eq_of_shapeOf_bitOf _ _ hsh_eq hsi_nd fun hbit_case => ?_
  have hsite : ∃ r : Fin c.q, qubitSite c r = i := by
    rw [← hsh_eq, shapeOf_encodeClkConfig] at hbit_case
    by_cases h1 : i.val < c.a
    · rw [ite_eq_left h1] at hbit_case; rcases hbit_case with h | h | h <;> cases h
    · rw [ite_eq_right h1] at hbit_case
      by_cases h2 : i.val < c.a + c.k
      · refine ⟨⟨i.val - c.a, by unfold ClkConfig.q; omega⟩, Fin.ext ?_⟩
        unfold qubitSite; rw [dite_eq_left (by dsimp only; omega)]; dsimp only; omega
      · rw [ite_eq_right h2] at hbit_case
        by_cases h3 : i.val = c.a + c.k
        · rw [ite_eq_left h3] at hbit_case
          have hA : c.h = .A := by
            rcases hbit_case with h' | h' | h'
            · cases hh' : c.h <;> simp [hh', HeadKind.toShape] at h'
            · cases hh' : c.h <;> simp [hh', HeadKind.toShape] at h'
            · cases hh' : c.h <;> simp [hh', HeadKind.toShape] at h'; rfl
          refine ⟨⟨c.k, by unfold ClkConfig.q; simp [hA]⟩, Fin.ext ?_⟩
          unfold qubitSite
          rw [dite_eq_right (by dsimp only; omega), dite_eq_left hA]
          dsimp only; omega
        · rw [ite_eq_right h3] at hbit_case
          by_cases h4 : i.val < c.a + c.k + 1 + c.m
          · by_cases hA : c.h = .A
            · refine ⟨⟨i.val - c.a, by unfold ClkConfig.q; simp [hA]; omega⟩, Fin.ext ?_⟩
              unfold qubitSite
              rw [dite_eq_right (by dsimp only; omega), dite_eq_left hA]
              dsimp only; omega
            · refine ⟨⟨i.val - c.a - 1, by unfold ClkConfig.q; simp [hA]; omega⟩, Fin.ext ?_⟩
              unfold qubitSite
              rw [dite_eq_right (by dsimp only; omega), dite_eq_right hA]
              dsimp only; omega
          · rw [ite_eq_right h4] at hbit_case; rcases hbit_case with h | h | h <;> cases h
  obtain ⟨r, rfl⟩ := hsite
  exact bitOf_encodeClkConfig_qubitSite c x r

/-- Extract the `Qubits c.q` slice of `ψ : Qudits M 12` at clock configuration `c : ClkConfig M`. -/
@[expose] noncomputable def clkSlice {M : ℕ} (ψ : Qudits M 12) (c : ClkConfig M) : Qubits c.q :=
  WithLp.toLp 2 fun x => ψ.ofLp (encodeClkConfig c x)

/-- Componentwise evaluation of `clkSlice`. -/
theorem clkSlice_apply {M : ℕ} (ψ : Qudits M 12) (c : ClkConfig M) (x : Fin c.q → Bool) :
    (clkSlice ψ c).ofLp x = ψ.ofLp (encodeClkConfig c x) :=
  rfl

theorem norm_sq_eq_sum_clkSlice {N S : ℕ} {ψ : Qudits (S + N + 2) 12}
    (hψ : ψ ∈ clkKernelSubspace N S) :
    ‖ψ‖ ^ 2 = ∑ c : ClkConfig (S + N + 2), ‖clkSlice ψ c‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [EuclideanSpace.norm_sq_eq, clkSlice]
  rw [← Fintype.sum_sigma']
  have hfilt : ∑ y : Fin (S + N + 2) → Fin 12, ‖ψ.ofLp y‖ ^ 2 =
      ∑ y ∈ Finset.univ.filter (fun y => IsClkLegal (S + N + 2) y), ‖ψ.ofLp y‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hl : IsClkLegal (S + N + 2) y
    · rw [ite_eq_left hl]
    · rw [ite_eq_right hl, hψ y hl, norm_zero, zero_pow two_ne_zero]
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun p _ => encodeClkConfig p.1 p.2)
    (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, isClkLegal_encodeClkConfig p.1 p.2⟩)
    (fun p₁ _ p₂ _ h => encodeClkConfig_injective h)
    (fun y hy => by
      obtain ⟨c, x, rfl⟩ := exists_encodeClkConfig_of_isClkLegal (by omega)
        (Finset.mem_filter.mp hy).2
      exact ⟨⟨c, x⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

theorem widthPenaltyCount_encodeClkConfig {N S : ℕ} (c : ClkConfig (S + N + 2))
    (x y : Fin c.q → Bool) :
    widthPenaltyCount N S (encodeClkConfig c x) =
      widthPenaltyCount N S (encodeClkConfig c y) := by
  unfold widthPenaltyCount
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, widthBondForbidden_eq,
    shapeOf_encodeClkConfig]

/-- Clock-only width penalty of `c : ClkConfig (S + N + 2)` (independent of data qubits). -/
@[expose] def clkWidthPenalty (N S : ℕ) (c : ClkConfig (S + N + 2)) : ℕ :=
  widthPenaltyCount N S (encodeClkConfig c fun _ => false)

/-- Explicit formula for `clkWidthPenalty`. -/
theorem clkWidthPenalty_eq (N S : ℕ) (c : ClkConfig (S + N + 2)) :
    clkWidthPenalty N S c = widthPenaltyCount N S (encodeClkConfig c fun _ => false) :=
  rfl

theorem re_inner_evalHWidth_of_mem_clk {N S : ℕ} {ψ : Qudits (S + N + 2) 12}
    (hψ : ψ ∈ clkKernelSubspace N S) :
    RCLike.re ⟪evalHWidth N S ψ, ψ⟫_ℂ =
      ∑ c : ClkConfig (S + N + 2), (clkWidthPenalty N S c : ℝ) * ‖clkSlice ψ c‖ ^ 2 := by
  rw [re_inner_evalHWidth]
  simp only [EuclideanSpace.norm_sq_eq, clkSlice, Finset.mul_sum]
  rw [← Fintype.sum_sigma']
  have hfilt : ∑ y : Fin (S + N + 2) → Fin 12,
        (widthPenaltyCount N S y : ℝ) * ‖ψ.ofLp y‖ ^ 2 =
      ∑ y ∈ Finset.univ.filter (fun y => IsClkLegal (S + N + 2) y),
        (widthPenaltyCount N S y : ℝ) * ‖ψ.ofLp y‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hl : IsClkLegal (S + N + 2) y
    · rw [ite_eq_left hl]
    · rw [ite_eq_right hl, hψ y hl, norm_zero, zero_pow two_ne_zero, mul_zero]
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun p _ => encodeClkConfig p.1 p.2)
    (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, isClkLegal_encodeClkConfig p.1 p.2⟩)
    (fun p₁ _ p₂ _ h => encodeClkConfig_injective h)
    (fun y hy => by
      obtain ⟨c, x, rfl⟩ := exists_encodeClkConfig_of_isClkLegal (by omega)
        (Finset.mem_filter.mp hy).2
      exact ⟨⟨c, x⟩, Finset.mem_univ _, rfl⟩)
    (fun p _ => by
      dsimp only
      rw [clkWidthPenalty, widthPenaltyCount_encodeClkConfig p.1 (fun _ => false) p.2])

end ClockClassification

end Papers.arxiv_0810_4840
