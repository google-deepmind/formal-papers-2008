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

public import Papers.arxiv_0810_4840.Binomial
public import Papers.arxiv_0810_4840.Defs

import CslibFrontier.Computability.Circuit.Quantum.Classical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jordan Alternating-Projection Algebra, `binomTail` Monotonicity, and Gate Inversion

Pure algebraic and reversible-circuit foundations for witness-preserving Marriott–Watrous
amplification: monotonicity of `binomTail m τ p`, the division-free polynomial Jordan alternating-
projection identities (`norm_sq_altProjOp_eigenvector`, `inner_altProjOp_eigenvectors`), exact
`PhaseGateCode` circuit inversion (`invertPhaseCodes`), and general classical compute-XOR-uncompute
(`classicalRun_compute_xor_uncompute`).

## Main definitions

- `agreeBits`, `agreeEquiv`, `snocEquiv`: agreement-bit bijection for alternating projections.
- `altStepOp`, `altProjOp`: alternating projection operators for an isometry `E` and projector `P₁`.
- `phaseCodeInv`, `invertPhaseCodes`: exact gate-level inverse of a `PhaseGateCode` circuit.

## Main results

- `binomTail_mono`: monotonicity of `binomTail m τ p` in `p ∈ [0, 1]`.
- `norm_sq_altProjOp_eigenvector`, `inner_altProjOp_eigenvectors`: exact squared norm and
  orthogonality of alternating projections on eigenvectors of `E† P₁ E`.
- `matrix_ofPhaseCodes_invertPhaseCodes`, `classicalRun_compute_xor_uncompute`.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Quantum Finset
open scoped BigOperators

/-! ### Monotonicity of `binomTail` -/

section BinomTailMono

/-- `binomTail m τ p` is nonnegative for `p ∈ [0, 1]`. -/
theorem binomTail_nonneg {m τ : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomTail m τ p :=
  Finset.sum_nonneg fun v _ => binomWeight_nonneg hp0 hp1 v

/-- `binomTail m τ p ≤ 1` for `p ∈ [0, 1]`. -/
theorem binomTail_le_one {m τ : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomTail m τ p ≤ 1 := by
  rw [← sum_binomWeight m p]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ =>
    binomWeight_nonneg hp0 hp1 v

/-- `binomTail m τ p` is antitone in the threshold `τ`. -/
theorem binomTail_antitone_thresh {m τ₁ τ₂ : ℕ} (hτ : τ₁ ≤ τ₂) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomTail m τ₂ p ≤ binomTail m τ₁ p := by
  rw [binomTail_eq_sum, binomTail_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) (fun v _ _ =>
    binomWeight_nonneg hp0 hp1 v)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  omega

/-- Equivalence splitting `(Fin (m + 1) → Bool)` into its prefix and last coordinate. -/
def snocEquiv (m : ℕ) : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool where
  toFun v := (Fin.init v, v (Fin.last m))
  invFun p := Fin.snoc p.1 p.2
  left_inv v := Fin.snoc_init_self v
  right_inv p := by ext <;> simp

private theorem binomWeight_snoc (m : ℕ) (p : ℝ) (u : Fin m → Bool) (b : Bool) :
    binomWeight (m + 1) p (Fin.snoc u b) = binomWeight m p u * (if b then p else 1 - p) := by
  rw [binomWeight_eq_prod, binomWeight_eq_prod, Fin.prod_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private theorem trueCount_snoc (m : ℕ) (u : Fin m → Bool) (b : Bool) :
    trueCount (Fin.snoc u b) = trueCount u + (if b then 1 else 0) := by
  rw [trueCount_eq_card, trueCount_eq_card]
  simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private theorem binomTail_zero (τ : ℕ) (p : ℝ) : binomTail 0 τ p = 0 := by
  rw [binomTail_eq_sum]
  refine Finset.sum_eq_zero fun v hv => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, trueCount_zero] at hv
  omega

private theorem binomTail_succ_zero (m : ℕ) (p : ℝ) :
    binomTail (m + 1) 0 p = p + (1 - p) * binomTail m 0 p := by
  rw [binomTail_eq_sum, binomTail_eq_sum]
  rw [Finset.sum_filter, Fintype.sum_equiv (snocEquiv m) _ (fun q : (Fin m → Bool) × Bool =>
    if 0 < trueCount (Fin.snoc q.1 q.2) then binomWeight (m + 1) p (Fin.snoc q.1 q.2) else 0)
    (fun v => by simp [snocEquiv])]
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
  have htrue : (∑ u : Fin m → Bool,
      if 0 < trueCount (Fin.snoc u true) then binomWeight (m + 1) p (Fin.snoc u true) else 0) =
      p := by
    have h1 : ∀ u : Fin m → Bool,
        (if 0 < trueCount (Fin.snoc u true) then binomWeight (m + 1) p (Fin.snoc u true) else 0) =
          binomWeight m p u * p := fun u => by
      rw [trueCount_snoc, binomWeight_snoc]
      simp
    simp_rw [h1, ← Finset.sum_mul, sum_binomWeight, one_mul]
  have hfalse : (∑ u : Fin m → Bool,
      if 0 < trueCount (Fin.snoc u false) then binomWeight (m + 1) p (Fin.snoc u false) else 0) =
      (1 - p) * ∑ u : Fin m → Bool with 0 < trueCount u, binomWeight m p u := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [trueCount_snoc, binomWeight_snoc]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    split_ifs <;> ring
  rw [htrue, hfalse]

private theorem binomTail_succ_succ (m τ : ℕ) (p : ℝ) :
    binomTail (m + 1) (τ + 1) p = p * binomTail m τ p + (1 - p) * binomTail m (τ + 1) p := by
  rw [binomTail_eq_sum, binomTail_eq_sum, binomTail_eq_sum]
  rw [Finset.sum_filter, Fintype.sum_equiv (snocEquiv m) _ (fun q : (Fin m → Bool) × Bool =>
    if τ + 1 < trueCount (Fin.snoc q.1 q.2) then binomWeight (m + 1) p (Fin.snoc q.1 q.2) else 0)
    (fun v => by simp [snocEquiv])]
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
  have htrue : (∑ u : Fin m → Bool,
      if τ + 1 < trueCount (Fin.snoc u true) then
        binomWeight (m + 1) p (Fin.snoc u true) else 0) =
      p * ∑ u : Fin m → Bool with τ < trueCount u, binomWeight m p u := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [trueCount_snoc, binomWeight_snoc]
    simp only [↓reduceIte, Nat.add_lt_add_iff_right]
    split_ifs <;> ring
  have hfalse : (∑ u : Fin m → Bool,
      if τ + 1 < trueCount (Fin.snoc u false) then
        binomWeight (m + 1) p (Fin.snoc u false) else 0) =
      (1 - p) * ∑ u : Fin m → Bool with τ + 1 < trueCount u, binomWeight m p u := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [trueCount_snoc, binomWeight_snoc]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    split_ifs <;> ring
  rw [htrue, hfalse]

/-- **`binomTail m τ p` is monotone in `p ∈ [0, 1]`**. -/
theorem binomTail_mono {m τ : ℕ} {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    binomTail m τ p ≤ binomTail m τ q := by
  have hp1 : p ≤ 1 := hpq.trans hq1
  have hq0 : 0 ≤ q := hp0.trans hpq
  induction m generalizing τ with
  | zero => simp [binomTail_zero]
  | succ m ih =>
    cases τ with
    | zero =>
      rw [binomTail_succ_zero, binomTail_succ_zero]
      have hle : binomTail m 0 p ≤ binomTail m 0 q := ih
      have h1 : binomTail m 0 q ≤ 1 := binomTail_le_one hq0 hq1
      nlinarith
    | succ τ =>
      rw [binomTail_succ_succ, binomTail_succ_succ]
      have h1 : binomTail m τ p ≤ binomTail m τ q := ih
      have h2 : binomTail m (τ + 1) p ≤ binomTail m (τ + 1) q := ih
      have hord : binomTail m (τ + 1) q ≤ binomTail m τ q :=
        binomTail_antitone_thresh (Nat.le_succ τ) hq0 hq1
      nlinarith

end BinomTailMono

/-! ### Abstract Jordan Alternating-Projection Algebra -/

section JordanAltProj

/-- Agreement indicators of an alternating-projection record `r : Fin m → Bool`:
`d_0 = r_0` and `d_t = (r_t == r_{t-1})` for `t ≥ 1`. -/
@[expose] def agreeBits {m : ℕ} (r : Fin m → Bool) : Fin m → Bool :=
  fun i => if h : i.val = 0 then r i else (r i == r ⟨i.val - 1, by omega⟩)

/-- Pointwise formula for `agreeBits`. -/
theorem agreeBits_apply {m : ℕ} (r : Fin m → Bool) (i : Fin m) :
    agreeBits r i = if _ : i.val = 0 then r i else (r i == r ⟨i.val - 1, by omega⟩) := rfl

/-- At index `0`, `agreeBits r` equals `r ⟨0, _⟩`. -/
@[simp]
theorem agreeBits_zero {m : ℕ} (r : Fin m → Bool) (h : 0 < m) :
    agreeBits r ⟨0, h⟩ = r ⟨0, h⟩ := by
  unfold agreeBits; simp

/-- At index `k + 1`, `agreeBits r` compares `r (k + 1)` with `r k`. -/
theorem agreeBits_succ {m : ℕ} (r : Fin m → Bool) {k : ℕ} (hk : k + 1 < m) :
    agreeBits r ⟨k + 1, hk⟩ = (r ⟨k + 1, hk⟩ == r ⟨k, by omega⟩) := by
  unfold agreeBits; simp

/-- Inverse of `agreeBits`: reconstruct `r : Fin m → Bool` from its agreement indicators `d`. -/
private def invAgreeBits {m : ℕ} (d : Fin m → Bool) : Fin m → Bool :=
  fun i =>
    (List.range (i.val + 1)).foldl
      (fun prev j => if h : j < m then (prev == d ⟨j, h⟩) else prev) true

private theorem invAgreeBits_zero {m : ℕ} (d : Fin m → Bool) (h0 : 0 < m) :
    invAgreeBits d ⟨0, h0⟩ = d ⟨0, h0⟩ := by
  simp [invAgreeBits, h0]

private theorem invAgreeBits_succ {m : ℕ} (d : Fin m → Bool) {i : ℕ} (hi : i + 1 < m) :
    invAgreeBits d ⟨i + 1, hi⟩ = (invAgreeBits d ⟨i, by omega⟩ == d ⟨i + 1, hi⟩) := by
  simp only [invAgreeBits, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    hi, ↓reduceDIte]

/-- Bijection between alternating-projection outcome strings and agreement bitstrings. -/
def agreeEquiv (m : ℕ) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun := agreeBits
  invFun := invAgreeBits
  left_inv r := by
    funext i
    rcases i with ⟨i, hi⟩
    induction i with
    | zero =>
      rw [invAgreeBits_zero _ hi]
      simp [agreeBits]
    | succ i ih =>
      rw [invAgreeBits_succ _ hi, ih (by omega)]
      simp only [agreeBits, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      cases r ⟨i, by omega⟩ <;> cases r ⟨i + 1, hi⟩ <;> rfl
  right_inv d := by
    funext i
    rcases i with ⟨i, hi⟩
    cases i with
    | zero =>
      simp only [agreeBits, ↓reduceDIte]
      exact invAgreeBits_zero d hi
    | succ i =>
      simp only [agreeBits, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel,
        invAgreeBits_succ d hi]
      cases invAgreeBits d ⟨i, by omega⟩ <;> cases d ⟨i + 1, hi⟩ <;> rfl

/-- The last recorded bit of `r : Fin m → Bool`, defaulting to `true` when `m = 0`. -/
private def lastBit : (m : ℕ) → (Fin m → Bool) → Bool
  | 0, _ => true
  | m + 1, r => r (Fin.last m)

/-- Polynomial-free step-multiplier recurrence for unnormalized Jordan basis vectors. -/
private def jordanStepCoeff (m : ℕ) (prev b : Bool) (p : ℝ) : ℝ :=
  if m % 2 = 0 then
    if prev then 1 else if b then 1 - p else -p
  else
    if prev then (if b then p else 1) else (if b then 1 - p else -1)

/-- Total scalar coefficient along a record `r : Fin m → Bool`. -/
private def jordanCoeff : (m : ℕ) → ℝ → (Fin m → Bool) → ℝ
  | 0, _, _ => 1
  | m + 1, p, r =>
    jordanCoeff m p (Fin.init r) *
      jordanStepCoeff m (lastBit m (Fin.init r)) (r (Fin.last m)) p

/-- Squared norm of the unnormalized Jordan basis vector for a unit eigenvector with eigenvalue `p`.
-/
private def jordanBaseNormSq (m : ℕ) (prev : Bool) (p : ℝ) : ℝ :=
  if m % 2 = 0 then (if prev then 1 else p * (1 - p))
  else (if prev then p else 1 - p)

private theorem agreeBits_snoc {m : ℕ} (r : Fin (m + 1) → Bool) :
    agreeBits r = Fin.snoc (agreeBits (Fin.init r)) (r (Fin.last m) == lastBit m (Fin.init r)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    cases m with
    | zero =>
      simp [agreeBits, lastBit]
    | succ m =>
      simp only [agreeBits, Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel,
        lastBit, Fin.init]
      rfl
  · rw [Fin.snoc_castSucc]
    by_cases hj : j.val = 0
    · simp [agreeBits, hj, Fin.init]
    · simp only [agreeBits, Fin.val_castSucc, hj, ↓reduceDIte, Fin.init]
      rfl

private theorem jordanCoeff_sq_mul_baseNormSq (m : ℕ) (p : ℝ) (r : Fin m → Bool) :
    (jordanCoeff m p r) ^ 2 * jordanBaseNormSq m (lastBit m r) p =
      binomWeight m p (agreeBits r) := by
  induction m with
  | zero =>
    simp [jordanCoeff, jordanBaseNormSq, lastBit, binomWeight_zero]
  | succ m ih =>
    rw [agreeBits_snoc r, binomWeight_snoc, ← ih (Fin.init r)]
    have hlast : lastBit (m + 1) r = r (Fin.last m) := rfl
    simp only [jordanCoeff, hlast, jordanStepCoeff, jordanBaseNormSq]
    have hmod : (m + 1) % 2 = 0 ↔ m % 2 ≠ 0 := by omega
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [hm, hm1, ↓reduceIte]
      cases lastBit m (Fin.init r) <;> cases r (Fin.last m) <;> simp <;> ring
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, hm1, ↓reduceIte]
      cases lastBit m (Fin.init r) <;> cases r (Fin.last m) <;> simp <;> ring

section Operators

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The alternating projection step operator: `P₁` / `1 - P₁` on even steps, `P₀ = E E†` / `1 - P₀`
on odd steps. -/
@[expose] noncomputable def altStepOp (E : V →ₗᵢ[ℂ] H) (P₁ : H →ₗ[ℂ] H) (t : ℕ) (b : Bool) :
    H →ₗ[ℂ] H :=
  let P₀ : H →ₗ[ℂ] H := E.toLinearMap ∘ₗ E.toLinearMap.adjoint
  if t % 2 = 0 then (if b then P₁ else 1 - P₁) else (if b then P₀ else 1 - P₀)

/-- Explicit formula for `altStepOp` on even step indices. -/
theorem altStepOp_of_even (E : V →ₗᵢ[ℂ] H) (P₁ : H →ₗ[ℂ] H) {t : ℕ} (ht : t % 2 = 0) (b : Bool) :
    altStepOp E P₁ t b = if b then P₁ else 1 - P₁ := by
  unfold altStepOp; rw [ite_eq_left ht]

/-- Explicit formula for `altStepOp` on odd step indices. -/
theorem altStepOp_of_odd (E : V →ₗᵢ[ℂ] H) (P₁ : H →ₗ[ℂ] H) {t : ℕ} (ht : t % 2 ≠ 0) (b : Bool) :
    altStepOp E P₁ t b =
      if b then E.toLinearMap ∘ₗ E.toLinearMap.adjoint
      else 1 - E.toLinearMap ∘ₗ E.toLinearMap.adjoint := by
  unfold altStepOp; rw [ite_eq_right ht]

/-- Product of `m` alternating projections along outcome string `r : Fin m → Bool`. -/
@[expose] noncomputable def altProjOp (E : V →ₗᵢ[ℂ] H) (P₁ : H →ₗ[ℂ] H) :
    (m : ℕ) → (Fin m → Bool) → H →ₗ[ℂ] H
  | 0, _ => 1
  | m + 1, r => altStepOp E P₁ m (r (Fin.last m)) ∘ₗ altProjOp E P₁ m (Fin.init r)

/-- Zero-step alternating projection product is the identity operator. -/
@[simp]
theorem altProjOp_zero (E : V →ₗᵢ[ℂ] H) (P₁ : H →ₗ[ℂ] H) (r : Fin 0 → Bool) :
    altProjOp E P₁ 0 r = 1 := rfl

/-- Step-`(m + 1)` alternating projection product factors as `altStepOp ∘ altProjOp`. -/
theorem altProjOp_succ (E : V →ₗᵢ[ℂ] H) (P₁ : H →ₗ[ℂ] H) (m : ℕ) (r : Fin (m + 1) → Bool) :
    altProjOp E P₁ (m + 1) r =
      altStepOp E P₁ m (r (Fin.last m)) ∘ₗ altProjOp E P₁ m (Fin.init r) := rfl

/-- Unnormalized Jordan basis vector for `ψ : V` and `p : ℝ`. -/
private noncomputable def jordanBaseVec (E : V →ₗᵢ[ℂ] H) (P₁ : H →ₗ[ℂ] H)
    (m : ℕ) (prev : Bool) (p : ℝ) (ψ : V) : H :=
  if m % 2 = 0 then
    if prev then E ψ else P₁ (E ψ) - (p : ℂ) • E ψ
  else
    if prev then P₁ (E ψ) else E ψ - P₁ (E ψ)

private theorem adjoint_comp_self_isometry (E : V →ₗᵢ[ℂ] H) :
    E.toLinearMap.adjoint ∘ₗ E.toLinearMap = 1 := by
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, one_apply_eq_self]
  exact E.inner_map_map u v

private theorem altProjOp_apply_eigenvector (E : V →ₗᵢ[ℂ] H) (P₁ : H →ₗ[ℂ] H)
    (hP₁_idem : P₁ ∘ₗ P₁ = P₁) {ψ : V} {p : ℝ}
    (heig : (E.toLinearMap.adjoint ∘ₗ P₁ ∘ₗ E.toLinearMap) ψ = (p : ℂ) • ψ)
    (m : ℕ) (r : Fin m → Bool) :
    altProjOp E P₁ m r (E ψ) =
      (jordanCoeff m p r : ℂ) • jordanBaseVec E P₁ m (lastBit m r) p ψ := by
  have hP₁P₁ : P₁ (P₁ (E ψ)) = P₁ (E ψ) := LinearMap.congr_fun hP₁_idem (E ψ)
  have hP₀_E : (E.toLinearMap ∘ₗ E.toLinearMap.adjoint) (E ψ) = E ψ := by
    change E ((E.toLinearMap.adjoint ∘ₗ E.toLinearMap) ψ) = E ψ
    rw [adjoint_comp_self_isometry]; rfl
  have hP₀_P₁ : (E.toLinearMap ∘ₗ E.toLinearMap.adjoint) (P₁ (E ψ)) = (p : ℂ) • E ψ := by
    change E ((E.toLinearMap.adjoint ∘ₗ P₁ ∘ₗ E.toLinearMap) ψ) = (p : ℂ) • E ψ
    rw [heig, map_smul]
  induction m with
  | zero =>
    simp [altProjOp, jordanCoeff, jordanBaseVec, lastBit]
  | succ m ih =>
    rw [altProjOp, LinearMap.comp_apply, ih (Fin.init r), map_smul]
    simp only [jordanCoeff, Complex.ofReal_mul, mul_smul]
    congr 1
    have hlast : lastBit (m + 1) r = r (Fin.last m) := rfl
    simp only [altStepOp, jordanStepCoeff, jordanBaseVec, hlast]
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [hm, hm1, ↓reduceIte]
      cases lastBit m (Fin.init r) <;> cases r (Fin.last m)
      · simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.sub_apply, one_apply_eq_self,
          map_sub, map_smul, hP₁P₁, Complex.ofReal_neg]
        module
      · simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_smul, hP₁P₁, Complex.ofReal_sub,
          Complex.ofReal_one]
        module
      · simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.sub_apply, one_apply_eq_self,
          Complex.ofReal_one, one_smul]
      · simp only [↓reduceIte, Complex.ofReal_one, one_smul]
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, hm1, ↓reduceIte]
      cases lastBit m (Fin.init r) <;> cases r (Fin.last m)
      · simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.sub_apply, one_apply_eq_self,
          map_sub, hP₀_E, hP₀_P₁, Complex.ofReal_neg, Complex.ofReal_one]
        module
      · simp only [Bool.false_eq_true, ↓reduceIte, map_sub, hP₀_E, hP₀_P₁, Complex.ofReal_sub,
          Complex.ofReal_one]
        module
      · simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.sub_apply, one_apply_eq_self,
          hP₀_P₁, Complex.ofReal_one, one_smul]
      · simp only [↓reduceIte, hP₀_P₁]

private theorem norm_sq_jordanBaseVec (E : V →ₗᵢ[ℂ] H) (P₁ : H →ₗ[ℂ] H)
    (hP₁_symm : P₁.IsSymmetric) (hP₁_idem : P₁ ∘ₗ P₁ = P₁) {ψ : V} {p : ℝ}
    (heig : (E.toLinearMap.adjoint ∘ₗ P₁ ∘ₗ E.toLinearMap) ψ = (p : ℂ) • ψ)
    (m : ℕ) (prev : Bool) :
    ‖jordanBaseVec E P₁ m prev p ψ‖ ^ 2 = jordanBaseNormSq m prev p * ‖ψ‖ ^ 2 := by
  have hE : ‖E ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by rw [E.norm_map]
  have hinner_P₁ : inner ℂ (E ψ) (P₁ (E ψ)) = ((p * ‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : inner ℂ (E ψ) (P₁ (E ψ)) =
        inner ℂ ψ ((E.toLinearMap.adjoint ∘ₗ P₁ ∘ₗ E.toLinearMap) ψ) := by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right]; rfl
    rw [h1, heig, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    push_cast; rfl
  have hP₁_sq : ‖P₁ (E ψ)‖ ^ 2 = p * ‖ψ‖ ^ 2 := by
    have h1 : ((‖P₁ (E ψ)‖ ^ 2 : ℝ) : ℂ) = inner ℂ (P₁ (E ψ)) (P₁ (E ψ)) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
    have h2 : inner ℂ (P₁ (E ψ)) (P₁ (E ψ)) = inner ℂ (E ψ) (P₁ (E ψ)) := by
      rw [hP₁_symm, ← LinearMap.comp_apply, hP₁_idem]
    exact Complex.ofReal_injective (h1.trans (h2.trans hinner_P₁))
  have hre : RCLike.re (inner ℂ (E ψ) (P₁ (E ψ))) = p * ‖ψ‖ ^ 2 := by
    rw [hinner_P₁, RCLike.re_to_complex, Complex.ofReal_re]
  unfold jordanBaseVec jordanBaseNormSq
  by_cases hm : m % 2 = 0
  · simp only [hm, ↓reduceIte]
    cases prev
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs,
        sq_abs, hP₁_sq, hE, inner_smul_right, ← inner_conj_symm]
      have hre2 : RCLike.re ((p : ℂ) * (starRingEnd ℂ) (inner ℂ (E ψ) (P₁ (E ψ)))) =
          p ^ 2 * ‖ψ‖ ^ 2 := by
        rw [hinner_P₁, Complex.conj_ofReal, ← Complex.ofReal_mul, RCLike.re_to_complex,
          Complex.ofReal_re]
        ring
      rw [hre2]; ring
    · simp only [↓reduceIte, hE, one_mul]
  · simp only [hm, ↓reduceIte]
    cases prev
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [norm_sub_sq (𝕜 := ℂ), hE, hP₁_sq, hre]; ring
    · simp only [↓reduceIte, hP₁_sq]

/-- **Exact squared norm of alternating projections on an eigenvector**. -/
theorem norm_sq_altProjOp_eigenvector (E : V →ₗᵢ[ℂ] H) (P₁ : H →ₗ[ℂ] H)
    (hP₁_symm : P₁.IsSymmetric) (hP₁_idem : P₁ ∘ₗ P₁ = P₁) {ψ : V} {p : ℝ}
    (heig : (E.toLinearMap.adjoint ∘ₗ P₁ ∘ₗ E.toLinearMap) ψ = (p : ℂ) • ψ)
    (m : ℕ) (r : Fin m → Bool) :
    ‖altProjOp E P₁ m r (E ψ)‖ ^ 2 = binomWeight m p (agreeBits r) * ‖ψ‖ ^ 2 := by
  rw [altProjOp_apply_eigenvector E P₁ hP₁_idem heig m r, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_jordanBaseVec E P₁ hP₁_symm hP₁_idem heig,
    ← mul_assoc, jordanCoeff_sq_mul_baseNormSq]

/-- **Exact orthogonality of alternating projections on orthogonal eigenvectors**. -/
theorem inner_altProjOp_eigenvectors (E : V →ₗᵢ[ℂ] H) (P₁ : H →ₗ[ℂ] H)
    (hP₁_symm : P₁.IsSymmetric) (hP₁_idem : P₁ ∘ₗ P₁ = P₁) {ψ ψ' : V} {p p' : ℝ}
    (heig : (E.toLinearMap.adjoint ∘ₗ P₁ ∘ₗ E.toLinearMap) ψ = (p : ℂ) • ψ)
    (heig' : (E.toLinearMap.adjoint ∘ₗ P₁ ∘ₗ E.toLinearMap) ψ' = (p' : ℂ) • ψ')
    (hperp : inner ℂ ψ ψ' = 0) (m : ℕ) (r : Fin m → Bool) :
    inner ℂ (altProjOp E P₁ m r (E ψ)) (altProjOp E P₁ m r (E ψ')) = 0 := by
  rw [altProjOp_apply_eigenvector E P₁ hP₁_idem heig m r,
    altProjOp_apply_eigenvector E P₁ hP₁_idem heig' m r,
    inner_smul_left, inner_smul_right]
  have hEE : inner ℂ (E ψ) (E ψ') = 0 := by rw [E.inner_map_map, hperp]
  have hEP : inner ℂ (E ψ) (P₁ (E ψ')) = 0 := by
    have h1 : inner ℂ (E ψ) (P₁ (E ψ')) =
        inner ℂ ψ ((E.toLinearMap.adjoint ∘ₗ P₁ ∘ₗ E.toLinearMap) ψ') := by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right]; rfl
    rw [h1, heig', inner_smul_right, hperp, mul_zero]
  have hPE : inner ℂ (P₁ (E ψ)) (E ψ') = 0 := by
    rw [hP₁_symm, hEP]
  have hPP : inner ℂ (P₁ (E ψ)) (P₁ (E ψ')) = 0 := by
    rw [hP₁_symm, ← LinearMap.comp_apply, hP₁_idem, hEP]
  suffices h0 : inner ℂ (jordanBaseVec E P₁ m (lastBit m r) p ψ)
      (jordanBaseVec E P₁ m (lastBit m r) p' ψ') = 0 by simp [h0]
  unfold jordanBaseVec
  by_cases hm : m % 2 = 0
  · simp only [hm, ↓reduceIte]
    cases lastBit m r
    · simp only [Bool.false_eq_true, ↓reduceIte, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, hEE, hEP, hPE, hPP, mul_zero, sub_self]
    · simp [hEE]
  · simp only [hm, ↓reduceIte]
    cases lastBit m r
    · simp [inner_sub_left, inner_sub_right, hEE, hEP, hPE, hPP]
    · simp [hPP]

end Operators

end JordanAltProj

/-! ### Inverting `PhaseGateCode` Circuits and General Compute-XOR-Uncompute -/

section GateInversion

/-- Invert a single `PhaseGateCode` (Hadamard and classical gates are self-inverse; phase gates
toggle their `inv` flag). -/
@[expose] def phaseCodeInv : PhaseGateCode → PhaseGateCode
  | (false, g) => (false, g)
  | (true, inv, t, cs) => (true, !inv, t, cs)

/-- Invert a list of `PhaseGateCode`s by inverting each gate and reversing the list. -/
@[expose] def invertPhaseCodes (gs : List PhaseGateCode) : List PhaseGateCode :=
  (gs.map phaseCodeInv).reverse

theorem wellFormed_phaseCodeInv {m : ℕ} {c : PhaseGateCode} :
    (phaseCodeInv c).WellFormed m ↔ c.WellFormed m := by
  rcases c with ⟨b, inv, t, cs⟩
  cases b <;> rfl

theorem wellFormed_invertPhaseCodes {m : ℕ} {gs : List PhaseGateCode}
    (hgs : ∀ c ∈ gs, c.WellFormed m) :
    ∀ c ∈ invertPhaseCodes gs, c.WellFormed m := by
  intro c hc
  rw [invertPhaseCodes, List.mem_reverse] at hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  exact wellFormed_phaseCodeInv.mpr (hgs c' hc')

private theorem mul_self_toPlacedGate_gateCode {m : ℕ} {g : GateCode} {p : PlacedGate m}
    (hp : GateCode.toPlacedGate? m g = some p) : p.matrix * p.matrix = 1 := by
  have hofPerm_sq : ∀ {k : ℕ} (σ : Equiv.Perm (Fin k → Bool)),
      (∀ x, σ (σ x) = x) → Gate.ofPerm σ * Gate.ofPerm σ = 1 := fun σ hσ => by
    apply Subtype.ext
    change (Gate.ofPerm σ).1 * (Gate.ofPerm σ).1 = 1
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Gate.ofPerm_apply]
    rw [Finset.sum_eq_single (σ x)]
    · simp only [↓reduceIte, mul_one]
      exact if_congr ⟨fun h => by rw [h, hσ], fun h => by rw [h, hσ]⟩ rfl rfl
    · intro z _ hz
      simp [hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hofInv_sq : ∀ {k : ℕ} {f : (Fin k → Bool) → Fin k → Bool} (hf : Function.Involutive f),
      Gate.ofInvolutive f hf * Gate.ofInvolutive f hf = 1 := fun hf =>
    hofPerm_sq (hf.toPerm _) hf
  have hgate_sq : p.gate * p.gate = 1 := by
    match g, hp with
    | (true, t, []), hp =>
      obtain ⟨_, ⟨rfl⟩⟩ := Option.dite_none_right_eq_some.mp hp
      exact Gate.hadamard_mul_self
    | (true, t, _ :: _), hp => simp [GateCode.toPlacedGate?] at hp
    | (false, t, []), hp =>
      obtain ⟨_, ⟨rfl⟩⟩ := Option.dite_none_right_eq_some.mp hp
      exact hofInv_sq _
    | (false, t, [c]), hp =>
      obtain ⟨_, ⟨rfl⟩⟩ := Option.dite_none_right_eq_some.mp hp
      exact hofInv_sq _
    | (false, t, [c₁, c₂]), hp =>
      obtain ⟨_, ⟨rfl⟩⟩ := Option.dite_none_right_eq_some.mp hp
      exact hofInv_sq _
    | (false, t, _ :: _ :: _ :: _), hp => simp [GateCode.toPlacedGate?] at hp
  unfold PlacedGate.matrix
  rw [← map_mul, hgate_sq, map_one]

private theorem mul_ctrlPhase_matrix {m k : ℕ} (inv : Bool) (e : Fin k ↪ Fin m) :
    (PlacedGate.ctrlPhase (!inv) e).matrix * (PlacedGate.ctrlPhase inv e).matrix = 1 := by
  apply Subtype.ext
  change (PlacedGate.ctrlPhase (!inv) e).matrix.1 * (PlacedGate.ctrlPhase inv e).matrix.1 = 1
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [PlacedGate.ctrlPhase_matrix_apply]
  rw [Finset.sum_eq_single x]
  · by_cases hyx : y = x
    · subst hyx
      by_cases h : ∀ i, y (e i) = true
      · cases inv <;> simp [h]
      · simp [h]
    · simp [hyx]
  · intro z _ hz; simp [hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem mul_toPlacedGate_phaseCodeInv {m : ℕ} {c : PhaseGateCode} {p p' : PlacedGate m}
    (hp : PhaseGateCode.toPlacedGate? m c = some p)
    (hp' : PhaseGateCode.toPlacedGate? m (phaseCodeInv c) = some p') :
    p'.matrix * p.matrix = 1 := by
  match c, hp, hp' with
  | (false, g), hp, hp' =>
    have heq : p' = p := Option.some.inj (hp'.symm.trans hp)
    subst heq
    exact mul_self_toPlacedGate_gateCode hp
  | (true, inv, t, []), hp, hp' =>
    obtain ⟨ht, ⟨rfl⟩⟩ := Option.dite_none_right_eq_some.mp hp
    obtain ⟨_, ⟨rfl⟩⟩ := Option.dite_none_right_eq_some.mp hp'
    exact mul_ctrlPhase_matrix inv _
  | (true, inv, t, [c]), hp, hp' =>
    obtain ⟨h, ⟨rfl⟩⟩ := Option.dite_none_right_eq_some.mp hp
    obtain ⟨_, ⟨rfl⟩⟩ := Option.dite_none_right_eq_some.mp hp'
    exact mul_ctrlPhase_matrix inv _
  | (true, _, _, _ :: _ :: _), hp, _ => simp [PhaseGateCode.toPlacedGate?] at hp

theorem matrix_ofPhaseCodes_invertPhaseCodes {m : ℕ} {gs : List PhaseGateCode}
    (hgs : ∀ c ∈ gs, c.WellFormed m) :
    Circuit.matrix (Circuit.ofPhaseCodes m (invertPhaseCodes gs)) =
      (Circuit.matrix (Circuit.ofPhaseCodes m gs))⁻¹ := by
  induction gs with
  | nil => simp [invertPhaseCodes, Circuit.ofPhaseCodes]
  | cons c gs ih =>
    have hc : c.WellFormed m := hgs c List.mem_cons_self
    have hgs' : ∀ c' ∈ gs, c'.WellFormed m := fun c' hc' => hgs c' (List.mem_cons_of_mem _ hc')
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (PhaseGateCode.isSome_toPlacedGate?_iff.mpr hc)
    obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp
      (PhaseGateCode.isSome_toPlacedGate?_iff.mpr (wellFormed_phaseCodeInv.mpr hc))
    have hinv_cons : invertPhaseCodes (c :: gs) = invertPhaseCodes gs ++ [phaseCodeInv c] := by
      simp [invertPhaseCodes]
    have hfilt_app : Circuit.ofPhaseCodes m (invertPhaseCodes gs ++ [phaseCodeInv c]) =
        Circuit.ofPhaseCodes m (invertPhaseCodes gs) ++ [p'] := by
      simp [Circuit.ofPhaseCodes, List.filterMap_append, hp']
    have hfilt_cons : Circuit.ofPhaseCodes m (c :: gs) = p :: Circuit.ofPhaseCodes m gs := by
      simp [Circuit.ofPhaseCodes, hp]
    rw [hinv_cons, hfilt_app, hfilt_cons, Circuit.matrix_append, Circuit.matrix_cons,
      Circuit.matrix_cons, Circuit.matrix_nil, one_mul, ih hgs', mul_inv_rev]
    congr 1
    exact eq_inv_of_mul_eq_one_left (mul_toPlacedGate_phaseCodeInv hp hp')

theorem eval_ofPhaseCodes_invertPhaseCodes {m : ℕ} {gs : List PhaseGateCode}
    (hgs : ∀ c ∈ gs, c.WellFormed m) (ψ : Qubits m) :
    Circuit.eval (Circuit.ofPhaseCodes m (invertPhaseCodes gs))
      (Circuit.eval (Circuit.ofPhaseCodes m gs) ψ) = ψ := by
  rw [← Circuit.eval_append, Circuit.eval, Circuit.matrix_append,
    matrix_ofPhaseCodes_invertPhaseCodes hgs, inv_mul_cancel, unitaryEquiv_one]

theorem eval_ofPhaseCodes_invertPhaseCodes_right {m : ℕ} {gs : List PhaseGateCode}
    (hgs : ∀ c ∈ gs, c.WellFormed m) (ψ : Qubits m) :
    Circuit.eval (Circuit.ofPhaseCodes m gs)
      (Circuit.eval (Circuit.ofPhaseCodes m (invertPhaseCodes gs)) ψ) = ψ := by
  rw [← Circuit.eval_append, Circuit.eval, Circuit.matrix_append,
    matrix_ofPhaseCodes_invertPhaseCodes hgs, mul_inv_cancel, unitaryEquiv_one]

theorem classicalRun_reverse_eq_classicalUnrun {N : ℕ} (gs : List GateCode) (x : Fin N → Bool) :
    GateCode.classicalRun gs.reverse x = GateCode.classicalUnrun gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, GateCode.classicalRun_append, GateCode.classicalRun_cons,
      GateCode.classicalRun_nil, GateCode.classicalUnrun_cons, ih]

theorem classicalStep_update_of_not_mem {N : ℕ} (g : GateCode) (r : Fin N) (b : Bool)
    (ht : g.2.1 ≠ r.val) (hc : r.val ∉ g.2.2) (x : Fin N → Bool) :
    GateCode.classicalStep g (Function.update x r b) =
      Function.update (GateCode.classicalStep g x) r b := by
  refine funext_readBit fun p => ?_
  have hall : g.2.2.all (readBit (Function.update x r b)) = g.2.2.all (readBit x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    refine forall₂_congr fun c hc' => ?_
    have hcr : c ≠ r.val := fun h => hc (h ▸ hc')
    by_cases hcN : c < N
    · rw [readBit_of_lt _ hcN, readBit_of_lt _ hcN,
        Function.update_of_ne (fun h => hcr (congrArg Fin.val h))]
    · rw [readBit_of_le _ (not_lt.mp hcN), readBit_of_le _ (not_lt.mp hcN)]
  by_cases hpr : p = r.val
  · subst hpr
    rw [GateCode.readBit_classicalStep, readBit_of_lt _ r.isLt, readBit_of_lt _ r.isLt,
      Function.update_self, Function.update_self]
    simp [Ne.symm ht]
  · rw [GateCode.readBit_classicalStep, hall]
    by_cases hpN : p < N
    · rw [readBit_of_lt _ hpN, readBit_of_lt _ hpN,
        Function.update_of_ne (fun h => hpr (congrArg Fin.val h)),
        Function.update_of_ne (fun h => hpr (congrArg Fin.val h)),
        ← readBit_of_lt x hpN, ← readBit_of_lt (GateCode.classicalStep g x) hpN,
        GateCode.readBit_classicalStep]
    · rw [readBit_of_le _ (not_lt.mp hpN), readBit_of_le _ (not_lt.mp hpN)]
      simp [show ¬(p = g.2.1 ∧ g.2.1 < N) by omega]

theorem classicalRun_compute_xor_uncompute {N : ℕ} {gs : List GateCode}
    (hgs : GateCode.IsClassical N gs) {r src : ℕ} (hr : r < N) (_hsrc : src < N) (_hne : r ≠ src)
    (ht : ∀ g ∈ gs, g.2.1 ≠ r) (hc : ∀ g ∈ gs, r ∉ g.2.2) (x : Fin N → Bool) :
    GateCode.classicalRun (gs ++ [(false, r, [src])] ++ gs.reverse) x =
      Function.update x ⟨r, hr⟩ (x ⟨r, hr⟩ ^^ readBit (GateCode.classicalRun gs x) src) := by
  have hunrun_upd : ∀ (L : List GateCode) (b : Bool) (y : Fin N → Bool),
      (∀ g ∈ L, g.2.1 ≠ r) → (∀ g ∈ L, r ∉ g.2.2) →
      GateCode.classicalUnrun L (Function.update y ⟨r, hr⟩ b) =
        Function.update (GateCode.classicalUnrun L y) ⟨r, hr⟩ b := by
    intro L b y htL hcL
    induction L generalizing y with
    | nil => rfl
    | cons g L ih =>
      rw [GateCode.classicalUnrun_cons, GateCode.classicalUnrun_cons,
        ih y (fun g' hg' => htL g' (List.mem_cons_of_mem _ hg'))
          (fun g' hg' => hcL g' (List.mem_cons_of_mem _ hg')),
        classicalStep_update_of_not_mem g ⟨r, hr⟩ b (htL g List.mem_cons_self)
          (hcL g List.mem_cons_self)]
  have hstep : GateCode.classicalStep (false, r, [src]) (GateCode.classicalRun gs x) =
      Function.update (GateCode.classicalRun gs x) ⟨r, hr⟩
        ((GateCode.classicalRun gs x) ⟨r, hr⟩ ^^ readBit (GateCode.classicalRun gs x) src) := by
    simp [GateCode.classicalStep, hr]
  have hkeep_r : (GateCode.classicalRun gs x) ⟨r, hr⟩ = x ⟨r, hr⟩ := by
    rw [← readBit_fin (GateCode.classicalRun gs x) ⟨r, hr⟩,
      ← readBit_fin x ⟨r, hr⟩]
    exact GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ht g hg) x
  rw [GateCode.classicalRun_append, GateCode.classicalRun_append, GateCode.classicalRun_cons,
    GateCode.classicalRun_nil, hstep, hkeep_r, classicalRun_reverse_eq_classicalUnrun,
    hunrun_upd gs _ _ ht hc, GateCode.classicalUnrun_classicalRun hgs]

theorem isClassical_reverse {N : ℕ} {gs : List GateCode} (hgs : GateCode.IsClassical N gs) :
    GateCode.IsClassical N gs.reverse := fun g hg => hgs g (List.mem_reverse.mp hg)

end GateInversion


end Papers.arxiv_0810_4840
