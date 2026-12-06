module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Kai-Min Chung, Zhenming
   Liu, Michael Mitzenmacher, Rafail Ostrovsky, "AMS Without 4-Wise Independence on Product
   Domains", arXiv:0806.4790, https://arxiv.org/abs/0806.4790. Original paper copyright (c) 2008
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Foundations.Data.Finset.Median
public import CslibFrontier.Probability.KWiseIndependent
public import CslibFrontier.Probability.KWiseIndependent.Trinomial
public import CslibFrontier.Probability.MedianOfMeans
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_0806_4790.CaseTwo
public import Papers.arxiv_0806_4790.Defs
public import Papers.arxiv_0806_4790.GeneralVariance
import CslibFrontier.Foundations.Algebra.FiniteMagnitude
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Fintype.Grid
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Streaming Algorithms, Theorem 1, Theorem 2, and Corollaries 1–2 (`arXiv:0806.4790`)

This module formalizes the one-pass randomized streaming algorithms and space/accuracy theorems of
Braverman, Chung, Liu, Mitzenmacher, and Ostrovsky, *"AMS Without 4-Wise Independence on Product
Domains"* (`arXiv:0806.4790`):

* **Generic median-of-means amplification (`productMoM`)** and **Theorem 2
  (`main.tex:517-524`)**: given any streaming algorithm maintaining one instance of the product
  sketch `Y` in `b` bits, `2 r` groups of `s₁` parallel copies estimate `‖v‖²` within
  `[(1 - ε) ‖v‖², (1 + ε) ‖v‖²]` with probability `≥ 1 - δ` in `2 r s₁ b` bits
  (`O(3^k ε⁻² log(1/δ) b)` bits).
* **Concrete `k`-dimensional empirical independence sketch (`indepMoM`, `indepMoML2`)**:
  generalizes Figure 1 (`main.tex:304-316`) to arbitrary `k`, instantiated with the explicit
  4-wise independent trinomial polynomial hash family `Cslib.Probability.trinomialPolyHash`
  (`O(log n)` seed bits per coordinate) and binary signs `bitSign`, with both public-coin
  (`SpaceLE`) and seed-inclusive (`exists_injOn_iUnion_reachable_*`) bit-complexity guarantees.
* **Theorem 1 (`main.tex:485-501`)**: one-pass `k = 2` randomized streaming
  algorithm estimating `‖v‖²` within relative error `ε` (and hence also additive error `ε`, since
  `‖v‖² ≤ 1 / 2`) with failure probability `≤ δ` and seed-inclusive space
  `O(ε⁻² log(1/δ) (log m + log n))`.
* **Corollary 2 (`main.tex:528-534`)** and **Corollary 1 (`main.tex:198-205`)**: one-pass
  randomized streaming algorithms estimating `‖v‖²` and `‖v‖` (via `Real.sqrt`) on `k`-tuple
  streams within relative error `ε` with failure probability `≤ δ` and seed-inclusive space
  `O((k + 1) 3^k ε⁻² log(1/δ) (log m + log n))` (uniformly in `k, n, m, ε, δ`, and hence
  `O_k(3^k ε⁻² log(1/δ) (log m + log n))` for fixed `k`).

## Main definitions

* `Papers.arxiv_0806_4790.momSamples`, `Papers.arxiv_0806_4790.momGroups`: explicit group
  size `s₁ = ⌈3 · 3^k / ε²⌉` and repetition parameter `r = ⌈log(1/δ) / log(9/8)⌉`.
* `Papers.arxiv_0806_4790.productMoMSketch`, `Papers.arxiv_0806_4790.productMoM`:
  median-of-means amplification of an arbitrary single-copy product-sketch streaming algorithm.
* `Papers.arxiv_0806_4790.IndepSingleState`, `Papers.arxiv_0806_4790.indepSingleStoredAlg`:
  one-pass seed-storing `k`-tuple empirical independence sketch.
* `Papers.arxiv_0806_4790.indepMoM`, `Papers.arxiv_0806_4790.indepMoML2`: randomized one-pass
  streaming algorithms for `‖v‖²` and `‖v‖`.

## Main results

* `Papers.arxiv_0806_4790.theorem_main1`, `Papers.arxiv_0806_4790.theorem_main1_asymptotic`:
  Theorem 2 (`main.tex:517-524`).
* `Papers.arxiv_0806_4790.theorem_case2`, `Papers.arxiv_0806_4790.theorem_case2_asymptotic`:
  Theorem 1 (`main.tex:485-501`).
* `Papers.arxiv_0806_4790.corollary_l2_sq_independence`,
  `Papers.arxiv_0806_4790.corollary_l2_sq_independence_asymptotic`: Corollary 2
  (`main.tex:528-534`).
* `Papers.arxiv_0806_4790.corollary_l2_independence`,
  `Papers.arxiv_0806_4790.corollary_l2_independence_asymptotic`: Corollary 1
  (`main.tex:198-205`).
-/

public section

namespace Papers.arxiv_0806_4790

open Finset Fintype Cslib.Probability Cslib.Streaming
open scoped BigOperators

/-! ### Explicit median-of-means parameters and logarithmic bounds -/

/-- Number of independent copies averaged in each group: `s₁ = ⌈3 · 3^k / ε²⌉`. -/
noncomputable def momSamples (k : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (3 * (3 : ℝ) ^ k / ε ^ 2)

/-- Half the number of independent median groups: `r = ⌈log(1 / δ) / log(9 / 8)⌉`. -/
noncomputable def momGroups (δ : ℝ) : ℕ :=
  Nat.ceil (Real.log (1 / δ) / Real.log (9 / 8))

theorem momSamples_mul_sq_ge (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    3 * (3 : ℝ) ^ k ≤ (momSamples k ε : ℝ) * ε ^ 2 := by
  unfold momSamples
  have hsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  exact (div_le_iff₀ hsq).mp (Nat.le_ceil _)

theorem momSamples_pos (k : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < momSamples k ε := by
  have h := momSamples_mul_sq_ge k hε
  by_contra! h0
  have heq : momSamples k ε = 0 := Nat.le_zero.mp h0
  rw [heq, Nat.cast_zero, zero_mul] at h
  have hpos : (0 : ℝ) < 3 * (3 : ℝ) ^ k := by positivity
  linarith

theorem momSamples_le_of_lt_one (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (momSamples k ε : ℝ) ≤ 4 * (3 : ℝ) ^ k / ε ^ 2 := by
  unfold momSamples
  have hsq : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hsq1 : ε ^ 2 ≤ 1 := by nlinarith
  have hpow : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hnonneg : 0 ≤ 3 * (3 : ℝ) ^ k / ε ^ 2 := by positivity
  have hceil : (Nat.ceil (3 * (3 : ℝ) ^ k / ε ^ 2) : ℝ) < 3 * (3 : ℝ) ^ k / ε ^ 2 + 1 :=
    Nat.ceil_lt_add_one hnonneg
  have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ k / ε ^ 2 := by
    rw [le_div_iff₀ hsq, one_mul]
    linarith
  have hrhs : 3 * (3 : ℝ) ^ k / ε ^ 2 + (3 : ℝ) ^ k / ε ^ 2 = 4 * (3 : ℝ) ^ k / ε ^ 2 := by ring
  linarith

private theorem one_ninth_le_log_nine_eighths : (1 / 9 : ℝ) ≤ Real.log (9 / 8) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 9)
  have hinv : Real.log (9 / 8 : ℝ) = -Real.log (8 / 9 : ℝ) := by
    rw [show (9 / 8 : ℝ) = (8 / 9 : ℝ)⁻¹ by norm_num, Real.log_inv]
  linarith

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hinv : Real.log (2 : ℝ) = -Real.log (1 / 2 : ℝ) := by
    rw [one_div, Real.log_inv, neg_neg]
  linarith

theorem eight_ninths_pow_momGroups_le {δ : ℝ} (hδ0 : 0 < δ) :
    (8 / 9 : ℝ) ^ momGroups δ ≤ δ := by
  have hlog98 : 0 < Real.log (9 / 8 : ℝ) :=
    lt_of_lt_of_le (by norm_num) one_ninth_le_log_nine_eighths
  have hceil : Real.log (1 / δ) / Real.log (9 / 8) ≤ (momGroups δ : ℝ) := Nat.le_ceil _
  have hmul : Real.log (1 / δ) ≤ (momGroups δ : ℝ) * Real.log (9 / 8) :=
    (div_le_iff₀ hlog98).mp hceil
  have hlog_pow : Real.log ((8 / 9 : ℝ) ^ momGroups δ) ≤ Real.log δ := by
    rw [Real.log_pow, show (8 / 9 : ℝ) = (9 / 8 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have hlog_inv : Real.log (1 / δ) = -Real.log δ := by
      rw [one_div, Real.log_inv]
    linarith
  have hpos : (0 : ℝ) < (8 / 9 : ℝ) ^ momGroups δ := by positivity
  exact (Real.log_le_log_iff hpos hδ0).mp hlog_pow

theorem momGroups_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < momGroups δ := by
  unfold momGroups
  have hlog98 : 0 < Real.log (9 / 8 : ℝ) :=
    lt_of_lt_of_le (by norm_num) one_ninth_le_log_nine_eighths
  have hlogδ : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; exact hδ1)
  exact Nat.ceil_pos.mpr (div_pos hlogδ hlog98)

theorem momGroups_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (momGroups δ : ℝ) ≤ 9 * (Real.log (1 / δ) + 1) := by
  unfold momGroups
  have hlog98 : (1 / 9 : ℝ) ≤ Real.log (9 / 8) := one_ninth_le_log_nine_eighths
  have hlog98_pos : 0 < Real.log (9 / 8 : ℝ) := lt_of_lt_of_le (by norm_num) hlog98
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; exact hδ1.le)
  have hceil : (Nat.ceil (Real.log (1 / δ) / Real.log (9 / 8)) : ℝ) <
      Real.log (1 / δ) / Real.log (9 / 8) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hlogδ hlog98_pos.le)
  have hdiv : Real.log (1 / δ) / Real.log (9 / 8) ≤ 9 * Real.log (1 / δ) := by
    rw [div_le_iff₀ hlog98_pos]
    nlinarith
  linarith

theorem momGroups_le_of_le_half {δ : ℝ} (hδ0 : 0 < δ) (hδh : δ ≤ 1 / 2) :
    (momGroups δ : ℝ) ≤ 11 * Real.log (1 / δ) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (1 / δ) := by
    refine half_le_log_two.trans (Real.log_le_log (by norm_num) ?_)
    rw [le_div_iff₀ hδ0]
    linarith
  have hlog98 : (1 / 9 : ℝ) ≤ Real.log (9 / 8) := one_ninth_le_log_nine_eighths
  have hlog98_pos : 0 < Real.log (9 / 8 : ℝ) := lt_of_lt_of_le (by norm_num) hlog98
  have hlogδ : 0 ≤ Real.log (1 / δ) := by linarith
  have hceil : (momGroups δ : ℝ) < Real.log (1 / δ) / Real.log (9 / 8) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hlogδ hlog98_pos.le)
  have hdiv : Real.log (1 / δ) / Real.log (9 / 8) ≤ 9 * Real.log (1 / δ) := by
    rw [div_le_iff₀ hlog98_pos]
    nlinarith
  linarith

/-- Elementary upper bound `(Nat.clog 2 N : ℝ) ≤ 2 * Real.log N + 1` for `N ≥ 2`. -/
private theorem nat_clog_two_le_real_log {N : ℕ} (hN : 2 ≤ N) :
    (Nat.clog 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) + 1 := by
  have hpos : 0 < Nat.clog 2 N := Nat.clog_pos (by norm_num) (by omega)
  have hlt : 2 ^ (Nat.clog 2 N - 1) < N := by
    by_contra! hle
    have := (Nat.clog_le_iff_le_pow one_lt_two).mpr hle
    omega
  have hltR : ((2 : ℝ) ^ (Nat.clog 2 N - 1)) < (N : ℝ) := by exact_mod_cast hlt
  have hlog := Real.log_lt_log (by positivity) hltR
  rw [Real.log_pow] at hlog
  have hsub : ((Nat.clog 2 N - 1 : ℕ) : ℝ) = (Nat.clog 2 N : ℝ) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  rw [hsub] at hlog
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have hnonneg : (0 : ℝ) ≤ (Nat.clog 2 N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (Nat.clog 2 N : ℝ) := by exact_mod_cast hpos
    linarith
  nlinarith

/-! ### Bit-string packing for parallel streaming copies -/

private def gridBitsEquiv (a c b : ℕ) : (Fin a × Fin c) × Fin b ≃ Fin (a * c * b) :=
  ((finProdFinEquiv (m := a) (n := c)).prodCongr (Equiv.refl (Fin b))).trans
    (finProdFinEquiv (m := a * c) (n := b))

/-- Pack a `Fin a × Fin c` grid of `b`-bit strings into a single `(a * c * b)`-bit string. -/
private def packGridBits {a c b : ℕ} (f : Fin a → Fin c → Cslib.BitString b) :
    Cslib.BitString (a * c * b) :=
  fun t ↦
    let p := (gridBitsEquiv a c b).symm t
    f p.1.1 p.1.2 p.2

private theorem packGridBits_injective {a c b : ℕ} :
    Function.Injective (@packGridBits a c b) := by
  intro f₁ f₂ h
  funext i l j
  have ht := congrFun h (gridBitsEquiv a c b ((i, l), j))
  simpa only [packGridBits, Equiv.symm_apply_apply] using ht

/-! ### Generic median-of-means product sketch & Theorem 2 -/

section GenericMoM

variable {ι σ Y : Type*} {k n : ℕ}

/-- Median-of-means amplification of a single-copy streaming algorithm family `base` using
`2 * r` groups of `s₁` independent seed tuples `ω i l : Fin k → ι` (`main.tex:517-524`). -/
noncomputable def productMoMSketch (base : (Fin k → ι) → Algorithm σ (Fin k → Fin n) ℝ)
    (r s₁ : ℕ) (ω : Fin (2 * r) → Fin s₁ → Fin k → ι) :
    Algorithm (Fin (2 * r) → Fin s₁ → σ) (Fin k → Fin n) ℝ where
  init := fun i l ↦ (base (ω i l)).init
  update q a := fun i l ↦ (base (ω i l)).update (q i l) a
  output q := Cslib.median fun i ↦ 𝔼 l, (base (ω i l)).output (q i l)

/-- Randomized median-of-means streaming algorithm drawing `2 * r * s₁` independent uniform
`k`-tuples of hash seeds (`main.tex:517-524`). -/
noncomputable def productMoM [Fintype ι] [Nonempty ι]
    (base : (Fin k → ι) → Algorithm σ (Fin k → Fin n) ℝ) (r s₁ : ℕ) :
    Randomized (Fin (2 * r) → Fin s₁ → σ) (Fin k → Fin n) ℝ :=
  (PMF.uniformOfFintype (Fin (2 * r) → Fin s₁ → Fin k → ι)).map (productMoMSketch base r s₁)

private theorem stateFrom_productMoMSketch
    (base : (Fin k → ι) → Algorithm σ (Fin k → Fin n) ℝ) (r s₁ : ℕ)
    (ω : Fin (2 * r) → Fin s₁ → Fin k → ι) (q : Fin (2 * r) → Fin s₁ → σ)
    (s : List (Fin k → Fin n)) :
    (productMoMSketch base r s₁ ω).stateFrom q s =
      fun i l ↦ (base (ω i l)).stateFrom (q i l) s := by
  induction s generalizing q with
  | nil => rfl
  | cons a xs ih =>
    rw [Algorithm.stateFrom_cons, ih]
    rfl

theorem state_productMoMSketch (base : (Fin k → ι) → Algorithm σ (Fin k → Fin n) ℝ) (r s₁ : ℕ)
    (ω : Fin (2 * r) → Fin s₁ → Fin k → ι) (s : List (Fin k → Fin n)) :
    (productMoMSketch base r s₁ ω).state s = fun i l ↦ (base (ω i l)).state s :=
  stateFrom_productMoMSketch base r s₁ ω _ s

theorem run_productMoMSketch (base : (Fin k → ι) → Algorithm σ (Fin k → Fin n) ℝ) (r s₁ : ℕ)
    (ω : Fin (2 * r) → Fin s₁ → Fin k → ι) (s : List (Fin k → Fin n)) :
    (productMoMSketch base r s₁ ω).run s =
      medianOfMeans (fun θ : Fin k → ι ↦ (base θ).run s) ω := by
  rw [Algorithm.run, state_productMoMSketch]
  rfl

/-- Public-coin space bound: if each single-copy algorithm `base θ` uses at most `b` bits, then
`productMoM base r s₁` uses at most `2 * r * s₁ * b` bits. -/
theorem spaceLE_productMoM [Fintype ι] [Nonempty ι]
    (base : (Fin k → ι) → Algorithm σ (Fin k → Fin n) ℝ) {r s₁ m b : ℕ}
    (hbase : ∀ θ, (base θ).SpaceLE m b) :
    (productMoM base r s₁).SpaceLE m (2 * r * s₁ * b) := by
  intro A hA
  rw [productMoM, PMF.support_map] at hA
  obtain ⟨ω, -, rfl⟩ := hA
  choose enc henc using fun i l ↦ hbase (ω i l)
  refine ⟨fun q ↦ packGridBits fun i l ↦ enc i l (q i l), ?_⟩
  rintro q₁ ⟨s₁', hs₁', rfl⟩ q₂ ⟨s₂', hs₂', rfl⟩ hEq
  have hgrid := packGridBits_injective hEq
  funext i l
  simp only [state_productMoMSketch] at hgrid ⊢
  have hij := congrFun (congrFun hgrid i) l
  exact henc i l ((base (ω i l)).state_mem_reachable hs₁')
    ((base (ω i l)).state_mem_reachable hs₂') hij

/-- Seed-inclusive space bound: if a single `b`-bit encoding injects all states reachable from any
seed tuple `θ`, then a single `(2 * r * s₁ * b)`-bit encoding injects all states reachable by
`productMoMSketch` from any seed array `ω`. -/
theorem exists_injOn_iUnion_reachable_productMoM
    (base : (Fin k → ι) → Algorithm σ (Fin k → Fin n) ℝ) {r s₁ m b : ℕ}
    (hbase : ∃ enc : σ → Cslib.BitString b, Set.InjOn enc (⋃ θ, (base θ).reachable m)) :
    ∃ enc : (Fin (2 * r) → Fin s₁ → σ) → Cslib.BitString (2 * r * s₁ * b),
      Set.InjOn enc (⋃ ω, (productMoMSketch base r s₁ ω).reachable m) := by
  obtain ⟨enc, henc⟩ := hbase
  refine ⟨fun q ↦ packGridBits fun i l ↦ enc (q i l), ?_⟩
  rintro q₁ hq₁ q₂ hq₂ hEq
  obtain ⟨_, ⟨ω₁, rfl⟩, s₁', hs₁', rfl⟩ := hq₁
  obtain ⟨_, ⟨ω₂, rfl⟩, s₂', hs₂', rfl⟩ := hq₂
  have hgrid := packGridBits_injective hEq
  funext i l
  simp only [state_productMoMSketch] at hgrid ⊢
  have hij := congrFun (congrFun hgrid i) l
  exact henc
    (Set.mem_iUnion.mpr ⟨ω₁ i l, (base (ω₁ i l)).state_mem_reachable hs₁'⟩)
    (Set.mem_iUnion.mpr ⟨ω₂ i l, (base (ω₂ i l)).state_mem_reachable hs₂'⟩) hij

/-- Seed-density error bound for `productMoMSketch` via Lemma 2 and
`Cslib.Probability.dens_abs_medianOfMeans_sub_gt_le`. -/
theorem dens_productMoMSketch_error_le [Fintype ι] [Fintype Y] [DecidableEq Y]
    {h : ι → Fin n → Y} {sgn : Y → ℝ} (hh : IsKWiseIndependentHash 4 h)
    (hsgn : ∀ y, sgn y ^ 2 = 1) (hsgn₀ : 𝔼 y, sgn y = 0)
    (base : (Fin k → ι) → Algorithm σ (Fin k → Fin n) ℝ)
    {v : (Fin k → Fin n) → ℝ} {s : List (Fin k → Fin n)}
    (hrun : ∀ θ, (base θ).run s = productSketch h sgn θ v)
    {r s₁ : ℕ} {ε : ℝ} (hε : 0 < ε) (hs₁ : 3 * (3 : ℝ) ^ k ≤ (s₁ : ℝ) * ε ^ 2) :
    (Finset.dens {ω : Fin (2 * r) → Fin s₁ → Fin k → ι |
      ε * sqL2Norm v < |(productMoMSketch base r s₁ ω).run s - sqL2Norm v|} : ℝ) ≤
      (8 / 9) ^ r := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [pow_zero]
    exact_mod_cast Finset.dens_le_one
  have hι := hh.nonempty
  set g : (Fin k → ι) → ℝ := fun θ ↦ productSketch h sgn θ v
  have hrun' : ∀ ω, (productMoMSketch base r s₁ ω).run s = medianOfMeans g ω := fun ω ↦ by
    rw [run_productMoMSketch]
    simp only [g, hrun]
  simp only [hrun']
  obtain ⟨hmean, hvar⟩ := lemma_main hh hsgn hsgn₀ v
  rcases (sqL2Norm_nonneg v).eq_or_lt with hzero | hpos
  · have hv0 : v = 0 := sqL2Norm_eq_zero_iff.mp hzero.symm
    have hg0 : ∀ θ, g θ = 0 := fun θ ↦ by simp only [g, hv0, productSketch_zero]
    have hempty : ({ω : Fin (2 * r) → Fin s₁ → Fin k → ι |
        ε * sqL2Norm v < |medianOfMeans g ω - sqL2Norm v|} : Finset _) = ∅ := by
      have : Nonempty (Fin (2 * r)) := ⟨⟨0, by omega⟩⟩
      refine Finset.filter_false_of_mem fun ω _ ↦ ?_
      simp only [medianOfMeans, hg0, Finset.expect_const_zero, Cslib.median_const, ← hzero,
        mul_zero, sub_zero, abs_zero, not_lt, le_refl]
    rw [hempty, Finset.dens_empty, NNRat.cast_zero]
    positivity
  · have hs₁_ne : NeZero s₁ := ⟨by
      rintro rfl
      simp only [Nat.cast_zero, zero_mul] at hs₁
      have : (0 : ℝ) < 3 * (3 : ℝ) ^ k := by positivity
      linarith⟩
    have hvar3 : 3 * 𝔼 θ : Fin k → ι, (g θ - 𝔼 θ', g θ') ^ 2 ≤
        (s₁ : ℝ) * (ε * sqL2Norm v) ^ 2 := by
      have hsqnn : 0 ≤ sqL2Norm v ^ 2 := sq_nonneg _
      calc 3 * 𝔼 θ : Fin k → ι, (g θ - 𝔼 θ', g θ') ^ 2
          ≤ 3 * ((3 : ℝ) ^ k * (𝔼 θ : Fin k → ι, g θ) ^ 2) := by gcongr
        _ = (3 * (3 : ℝ) ^ k) * sqL2Norm v ^ 2 := by rw [hmean]; ring
        _ ≤ ((s₁ : ℝ) * ε ^ 2) * sqL2Norm v ^ 2 := by gcongr
        _ = (s₁ : ℝ) * (ε * sqL2Norm v) ^ 2 := by ring
    have hmean_g : 𝔼 θ : Fin k → ι, g θ = sqL2Norm v := hmean
    have hdens := dens_abs_medianOfMeans_sub_gt_le (r := r) g (mul_pos hε hpos) hvar3
    simpa only [hmean_g] using hdens

/-- Correctness of `productMoM` (`Solves`) for any statistic `v s`. -/
theorem solves_productMoM [Fintype ι] [Nonempty ι] [Fintype Y] [DecidableEq Y]
    {h : ι → Fin n → Y} {sgn : Y → ℝ} (hh : IsKWiseIndependentHash 4 h)
    (hsgn : ∀ y, sgn y ^ 2 = 1) (hsgn₀ : 𝔼 y, sgn y = 0)
    (v : List (Fin k → Fin n) → (Fin k → Fin n) → ℝ)
    (base : (Fin k → ι) → Algorithm σ (Fin k → Fin n) ℝ) {m r s₁ : ℕ}
    (hrun : ∀ s : List (Fin k → Fin n), s.length ≤ m →
      ∀ θ, (base θ).run s = productSketch h sgn θ (v s))
    {ε δ : ℝ} (hε : 0 < ε) (hs₁ : 3 * (3 : ℝ) ^ k ≤ (s₁ : ℝ) * ε ^ 2)
    (hδ : (8 / 9 : ℝ) ^ r ≤ δ) :
    (productMoM base r s₁).Solves δ
      (fun s y ↦ (1 - ε) * sqL2Norm (v s) ≤ y ∧ y ≤ (1 + ε) * sqL2Norm (v s)) m := by
  classical
  intro s hs
  rw [productMoM, Randomized.errorProb_map_uniformOfFintype]
  have hsub : (Finset.univ.filter fun ω : Fin (2 * r) → Fin s₁ → Fin k → ι ↦
        ¬((1 - ε) * sqL2Norm (v s) ≤ (productMoMSketch base r s₁ ω).run s ∧
          (productMoMSketch base r s₁ ω).run s ≤ (1 + ε) * sqL2Norm (v s))) =
      Finset.univ.filter fun ω : Fin (2 * r) → Fin s₁ → Fin k → ι ↦
        ε * sqL2Norm (v s) < |(productMoMSketch base r s₁ ω).run s - sqL2Norm (v s)| := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le, lt_abs]
    constructor
    · rintro (h1 | h2)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h1 | h2)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  have hcast : (Finset.dens {ω : Fin (2 * r) → Fin s₁ → Fin k → ι |
      ¬((1 - ε) * sqL2Norm (v s) ≤ (productMoMSketch base r s₁ ω).run s ∧
        (productMoMSketch base r s₁ ω).run s ≤ (1 + ε) * sqL2Norm (v s))} : ℝ) =
      (Finset.dens {ω : Fin (2 * r) → Fin s₁ → Fin k → ι |
        ε * sqL2Norm (v s) < |(productMoMSketch base r s₁ ω).run s - sqL2Norm (v s)|} : ℝ) := by
    exact_mod_cast congrArg Finset.dens hsub
  rw [hcast]
  exact (dens_productMoMSketch_error_le hh hsgn hsgn₀ base (hrun s hs) hε hs₁).trans hδ

/-- **Theorem 2 (`main.tex:517-524`)**:
let `v` be an arbitrary vector statistic on length-`≤ m` streams of `k`-tuples in `[n]^k`, and let
`ε, δ ∈ (0, 1)`. If a streaming algorithm family `base` maintains one instance of the product
sketch `Y` in `b` bits (both public-coin and, if supplied, seed-inclusively), then `productMoM`
estimates `‖v(s)‖²` within `[(1 - ε) ‖v(s)‖², (1 + ε) ‖v(s)‖²]` with failure probability at most
`δ` using `B = 2 * momGroups δ * momSamples k ε * b ≤ 72 * 3^k * ε⁻² * (log(1/δ) + 1) * b` bits. -/
theorem theorem_main1 [Fintype ι] [Nonempty ι] [Fintype Y] [DecidableEq Y]
    {h : ι → Fin n → Y} {sgn : Y → ℝ} (hh : IsKWiseIndependentHash 4 h)
    (hsgn : ∀ y, sgn y ^ 2 = 1) (hsgn₀ : 𝔼 y, sgn y = 0)
    (v : List (Fin k → Fin n) → (Fin k → Fin n) → ℝ)
    (base : (Fin k → ι) → Algorithm σ (Fin k → Fin n) ℝ) {m b : ℕ}
    (hrun : ∀ s : List (Fin k → Fin n), s.length ≤ m →
      ∀ θ, (base θ).run s = productSketch h sgn θ (v s))
    (hspace : ∀ θ, (base θ).SpaceLE m b)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let r := momGroups δ
    let s₁ := momSamples k ε
    let B := 2 * r * s₁ * b
    (productMoM base r s₁).Solves δ
        (fun s y ↦ (1 - ε) * sqL2Norm (v s) ≤ y ∧ y ≤ (1 + ε) * sqL2Norm (v s)) m ∧
      (productMoM base r s₁).SpaceLE m B ∧
      (B : ℝ) ≤ 72 * (3 : ℝ) ^ k * (1 / ε ^ 2) * (Real.log (1 / δ) + 1) * (b : ℝ) := by
  intro r s₁ B
  refine ⟨solves_productMoM hh hsgn hsgn₀ v base hrun hε0 (momSamples_mul_sq_ge k hε0)
      (eight_ninths_pow_momGroups_le hδ0),
    spaceLE_productMoM base hspace, ?_⟩
  have hr := momGroups_le hδ0 hδ1
  have hs := momSamples_le_of_lt_one k hε0 hε1
  have hB : (B : ℝ) = 2 * (r : ℝ) * (s₁ : ℝ) * (b : ℝ) := by
    simp only [B, Nat.cast_mul, Nat.cast_ofNat]
  rw [hB]
  have h1 : 2 * (r : ℝ) * (s₁ : ℝ) ≤ 72 * (3 : ℝ) ^ k * (1 / ε ^ 2) * (Real.log (1 / δ) + 1) := by
    have hmul : (r : ℝ) * (s₁ : ℝ) ≤ (9 * (Real.log (1 / δ) + 1)) * (4 * (3 : ℝ) ^ k / ε ^ 2) :=
      mul_le_mul hr hs (Nat.cast_nonneg _) (by
        have : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; exact hδ1.le)
        linarith)
    have hrhs : 2 * ((9 * (Real.log (1 / δ) + 1)) * (4 * (3 : ℝ) ^ k / ε ^ 2)) =
        72 * (3 : ℝ) ^ k * (1 / ε ^ 2) * (Real.log (1 / δ) + 1) := by ring
    linarith
  exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg b)

/-- Asymptotic form of Theorem 2 (`main.tex:517-524`) for `δ ≤ 1 / 2`:
pure multiplicative space bound `B ≤ 88 * 3^k * ε⁻² * log(1 / δ) * b`, together with the
seed-inclusive encoding bound whenever `base` admits a seed-inclusive `b`-bit encoding. -/
theorem theorem_main1_asymptotic [Fintype ι] [Nonempty ι] [Fintype Y] [DecidableEq Y]
    {h : ι → Fin n → Y} {sgn : Y → ℝ} (hh : IsKWiseIndependentHash 4 h)
    (hsgn : ∀ y, sgn y ^ 2 = 1) (hsgn₀ : 𝔼 y, sgn y = 0)
    (v : List (Fin k → Fin n) → (Fin k → Fin n) → ℝ)
    (base : (Fin k → ι) → Algorithm σ (Fin k → Fin n) ℝ) {m b : ℕ}
    (hrun : ∀ s : List (Fin k → Fin n), s.length ≤ m →
      ∀ θ, (base θ).run s = productSketch h sgn θ (v s))
    (hspace : ∃ enc : σ → Cslib.BitString b, Set.InjOn enc (⋃ θ, (base θ).reachable m))
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδh : δ ≤ 1 / 2) :
    let r := momGroups δ
    let s₁ := momSamples k ε
    let B := 2 * r * s₁ * b
    (productMoM base r s₁).Solves δ
        (fun s y ↦ (1 - ε) * sqL2Norm (v s) ≤ y ∧ y ≤ (1 + ε) * sqL2Norm (v s)) m ∧
      (∃ enc : (Fin (2 * r) → Fin s₁ → σ) → Cslib.BitString B,
        Set.InjOn enc (⋃ ω, (productMoMSketch base r s₁ ω).reachable m)) ∧
      (B : ℝ) ≤ 88 * (3 : ℝ) ^ k * (1 / ε ^ 2) * Real.log (1 / δ) * (b : ℝ) := by
  intro r s₁ B
  have hδ1 : δ < 1 := lt_of_le_of_lt hδh (by norm_num)
  refine ⟨solves_productMoM hh hsgn hsgn₀ v base hrun hε0 (momSamples_mul_sq_ge k hε0)
      (eight_ninths_pow_momGroups_le hδ0),
    exists_injOn_iUnion_reachable_productMoM base hspace, ?_⟩
  have hr := momGroups_le_of_le_half hδ0 hδh
  have hs := momSamples_le_of_lt_one k hε0 hε1
  have hB : (B : ℝ) = 2 * (r : ℝ) * (s₁ : ℝ) * (b : ℝ) := by
    simp only [B, Nat.cast_mul, Nat.cast_ofNat]
  rw [hB]
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; exact hδ1.le)
  have h1 : 2 * (r : ℝ) * (s₁ : ℝ) ≤ 88 * (3 : ℝ) ^ k * (1 / ε ^ 2) * Real.log (1 / δ) := by
    have hmul : (r : ℝ) * (s₁ : ℝ) ≤ (11 * Real.log (1 / δ)) * (4 * (3 : ℝ) ^ k / ε ^ 2) :=
      mul_le_mul hr hs (Nat.cast_nonneg _) (by positivity)
    have hrhs : 2 * ((11 * Real.log (1 / δ)) * (4 * (3 : ℝ) ^ k / ε ^ 2)) =
        88 * (3 : ℝ) ^ k * (1 / ε ^ 2) * Real.log (1 / δ) := by ring
    linarith
  exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg b)

end GenericMoM

/-! ### Concrete `k`-dimensional independence streaming sketch (`main.tex:304-321, 508, 526-534`) -/

section ConcreteIndepSketch

/-- Seed-storing memory state of one copy of the `k`-dimensional empirical independence sketch
(generalizing Figure 1, `main.tex:304-316`): stores the `k` hash seeds, stream length `len`,
joint counter `joint = ∑_{a ∈ s} ∏ j, sgn (h (θ j) (a j))`, and `k` marginal counters
`marg j = ∑_{a ∈ s} sgn (h (θ j) (a j))`. -/
@[ext] structure IndepSingleState (ι : Type*) (k : ℕ) where
  /-- The `k` independent 4-wise independent hash seeds. -/
  seeds : Fin k → ι
  /-- Number of stream items processed so far. -/
  len : ℕ
  /-- Joint tug-of-war counter `t₀`. -/
  joint : ℤ
  /-- Coordinate marginal tug-of-war counters `t_1, …, t_k`. -/
  marg : Fin k → ℤ

/-- Single-copy one-pass streaming algorithm maintaining the product sketch `Y` for the
`k`-dimensional empirical independence vector `independenceDiffVec s`, storing its seeds in
memory so that `update` and `output` do not depend on `θ`. -/
noncomputable def indepSingleStoredAlg {ι Y : Type*} {k n : ℕ} (h : ι → Fin n → Y) (sgn : Y → ℤ)
    (θ : Fin k → ι) : Algorithm (IndepSingleState ι k) (Fin k → Fin n) ℝ where
  init := ⟨θ, 0, 0, 0⟩
  update q a :=
    ⟨q.seeds,
     q.len + 1,
     q.joint + ∏ j : Fin k, sgn (h (q.seeds j) (a j)),
     fun j ↦ q.marg j + sgn (h (q.seeds j) (a j))⟩
  output q :=
    if q.len = 0 then 0
    else (((q.joint : ℝ) / (q.len : ℝ)) -
      ∏ j : Fin k, ((q.marg j : ℝ) / (q.len : ℝ))) ^ 2

private theorem stateFrom_indepSingleStoredAlg {ι Y : Type*} {k n : ℕ} (h : ι → Fin n → Y)
    (sgn : Y → ℤ) (θ : Fin k → ι) (q : IndepSingleState ι k) (s : List (Fin k → Fin n)) :
    (indepSingleStoredAlg h sgn θ).stateFrom q s =
      ⟨q.seeds,
       q.len + s.length,
       q.joint + (s.map fun a ↦ ∏ j : Fin k, sgn (h (q.seeds j) (a j))).sum,
       fun j ↦ q.marg j + (s.map fun a ↦ sgn (h (q.seeds j) (a j))).sum⟩ := by
  induction s generalizing q with
  | nil =>
    ext
    · rfl
    · simp [Algorithm.stateFrom_nil]
    · simp [Algorithm.stateFrom_nil]
    · simp [Algorithm.stateFrom_nil]
  | cons a xs ih =>
    rw [Algorithm.stateFrom_cons, ih]
    simp only [indepSingleStoredAlg, List.length_cons, List.map_cons, List.sum_cons]
    ext
    · rfl
    · dsimp; omega
    · dsimp; omega
    · dsimp; omega

theorem state_indepSingleStoredAlg {ι Y : Type*} {k n : ℕ} (h : ι → Fin n → Y) (sgn : Y → ℤ)
    (θ : Fin k → ι) (s : List (Fin k → Fin n)) :
    (indepSingleStoredAlg h sgn θ).state s =
      ⟨θ,
       s.length,
       (s.map fun a ↦ ∏ j : Fin k, sgn (h (θ j) (a j))).sum,
       fun j ↦ (s.map fun a ↦ sgn (h (θ j) (a j))).sum⟩ := by
  rw [Algorithm.state, stateFrom_indepSingleStoredAlg]
  ext <;> simp [indepSingleStoredAlg]

/-- Exact output identity for `indepSingleStoredAlg`: on every non-empty stream `s` (and on all
streams whenever `0 < k`), `indepSingleStoredAlg` computes the exact product sketch `Y` of
`independenceDiffVec s`. -/
theorem run_indepSingleStoredAlg_eq_productSketch {ι Y : Type*} {k n : ℕ} (h : ι → Fin n → Y)
    (sgn : Y → ℤ) (θ : Fin k → ι) (s : List (Fin k → Fin n)) (hs : s ≠ [] ∨ 0 < k) :
    (indepSingleStoredAlg h sgn θ).run s =
      productSketch h (fun y ↦ (sgn y : ℝ)) θ (independenceDiffVec s) := by
  rw [Algorithm.run, state_indepSingleStoredAlg]
  rcases eq_or_ne s [] with rfl | hne
  · have hk : 0 < k := hs.resolve_left (not_not.mpr rfl)
    simp only [indepSingleStoredAlg, List.length_nil, ↓reduceIte, independenceDiffVec_nil hk,
      productSketch_zero]
  · have hlen : s.length ≠ 0 := (List.length_pos_of_ne_nil hne).ne'
    simp only [indepSingleStoredAlg, hlen, ↓reduceIte]
    rw [productSketch_eq_sq_sum, sum_independenceDiffVec_mul_productHash]
    have hjoint : (((s.map fun a ↦ ∏ j : Fin k, sgn (h (θ j) (a j))).sum : ℤ) : ℝ) =
        (s.map fun a ↦ productHash h (fun y ↦ (sgn y : ℝ)) θ a).sum := by
      rw [Int.cast_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun a _ ↦ ?_
      simp [productHash_eq_prod, Int.cast_prod]
    have hmarg : ∀ j : Fin k, (((s.map fun a ↦ sgn (h (θ j) (a j))).sum : ℤ) : ℝ) =
        (s.map fun a ↦ (sgn (h (θ j) (a j)) : ℝ)).sum := fun j ↦ by
      rw [Int.cast_list_sum, List.map_map]; rfl
    simp only [hjoint, hmarg]

/-- At `k = 2`, `indepSingleStoredAlg` agrees identically on every stream with the 2-D sketch
routine `twoDApproxAlg` of Figure 1 (`main.tex:304-316`). -/
theorem run_indepSingleStoredAlg_two_eq_twoDApproxAlg {ι Y : Type*} {n : ℕ} (h : ι → Fin n → Y)
    (sgn : Y → ℤ) (θ₁ θ₂ : ι) (s : List (Fin 2 → Fin n)) :
    (indepSingleStoredAlg h sgn ![θ₁, θ₂]).run s = (twoDApproxAlg h sgn θ₁ θ₂).run s := by
  rw [run_indepSingleStoredAlg_eq_productSketch h sgn ![θ₁, θ₂] s (Or.inr (by norm_num)),
    run_twoDApproxAlg_eq_productSketch]

/-- Counter range bounds on streams of length at most `m`. -/
private theorem indepSingleStoredAlg_mem_bounds {ι Y : Type*} {k n : ℕ} (h : ι → Fin n → Y)
    {sgn : Y → ℤ} (hsgn : ∀ y, |sgn y| ≤ 1) (θ : Fin k → ι) {m : ℕ}
    {s : List (Fin k → Fin n)} (hs : s.length ≤ m) :
    let q := (indepSingleStoredAlg h sgn θ).state s
    q.len ≤ m ∧ q.joint ∈ Finset.Icc (-(m : ℤ)) m ∧
      ∀ j : Fin k, q.marg j ∈ Finset.Icc (-(m : ℤ)) m := by
  intro q
  dsimp only [q]
  rw [state_indepSingleStoredAlg]
  refine ⟨hs, Finset.mem_Icc.mpr (abs_le.mp ?_), fun j ↦ Finset.mem_Icc.mpr (abs_le.mp ?_)⟩
  · have hprod : ∀ a : Fin k → Fin n, |∏ j : Fin k, sgn (h (θ j) (a j))| ≤ 1 := fun a ↦ by
      induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
      | empty => simp
      | cons j t hj ih =>
        rw [Finset.prod_cons, abs_mul]
        nlinarith [hsgn (h (θ j) (a j)), abs_nonneg (sgn (h (θ j) (a j))),
          abs_nonneg (∏ i ∈ t, sgn (h (θ i) (a i)))]
    exact (List.abs_sum_map_le hprod s).trans (by exact_mod_cast hs : ((s.length : ℕ) : ℤ) ≤ m)
  · exact (List.abs_sum_map_le (fun a ↦ hsgn (h (θ j) (a j))) s).trans
      (by exact_mod_cast hs : ((s.length : ℕ) : ℤ) ≤ m)

private def indepSingleStateEquiv (ι : Type*) (k : ℕ) :
    IndepSingleState ι k ≃ (Fin k → ι) × ℕ × ℤ × (Fin k → ℤ) where
  toFun q := (q.seeds, q.len, q.joint, q.marg)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Seed-inclusive single-copy space bound for `indepSingleStoredAlg`: on streams of length `≤ m`,
all reachable states across all seed tuples `θ : Fin k → ι` inject into `b` bits whenever
`|ι|^k * (m + 1) * (2 m + 1)^(k + 1) ≤ 2^b`. -/
theorem exists_injOn_iUnion_reachable_indepSingleStoredAlg {ι Y : Type*} [Fintype ι] {k n : ℕ}
    (h : ι → Fin n → Y) {sgn : Y → ℤ} (hsgn : ∀ y, |sgn y| ≤ 1) {m b : ℕ}
    (hb : Fintype.card ι ^ k * (m + 1) * (2 * m + 1) ^ (k + 1) ≤ 2 ^ b) :
    ∃ enc : IndepSingleState ι k → Cslib.BitString b,
      Set.InjOn enc (⋃ θ, (indepSingleStoredAlg h sgn θ).reachable m) := by
  classical
  let T : Finset (IndepSingleState ι k) :=
    ((Finset.univ : Finset (Fin k → ι)) ×ˢ
      (Finset.Iic m ×ˢ
        (Finset.Icc (-(m : ℤ)) m ×ˢ
          Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-(m : ℤ)) m))).map
      (indepSingleStateEquiv ι k).symm.toEmbedding
  refine Algorithm.exists_injOn_of_subset_finset (T := T) ?_ ?_
  · rintro _ ⟨_, ⟨θ, rfl⟩, s, hs, rfl⟩
    have hbd := indepSingleStoredAlg_mem_bounds h hsgn θ hs
    simp only [Finset.mem_coe, T, Finset.mem_map_equiv, Equiv.symm_symm]
    simp only [indepSingleStateEquiv, Equiv.coe_fn_mk, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.mem_Iic, Fintype.mem_piFinset]
    exact ⟨hbd.1, hbd.2.1, hbd.2.2⟩
  · have hIcc : #(Finset.Icc (-(m : ℤ)) m) = 2 * m + 1 := by
      rw [Int.card_Icc]
      omega
    have hcard : #T = Fintype.card ι ^ k * (m + 1) * (2 * m + 1) ^ (k + 1) := by
      simp only [T, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, Fintype.card_fin, Nat.card_Iic, Fintype.card_piFinset, hIcc]
      ring
    rwa [hcard]

/-- Explicit single-copy bit budget for `trinomialPolyHash (trinomialStep n 1) 4 n 1`:
`4 * k * trinomialDeg n 1 + Nat.clog 2 (m + 1) + (k + 1) * Nat.clog 2 (2 * m + 1)`. -/
def trinomialIndepSingleBits (n m k : ℕ) : ℕ :=
  4 * k * trinomialDeg n 1 + Nat.clog 2 (m + 1) + (k + 1) * Nat.clog 2 (2 * m + 1)

/-- Seed type for the explicit 4-wise independent trinomial sign hash on `Fin n`. -/
abbrev TrinomialSeed (n : ℕ) : Type :=
  Fin 4 → Fin (2 ^ trinomialDeg n 1)

/-- The explicit 4-wise independent trinomial 1-bit hash family on `Fin n` from `CslibFrontier`. -/
noncomputable def trinomialSignHash (n : ℕ) : TrinomialSeed n → Fin n → Fin (2 ^ 1) :=
  trinomialPolyHash (trinomialStep n 1) 4 n 1

theorem isKWiseIndependentHash_trinomialSignHash (n : ℕ) :
    IsKWiseIndependentHash 4 (trinomialSignHash n) :=
  isKWiseIndependentHash_trinomialPolyHash (le_two_pow_trinomialDeg n 1) (le_trinomialDeg n 1)

theorem card_trinomialSeed (n : ℕ) :
    Fintype.card (TrinomialSeed n) = 2 ^ (4 * trinomialDeg n 1) := by
  simp only [TrinomialSeed, Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm]

theorem trinomialIndepSingleBits_spec (n m k : ℕ) :
    Fintype.card (TrinomialSeed n) ^ k * (m + 1) * (2 * m + 1) ^ (k + 1) ≤
      2 ^ trinomialIndepSingleBits n m k := by
  have h0 : Fintype.card (TrinomialSeed n) ^ k = 2 ^ (4 * k * trinomialDeg n 1) := by
    rw [card_trinomialSeed, ← pow_mul]
    congr 1
    ring
  have h1 : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog one_lt_two (m + 1)
  have h2 : (2 * m + 1) ^ (k + 1) ≤ 2 ^ ((k + 1) * Nat.clog 2 (2 * m + 1)) := by
    calc (2 * m + 1) ^ (k + 1) ≤ (2 ^ Nat.clog 2 (2 * m + 1)) ^ (k + 1) :=
          Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two (2 * m + 1)) (k + 1)
      _ = 2 ^ ((k + 1) * Nat.clog 2 (2 * m + 1)) := by rw [← pow_mul, mul_comm]
  calc Fintype.card (TrinomialSeed n) ^ k * (m + 1) * (2 * m + 1) ^ (k + 1)
      = 2 ^ (4 * k * trinomialDeg n 1) * (m + 1) * (2 * m + 1) ^ (k + 1) := by rw [h0]
    _ ≤ 2 ^ (4 * k * trinomialDeg n 1) * 2 ^ Nat.clog 2 (m + 1) *
          2 ^ ((k + 1) * Nat.clog 2 (2 * m + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    _ = 2 ^ trinomialIndepSingleBits n m k := by
        rw [trinomialIndepSingleBits, pow_add, pow_add]

/-- Logarithmic upper bound on `trinomialIndepSingleBits n m k` valid for all `n, m, k : ℕ`:
`bSingle ≤ 48 * (k + 1) * (Real.log (m + 2) + Real.log (n + 2))`. -/
theorem trinomialIndepSingleBits_le_real_log (n m k : ℕ) :
    (trinomialIndepSingleBits n m k : ℝ) ≤
      48 * ((k : ℝ) + 1) * (Real.log ((m : ℝ) + 2) + Real.log ((n : ℝ) + 2)) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have hlogn : (1 / 2 : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hlogm : (1 / 2 : ℝ) ≤ Real.log ((m : ℝ) + 2) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  have hdeg_nat : trinomialDeg n 1 ≤ 3 * Nat.clog 2 (max n 2) := by
    have h := trinomialDeg_le_three_mul n 1
    have h1 : 1 ≤ Nat.clog 2 (max n 2) := Nat.clog_pos one_lt_two (by omega)
    have hmax : max (Nat.clog 2 (max n 2)) (max 1 1) = Nat.clog 2 (max n 2) := by omega
    rwa [hmax] at h
  have hclog_n : (Nat.clog 2 (max n 2) : ℝ) ≤ 4 * Real.log ((n : ℝ) + 2) := by
    have h1 := nat_clog_two_le_real_log (N := max n 2) (le_max_right n 2)
    have hle : ((max n 2 : ℕ) : ℝ) ≤ (n : ℝ) + 2 := by
      have : max n 2 ≤ n + 2 := by omega
      exact_mod_cast this
    have h2 : Real.log ((max n 2 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_le_log (by positivity) hle
    linarith
  have hdeg : (trinomialDeg n 1 : ℝ) ≤ 12 * Real.log ((n : ℝ) + 2) := by
    have h1 : (trinomialDeg n 1 : ℝ) ≤ 3 * (Nat.clog 2 (max n 2) : ℝ) := by exact_mod_cast hdeg_nat
    linarith
  have hclog_2m1 : (Nat.clog 2 (2 * m + 1) : ℝ) ≤ 6 * Real.log ((m : ℝ) + 2) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [mul_zero, zero_add, Nat.clog_one_right, Nat.cast_zero]
      linarith
    · have h1 := nat_clog_two_le_real_log (N := 2 * m + 1) (by omega)
      have hsq : ((2 * m + 1 : ℕ) : ℝ) ≤ ((m : ℝ) + 2) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have h2 : Real.log ((2 * m + 1 : ℕ) : ℝ) ≤ 2 * Real.log ((m : ℝ) + 2) := by
        calc Real.log ((2 * m + 1 : ℕ) : ℝ) ≤ Real.log (((m : ℝ) + 2) ^ 2) :=
              Real.log_le_log (by positivity) hsq
          _ = 2 * Real.log ((m : ℝ) + 2) := by rw [Real.log_pow]; norm_num
      linarith
  have hclog_m1 : (Nat.clog 2 (m + 1) : ℝ) ≤ 6 * Real.log ((m : ℝ) + 2) := by
    have hmono : Nat.clog 2 (m + 1) ≤ Nat.clog 2 (2 * m + 1) := Nat.clog_mono_right 2 (by omega)
    exact (Nat.cast_le.mpr hmono).trans hclog_2m1
  unfold trinomialIndepSingleBits
  push_cast
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

/-- For `2 ≤ m` and `2 ≤ n`, `Real.log (m + 2) ≤ 2 * Real.log m` and
`Real.log (n + 2) ≤ 2 * Real.log n`, yielding a pure `Real.log m + Real.log n` bound. -/
theorem trinomialIndepSingleBits_le_real_log_of_ge_two {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (k : ℕ) :
    (trinomialIndepSingleBits n m k : ℝ) ≤
      96 * ((k : ℝ) + 1) * (Real.log (m : ℝ) + Real.log (n : ℝ)) := by
  have hbase := trinomialIndepSingleBits_le_real_log n m k
  have hm_sq : (m : ℝ) + 2 ≤ (m : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hn_sq : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hlogm : Real.log ((m : ℝ) + 2) ≤ 2 * Real.log (m : ℝ) := by
    calc Real.log ((m : ℝ) + 2) ≤ Real.log ((m : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) hm_sq
      _ = 2 * Real.log (m : ℝ) := by rw [Real.log_pow]; norm_num
  have hlogn : Real.log ((n : ℝ) + 2) ≤ 2 * Real.log (n : ℝ) := by
    calc Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) hn_sq
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- The explicit randomized one-pass streaming algorithm for `‖v‖²` on `k`-tuples in `[n]^k`,
instantiated with `trinomialSignHash n` and `bitSign`. -/
noncomputable def indepMoM (n k r s₁ : ℕ) :
    Randomized (Fin (2 * r) → Fin s₁ → IndepSingleState (TrinomialSeed n) k)
      (Fin k → Fin n) ℝ :=
  productMoM (indepSingleStoredAlg (trinomialSignHash n) bitSign) r s₁

/-- Square-root post-processed variant of `indepMoM` for estimating the unsquared `ℓ₂` distance
`‖v‖` (Corollary 1, `main.tex:198-205`). -/
noncomputable def indepMoML2 (n k r s₁ : ℕ) :
    Randomized (Fin (2 * r) → Fin s₁ → IndepSingleState (TrinomialSeed n) k)
      (Fin k → Fin n) ℝ :=
  (indepMoM n k r s₁).map fun A ↦ A.reduce [] id Real.sqrt

/-- Elementary bridge from relative approximation of `x²` to relative approximation of `x`:
if `x ≥ 0`, `ε ≥ 0`, and `|z - x²| ≤ ε x²`, then `|√z - x| ≤ ε x`. -/
theorem abs_sqrt_sub_le_of_abs_sub_sq_le {z x ε : ℝ} (hx : 0 ≤ x) (hε : 0 ≤ ε)
    (h : |z - x ^ 2| ≤ ε * x ^ 2) :
    |Real.sqrt z - x| ≤ ε * x := by
  rw [abs_le] at h ⊢
  constructor
  · by_cases hε1 : 1 ≤ ε
    · have h1 : (1 - ε) * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hx
      have h2 : 0 ≤ Real.sqrt z := Real.sqrt_nonneg z
      linarith
    · push Not at hε1
      have hnn : 0 ≤ (1 - ε) * x := mul_nonneg (by linarith) hx
      have hsq : ((1 - ε) * x) ^ 2 ≤ z := by
        have h1 : (1 - ε) ^ 2 ≤ 1 - ε := by nlinarith
        have h2 : ((1 - ε) * x) ^ 2 = (1 - ε) ^ 2 * x ^ 2 := by ring
        nlinarith [sq_nonneg x]
      have hle : (1 - ε) * x ≤ Real.sqrt z := Real.le_sqrt_of_sq_le hsq
      linarith
  · have hnn : 0 ≤ (1 + ε) * x := mul_nonneg (by linarith) hx
    have hsq : z ≤ ((1 + ε) * x) ^ 2 := by
      have h1 : 1 + ε ≤ (1 + ε) ^ 2 := by nlinarith
      have h2 : ((1 + ε) * x) ^ 2 = (1 + ε) ^ 2 * x ^ 2 := by ring
      nlinarith [sq_nonneg x]
    have hle : Real.sqrt z ≤ (1 + ε) * x := (Real.sqrt_le_iff).mpr ⟨hnn, hsq⟩
    linarith

/-- Helper: weakening the correctness relation preserves `Randomized.Solves`. -/
private theorem solves_of_imp {σ α β : Type*} {μ : Randomized σ α β} {δ : ℝ} {m : ℕ}
    {R₁ R₂ : List α → β → Prop} (hμ : μ.Solves δ R₁ m)
    (himp : ∀ s : List α, s.length ≤ m → ∀ y : β, R₁ s y → R₂ s y) :
    μ.Solves δ R₂ m := fun s hs ↦ by
  have hle : μ.errorProb R₂ s ≤ μ.errorProb R₁ s := by
    unfold Randomized.errorProb
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _) ?_
    exact MeasureTheory.measure_mono (μ := μ.toOuterMeasure) fun A hA hR1 ↦
      hA (himp s hs (A.run s) hR1)
  exact hle.trans (hμ s hs)

/-! ### Corollary 2 (`main.tex:528-534`), Corollary 1 (`main.tex:198-205`), and Theorem 1 -/

/-- **Corollary 2 (`main.tex:528-534`) — general-`k` squared `ℓ₂` independence estimation**:
for all `n, m, k : ℕ` with `1 ≤ k` (or any `k` on non-empty streams) and `ε, δ ∈ (0, 1)`, the
one-pass randomized streaming algorithm `indepMoM` estimates `‖v‖²` within relative error `ε`
with failure probability `≤ δ`, using seed-inclusive space
`B ≤ 3456 * (k + 1) * 3^k * ε⁻² * (log(1/δ) + 1) * (log(m + 2) + log(n + 2))` bits. -/
theorem corollary_l2_sq_independence (n m k : ℕ) (hk : 1 ≤ k)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let r := momGroups δ
    let s₁ := momSamples k ε
    let B := 2 * r * s₁ * trinomialIndepSingleBits n m k
    (indepMoM n k r s₁).Solves δ
        (fun s y ↦ |y - sqL2Norm (independenceDiffVec s)| ≤
          ε * sqL2Norm (independenceDiffVec s)) m ∧
      (indepMoM n k r s₁).SpaceLE m B ∧
      (∃ enc : (Fin (2 * r) → Fin s₁ → IndepSingleState (TrinomialSeed n) k) → Cslib.BitString B,
        Set.InjOn enc
          (⋃ ω, (productMoMSketch (indepSingleStoredAlg (trinomialSignHash n) bitSign)
            r s₁ ω).reachable m)) ∧
      (B : ℝ) ≤ 3456 * ((k : ℝ) + 1) * (3 : ℝ) ^ k * (1 / ε ^ 2) *
        (Real.log (1 / δ) + 1) * (Real.log ((m : ℝ) + 2) + Real.log ((n : ℝ) + 2)) := by
  intro r s₁ B
  have hsingle := exists_injOn_iUnion_reachable_indepSingleStoredAlg
    (k := k) (n := n) (trinomialSignHash n) bitSign_abs_le_one (trinomialIndepSingleBits_spec n m k)
  have hsp : ∀ θ : Fin k → TrinomialSeed n,
      (indepSingleStoredAlg (trinomialSignHash n) bitSign θ).SpaceLE m
        (trinomialIndepSingleBits n m k) := by
    obtain ⟨enc, henc⟩ := hsingle
    exact fun θ ↦ ⟨enc, henc.mono
      (Set.subset_iUnion
        (fun θ' ↦ (indepSingleStoredAlg (trinomialSignHash n) bitSign θ').reachable m) θ)⟩
  have hmain := theorem_main1 (isKWiseIndependentHash_trinomialSignHash n)
    bitSignReal_sq expect_bitSignReal independenceDiffVec
    (indepSingleStoredAlg (trinomialSignHash n) bitSign)
    (fun s _ θ ↦ run_indepSingleStoredAlg_eq_productSketch _ _ θ s (Or.inr hk))
    hsp hε0 hε1 hδ0 hδ1
  have hsol : (indepMoM n k r s₁).Solves δ
      (fun s y ↦ |y - sqL2Norm (independenceDiffVec s)| ≤
        ε * sqL2Norm (independenceDiffVec s)) m :=
    solves_of_imp hmain.1 fun s _ y hy ↦ abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨hsol, hmain.2.1, exists_injOn_iUnion_reachable_productMoM _ hsingle, ?_⟩
  have hb := trinomialIndepSingleBits_le_real_log n m k
  have hB : (B : ℝ) ≤ 72 * (3 : ℝ) ^ k * (1 / ε ^ 2) * (Real.log (1 / δ) + 1) *
      (trinomialIndepSingleBits n m k : ℝ) := hmain.2.2
  have hlog : 0 ≤ Real.log (1 / δ) + 1 := by
    have : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; exact hδ1.le)
    linarith
  have hfac : 0 ≤ 72 * (3 : ℝ) ^ k * (1 / ε ^ 2) * (Real.log (1 / δ) + 1) := by positivity
  calc (B : ℝ) ≤ 72 * (3 : ℝ) ^ k * (1 / ε ^ 2) * (Real.log (1 / δ) + 1) *
        (48 * ((k : ℝ) + 1) * (Real.log ((m : ℝ) + 2) + Real.log ((n : ℝ) + 2))) :=
        hB.trans (mul_le_mul_of_nonneg_left hb hfac)
    _ = 3456 * ((k : ℝ) + 1) * (3 : ℝ) ^ k * (1 / ε ^ 2) * (Real.log (1 / δ) + 1) *
        (Real.log ((m : ℝ) + 2) + Real.log ((n : ℝ) + 2)) := by ring

/-- Asymptotic form of Corollary 2 (`main.tex:528-534`) for `δ ≤ 1 / 2`, `2 ≤ m`, `2 ≤ n`:
pure `O((k + 1) 3^k ε⁻² log(1/δ) (log m + log n))` seed-inclusive memory bit bound. -/
theorem corollary_l2_sq_independence_asymptotic {n m k : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hk : 1 ≤ k) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδh : δ ≤ 1 / 2) :
    let r := momGroups δ
    let s₁ := momSamples k ε
    let B := 2 * r * s₁ * trinomialIndepSingleBits n m k
    (indepMoM n k r s₁).Solves δ
        (fun s y ↦ |y - sqL2Norm (independenceDiffVec s)| ≤
          ε * sqL2Norm (independenceDiffVec s)) m ∧
      (∃ enc : (Fin (2 * r) → Fin s₁ → IndepSingleState (TrinomialSeed n) k) → Cslib.BitString B,
        Set.InjOn enc
          (⋃ ω, (productMoMSketch (indepSingleStoredAlg (trinomialSignHash n) bitSign)
            r s₁ ω).reachable m)) ∧
      (B : ℝ) ≤ 8448 * ((k : ℝ) + 1) * (3 : ℝ) ^ k * (1 / ε ^ 2) *
        Real.log (1 / δ) * (Real.log (m : ℝ) + Real.log (n : ℝ)) := by
  intro r s₁ B
  have hsingle := exists_injOn_iUnion_reachable_indepSingleStoredAlg
    (k := k) (n := n) (trinomialSignHash n) bitSign_abs_le_one (trinomialIndepSingleBits_spec n m k)
  have hmain := theorem_main1_asymptotic (isKWiseIndependentHash_trinomialSignHash n)
    bitSignReal_sq expect_bitSignReal independenceDiffVec
    (indepSingleStoredAlg (trinomialSignHash n) bitSign)
    (fun s _ θ ↦ run_indepSingleStoredAlg_eq_productSketch _ _ θ s (Or.inr hk))
    hsingle hε0 hε1 hδ0 hδh
  have hsol : (indepMoM n k r s₁).Solves δ
      (fun s y ↦ |y - sqL2Norm (independenceDiffVec s)| ≤
        ε * sqL2Norm (independenceDiffVec s)) m :=
    solves_of_imp hmain.1 fun s _ y hy ↦ abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨hsol, hmain.2.1, ?_⟩
  have hb := trinomialIndepSingleBits_le_real_log_of_ge_two hn hm k
  have hlog : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hfac : 0 ≤ 88 * (3 : ℝ) ^ k * (1 / ε ^ 2) * Real.log (1 / δ) := by positivity
  calc (B : ℝ) ≤ 88 * (3 : ℝ) ^ k * (1 / ε ^ 2) * Real.log (1 / δ) *
        (96 * ((k : ℝ) + 1) * (Real.log (m : ℝ) + Real.log (n : ℝ))) :=
        hmain.2.2.trans (mul_le_mul_of_nonneg_left hb hfac)
    _ = 8448 * ((k : ℝ) + 1) * (3 : ℝ) ^ k * (1 / ε ^ 2) * Real.log (1 / δ) *
        (Real.log (m : ℝ) + Real.log (n : ℝ)) := by ring

/-- **Corollary 1 (`main.tex:198-205`) — general-`k` unsquared `ℓ₂` independence estimation**:
taking `Real.sqrt` of the output of `indepMoM` yields a one-pass randomized streaming algorithm
`indepMoML2` estimating the `ℓ₂` distance `‖v‖` within relative error `ε` with failure probability
`≤ δ` and the exact same memory bit bound. -/
theorem corollary_l2_independence (n m k : ℕ) (hk : 1 ≤ k)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let r := momGroups δ
    let s₁ := momSamples k ε
    let B := 2 * r * s₁ * trinomialIndepSingleBits n m k
    (indepMoML2 n k r s₁).Solves δ
        (fun s y ↦ |y - l2Norm (independenceDiffVec s)| ≤
          ε * l2Norm (independenceDiffVec s)) m ∧
      (indepMoML2 n k r s₁).SpaceLE m B ∧
      (∃ enc : (Fin (2 * r) → Fin s₁ → IndepSingleState (TrinomialSeed n) k) → Cslib.BitString B,
        Set.InjOn enc
          (⋃ ω, ((productMoMSketch (indepSingleStoredAlg (trinomialSignHash n) bitSign)
            r s₁ ω).reduce [] id Real.sqrt).reachable m)) ∧
      (B : ℝ) ≤ 3456 * ((k : ℝ) + 1) * (3 : ℝ) ^ k * (1 / ε ^ 2) *
        (Real.log (1 / δ) + 1) * (Real.log ((m : ℝ) + 2) + Real.log ((n : ℝ) + 2)) := by
  intro r s₁ B
  obtain ⟨hsol2, hsp2, hseed2, hB⟩ := corollary_l2_sq_independence n m k hk hε0 hε1 hδ0 hδ1
  have hsol : (indepMoML2 n k r s₁).Solves δ
      (fun s y ↦ |y - l2Norm (independenceDiffVec s)| ≤
        ε * l2Norm (independenceDiffVec s)) m := by
    intro s hs
    have hstep : (indepMoML2 n k r s₁).errorProb
        (fun s y ↦ |y - l2Norm (independenceDiffVec s)| ≤
          ε * l2Norm (independenceDiffVec s)) s ≤
        (indepMoM n k r s₁).errorProb
          (fun s z ↦ |z - sqL2Norm (independenceDiffVec s)| ≤
            ε * sqL2Norm (independenceDiffVec s)) s := by
      refine (Randomized.errorProb_map_reduce_le (indepMoM n k r s₁) [] id Real.sqrt
        (R := fun s z ↦ |z - sqL2Norm (independenceDiffVec s)| ≤
          ε * sqL2Norm (independenceDiffVec s)) s fun z hz ↦ ?_).trans_eq (by simp)
      simp only [List.nil_append, List.map_id] at hz
      rw [← l2Norm_sq (independenceDiffVec s)] at hz
      exact abs_sqrt_sub_le_of_abs_sub_sq_le (l2Norm_nonneg _) hε0.le hz
    exact hstep.trans (hsol2 s hs)
  have hsp : (indepMoML2 n k r s₁).SpaceLE m B :=
    (show (indepMoM n k r s₁).SpaceLE (([] : List (Fin k → Fin n)).length + m) B by
      simpa only [List.length_nil, zero_add] using hsp2).map_reduce [] id Real.sqrt
  have hseed : ∃ enc : (Fin (2 * r) → Fin s₁ → IndepSingleState (TrinomialSeed n) k) →
        Cslib.BitString B,
      Set.InjOn enc
        (⋃ ω, ((productMoMSketch (indepSingleStoredAlg (trinomialSignHash n) bitSign)
          r s₁ ω).reduce [] id Real.sqrt).reachable m) := by
    obtain ⟨enc, henc⟩ := hseed2
    refine ⟨enc, henc.mono ?_⟩
    rintro q ⟨_, ⟨ω, rfl⟩, s, hs, rfl⟩
    refine Set.mem_iUnion.mpr ⟨ω, s, hs, ?_⟩
    rw [Algorithm.state_reduce, List.nil_append, List.map_id]
  exact ⟨hsol, hsp, hseed, hB⟩

/-- Asymptotic form of Corollary 1 (`main.tex:198-205`) for `δ ≤ 1 / 2`, `2 ≤ m`, `2 ≤ n`. -/
theorem corollary_l2_independence_asymptotic {n m k : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hk : 1 ≤ k) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδh : δ ≤ 1 / 2) :
    let r := momGroups δ
    let s₁ := momSamples k ε
    let B := 2 * r * s₁ * trinomialIndepSingleBits n m k
    (indepMoML2 n k r s₁).Solves δ
        (fun s y ↦ |y - l2Norm (independenceDiffVec s)| ≤
          ε * l2Norm (independenceDiffVec s)) m ∧
      (∃ enc : (Fin (2 * r) → Fin s₁ → IndepSingleState (TrinomialSeed n) k) → Cslib.BitString B,
        Set.InjOn enc
          (⋃ ω, ((productMoMSketch (indepSingleStoredAlg (trinomialSignHash n) bitSign)
            r s₁ ω).reduce [] id Real.sqrt).reachable m)) ∧
      (B : ℝ) ≤ 8448 * ((k : ℝ) + 1) * (3 : ℝ) ^ k * (1 / ε ^ 2) *
        Real.log (1 / δ) * (Real.log (m : ℝ) + Real.log (n : ℝ)) := by
  intro r s₁ B
  have hδ1 : δ < 1 := lt_of_le_of_lt hδh (by norm_num)
  obtain ⟨hsol, -, hseed, -⟩ := corollary_l2_independence n m k hk hε0 hε1 hδ0 hδ1
  obtain ⟨-, -, hB⟩ := corollary_l2_sq_independence_asymptotic hn hm hk hε0 hε1 hδ0 hδh
  exact ⟨hsol, hseed, hB⟩

/-- **Theorem 1 (`main.tex:485-501`) — `k = 2` streaming algorithm**:
for every `ε, δ ∈ (0, 1)` and `n, m : ℕ`, the one-pass randomized streaming algorithm `indepMoM`
with `k = 2` (each copy computing the exact Figure 1 sketch `twoDApproxAlg`) outputs `Med`
satisfying both relative error `|Med - ‖v‖²| ≤ ε ‖v‖²` and additive error `|Med - ‖v‖²| ≤ ε`
(since `‖v‖² ≤ 1 / 2` for `k = 2`) with failure probability at most `δ`, using seed-inclusive space
`B ≤ 93312 * ε⁻² * (log(1/δ) + 1) * (log(m + 2) + log(n + 2))` bits. -/
theorem theorem_case2 (n m : ℕ) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let r := momGroups δ
    let s₁ := momSamples 2 ε
    let B := 2 * r * s₁ * trinomialIndepSingleBits n m 2
    (indepMoM n 2 r s₁).Solves δ
        (fun s y ↦ |y - sqL2Norm (independenceDiffVec s)| ≤
            ε * sqL2Norm (independenceDiffVec s) ∧
          |y - sqL2Norm (independenceDiffVec s)| ≤ ε) m ∧
      (indepMoM n 2 r s₁).SpaceLE m B ∧
      (∃ enc : (Fin (2 * r) → Fin s₁ → IndepSingleState (TrinomialSeed n) 2) → Cslib.BitString B,
        Set.InjOn enc
          (⋃ ω, (productMoMSketch (indepSingleStoredAlg (trinomialSignHash n) bitSign)
            r s₁ ω).reachable m)) ∧
      (B : ℝ) ≤ 93312 * (1 / ε ^ 2) * (Real.log (1 / δ) + 1) *
        (Real.log ((m : ℝ) + 2) + Real.log ((n : ℝ) + 2)) := by
  intro r s₁ B
  obtain ⟨hsol1, hsp, hseed, hB⟩ :=
    corollary_l2_sq_independence n m 2 (by norm_num) hε0 hε1 hδ0 hδ1
  have hsol : (indepMoM n 2 r s₁).Solves δ
      (fun s y ↦ |y - sqL2Norm (independenceDiffVec s)| ≤
          ε * sqL2Norm (independenceDiffVec s) ∧
        |y - sqL2Norm (independenceDiffVec s)| ≤ ε) m :=
    solves_of_imp hsol1 fun s _ y hy ↦ by
      have hhalf := sqL2Norm_independenceDiffVec_le_half_two s
      exact ⟨hy, hy.trans (by nlinarith)⟩
  refine ⟨hsol, hsp, hseed, ?_⟩
  linarith [show 3456 * ((2 : ℝ) + 1) * (3 : ℝ) ^ 2 * (1 / ε ^ 2) * (Real.log (1 / δ) + 1) *
      (Real.log ((m : ℝ) + 2) + Real.log ((n : ℝ) + 2)) =
    93312 * (1 / ε ^ 2) * (Real.log (1 / δ) + 1) *
      (Real.log ((m : ℝ) + 2) + Real.log ((n : ℝ) + 2)) by ring]

/-- Asymptotic form of Theorem 1 (`main.tex:485-501`) for `δ ≤ 1 / 2`,
`2 ≤ m`, `2 ≤ n`: pure `O(ε⁻² log(1/δ) (log m + log n))` seed-inclusive space bound. -/
theorem theorem_case2_asymptotic {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδh : δ ≤ 1 / 2) :
    let r := momGroups δ
    let s₁ := momSamples 2 ε
    let B := 2 * r * s₁ * trinomialIndepSingleBits n m 2
    (indepMoM n 2 r s₁).Solves δ
        (fun s y ↦ |y - sqL2Norm (independenceDiffVec s)| ≤
            ε * sqL2Norm (independenceDiffVec s) ∧
          |y - sqL2Norm (independenceDiffVec s)| ≤ ε) m ∧
      (∃ enc : (Fin (2 * r) → Fin s₁ → IndepSingleState (TrinomialSeed n) 2) → Cslib.BitString B,
        Set.InjOn enc
          (⋃ ω, (productMoMSketch (indepSingleStoredAlg (trinomialSignHash n) bitSign)
            r s₁ ω).reachable m)) ∧
      (B : ℝ) ≤ 228096 * (1 / ε ^ 2) * Real.log (1 / δ) *
        (Real.log (m : ℝ) + Real.log (n : ℝ)) := by
  intro r s₁ B
  have hδ1 : δ < 1 := lt_of_le_of_lt hδh (by norm_num)
  obtain ⟨hsol, -, hseed, -⟩ := theorem_case2 n m hε0 hε1 hδ0 hδ1
  obtain ⟨-, -, hB⟩ :=
    corollary_l2_sq_independence_asymptotic hn hm (by norm_num : 1 ≤ 2) hε0 hε1 hδ0 hδh
  refine ⟨hsol, hseed, ?_⟩
  linarith [show 8448 * ((2 : ℝ) + 1) * (3 : ℝ) ^ 2 * (1 / ε ^ 2) * Real.log (1 / δ) *
      (Real.log (m : ℝ) + Real.log (n : ℝ)) =
    228096 * (1 / ε ^ 2) * Real.log (1 / δ) * (Real.log (m : ℝ) + Real.log (n : ℝ)) by ring]

/-! ### Single-copy `Ω(k log(m + 1))` lower bound and fixed-`k` / unrestricted-`ε` corollaries -/

/-- **Public-coin lower bound for a single copy of the `k`-dimensional product sketch**:
for any `n ≥ 2` and `m, k : ℕ`, there exists a coordinate-seed tuple
`θ : Fin k → TrinomialSeed n` such that `indepSingleStoredAlg (trinomialSignHash n) bitSign θ`
reaches at least `(m + 1) ^ k` distinct memory states on streams of length at most `m`.
Consequently, even with free public randomness (without storing hash seeds), any `b`-bit encoding
of its reachable states satisfies `(m + 1) ^ k ≤ 2 ^ b`, showing why the linear `k`-factor in
`trinomialIndepSingleBits` is mathematically unavoidable uniformly in `k`. -/
theorem spaceLE_indepSingleStoredAlg_lower_bound {n : ℕ} (hn : 2 ≤ n) (m k : ℕ) :
    ∃ θ : Fin k → TrinomialSeed n, ∀ {b : ℕ},
      (indepSingleStoredAlg (trinomialSignHash n) bitSign θ).SpaceLE m b →
      (m + 1) ^ k ≤ 2 ^ b := by
  let x₀ : Fin n := ⟨0, by omega⟩
  let x₁ : Fin n := ⟨1, by omega⟩
  have hxne : x₀ ≠ x₁ := by
    intro h
    have := congrArg Fin.val h
    dsimp [x₀, x₁] at this
    omega
  let T : Finset (Fin n) := {x₀, x₁}
  have hTcard : #T = 2 := Finset.card_pair hxne
  let target : T → Fin (2 ^ 1) := fun x ↦ if x.1 = x₀ then 0 else 1
  have hdens :
      Finset.dens {θ₀ : TrinomialSeed n | T.restrict (trinomialSignHash n θ₀) = target} =
        ((Fintype.card (Fin (2 ^ 1)) : ℚ≥0) ^ #T)⁻¹ :=
    (isKWiseIndependentHash_trinomialSignHash n).dens_filter_restrict_eq
      (T := T) (by omega) target
  have hpos :
      0 < Finset.dens {θ₀ : TrinomialSeed n | T.restrict (trinomialSignHash n θ₀) = target} := by
    rw [hdens]
    positivity
  have hne :
      (Finset.univ.filter fun θ₀ : TrinomialSeed n ↦
        T.restrict (trinomialSignHash n θ₀) = target).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [Finset.dens, hempty] at hpos
  obtain ⟨θ₀, hθ₀⟩ := hne
  have hres : T.restrict (trinomialSignHash n θ₀) = target :=
    (Finset.mem_filter.mp hθ₀).2
  have hh0 : trinomialSignHash n θ₀ x₀ = 0 := by
    have := congrFun hres ⟨x₀, Finset.mem_insert_self x₀ {x₁}⟩
    simpa [T, target] using this
  have hh1 : trinomialSignHash n θ₀ x₁ = 1 := by
    have := congrFun hres ⟨x₁, Finset.mem_insert_of_mem (Finset.mem_singleton_self x₁)⟩
    simpa [T, target, hxne.symm] using this
  refine ⟨fun _ ↦ θ₀, fun {b} hb ↦ ?_⟩
  obtain ⟨enc, henc⟩ := hb
  let alg := indepSingleStoredAlg (trinomialSignHash n) bitSign (fun _ : Fin k ↦ θ₀)
  let streamOf : (Fin k → Fin (m + 1)) → List (Fin k → Fin n) := fun t ↦
    List.ofFn fun c : Fin m ↦ fun j : Fin k ↦ if c.1 < (t j).1 then x₀ else x₁
  have hlen : ∀ t, (streamOf t).length ≤ m := fun t ↦ by
    simp [streamOf]
  have hmarg : ∀ t (j : Fin k), (alg.state (streamOf t)).marg j = 2 * ((t j).1 : ℤ) - m := by
    intro t j
    rw [state_indepSingleStoredAlg]
    simp only [streamOf, List.map_ofFn, List.sum_ofFn, Function.comp_def]
    have hsum :
        (∑ c : Fin m, bitSign (trinomialSignHash n θ₀ (if c.1 < (t j).1 then x₀ else x₁))) =
          ∑ c : Fin m, (2 * (if c.1 < (t j).1 then (1 : ℤ) else 0) - 1) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      split_ifs <;> simp [hh0, hh1, bitSign_zero, bitSign_one]
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum]
    have hcnt : (∑ c : Fin m, if c.1 < (t j).1 then (1 : ℤ) else 0) = ((t j).1 : ℤ) := by
      rw [Finset.sum_boole]
      have hcard : #{c : Fin m | c.1 < (t j).1} = (t j).1 := by
        have ht : (t j).1 ≤ m := Nat.lt_succ_iff.mp (t j).isLt
        have himg :
            (Finset.univ.filter fun c : Fin m ↦ c.1 < (t j).1) =
              Finset.image (fun i : Fin (t j).1 ↦ ⟨i.1, lt_of_lt_of_le i.isLt ht⟩)
                Finset.univ := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
          constructor
          · intro hc; exact ⟨⟨c.1, hc⟩, rfl⟩
          · rintro ⟨i, hi⟩; rw [← hi]; exact i.isLt
        rw [himg, Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (Fin.mk.inj hab)),
          Finset.card_fin]
      exact_mod_cast hcard
    rw [hcnt]
  have hinj : Function.Injective fun t : Fin k → Fin (m + 1) ↦ enc (alg.state (streamOf t)) := by
    intro t₁ t₂ h
    have hst : alg.state (streamOf t₁) = alg.state (streamOf t₂) :=
      henc ⟨streamOf t₁, hlen t₁, rfl⟩ ⟨streamOf t₂, hlen t₂, rfl⟩ h
    funext j
    have hm1 := congrArg (fun q ↦ q.marg j) hst
    rw [hmarg t₁ j, hmarg t₂ j] at hm1
    exact Fin.ext (by omega)
  have hle := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_fun, Fintype.card_fin, Cslib.BitString] using hle

/-- Logarithmic form of `spaceLE_indepSingleStoredAlg_lower_bound`: for `n ≥ 2`, a single copy of
`indepSingleStoredAlg` requires at least `k * log (m + 1) / log 2` bits even with free public
randomness. -/
theorem spaceLE_indepSingleStoredAlg_log_lower_bound {n : ℕ} (hn : 2 ≤ n) (m k : ℕ) :
    ∃ θ : Fin k → TrinomialSeed n, ∀ {b : ℕ},
      (indepSingleStoredAlg (trinomialSignHash n) bitSign θ).SpaceLE m b →
      (k : ℝ) * Real.log ((m : ℝ) + 1) ≤ (b : ℝ) * Real.log 2 := by
  obtain ⟨θ, hθ⟩ := spaceLE_indepSingleStoredAlg_lower_bound hn m k
  refine ⟨θ, fun {b} hb ↦ ?_⟩
  have hnat : ((m + 1 : ℕ) ^ k : ℝ) ≤ ((2 : ℕ) ^ b : ℝ) := by exact_mod_cast hθ hb
  have h1 : 0 < ((m : ℝ) + 1) ^ k := by positivity
  have hlog := Real.log_le_log h1 (by simpa using hnat)
  simpa [Real.log_pow] using hlog

/-- Trivial `0`-bit deterministic streaming algorithm outputting `0` (valid whenever `1 ≤ ε`). -/
private def zeroEstAlg (α : Type*) : Algorithm Unit α ℝ where
  init := ()
  update _ _ := ()
  output _ := 0

private theorem spaceLE_pure_zeroEstAlg (α : Type*) (m : ℕ) :
    Randomized.SpaceLE (PMF.pure (zeroEstAlg α)) m 0 :=
  Randomized.spaceLE_pure (Algorithm.spaceLE_of_card_le (by rw [Fintype.card_unit, pow_zero]))

/-- **Theorem 1 (`main.tex:485-488`) for all `ε > 0`**:
for every `ε > 0`, `δ ∈ (0, 1 / 2]`, and `n, m ≥ 2`, there exists a one-pass randomized streaming
algorithm achieving both relative error `ε` and additive error `ε` for `‖v‖²` (`k = 2`) with
failure probability at most `δ` in at most `228096 * ε⁻² * log(1 / δ) * (log m + log n)` bits. -/
theorem theorem_case2_unrestricted_eps {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδh : δ ≤ 1 / 2) :
    ∃ (σ : Type) (μ : Randomized σ (Fin 2 → Fin n) ℝ) (B : ℕ),
      μ.Solves δ
          (fun s y ↦ |y - sqL2Norm (independenceDiffVec s)| ≤
              ε * sqL2Norm (independenceDiffVec s) ∧
            |y - sqL2Norm (independenceDiffVec s)| ≤ ε) m ∧
        μ.SpaceLE m B ∧
        (B : ℝ) ≤ 228096 * (1 / ε ^ 2) * Real.log (1 / δ) *
          (Real.log (m : ℝ) + Real.log (n : ℝ)) := by
  by_cases hε1 : ε < 1
  · have hδ1 : δ < 1 := lt_of_le_of_lt hδh (by norm_num)
    obtain ⟨hsol, -, hB⟩ := theorem_case2_asymptotic hn hm hε hε1 hδ0 hδh
    obtain ⟨-, hsp, -, -⟩ := theorem_case2 n m hε hε1 hδ0 hδ1
    exact ⟨_, indepMoM n 2 (momGroups δ) (momSamples 2 ε), _, hsol, hsp, hB⟩
  · push Not at hε1
    refine ⟨Unit, PMF.pure (zeroEstAlg _), 0, ?_, spaceLE_pure_zeroEstAlg _ m, ?_⟩
    · refine (Randomized.solves_pure (zeroEstAlg _) fun s _ ↦ ?_).mono hδ0.le le_rfl
      have hsq_nn : 0 ≤ sqL2Norm (independenceDiffVec s) := sqL2Norm_nonneg _
      have hsq_le : sqL2Norm (independenceDiffVec s) ≤ 1 / 2 :=
        sqL2Norm_independenceDiffVec_le_half_two s
      simp only [zeroEstAlg, Algorithm.run, zero_sub, abs_neg, abs_of_nonneg hsq_nn]
      exact ⟨by nlinarith, by linarith⟩
    · have hlogd : 0 ≤ Real.log (1 / δ) :=
        Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
      have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hsum : 0 ≤ Real.log (m : ℝ) + Real.log (n : ℝ) := add_nonneg hlogm hlogn
      have hfac : 0 ≤ 228096 * (1 / ε ^ 2) := by positivity
      simpa using mul_nonneg (mul_nonneg hfac hlogd) hsum

/-- **Fixed-`k` big-`O` form of Corollary 2 (`main.tex:528-534`) for all `ε > 0`**:
for every fixed `k ≥ 1`, there exists a constant `C > 0` (namely `8448 * (k + 1)`) such that for
all `n, m ≥ 2`, `ε > 0`, and `δ ∈ (0, 1 / 2]`, there exists a one-pass randomized streaming
algorithm estimating `‖v‖²` within relative error `ε` with failure probability `≤ δ` using at
most `C * 3^k * ε⁻² * log(1 / δ) * (log m + log n)` memory bits. -/
theorem corollary_l2_sq_independence_fixed_k (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ}, 2 ≤ n → 2 ≤ m →
      ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ ≤ 1 / 2 →
        ∃ (σ : Type) (μ : Randomized σ (Fin k → Fin n) ℝ) (B : ℕ),
          μ.Solves δ
              (fun s y ↦ |y - sqL2Norm (independenceDiffVec s)| ≤
                ε * sqL2Norm (independenceDiffVec s)) m ∧
            μ.SpaceLE m B ∧
            (B : ℝ) ≤ C * (3 : ℝ) ^ k * (1 / ε ^ 2) * Real.log (1 / δ) *
              (Real.log (m : ℝ) + Real.log (n : ℝ)) := by
  refine ⟨8448 * ((k : ℝ) + 1), by positivity, fun {n m} hn hm {ε δ} hε hδ0 hδh ↦ ?_⟩
  by_cases hε1 : ε < 1
  · have hδ1 : δ < 1 := lt_of_le_of_lt hδh (by norm_num)
    obtain ⟨hsol, -, hB⟩ := corollary_l2_sq_independence_asymptotic hn hm hk hε hε1 hδ0 hδh
    obtain ⟨-, hsp, -, -⟩ := corollary_l2_sq_independence n m k hk hε hε1 hδ0 hδ1
    exact ⟨_, indepMoM n k (momGroups δ) (momSamples k ε), _, hsol, hsp, hB⟩
  · push Not at hε1
    refine ⟨Unit, PMF.pure (zeroEstAlg _), 0, ?_, spaceLE_pure_zeroEstAlg _ m, ?_⟩
    · refine (Randomized.solves_pure (zeroEstAlg _) fun s _ ↦ ?_).mono hδ0.le le_rfl
      have hsq_nn : 0 ≤ sqL2Norm (independenceDiffVec s) := sqL2Norm_nonneg _
      simp only [zeroEstAlg, Algorithm.run, zero_sub, abs_neg, abs_of_nonneg hsq_nn]
      nlinarith
    · have hlogd : 0 ≤ Real.log (1 / δ) :=
        Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
      have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hsum : 0 ≤ Real.log (m : ℝ) + Real.log (n : ℝ) := add_nonneg hlogm hlogn
      have hfac : 0 ≤ 8448 * ((k : ℝ) + 1) * (3 : ℝ) ^ k * (1 / ε ^ 2) := by positivity
      simpa using mul_nonneg (mul_nonneg hfac hlogd) hsum

/-- **Fixed-`k` big-`O` form of Corollary 1 (`main.tex:198-205`) for all `ε > 0`**:
for every fixed `k ≥ 1`, there exists a constant `C > 0` (namely `8448 * (k + 1)`) such that for
all `n, m ≥ 2`, `ε > 0`, and `δ ∈ (0, 1 / 2]`, there exists a one-pass randomized streaming
algorithm estimating `‖v‖` within relative error `ε` with failure probability `≤ δ` using at most
`C * 3^k * ε⁻² * log(1 / δ) * (log m + log n)` memory bits. -/
theorem corollary_l2_independence_fixed_k (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ}, 2 ≤ n → 2 ≤ m →
      ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ ≤ 1 / 2 →
        ∃ (σ : Type) (μ : Randomized σ (Fin k → Fin n) ℝ) (B : ℕ),
          μ.Solves δ
              (fun s y ↦ |y - l2Norm (independenceDiffVec s)| ≤
                ε * l2Norm (independenceDiffVec s)) m ∧
            μ.SpaceLE m B ∧
            (B : ℝ) ≤ C * (3 : ℝ) ^ k * (1 / ε ^ 2) * Real.log (1 / δ) *
              (Real.log (m : ℝ) + Real.log (n : ℝ)) := by
  refine ⟨8448 * ((k : ℝ) + 1), by positivity, fun {n m} hn hm {ε δ} hε hδ0 hδh ↦ ?_⟩
  by_cases hε1 : ε < 1
  · have hδ1 : δ < 1 := lt_of_le_of_lt hδh (by norm_num)
    obtain ⟨hsol, -, hB⟩ := corollary_l2_independence_asymptotic hn hm hk hε hε1 hδ0 hδh
    obtain ⟨-, hsp, -, -⟩ := corollary_l2_independence n m k hk hε hε1 hδ0 hδ1
    exact ⟨_, indepMoML2 n k (momGroups δ) (momSamples k ε), _, hsol, hsp, hB⟩
  · push Not at hε1
    refine ⟨Unit, PMF.pure (zeroEstAlg _), 0, ?_, spaceLE_pure_zeroEstAlg _ m, ?_⟩
    · refine (Randomized.solves_pure (zeroEstAlg _) fun s _ ↦ ?_).mono hδ0.le le_rfl
      have hl2_nn : 0 ≤ l2Norm (independenceDiffVec s) := l2Norm_nonneg _
      simp only [zeroEstAlg, Algorithm.run, zero_sub, abs_neg, abs_of_nonneg hl2_nn]
      nlinarith
    · have hlogd : 0 ≤ Real.log (1 / δ) :=
        Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
      have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hsum : 0 ≤ Real.log (m : ℝ) + Real.log (n : ℝ) := add_nonneg hlogm hlogn
      have hfac : 0 ≤ 8448 * ((k : ℝ) + 1) * (3 : ℝ) ^ k * (1 / ε ^ 2) := by positivity
      simpa using mul_nonneg (mul_nonneg hfac hlogd) hsum

end ConcreteIndepSketch

end Papers.arxiv_0806_4790
