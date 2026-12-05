module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Weihua, Wu Junde, "The Uniqueness
   Problem of Sequence Product on Operator Effect Algebra $\varepsilon (H)$", arXiv:0812.0630
   (v1), https://arxiv.org/abs/0812.0630, DOI: https://doi.org/10.1088/1751-8113/42/18/185206.
   Original paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0812_0630.Defs
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
public import Mathlib.Algebra.Star.SelfAdjoint

import Mathlib.Analysis.Complex.Order

/-!
# Abstract Properties of Sequential Products on Quantum Effects

This module formalizes the abstract operational theory of sequential products on quantum effect
algebras $\mathcal{E}(H)$ and their extension to positive and self-adjoint operators from Liu
Weihua and Wu Junde, *The Uniqueness Problem of Sequence Product on Operator Effect Algebra
$\mathcal{E}(H)$* (`arXiv:0812.0630v1`), under standard Lean axioms:

1. **Operational identities and monotonicity**: zero-product annihilation, right unit identity,
   monotonicity in the second argument, and orthogonality/idempotence for sharp projections.
2. **Homogeneity and projection commutation**: scalar homogeneity in the second argument,
   commutation and absorption under sharp projections, scalar-multiple projection identities, and
   joint scaling symmetry via the Borel functional calculus and spectral projection-valued measure.
3. **Linear extension to self-adjoint operators**: well-defined extension `seqPosExtend` to
   positive operators and `seqSelfAdjointExtend` to self-adjoint operators, yielding an
   `ℝ`-linear operator `seqSelfAdjointLinearMap` on `selfAdjoint (H →L[ℂ] H)`.

## Main declarations

* `Papers.«arxiv-0812.0630».seq_zero`, `Papers.«arxiv-0812.0630».zero_seq`,
  `Papers.«arxiv-0812.0630».seq_one`, `Papers.«arxiv-0812.0630».seq_monotone_right`
* `Papers.«arxiv-0812.0630».projection_seq_oneSub`,
  `Papers.«arxiv-0812.0630».oneSub_seq_projection`,
  `Papers.«arxiv-0812.0630».projection_seq_self`
* `Papers.«arxiv-0812.0630».seq_scale_right`
* `Papers.«arxiv-0812.0630».comm_and_seq_eq_of_le_projection`
* `Papers.«arxiv-0812.0630».comm_scale_one_projection`,
  `Papers.«arxiv-0812.0630».scale_one_seq_projection`
* `Papers.«arxiv-0812.0630».comm_projection_scale_projection`,
  `Papers.«arxiv-0812.0630».projection_seq_scale_projection`,
  `Papers.«arxiv-0812.0630».scale_projection_seq_projection`
* `Papers.«arxiv-0812.0630».scale_one_seq_eq`,
  `Papers.«arxiv-0812.0630».comm_scale_projection_of_le`,
  `Papers.«arxiv-0812.0630».scale_projection_seq_of_le`
* `Papers.«arxiv-0812.0630».scale_seq_eq_seq_scale`
* `Papers.«arxiv-0812.0630».seqPosExtend`, `Papers.«arxiv-0812.0630».seqPosExtend_eq_smul`,
  `Papers.«arxiv-0812.0630».seqPosExtend_add`, `Papers.«arxiv-0812.0630».seqPosExtend_smul`
* `Papers.«arxiv-0812.0630».seqSelfAdjointExtend`,
  `Papers.«arxiv-0812.0630».seqSelfAdjointExtend_eq_sub`,
  `Papers.«arxiv-0812.0630».seqSelfAdjointExtend_of_effect`,
  `Papers.«arxiv-0812.0630».isSelfAdjoint_seqSelfAdjointExtend`,
  `Papers.«arxiv-0812.0630».seqSelfAdjointExtend_nonneg`,
  `Papers.«arxiv-0812.0630».seqSelfAdjointExtend_add`,
  `Papers.«arxiv-0812.0630».seqSelfAdjointExtend_smul`,
  `Papers.«arxiv-0812.0630».seqSelfAdjointLinearMap`

## Source correspondence

`main.tex` (`arXiv:0812.0630v1`, Section 2):
* Basic operational identities: `seq_zero`, `zero_seq`, `seq_one`, `seq_monotone_right`,
  `projection_seq_oneSub`, `oneSub_seq_projection`, `projection_seq_self`.
* Lemma 2.1: `seq_scale_right`.
* Lemma 2.2: `comm_and_seq_eq_of_le_projection`.
* Lemma 2.3: `comm_scale_one_projection`, `scale_one_seq_projection`.
* Lemma 2.4: `comm_projection_scale_projection`, `projection_seq_scale_projection`,
  `scale_projection_seq_projection`.
* Lemma 2.5: `scale_one_seq_eq`, `comm_scale_projection_of_le`, `scale_projection_seq_of_le`.
* Lemma 2.6: `scale_seq_eq_seq_scale`.
* Positive and self-adjoint extensions & Theorem 2.7: `seqPosExtend`, `seqPosExtend_eq_smul`,
  `seqPosExtend_add`, `seqPosExtend_smul`, `seqSelfAdjointExtend`,
  `seqSelfAdjointExtend_eq_sub`, `seqSelfAdjointExtend_of_effect`,
  `isSelfAdjoint_seqSelfAdjointExtend`, `seqSelfAdjointExtend_nonneg`,
  `seqSelfAdjointExtend_add`, `seqSelfAdjointExtend_smul`, `seqSelfAdjointLinearMap`.
-/

namespace Papers.arxiv_0812_0630

open scoped ComplexOrder InnerProductSpace NNReal
open MeasureTheory TauCeti

public section

section OperationalIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (seq : QuantumEffect H → QuantumEffect H → QuantumEffect H) [IsSequentialProduct seq]

private noncomputable def effectSub (C B : QuantumEffect H) (hBC : B ≤ C) : QuantumEffect H where
  toContinuousLinearMap := (C : H →L[ℂ] H) - B
  nonneg := sub_nonneg.mpr hBC
  le_one := (sub_le_self (C : H →L[ℂ] H) B.nonneg).trans C.le_one

@[simp]
private theorem coe_effectSub (C B : QuantumEffect H) (hBC : B ≤ C) :
    ((effectSub C B hBC : QuantumEffect H) : H →L[ℂ] H) = (C : H →L[ℂ] H) - B :=
  rfl

private theorem add_effectSub (C B : QuantumEffect H) (hBC : B ≤ C)
    (hle : (B : H →L[ℂ] H) + effectSub C B hBC ≤ 1 := by
      rw [coe_effectSub, add_sub_cancel]
      exact C.le_one) :
    B.add (effectSub C B hBC) hle = C := by
  ext
  simp

/-- Right annihilation by zero for any sequential product: `seq A 0 = 0`. -/
theorem seq_zero (A : QuantumEffect H) : seq A 0 = 0 := by
  have h00 : ((0 : QuantumEffect H) : H →L[ℂ] H) + (0 : QuantumEffect H) ≤ 1 := by simp
  have hadd : (0 : QuantumEffect H).add 0 h00 = 0 := by ext; simp
  have hsum := IsSequentialProduct.seq_add (seq := seq) A (0 : QuantumEffect H) 0 h00
  rw [hadd] at hsum
  have hsum' : (seq A 0 : H →L[ℂ] H) + (seq A 0 : H →L[ℂ] H) = (seq A 0 : H →L[ℂ] H) + 0 := by
    simpa using hsum
  exact QuantumEffect.ext (add_left_cancel hsum')

/-- Left annihilation by zero for any sequential product: `seq 0 A = 0`. -/
theorem zero_seq (A : QuantumEffect H) : seq 0 A = 0 := by
  have h0 := seq_zero seq A
  exact (IsSequentialProduct.comm_of_seq_eq_zero (seq := seq) A 0 h0).symm.trans h0

/-- Right identity law for any sequential product: `seq A 1 = A`. -/
theorem seq_one (A : QuantumEffect H) : seq A 1 = A := by
  have hcomm0 : seq A 0 = seq 0 A :=
    IsSequentialProduct.comm_of_seq_eq_zero (seq := seq) A 0 (seq_zero seq A)
  have hcomm1 := IsSequentialProduct.comm_oneSub (seq := seq) A 0 hcomm0
  rw [QuantumEffect.oneSub_zero, IsSequentialProduct.one_seq (seq := seq)] at hcomm1
  exact hcomm1

/-- Partition of `seq A` across an effect and its complement:
`seq A B + seq A B.oneSub = A`. -/
theorem seq_add_oneSub (A B : QuantumEffect H) :
    (seq A B : H →L[ℂ] H) + seq A B.oneSub = A := by
  have hle : (B : H →L[ℂ] H) + B.oneSub ≤ 1 := by
    rw [QuantumEffect.coe_oneSub, add_sub_cancel]
  have hadd : B.add B.oneSub hle = 1 := by
    ext
    simp
  rw [IsSequentialProduct.seq_add (seq := seq) A B B.oneSub hle, hadd, seq_one seq]

/-- Every sequential product is dominated by its left factor: `seq A B ≤ A`. -/
theorem seq_le_left (A B : QuantumEffect H) : seq A B ≤ A := by
  rw [QuantumEffect.le_def, ← seq_add_oneSub seq A B]
  exact le_add_of_nonneg_right (seq A B.oneSub).nonneg

/-- Monotonicity of a sequential product in its second argument. -/
theorem seq_monotone_right {A B C : QuantumEffect H} (hBC : B ≤ C) : seq A B ≤ seq A C := by
  have hle : (B : H →L[ℂ] H) + effectSub C B hBC ≤ 1 := by
    rw [coe_effectSub, add_sub_cancel]
    exact C.le_one
  have hsum := IsSequentialProduct.seq_add (seq := seq) A B (effectSub C B hBC) hle
  rw [add_effectSub C B hBC hle] at hsum
  rw [QuantumEffect.le_def, ← hsum]
  exact le_add_of_nonneg_right (seq A (effectSub C B hBC)).nonneg

/-- A sharp projection effect annihilates its complement on the right: `seq E E.oneSub = 0`. -/
theorem projection_seq_oneSub {E : QuantumEffect H} (hE : E.IsProjectionEffect) :
    seq E E.oneSub = 0 := by
  have hcomm : seq E E.oneSub = seq E.oneSub E :=
    IsSequentialProduct.comm_oneSub (seq := seq) E E rfl
  have h1 : seq E E.oneSub ≤ E := seq_le_left seq E E.oneSub
  have h2 : seq E E.oneSub ≤ E.oneSub := hcomm ▸ seq_le_left seq E.oneSub E
  exact QuantumEffect.eq_zero_of_le_projection_of_le_oneSub hE h1 h2

/-- A sharp projection effect annihilates its complement on the left: `seq E.oneSub E = 0`. -/
theorem oneSub_seq_projection {E : QuantumEffect H} (hE : E.IsProjectionEffect) :
    seq E.oneSub E = 0 :=
  (IsSequentialProduct.comm_oneSub (seq := seq) E E rfl).symm.trans
    (projection_seq_oneSub seq hE)

/-- Every sharp projection effect is idempotent under any sequential product: `seq E E = E`. -/
theorem projection_seq_self {E : QuantumEffect H} (hE : E.IsProjectionEffect) :
    seq E E = E := by
  have hsum := seq_add_oneSub seq E E
  rw [projection_seq_oneSub seq hE, QuantumEffect.coe_zero, add_zero] at hsum
  exact QuantumEffect.ext hsum

end OperationalIdentities

section ScalingAndProjections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (seq : QuantumEffect H → QuantumEffect H → QuantumEffect H) [IsSequentialProduct seq]

/-- Finite additivity of `seq A` over any finite family of effects whose sum is at most `1`. -/
private theorem seq_sum_eq {ι : Type*} (s : Finset ι) (A : QuantumEffect H)
    (f : ι → QuantumEffect H) (S : QuantumEffect H)
    (hS : (S : H →L[ℂ] H) = ∑ i ∈ s, (f i : H →L[ℂ] H)) :
    (seq A S : H →L[ℂ] H) = ∑ i ∈ s, (seq A (f i) : H →L[ℂ] H) := by
  classical
  induction s using Finset.induction_on generalizing S with
  | empty =>
    simp only [Finset.sum_empty] at hS ⊢
    have hS0 : S = 0 := QuantumEffect.ext hS
    rw [hS0, seq_zero seq, QuantumEffect.coe_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hS ⊢
    have hS_nonneg : 0 ≤ ∑ i ∈ s, (f i : H →L[ℂ] H) :=
      Finset.sum_nonneg fun i _ => (f i).nonneg
    have hS_le_one : ∑ i ∈ s, (f i : H →L[ℂ] H) ≤ 1 := by
      have hle : ∑ i ∈ s, (f i : H →L[ℂ] H) ≤ (f a : H →L[ℂ] H) + ∑ i ∈ s, (f i : H →L[ℂ] H) :=
        le_add_of_nonneg_left (f a).nonneg
      rw [← hS] at hle
      exact hle.trans S.le_one
    let S' : QuantumEffect H := ⟨∑ i ∈ s, (f i : H →L[ℂ] H), hS_nonneg, hS_le_one⟩
    have hle : (f a : H →L[ℂ] H) + S' ≤ 1 := by
      change (f a : H →L[ℂ] H) + ∑ i ∈ s, (f i : H →L[ℂ] H) ≤ 1
      rw [← hS]
      exact S.le_one
    have hadd : (f a).add S' hle = S := QuantumEffect.ext hS.symm
    have hseq := IsSequentialProduct.seq_add (seq := seq) A (f a) S' hle
    rw [hadd] at hseq
    rw [← hseq, ih S' rfl]

private theorem seq_scale_right_nat_inv (A B : QuantumEffect H) (n : ℕ) (hn : 1 ≤ n)
    (h0 : 0 ≤ (1 / (n : ℝ))) (h1 : (1 / (n : ℝ)) ≤ 1) :
    seq A (B.scale (1 / (n : ℝ)) h0 h1) = (seq A B).scale (1 / (n : ℝ)) h0 h1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hB : (B : H →L[ℂ] H) =
      ∑ _i ∈ Finset.range n, ((B.scale (1 / (n : ℝ)) h0 h1 : QuantumEffect H) : H →L[ℂ] H) := by
    simp only [QuantumEffect.coe_scale, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ n, smul_smul, mul_one_div_cancel hn_pos.ne', one_smul]
  have hsum := seq_sum_eq seq (Finset.range n) A (fun _ => B.scale (1 / (n : ℝ)) h0 h1) B hB
  simp only [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ n] at hsum
  apply QuantumEffect.ext
  rw [QuantumEffect.coe_scale, hsum, smul_smul, one_div_mul_cancel hn_pos.ne', one_smul]

private theorem seq_scale_right_rat (A B : QuantumEffect H) (q : ℚ) (hq0 : 0 ≤ (q : ℝ))
    (hq1 : (q : ℝ) ≤ 1) :
    seq A (B.scale (q : ℝ) hq0 hq1) = (seq A B).scale (q : ℝ) hq0 hq1 := by
  by_cases hqz : q = 0
  · subst hqz
    simp [seq_zero seq]
  have hq_pos : 0 < q := lt_of_le_of_ne (by exact_mod_cast hq0) (Ne.symm hqz)
  have hm_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have hm_nonneg : 0 ≤ q.num := hm_pos.le
  set m : ℕ := q.num.natAbs
  set n : ℕ := q.den
  have hm_int : (m : ℤ) = q.num := Int.natAbs_of_nonneg hm_nonneg
  have hm_eq : (m : ℝ) = q.num := by exact_mod_cast hm_int
  have hn_pos : 1 ≤ n := q.den_pos
  have hn_real_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hq_eq : (q : ℝ) = (m : ℝ) / n := by
    rw [hm_eq, Rat.cast_def]
  have h0 : 0 ≤ (1 / (n : ℝ)) := by positivity
  have h1 : (1 / (n : ℝ)) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn_pos) hn_real_pos.le
  have hsum_eq :
      ((B.scale (q : ℝ) hq0 hq1 : QuantumEffect H) : H →L[ℂ] H) =
        ∑ _i ∈ Finset.range m, ((B.scale (1 / (n : ℝ)) h0 h1 : QuantumEffect H) : H →L[ℂ] H) := by
    simp only [QuantumEffect.coe_scale, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ m, smul_smul, hq_eq, mul_one_div]
  have hsum := seq_sum_eq seq (Finset.range m) A
    (fun _ => B.scale (1 / (n : ℝ)) h0 h1) (B.scale (q : ℝ) hq0 hq1) hsum_eq
  simp only [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ m] at hsum
  apply QuantumEffect.ext
  rw [QuantumEffect.coe_scale, hsum, seq_scale_right_nat_inv seq A B n hn_pos h0 h1,
    QuantumEffect.coe_scale, smul_smul, hq_eq, mul_one_div]

omit [CompleteSpace H] in
private theorem re_inner_le_of_le {S T : H →L[ℂ] H} (hST : S ≤ T) (x : H) :
    RCLike.re ⟪x, S x⟫_ℂ ≤ RCLike.re ⟪x, T x⟫_ℂ := by
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (sub_nonneg.mpr hST)).re_inner_nonneg_right x
  simpa [sub_apply, inner_sub_right, map_sub, sub_nonneg] using hpos

private theorem eq_of_re_inner_eq {S T : H →L[ℂ] H} (hS : IsSelfAdjoint S)
    (hT : IsSelfAdjoint T) (h : ∀ x : H, RCLike.re ⟪x, S x⟫_ℂ = RCLike.re ⟪x, T x⟫_ℂ) :
    S = T := by
  apply ContinuousLinearMap.eq_of_diagonal
  intro x
  have hSim : (⟪x, S x⟫_ℂ).im = 0 := by
    have hconj : starRingEnd ℂ ⟪x, S x⟫_ℂ = ⟪x, S x⟫_ℂ := by
      rw [inner_conj_symm]
      exact hS.isSymmetric x x
    exact Complex.conj_eq_iff_im.mp hconj
  have hTim : (⟪x, T x⟫_ℂ).im = 0 := by
    have hconj : starRingEnd ℂ ⟪x, T x⟫_ℂ = ⟪x, T x⟫_ℂ := by
      rw [inner_conj_symm]
      exact hT.isSymmetric x x
    exact Complex.conj_eq_iff_im.mp hconj
  exact Complex.ext (h x) (hSim.trans hTim.symm)

private theorem scale_le_scale_of_le (B : QuantumEffect H) {a b : ℝ} (hab : a ≤ b)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    B.scale a ha₀ ha₁ ≤ B.scale b hb₀ hb₁ := by
  rw [QuantumEffect.le_def, ← sub_nonneg, QuantumEffect.coe_scale, QuantumEffect.coe_scale,
    ← sub_smul, ← algebraMap_smul ℂ (b - a)]
  exact smul_nonneg (Complex.real_le_real.mpr (sub_nonneg.mpr hab)) B.nonneg

private theorem scale_le_self (B : QuantumEffect H) (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    B.scale a ha₀ ha₁ ≤ B := by
  simpa using scale_le_scale_of_le B ha₁ ha₀ ha₁ zero_le_one le_rfl

omit [CompleteSpace H] in
private theorem re_inner_real_smul (r : ℝ) (T : H →L[ℂ] H) (x : H) :
    RCLike.re ⟪x, (r • T) x⟫_ℂ = r * RCLike.re ⟪x, T x⟫_ℂ := by
  rw [smul_apply, ← algebraMap_smul ℂ r (T x), inner_smul_right, Complex.coe_algebraMap,
    RCLike.re_eq_complex_re, Complex.re_ofReal_mul]

/-- Homogeneity of a sequential product with respect to real scalar contractions in its second
argument: `seq A (a • B) = a • seq A B` for `a ∈ [0, 1]`. -/
theorem seq_scale_right (A B : QuantumEffect H) (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    seq A (B.scale a ha₀ ha₁) = (seq A B).scale a ha₀ ha₁ := by
  rcases eq_or_lt_of_le ha₀ with rfl | ha_pos
  · simp [seq_zero seq]
  rcases eq_or_lt_of_le ha₁ with rfl | ha_lt
  · simp
  apply QuantumEffect.ext
  refine eq_of_re_inner_eq (seq A (B.scale a ha₀ ha₁)).isSelfAdjoint
    ((seq A B).scale a ha₀ ha₁).isSelfAdjoint fun x => ?_
  set L : ℝ := RCLike.re ⟪x, (seq A (B.scale a ha₀ ha₁) : H →L[ℂ] H) x⟫_ℂ
  set R : ℝ := RCLike.re ⟪x, (seq A B : H →L[ℂ] H) x⟫_ℂ
  have hR_nn : 0 ≤ R := (seq A B).re_inner_nonneg x
  have h_upper : ∀ ε : ℝ, 0 < ε → L ≤ (a + ε) * R := by
    intro ε hε
    obtain ⟨q, haq, hqu⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right a hε) ha_lt)
    have hq0 : 0 ≤ (q : ℝ) := (ha_pos.trans haq).le
    have hq1 : (q : ℝ) ≤ 1 := (hqu.trans_le (min_le_right _ _)).le
    have hle := seq_monotone_right seq (A := A) (scale_le_scale_of_le B haq.le ha₀ ha₁ hq0 hq1)
    rw [seq_scale_right_rat seq A B q hq0 hq1] at hle
    have hre := re_inner_le_of_le hle x
    rw [QuantumEffect.coe_scale, re_inner_real_smul] at hre
    exact hre.trans (mul_le_mul_of_nonneg_right (hqu.trans_le (min_le_left _ _)).le hR_nn)
  have h_lower : ∀ ε : ℝ, 0 < ε → (a - ε) * R ≤ L := by
    intro ε hε
    obtain ⟨q, hlq, hqa⟩ := exists_rat_btwn (max_lt (sub_lt_self a hε) ha_pos)
    have hq0 : 0 ≤ (q : ℝ) := ((le_max_right _ _).trans_lt hlq).le
    have hq1 : (q : ℝ) ≤ 1 := (hqa.trans ha_lt).le
    have hle := seq_monotone_right seq (A := A) (scale_le_scale_of_le B hqa.le hq0 hq1 ha₀ ha₁)
    rw [seq_scale_right_rat seq A B q hq0 hq1] at hle
    have hre := re_inner_le_of_le hle x
    rw [QuantumEffect.coe_scale, re_inner_real_smul] at hre
    exact (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans_lt hlq).le hR_nn).trans hre
  rw [QuantumEffect.coe_scale, re_inner_real_smul]
  change L = a * R
  rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
  · have hu := h_upper 1 zero_lt_one
    have hl := h_lower 1 zero_lt_one
    rw [← hR0, mul_zero] at hu hl ⊢
    exact le_antisymm hu hl
  · refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_)
      (le_of_forall_pos_le_add fun δ hδ => ?_)
    · have hu := h_upper (δ / R) (div_pos hδ hR_pos)
      rwa [add_mul, div_mul_cancel₀ _ hR_pos.ne'] at hu
    · have hl := h_lower (δ / R) (div_pos hδ hR_pos)
      rw [sub_mul, div_mul_cancel₀ _ hR_pos.ne', sub_le_iff_le_add] at hl
      exact hl

/-- If `E` is a sharp projection effect and `A ≤ E`, then `A` and `E` commute under any
sequential product and `seq E A = A`. -/
theorem comm_and_seq_eq_of_le_projection (E A : QuantumEffect H) (hE : E.IsProjectionEffect)
    (hAE : A ≤ E) : seq A E = seq E A ∧ seq E A = A := by
  have hle : (A : H →L[ℂ] H) + effectSub E A hAE ≤ 1 := by
    rw [coe_effectSub, add_sub_cancel]
    exact E.le_one
  have hsum := IsSequentialProduct.seq_add (seq := seq) E.oneSub A (effectSub E A hAE) hle
  rw [add_effectSub E A hAE hle, oneSub_seq_projection seq hE, QuantumEffect.coe_zero] at hsum
  have h_oneSub_A_coe : (seq E.oneSub A : H →L[ℂ] H) = 0 :=
    le_antisymm (le_add_of_nonneg_right (seq E.oneSub (effectSub E A hAE)).nonneg |>.trans_eq hsum)
      (seq E.oneSub A).nonneg
  have h_oneSub_A : seq E.oneSub A = 0 := QuantumEffect.ext h_oneSub_A_coe
  have hcomm_oneSub : seq A E.oneSub = seq E.oneSub A :=
    (IsSequentialProduct.comm_of_seq_eq_zero (seq := seq) E.oneSub A h_oneSub_A).symm
  have hcomm : seq A E = seq E A := by
    have h := IsSequentialProduct.comm_oneSub (seq := seq) A E.oneSub hcomm_oneSub
    rwa [QuantumEffect.oneSub_oneSub] at h
  have h_A_oneSub : seq A E.oneSub = 0 := hcomm_oneSub.trans h_oneSub_A
  have hpart := seq_add_oneSub seq A E
  rw [h_A_oneSub, QuantumEffect.coe_zero, add_zero] at hpart
  have hAE_eq : seq A E = A := QuantumEffect.ext hpart
  exact ⟨hcomm, hcomm.symm.trans hAE_eq⟩

private theorem oneSub_scale_add_scale_one (F : QuantumEffect H) (a : ℝ) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ 1) (h1a₀ : 0 ≤ 1 - a := sub_nonneg.mpr ha₁)
    (h1a₁ : 1 - a ≤ 1 := sub_le_self 1 ha₀) :
    ((F.oneSub.scale a ha₀ ha₁ : QuantumEffect H) : H →L[ℂ] H) +
      ((1 : QuantumEffect H).scale (1 - a) h1a₀ h1a₁ : H →L[ℂ] H) =
      ((F.scale a ha₀ ha₁).oneSub : H →L[ℂ] H) := by
  simp only [QuantumEffect.coe_scale, QuantumEffect.coe_oneSub, QuantumEffect.coe_one]
  rw [smul_sub, sub_smul, one_smul]
  abel

/-- Scalar multiples of the identity commute with every sharp projection effect under any
sequential product. -/
theorem comm_scale_one_projection (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (E : QuantumEffect H) (hE : E.IsProjectionEffect) :
    seq ((1 : QuantumEffect H).scale a ha₀ ha₁) E =
      seq E ((1 : QuantumEffect H).scale a ha₀ ha₁) := by
  have hle_oneSub : E.oneSub.scale a ha₀ ha₁ ≤ E.oneSub := scale_le_self E.oneSub a ha₀ ha₁
  have h_seq_le := seq_monotone_right seq (A := E) hle_oneSub
  rw [projection_seq_oneSub seq hE] at h_seq_le
  have h_zero : seq E (E.oneSub.scale a ha₀ ha₁) = 0 := le_antisymm h_seq_le bot_le
  have hcomm_oneSub : seq E (E.oneSub.scale a ha₀ ha₁) = seq (E.oneSub.scale a ha₀ ha₁) E :=
    IsSequentialProduct.comm_of_seq_eq_zero (seq := seq) E (E.oneSub.scale a ha₀ ha₁) h_zero
  have hle_E : E.scale a ha₀ ha₁ ≤ E := scale_le_self E a ha₀ ha₁
  have hcomm_E : seq E (E.scale a ha₀ ha₁) = seq (E.scale a ha₀ ha₁) E :=
    (comm_and_seq_eq_of_le_projection seq E (E.scale a ha₀ ha₁) hE hle_E).1.symm
  have hsum_eq : ((E.oneSub.scale a ha₀ ha₁ : QuantumEffect H) : H →L[ℂ] H) +
      E.scale a ha₀ ha₁ = ((1 : QuantumEffect H).scale a ha₀ ha₁ : H →L[ℂ] H) := by
    simp only [QuantumEffect.coe_scale, QuantumEffect.coe_oneSub, QuantumEffect.coe_one,
      smul_sub, sub_add_cancel]
  have hsum_le : ((E.oneSub.scale a ha₀ ha₁ : QuantumEffect H) : H →L[ℂ] H) +
      E.scale a ha₀ ha₁ ≤ 1 := by
    rw [hsum_eq]
    exact ((1 : QuantumEffect H).scale a ha₀ ha₁).le_one
  have hadd_eq : (E.oneSub.scale a ha₀ ha₁).add (E.scale a ha₀ ha₁) hsum_le =
      (1 : QuantumEffect H).scale a ha₀ ha₁ :=
    QuantumEffect.ext hsum_eq
  have hcomm_add := IsSequentialProduct.comm_add_of_comm (seq := seq)
    (E.oneSub.scale a ha₀ ha₁) (E.scale a ha₀ ha₁) E hcomm_oneSub hcomm_E hsum_le
  rw [hadd_eq] at hcomm_add
  exact hcomm_add.symm

/-- Evaluation of `seq (a • 1)` on a sharp projection effect: `seq (a • 1) E = a • E` for every
`a ∈ [0, 1]` and every sharp projection effect `E`. -/
theorem scale_one_seq_projection (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (E : QuantumEffect H) (hE : E.IsProjectionEffect) :
    seq ((1 : QuantumEffect H).scale a ha₀ ha₁) E = E.scale a ha₀ ha₁ := by
  rw [comm_scale_one_projection seq a ha₀ ha₁ E hE, seq_scale_right seq, seq_one seq]

/-- If `E ≤ F` are sharp projection effects and `a ∈ [0, 1]`, then `E` commutes with `a • F`
under any sequential product. -/
theorem comm_projection_scale_projection (E F : QuantumEffect H)
    (hE : E.IsProjectionEffect) (hF : F.IsProjectionEffect) (hEF : E ≤ F)
    (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    seq E (F.scale a ha₀ ha₁) = seq (F.scale a ha₀ ha₁) E := by
  have hEF_mul : (E : H →L[ℂ] H) * F = E ∧ (F : H →L[ℂ] H) * E = E :=
    hF.mul_right_and_mul_left_of_nonneg_of_le E.nonneg hEF
  let G : QuantumEffect H := effectSub F E hEF
  have hG_idem : IsIdempotentElem (G : H →L[ℂ] H) := by
    change ((F : H →L[ℂ] H) - E) * ((F : H →L[ℂ] H) - E) = (F : H →L[ℂ] H) - E
    rw [mul_sub, sub_mul, sub_mul, hF.isIdempotentElem, hE.isIdempotentElem,
      hEF_mul.1, hEF_mul.2]
    abel
  have hG_sa : IsSelfAdjoint (G : H →L[ℂ] H) := F.isSelfAdjoint.sub E.isSelfAdjoint
  have hG : G.IsProjectionEffect :=
    (QuantumEffect.isProjectionEffect_iff G).mpr
      (isStarProjection_iff'.mpr ⟨hG_idem, hG_sa.star_eq⟩)
  have hEG : E ≤ G.oneSub := by
    rw [QuantumEffect.le_def, QuantumEffect.coe_oneSub, coe_effectSub, le_sub_iff_add_le,
      add_sub_cancel]
    exact F.le_one
  have hEG_one : seq E G.oneSub = E :=
    (comm_and_seq_eq_of_le_projection seq G.oneSub E hG.one_sub hEG).1.trans
      (comm_and_seq_eq_of_le_projection seq G.oneSub E hG.one_sub hEG).2
  have hEG_zero : seq E G = 0 := by
    have hpart := seq_add_oneSub seq E G
    rw [hEG_one] at hpart
    have hpart' : (seq E G : H →L[ℂ] H) + E = 0 + E := by simpa using hpart
    exact QuantumEffect.ext (add_right_cancel hpart')
  have hE_scaleG_zero : seq E (G.scale a ha₀ ha₁) = 0 := by
    have hle := seq_monotone_right seq (A := E) (scale_le_self G a ha₀ ha₁)
    rw [hEG_zero] at hle
    exact le_antisymm hle bot_le
  have hcomm_G : seq E (G.scale a ha₀ ha₁) = seq (G.scale a ha₀ ha₁) E :=
    IsSequentialProduct.comm_of_seq_eq_zero (seq := seq) E (G.scale a ha₀ ha₁) hE_scaleG_zero
  have hcomm_E : seq E (E.scale a ha₀ ha₁) = seq (E.scale a ha₀ ha₁) E :=
    (comm_and_seq_eq_of_le_projection seq E (E.scale a ha₀ ha₁)
      hE (scale_le_self E a ha₀ ha₁)).1.symm
  have hsum_eq : ((E.scale a ha₀ ha₁ : QuantumEffect H) : H →L[ℂ] H) +
      G.scale a ha₀ ha₁ = (F.scale a ha₀ ha₁ : H →L[ℂ] H) := by
    simp only [QuantumEffect.coe_scale, coe_effectSub, G, ← smul_add, add_sub_cancel]
  have hsum_le : ((E.scale a ha₀ ha₁ : QuantumEffect H) : H →L[ℂ] H) +
      G.scale a ha₀ ha₁ ≤ 1 := by
    rw [hsum_eq]
    exact (F.scale a ha₀ ha₁).le_one
  have hadd_eq : (E.scale a ha₀ ha₁).add (G.scale a ha₀ ha₁) hsum_le =
      F.scale a ha₀ ha₁ :=
    QuantumEffect.ext hsum_eq
  have hcomm_add := IsSequentialProduct.comm_add_of_comm (seq := seq)
    (E.scale a ha₀ ha₁) (G.scale a ha₀ ha₁) E hcomm_E hcomm_G hsum_le
  rwa [hadd_eq] at hcomm_add

/-- If `F` is a sharp projection effect, `E ≤ F`, and `a ∈ [0, 1]`, then
`seq E (a • F) = a • E`. -/
theorem projection_seq_scale_projection (E F : QuantumEffect H)
    (hF : F.IsProjectionEffect) (hEF : E ≤ F)
    (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    seq E (F.scale a ha₀ ha₁) = E.scale a ha₀ ha₁ := by
  obtain ⟨hcomm, hseq⟩ := comm_and_seq_eq_of_le_projection seq F E hF hEF
  rw [seq_scale_right seq, hcomm, hseq]

/-- If `E ≤ F` are sharp projection effects and `a ∈ [0, 1]`, then
`seq (a • F) E = a • E`. -/
theorem scale_projection_seq_projection (E F : QuantumEffect H)
    (hE : E.IsProjectionEffect) (hF : F.IsProjectionEffect) (hEF : E ≤ F)
    (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    seq (F.scale a ha₀ ha₁) E = E.scale a ha₀ ha₁ := by
  rw [← comm_projection_scale_projection seq E F hE hF hEF a ha₀ ha₁,
    projection_seq_scale_projection seq E F hF hEF a ha₀ ha₁]

private theorem mem_spectrum_effect_re_mem_Icc (A : QuantumEffect H)
    (x : spectrum ℂ (A : H →L[ℂ] H)) :
    (x : ℂ).re ∈ Set.Icc (0 : ℝ) 1 ∧ (x : ℂ).im = 0 := by
  have hx0 : (0 : ℂ) ≤ (x : ℂ) := spectrum_nonneg_of_nonneg A.nonneg x.2
  have hx1_mem : (1 : ℂ) - (x : ℂ) ∈ spectrum ℂ (1 - (A : H →L[ℂ] H)) := by
    have hx := x.2
    rw [spectrum.mem_iff] at hx ⊢
    have heq : algebraMap ℂ (H →L[ℂ] H) (1 - (x : ℂ)) - (1 - (A : H →L[ℂ] H)) =
        -(algebraMap ℂ (H →L[ℂ] H) (x : ℂ) - (A : H →L[ℂ] H)) := by
      rw [map_sub, map_one]
      abel
    rwa [heq, IsUnit.neg_iff]
  have hx1 : (0 : ℂ) ≤ (1 : ℂ) - (x : ℂ) :=
    spectrum_nonneg_of_nonneg (sub_nonneg.mpr A.le_one) hx1_mem
  rw [Complex.le_def] at hx0 hx1
  refine ⟨⟨hx0.1, ?_⟩, hx0.2.symm⟩
  simpa [sub_nonneg] using hx1.1

private theorem borelCalculus_nonneg_of_re_nonneg (a : H →L[ℂ] H) [IsStarNormal a]
    (g : BoundedBorelFunction (spectrum ℂ a))
    (hg_im : ∀ x, (g x).im = 0) (hg_re : ∀ x, 0 ≤ (g x).re) :
    0 ≤ a.borelCalculus g := by
  let rFun : spectrum ℂ a → ℂ := fun x => ((Real.sqrt (g x).re : ℝ) : ℂ)
  have hr_meas : Measurable rFun :=
    Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp (Complex.continuous_re.measurable.comp g.measurable))
  have hr_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖rFun x‖ ≤ M := by
    refine ⟨Real.sqrt ‖g‖, Real.sqrt_nonneg _, fun x => ?_⟩
    simp only [rFun, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((Complex.re_le_norm (g x)).trans (g.norm_coe_le_norm x))
  let r : BoundedBorelFunction (spectrum ℂ a) :=
    BoundedBorelFunction.ofFunction rFun hr_meas hr_bound
  have hgr : g = star r * r := by
    ext x
    rw [BoundedBorelFunction.mul_apply, BoundedBorelFunction.star_apply,
      BoundedBorelFunction.ofFunction_apply]
    change g x =
      starRingEnd ℂ ((Real.sqrt (g x).re : ℝ) : ℂ) * ((Real.sqrt (g x).re : ℝ) : ℂ)
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hg_re x)]
    exact Complex.ext rfl (hg_im x)
  rw [hgr, map_mul, map_star]
  exact star_mul_self_nonneg (a.borelCalculus r)

private noncomputable def dyadicInterval (n : ℕ) (i : Fin (2 ^ n)) : Set ℝ :=
  if (i : ℕ) + 1 < 2 ^ n then
    Set.Ico ((i : ℝ) / 2 ^ n) (((i : ℝ) + 1) / 2 ^ n)
  else
    Set.Icc ((i : ℝ) / 2 ^ n) 1

private noncomputable def dyadicSet (a : H →L[ℂ] H) (n : ℕ) (i : Fin (2 ^ n)) :
    Set (spectrum ℂ a) :=
  {x : spectrum ℂ a | (x : ℂ).re ∈ dyadicInterval n i}

omit [CompleteSpace H] in
private theorem measurableSet_dyadicSet (a : H →L[ℂ] H) (n : ℕ) (i : Fin (2 ^ n)) :
    MeasurableSet (dyadicSet a n i) := by
  have hint : MeasurableSet (dyadicInterval n i) := by
    unfold dyadicInterval
    split_ifs
    · exact measurableSet_Ico
    · exact measurableSet_Icc
  exact hint.preimage (Complex.continuous_re.comp continuous_subtype_val).measurable

omit [CompleteSpace H] in
private theorem pairwise_disjoint_dyadicSet (a : H →L[ℂ] H) (n : ℕ) :
    Pairwise (Function.onFun Disjoint (dyadicSet a n)) := by
  have hlt : ∀ {i j : Fin (2 ^ n)}, (i : ℕ) < (j : ℕ) →
      Disjoint (dyadicSet a n i) (dyadicSet a n j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hi_lt : (i : ℕ) + 1 < 2 ^ n := lt_of_le_of_lt hij j.isLt
    have hxi' : (x : ℂ).re < ((i : ℝ) + 1) / 2 ^ n := by
      dsimp only [dyadicSet, dyadicInterval, Set.mem_ofPred_eq] at hxi
      split_ifs at hxi
      exact hxi.2
    have hxj' : (j : ℝ) / 2 ^ n ≤ (x : ℂ).re := by
      dsimp only [dyadicSet, dyadicInterval, Set.mem_ofPred_eq] at hxj
      split_ifs at hxj
      · exact hxj.1
      · exact hxj.1
    have hij_real : ((i : ℝ) + 1) / 2 ^ n ≤ (j : ℝ) / 2 ^ n := by
      gcongr
      exact_mod_cast Nat.succ_le_of_lt hij
    linarith
  intro i j hij
  rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
  · exact hlt h
  · exact (hlt h).symm

private theorem mem_dyadicInterval_bounds {n : ℕ} {i : Fin (2 ^ n)} {r : ℝ}
    (hr : r ∈ dyadicInterval n i) :
    (i : ℝ) / 2 ^ n ≤ r ∧ r ≤ ((i : ℝ) + 1) / 2 ^ n := by
  dsimp only [dyadicInterval] at hr
  split_ifs at hr with h
  · exact ⟨hr.1, hr.2.le⟩
  · have hi_eq : (i : ℕ) + 1 = 2 ^ n := by omega
    have htop : ((i : ℝ) + 1) / 2 ^ n = 1 := by
      have hi_real : (i : ℝ) + 1 = (2 ^ n : ℝ) := by exact_mod_cast hi_eq
      rw [hi_real, div_self (by positivity)]
    rw [htop]
    exact hr

private theorem exists_mem_dyadicSet (A : QuantumEffect H) (n : ℕ)
    (x : spectrum ℂ (A : H →L[ℂ] H)) :
    ∃ i : Fin (2 ^ n), x ∈ dyadicSet (A : H →L[ℂ] H) n i := by
  obtain ⟨⟨hx0, hx1⟩, -⟩ := mem_spectrum_effect_re_mem_Icc A x
  have h2pos : (0 : ℝ) < 2 ^ n := by positivity
  rcases eq_or_lt_of_le hx1 with hx1_eq | hx1_lt
  · refine ⟨⟨2 ^ n - 1, Nat.sub_lt (by positivity) Nat.one_pos⟩, ?_⟩
    have hnot : ¬ ((2 ^ n - 1 : ℕ) + 1 < 2 ^ n) := by omega
    dsimp only [dyadicSet, dyadicInterval, Set.mem_ofPred_eq]
    split_ifs
    rw [hx1_eq]
    refine ⟨div_le_one_of_le₀ ?_ h2pos.le, le_rfl⟩
    exact_mod_cast Nat.sub_le (2 ^ n) 1
  · set k : ℕ := Nat.floor ((x : ℂ).re * 2 ^ n)
    have hk_lt : k < 2 ^ n := by
      rw [Nat.floor_lt (mul_nonneg hx0 h2pos.le)]
      exact_mod_cast (mul_lt_of_lt_one_left h2pos hx1_lt)
    refine ⟨⟨k, hk_lt⟩, ?_⟩
    have hk_le : (k : ℝ) ≤ (x : ℂ).re * 2 ^ n := Nat.floor_le (mul_nonneg hx0 h2pos.le)
    have hk_gt : (x : ℂ).re * 2 ^ n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlow : (k : ℝ) / 2 ^ n ≤ (x : ℂ).re := (div_le_iff₀ h2pos).mpr hk_le
    have hhigh : (x : ℂ).re < ((k : ℝ) + 1) / 2 ^ n := (lt_div_iff₀ h2pos).mpr hk_gt
    dsimp only [dyadicSet, dyadicInterval, Set.mem_ofPred_eq]
    split_ifs
    · exact ⟨hlow, hhigh⟩
    · exact ⟨hlow, hx1⟩

omit [CompleteSpace H] in
private theorem dyadic_sum_apply {a : H →L[ℂ] H} (n : ℕ)
    (hS : ∀ i : Fin (2 ^ n), MeasurableSet (dyadicSet a n i))
    (c : Fin (2 ^ n) → ℂ) {i₀ : Fin (2 ^ n)} {x : spectrum ℂ a}
    (hx : x ∈ dyadicSet a n i₀) :
    (∑ i : Fin (2 ^ n), c i • BoundedBorelFunction.indicator (dyadicSet a n i) (hS i) 1) x =
      c i₀ := by
  classical
  have hsum : ∀ s : Finset (Fin (2 ^ n)),
      (∑ i ∈ s, c i • BoundedBorelFunction.indicator (dyadicSet a n i) (hS i) 1) x =
        ∑ i ∈ s, (c i • BoundedBorelFunction.indicator (dyadicSet a n i) (hS i) 1) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih => simp [Finset.sum_insert hk, ih]
  rw [hsum Finset.univ, Finset.sum_eq_single i₀]
  · simp [hx]
  · intro i _ hi
    have hnot : x ∉ dyadicSet a n i :=
      Set.disjoint_left.mp (pairwise_disjoint_dyadicSet a n hi.symm) hx
    simp [hnot]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i₀))

/-- Spectral approximation identity for scalar multiples of the identity:
`seq (b • 1) A = b • A` for every `b ∈ [0, 1]` and every `A : QuantumEffect H`. -/
theorem scale_one_seq_eq (b : ℝ) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) (A : QuantumEffect H) :
    seq ((1 : QuantumEffect H).scale b hb₀ hb₁) A = A.scale b hb₀ hb₁ := by
  let a : H →L[ℂ] H := A
  have ha_norm : IsStarNormal a := A.isStarNormal
  let P := a.spectralPVM
  let Ib : QuantumEffect H := (1 : QuantumEffect H).scale b hb₀ hb₁
  have h_approx : ∀ n : ℕ, ∃ An Bn : QuantumEffect H,
      An ≤ A ∧ A ≤ Bn ∧
      (Bn : H →L[ℂ] H) - An = (((1 : ℝ) / 2 ^ n : ℝ) : ℂ) • (1 : H →L[ℂ] H) ∧
      seq Ib An = An.scale b hb₀ hb₁ ∧
      seq Ib Bn = Bn.scale b hb₀ hb₁ := by
    intro n
    have h2pos : (0 : ℝ) < 2 ^ n := by positivity
    let S : Fin (2 ^ n) → Set (spectrum ℂ a) := dyadicSet a n
    have hS : ∀ i, MeasurableSet (S i) := measurableSet_dyadicSet a n
    let cLow : Fin (2 ^ n) → ℝ := fun i => (i : ℝ) / 2 ^ n
    let cHigh : Fin (2 ^ n) → ℝ := fun i => ((i : ℝ) + 1) / 2 ^ n
    have hcLow0 : ∀ i, 0 ≤ cLow i := fun i => by positivity
    have hcLow1 : ∀ i, cLow i ≤ 1 := fun i =>
      div_le_one_of_le₀ (by exact_mod_cast i.isLt.le) h2pos.le
    have hcHigh0 : ∀ i, 0 ≤ cHigh i := fun i => by positivity
    have hcHigh1 : ∀ i, cHigh i ≤ 1 := fun i =>
      div_le_one_of_le₀ (by exact_mod_cast (Nat.succ_le_of_lt i.isLt)) h2pos.le
    let fLow : BoundedBorelFunction (spectrum ℂ a) :=
      ∑ i : Fin (2 ^ n), ((cLow i : ℝ) : ℂ) • BoundedBorelFunction.indicator (S i) (hS i) 1
    let fHigh : BoundedBorelFunction (spectrum ℂ a) :=
      ∑ i : Fin (2 ^ n), ((cHigh i : ℝ) : ℂ) • BoundedBorelFunction.indicator (S i) (hS i) 1
    let fId : BoundedBorelFunction (spectrum ℂ a) :=
      BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ a))
    have hfId_eq : a.borelCalculus fId = a := a.borelCalculus_restrict_id
    have h_low_le_id : a.borelCalculus fLow ≤ a := by
      conv_rhs => rw [← hfId_eq]
      rw [← sub_nonneg, ← map_sub]
      refine borelCalculus_nonneg_of_re_nonneg a (fId - fLow) (fun x => ?_) (fun x => ?_)
      · obtain ⟨i₀, hx⟩ := exists_mem_dyadicSet A n x
        obtain ⟨-, him⟩ := mem_spectrum_effect_re_mem_Icc A x
        simp only [fId, BoundedBorelFunction.sub_apply, BoundedBorelFunction.ofContinuousMap_apply,
          ContinuousMap.coe_restrict, ContinuousMap.coe_id]
        rw [dyadic_sum_apply n hS (fun i => ((cLow i : ℝ) : ℂ)) hx]
        simp [him]
      · obtain ⟨i₀, hx⟩ := exists_mem_dyadicSet A n x
        obtain ⟨hlow, -⟩ := mem_dyadicInterval_bounds hx
        simp only [fId, BoundedBorelFunction.sub_apply, BoundedBorelFunction.ofContinuousMap_apply,
          ContinuousMap.coe_restrict, ContinuousMap.coe_id]
        rw [dyadic_sum_apply n hS (fun i => ((cLow i : ℝ) : ℂ)) hx,
          Complex.sub_re, Complex.ofReal_re, sub_nonneg]
        exact hlow
    have h_id_le_high : a ≤ a.borelCalculus fHigh := by
      conv_lhs => rw [← hfId_eq]
      rw [← sub_nonneg, ← map_sub]
      refine borelCalculus_nonneg_of_re_nonneg a (fHigh - fId) (fun x => ?_) (fun x => ?_)
      · obtain ⟨i₀, hx⟩ := exists_mem_dyadicSet A n x
        obtain ⟨-, him⟩ := mem_spectrum_effect_re_mem_Icc A x
        simp only [fId, BoundedBorelFunction.sub_apply, BoundedBorelFunction.ofContinuousMap_apply,
          ContinuousMap.coe_restrict, ContinuousMap.coe_id]
        rw [dyadic_sum_apply n hS (fun i => ((cHigh i : ℝ) : ℂ)) hx]
        simp [him]
      · obtain ⟨i₀, hx⟩ := exists_mem_dyadicSet A n x
        obtain ⟨-, hhigh⟩ := mem_dyadicInterval_bounds hx
        simp only [fId, BoundedBorelFunction.sub_apply, BoundedBorelFunction.ofContinuousMap_apply,
          ContinuousMap.coe_restrict, ContinuousMap.coe_id]
        rw [dyadic_sum_apply n hS (fun i => ((cHigh i : ℝ) : ℂ)) hx,
          Complex.sub_re, Complex.ofReal_re, sub_nonneg]
        exact hhigh
    have h_low_nonneg : 0 ≤ a.borelCalculus fLow := by
      refine borelCalculus_nonneg_of_re_nonneg a fLow (fun x => ?_) (fun x => ?_)
      · obtain ⟨i₀, hx⟩ := exists_mem_dyadicSet A n x
        rw [dyadic_sum_apply n hS (fun i => ((cLow i : ℝ) : ℂ)) hx]
        simp
      · obtain ⟨i₀, hx⟩ := exists_mem_dyadicSet A n x
        rw [dyadic_sum_apply n hS (fun i => ((cLow i : ℝ) : ℂ)) hx]
        simpa using hcLow0 i₀
    have h_high_le_one : a.borelCalculus fHigh ≤ 1 := by
      rw [← sub_nonneg, ← map_one a.borelCalculus, ← map_sub]
      refine borelCalculus_nonneg_of_re_nonneg a (1 - fHigh) (fun x => ?_) (fun x => ?_)
      · obtain ⟨i₀, hx⟩ := exists_mem_dyadicSet A n x
        simp only [BoundedBorelFunction.sub_apply, BoundedBorelFunction.one_apply]
        rw [dyadic_sum_apply n hS (fun i => ((cHigh i : ℝ) : ℂ)) hx]
        simp
      · obtain ⟨i₀, hx⟩ := exists_mem_dyadicSet A n x
        simp only [BoundedBorelFunction.sub_apply, BoundedBorelFunction.one_apply]
        rw [dyadic_sum_apply n hS (fun i => ((cHigh i : ℝ) : ℂ)) hx]
        simpa [sub_nonneg] using hcHigh1 i₀
    let An : QuantumEffect H := ⟨a.borelCalculus fLow, h_low_nonneg, h_low_le_id.trans A.le_one⟩
    let Bn : QuantumEffect H := ⟨a.borelCalculus fHigh, A.nonneg.trans h_id_le_high, h_high_le_one⟩
    refine ⟨An, Bn, h_low_le_id, h_id_le_high, ?_, ?_, ?_⟩
    · have hdiff : fHigh - fLow =
          (((1 : ℝ) / 2 ^ n : ℝ) : ℂ) • (1 : BoundedBorelFunction (spectrum ℂ a)) := by
        ext x
        obtain ⟨i₀, hx⟩ := exists_mem_dyadicSet A n x
        simp only [BoundedBorelFunction.sub_apply, BoundedBorelFunction.smul_apply,
          BoundedBorelFunction.one_apply, mul_one]
        rw [dyadic_sum_apply n hS (fun i => ((cHigh i : ℝ) : ℂ)) hx,
          dyadic_sum_apply n hS (fun i => ((cLow i : ℝ) : ℂ)) hx,
          ← Complex.ofReal_sub]
        congr 1
        dsimp only [cHigh, cLow]
        ring
      change a.borelCalculus fHigh - a.borelCalculus fLow = _
      rw [← map_sub, hdiff, map_smul, map_one]
    · let E : Fin (2 ^ n) → QuantumEffect H := fun i =>
        QuantumEffect.ofProjection (P.proj (S i) (hS i)) (P.isStarProjection_proj (S i) (hS i))
      have hE : ∀ i, (E i).IsProjectionEffect := fun i =>
        P.isStarProjection_proj (S i) (hS i)
      have hAn_sum : (An : H →L[ℂ] H) =
          ∑ i : Fin (2 ^ n), ((E i).scale (cLow i) (hcLow0 i) (hcLow1 i) : H →L[ℂ] H) := by
        change a.borelCalculus fLow = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, ContinuousLinearMap.borelCalculus_indicator, QuantumEffect.coe_scale,
          QuantumEffect.coe_ofProjection, ← algebraMap_smul ℂ (cLow i), Complex.coe_algebraMap]
      have hseq_sum := seq_sum_eq seq Finset.univ Ib
        (fun i => (E i).scale (cLow i) (hcLow0 i) (hcLow1 i)) An hAn_sum
      apply QuantumEffect.ext
      rw [hseq_sum, QuantumEffect.coe_scale, hAn_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [seq_scale_right seq, scale_one_seq_projection seq b hb₀ hb₁ (E i) (hE i)]
      simp only [QuantumEffect.coe_scale, smul_smul, mul_comm b (cLow i)]
    · let E : Fin (2 ^ n) → QuantumEffect H := fun i =>
        QuantumEffect.ofProjection (P.proj (S i) (hS i)) (P.isStarProjection_proj (S i) (hS i))
      have hE : ∀ i, (E i).IsProjectionEffect := fun i =>
        P.isStarProjection_proj (S i) (hS i)
      have hBn_sum : (Bn : H →L[ℂ] H) =
          ∑ i : Fin (2 ^ n), ((E i).scale (cHigh i) (hcHigh0 i) (hcHigh1 i) : H →L[ℂ] H) := by
        change a.borelCalculus fHigh = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, ContinuousLinearMap.borelCalculus_indicator, QuantumEffect.coe_scale,
          QuantumEffect.coe_ofProjection, ← algebraMap_smul ℂ (cHigh i), Complex.coe_algebraMap]
      have hseq_sum := seq_sum_eq seq Finset.univ Ib
        (fun i => (E i).scale (cHigh i) (hcHigh0 i) (hcHigh1 i)) Bn hBn_sum
      apply QuantumEffect.ext
      rw [hseq_sum, QuantumEffect.coe_scale, hBn_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [seq_scale_right seq, scale_one_seq_projection seq b hb₀ hb₁ (E i) (hE i)]
      simp only [QuantumEffect.coe_scale, smul_smul, mul_comm b (cHigh i)]
  apply QuantumEffect.ext
  refine eq_of_re_inner_eq (seq Ib A).isSelfAdjoint (A.scale b hb₀ hb₁).isSelfAdjoint fun x => ?_
  set L : ℝ := RCLike.re ⟪x, (seq Ib A : H →L[ℂ] H) x⟫_ℂ
  set R : ℝ := RCLike.re ⟪x, (A.scale b hb₀ hb₁ : H →L[ℂ] H) x⟫_ℂ
  have h_abs_le : ∀ ε : ℝ, 0 < ε → |L - R| ≤ ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ ^ 2 / ε)
    obtain ⟨An, Bn, hAnA, hABn, hdiff, hseqAn, hseqBn⟩ := h_approx n
    have hL_low : RCLike.re ⟪x, (An.scale b hb₀ hb₁ : H →L[ℂ] H) x⟫_ℂ ≤ L := by
      have h := seq_monotone_right seq (A := Ib) hAnA
      rw [hseqAn] at h
      exact re_inner_le_of_le h x
    have hL_high : L ≤ RCLike.re ⟪x, (Bn.scale b hb₀ hb₁ : H →L[ℂ] H) x⟫_ℂ := by
      have h := seq_monotone_right seq (A := Ib) hABn
      rw [hseqBn] at h
      exact re_inner_le_of_le h x
    have hR_low : RCLike.re ⟪x, (An.scale b hb₀ hb₁ : H →L[ℂ] H) x⟫_ℂ ≤ R := by
      refine re_inner_le_of_le ?_ x
      rw [QuantumEffect.coe_scale, QuantumEffect.coe_scale, ← sub_nonneg, ← smul_sub,
        ← algebraMap_smul ℂ b]
      exact smul_nonneg (Complex.real_le_real.mpr hb₀) (sub_nonneg.mpr hAnA)
    have hR_high : R ≤ RCLike.re ⟪x, (Bn.scale b hb₀ hb₁ : H →L[ℂ] H) x⟫_ℂ := by
      refine re_inner_le_of_le ?_ x
      rw [QuantumEffect.coe_scale, QuantumEffect.coe_scale, ← sub_nonneg, ← smul_sub,
        ← algebraMap_smul ℂ b]
      exact smul_nonneg (Complex.real_le_real.mpr hb₀) (sub_nonneg.mpr hABn)
    have hgap :
        RCLike.re ⟪x, (Bn.scale b hb₀ hb₁ : H →L[ℂ] H) x⟫_ℂ -
          RCLike.re ⟪x, (An.scale b hb₀ hb₁ : H →L[ℂ] H) x⟫_ℂ ≤ ε := by
      rw [QuantumEffect.coe_scale, QuantumEffect.coe_scale, re_inner_real_smul,
        re_inner_real_smul, ← mul_sub]
      have hsub_inner :
          RCLike.re ⟪x, (Bn : H →L[ℂ] H) x⟫_ℂ - RCLike.re ⟪x, (An : H →L[ℂ] H) x⟫_ℂ =
            (1 / 2 ^ n : ℝ) * ‖x‖ ^ 2 := by
        have h1 : RCLike.re ⟪x, (Bn : H →L[ℂ] H) x⟫_ℂ - RCLike.re ⟪x, (An : H →L[ℂ] H) x⟫_ℂ =
            RCLike.re ⟪x, ((Bn : H →L[ℂ] H) - An) x⟫_ℂ := by
          simp
        rw [h1, hdiff, ← Complex.coe_algebraMap, algebraMap_smul, re_inner_real_smul,
          ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K,
          RCLike.re_eq_complex_re]
        norm_cast
      rw [hsub_inner]
      have h2pow : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
      have h2pos : (0 : ℝ) < 2 ^ n := by positivity
      have hdiv_lt : ‖x‖ ^ 2 / 2 ^ n < ε := (div_lt_comm₀ hε h2pos).mp (hn.trans h2pow)
      calc
        b * ((1 / 2 ^ n : ℝ) * ‖x‖ ^ 2) ≤ 1 * ((1 / 2 ^ n : ℝ) * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hb₁ (by positivity)
        _ = ‖x‖ ^ 2 / 2 ^ n := by ring
        _ ≤ ε := hdiv_lt.le
    rw [abs_le]
    constructor <;> linarith
  have habs0 : |L - R| = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using h_abs_le ε hε) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp habs0)

private theorem comm_scale_one (b : ℝ) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) (A : QuantumEffect H) :
    seq ((1 : QuantumEffect H).scale b hb₀ hb₁) A =
      seq A ((1 : QuantumEffect H).scale b hb₀ hb₁) := by
  rw [scale_one_seq_eq seq b hb₀ hb₁ A, seq_scale_right seq, seq_one seq]

/-- If `E` is a sharp projection effect, `A ≤ E`, and `a ∈ [0, 1]`, then `a • E` and `A` commute
under any sequential product. -/
theorem comm_scale_projection_of_le (E A : QuantumEffect H) (hE : E.IsProjectionEffect)
    (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hAE : A ≤ E) :
    seq (E.scale a ha₀ ha₁) A = seq A (E.scale a ha₀ ha₁) := by
  obtain ⟨hcomm_AE, hseq_EA⟩ := comm_and_seq_eq_of_le_projection seq E A hE hAE
  have hseq_AE : seq A E = A := hcomm_AE.trans hseq_EA
  have h_A_oneSub : seq A E.oneSub = 0 := by
    have hpart := seq_add_oneSub seq A E
    rw [hseq_AE, add_eq_left] at hpart
    exact QuantumEffect.ext hpart
  have h_A_scale_oneSub : seq A (E.oneSub.scale a ha₀ ha₁) = 0 := by
    have hle := seq_monotone_right seq (A := A) (scale_le_self E.oneSub a ha₀ ha₁)
    rw [h_A_oneSub] at hle
    exact le_antisymm hle bot_le
  have hcomm1 : seq A (E.oneSub.scale a ha₀ ha₁) = seq (E.oneSub.scale a ha₀ ha₁) A :=
    IsSequentialProduct.comm_of_seq_eq_zero (seq := seq) A (E.oneSub.scale a ha₀ ha₁)
      h_A_scale_oneSub
  have h1a₀ : 0 ≤ 1 - a := sub_nonneg.mpr ha₁
  have h1a₁ : 1 - a ≤ 1 := sub_le_self 1 ha₀
  have hcomm2 : seq A ((1 : QuantumEffect H).scale (1 - a) h1a₀ h1a₁) =
      seq ((1 : QuantumEffect H).scale (1 - a) h1a₀ h1a₁) A :=
    (comm_scale_one seq (1 - a) h1a₀ h1a₁ A).symm
  have hsum_le : ((E.oneSub.scale a ha₀ ha₁ : QuantumEffect H) : H →L[ℂ] H) +
      ((1 : QuantumEffect H).scale (1 - a) h1a₀ h1a₁ : H →L[ℂ] H) ≤ 1 := by
    rw [oneSub_scale_add_scale_one E a ha₀ ha₁ h1a₀ h1a₁]
    exact (E.scale a ha₀ ha₁).oneSub.le_one
  have hadd_eq : (E.oneSub.scale a ha₀ ha₁).add
      ((1 : QuantumEffect H).scale (1 - a) h1a₀ h1a₁) hsum_le =
      (E.scale a ha₀ ha₁).oneSub :=
    QuantumEffect.ext (oneSub_scale_add_scale_one E a ha₀ ha₁ h1a₀ h1a₁)
  have hcomm_oneSub := IsSequentialProduct.comm_add_of_comm (seq := seq)
    (E.oneSub.scale a ha₀ ha₁) ((1 : QuantumEffect H).scale (1 - a) h1a₀ h1a₁)
    A hcomm1 hcomm2 hsum_le
  rw [hadd_eq] at hcomm_oneSub
  have hcomm_final := IsSequentialProduct.comm_oneSub (seq := seq) A (E.scale a ha₀ ha₁).oneSub
    hcomm_oneSub
  rw [QuantumEffect.oneSub_oneSub] at hcomm_final
  exact hcomm_final.symm

/-- If `E` is a sharp projection effect, `A ≤ E`, and `a ∈ [0, 1]`, then `seq (a • E) A = a • A`. -/
theorem scale_projection_seq_of_le (E A : QuantumEffect H) (hE : E.IsProjectionEffect)
    (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hAE : A ≤ E) :
    seq (E.scale a ha₀ ha₁) A = A.scale a ha₀ ha₁ := by
  rw [comm_scale_projection_of_le seq E A hE a ha₀ ha₁ hAE, seq_scale_right seq,
    (comm_and_seq_eq_of_le_projection seq E A hE hAE).1,
    (comm_and_seq_eq_of_le_projection seq E A hE hAE).2]

/-- Joint scaling symmetry: for any `a ∈ [0, 1]` and `A B : QuantumEffect H`,
`seq (a • A) B = seq A (a • B) = a • seq A B`. -/
theorem scale_seq_eq_seq_scale (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (A B : QuantumEffect H) :
    seq (A.scale a ha₀ ha₁) B = seq A (B.scale a ha₀ ha₁) ∧
      seq A (B.scale a ha₀ ha₁) = (seq A B).scale a ha₀ ha₁ := by
  have h_right : seq A (B.scale a ha₀ ha₁) = (seq A B).scale a ha₀ ha₁ :=
    seq_scale_right seq A B a ha₀ ha₁
  have h_assoc := IsSequentialProduct.seq_assoc_of_comm (seq := seq)
    A ((1 : QuantumEffect H).scale a ha₀ ha₁) B (comm_scale_one seq a ha₀ ha₁ A).symm
  rw [scale_one_seq_eq seq a ha₀ ha₁ B,
    ← comm_scale_one seq a ha₀ ha₁ A, scale_one_seq_eq seq a ha₀ ha₁ A] at h_assoc
  exact ⟨h_assoc.symm, h_right⟩

end ScalingAndProjections

section SelfAdjointExtension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem inv_add_norm_smul_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    0 ≤ (‖A‖ + 1)⁻¹ • A := by
  have hM_pos : 0 < ‖A‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg A) zero_lt_one
  rw [← algebraMap_smul ℂ (‖A‖ + 1)⁻¹ A]
  exact smul_nonneg (Complex.real_le_real.mpr (inv_nonneg.mpr hM_pos.le)) hA

private theorem inv_add_norm_smul_le_one {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    (‖A‖ + 1)⁻¹ • A ≤ 1 := by
  have hM_pos : 0 < ‖A‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg A) zero_lt_one
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ (inv_add_norm_smul_nonneg hA), norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le), inv_mul_le_iff₀ hM_pos, mul_one]
  exact le_add_of_nonneg_right zero_le_one

/-- Extension of `seq B` from `QuantumEffect H` to bounded positive operators `0 ≤ A`, defined
by `seqPosExtend seq B A = M • seq B (M⁻¹ • A)` for `M = ‖A‖ + 1`. -/
noncomputable def seqPosExtend
    (seq : QuantumEffect H → QuantumEffect H → QuantumEffect H)
    (B : QuantumEffect H) (A : H →L[ℂ] H) : H →L[ℂ] H := by
  classical
  exact if hA : 0 ≤ A then
    (‖A‖ + 1) • (seq B ⟨(‖A‖ + 1)⁻¹ • A,
      inv_add_norm_smul_nonneg hA, inv_add_norm_smul_le_one hA⟩ : H →L[ℂ] H)
  else 0

private theorem seqPosExtend_of_nonneg
    (seq : QuantumEffect H → QuantumEffect H → QuantumEffect H)
    (B : QuantumEffect H) {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    seqPosExtend seq B A =
      (‖A‖ + 1) • (seq B ⟨(‖A‖ + 1)⁻¹ • A,
        inv_add_norm_smul_nonneg hA, inv_add_norm_smul_le_one hA⟩ : H →L[ℂ] H) := by
  classical
  rw [seqPosExtend]
  split_ifs
  rfl

variable (seq : QuantumEffect H → QuantumEffect H → QuantumEffect H) [IsSequentialProduct seq]
variable (B : QuantumEffect H)

private theorem seqPosExtend_eq_smul_of_le {A : H →L[ℂ] H}
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hle : M₁ ≤ M₂)
    {E₁ E₂ : QuantumEffect H} (hE₁ : (E₁ : H →L[ℂ] H) = M₁⁻¹ • A)
    (hE₂ : (E₂ : H →L[ℂ] H) = M₂⁻¹ • A) :
    M₁ • (seq B E₁ : H →L[ℂ] H) = M₂ • (seq B E₂ : H →L[ℂ] H) := by
  have hM₂ : 0 < M₂ := hM₁.trans_le hle
  have hr₀ : 0 ≤ M₁ / M₂ := div_nonneg hM₁.le hM₂.le
  have hr₁ : M₁ / M₂ ≤ 1 := div_le_one_of_le₀ hle hM₂.le
  have hE_eq : E₂ = E₁.scale (M₁ / M₂) hr₀ hr₁ := by
    apply QuantumEffect.ext
    rw [QuantumEffect.coe_scale, hE₁, hE₂, smul_smul, div_eq_mul_inv, mul_right_comm,
      mul_inv_cancel₀ hM₁.ne', one_mul]
  rw [hE_eq, seq_scale_right seq, QuantumEffect.coe_scale, smul_smul,
    mul_div_cancel₀ _ hM₂.ne']

private theorem seqPosExtend_eq_smul_of_eq {A : H →L[ℂ] H} (hA : 0 ≤ A)
    (M : ℝ) (hM : 0 < M) {E : QuantumEffect H} (hE : (E : H →L[ℂ] H) = M⁻¹ • A) :
    seqPosExtend seq B A = M • (seq B E : H →L[ℂ] H) := by
  rw [seqPosExtend_of_nonneg seq B hA]
  set M₀ : ℝ := ‖A‖ + 1
  have hM₀ : 0 < M₀ := add_pos_of_nonneg_of_pos (norm_nonneg A) zero_lt_one
  rcases le_total M₀ M with hle | hle
  · exact seqPosExtend_eq_smul_of_le seq B hM₀ hle rfl hE
  · exact (seqPosExtend_eq_smul_of_le seq B hM hle hE rfl).symm

/-- Well-definedness of `seqPosExtend`: for any `0 ≤ A` and any `M > 0` with `M⁻¹ • A ≤ 1`,
`seqPosExtend seq B A = M • seq B (M⁻¹ • A)`. -/
theorem seqPosExtend_eq_smul {A : H →L[ℂ] H} (hA : 0 ≤ A)
    (M : ℝ) (hM : 0 < M) (hMA : M⁻¹ • A ≤ 1)
    (hMA₀ : 0 ≤ M⁻¹ • A := by
      rw [← algebraMap_smul ℂ M⁻¹ A]
      exact smul_nonneg (Complex.real_le_real.mpr (inv_nonneg.mpr hM.le)) hA) :
    seqPosExtend seq B A = M • (seq B ⟨M⁻¹ • A, hMA₀, hMA⟩ : H →L[ℂ] H) :=
  seqPosExtend_eq_smul_of_eq seq B hA M hM rfl

omit [CompleteSpace H] in
private theorem inv_smul_nonneg_of_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ M⁻¹ • A := by
  rw [← algebraMap_smul ℂ M⁻¹ A]
  exact smul_nonneg (Complex.real_le_real.mpr (inv_nonneg.mpr hM)) hA

private theorem inv_smul_le_one_of_norm_le {A : H →L[ℂ] H} (hA : 0 ≤ A)
    {M : ℝ} (hM : 0 < M) (hnorm : ‖A‖ ≤ M) : M⁻¹ • A ≤ 1 := by
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ (inv_smul_nonneg_of_nonneg hA hM.le),
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le), inv_mul_le_iff₀ hM, mul_one]
  exact hnorm

/-- Additivity of `seqPosExtend` on positive operators:
`seqPosExtend seq B (A₁ + A₂) = seqPosExtend seq B A₁ + seqPosExtend seq B A₂`. -/
theorem seqPosExtend_add {A₁ A₂ : H →L[ℂ] H} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    seqPosExtend seq B (A₁ + A₂) = seqPosExtend seq B A₁ + seqPosExtend seq B A₂ := by
  set M : ℝ := ‖A₁‖ + ‖A₂‖ + 1
  have hM : 0 < M := by positivity
  have h1 : ‖A₁‖ ≤ M := by linarith [norm_nonneg A₂]
  have h2 : ‖A₂‖ ≤ M := by linarith [norm_nonneg A₁]
  have h12 : ‖A₁ + A₂‖ ≤ M := (norm_add_le A₁ A₂).trans (by linarith)
  let E₁ : QuantumEffect H :=
    ⟨M⁻¹ • A₁, inv_smul_nonneg_of_nonneg hA₁ hM.le, inv_smul_le_one_of_norm_le hA₁ hM h1⟩
  let E₂ : QuantumEffect H :=
    ⟨M⁻¹ • A₂, inv_smul_nonneg_of_nonneg hA₂ hM.le, inv_smul_le_one_of_norm_le hA₂ hM h2⟩
  have hE₁₂_eq : (E₁ : H →L[ℂ] H) + E₂ = M⁻¹ • (A₁ + A₂) := (smul_add M⁻¹ A₁ A₂).symm
  have hE₁₂_le : (E₁ : H →L[ℂ] H) + E₂ ≤ 1 := by
    rw [hE₁₂_eq]
    exact inv_smul_le_one_of_norm_le (add_nonneg hA₁ hA₂) hM h12
  rw [seqPosExtend_eq_smul_of_eq seq B (add_nonneg hA₁ hA₂) M hM
      (E := E₁.add E₂ hE₁₂_le) (by simp [hE₁₂_eq]),
    ← IsSequentialProduct.seq_add (seq := seq) B E₁ E₂ hE₁₂_le, smul_add,
    ← seqPosExtend_eq_smul_of_eq seq B hA₁ M hM rfl,
    ← seqPosExtend_eq_smul_of_eq seq B hA₂ M hM rfl]

/-- Positive homogeneity of `seqPosExtend`:
`seqPosExtend seq B (c • A) = c • seqPosExtend seq B A` for `0 ≤ c` and `0 ≤ A`. -/
theorem seqPosExtend_smul {A : H →L[ℂ] H} (hA : 0 ≤ A) (c : ℝ) (hc : 0 ≤ c) :
    seqPosExtend seq B (c • A) = c • seqPosExtend seq B A := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have h0 : seqPosExtend seq B (0 : H →L[ℂ] H) = 0 := by
      rw [seqPosExtend_eq_smul_of_eq seq B le_rfl 1 zero_lt_one (E := 0) (by simp),
        seq_zero seq, QuantumEffect.coe_zero, smul_zero]
    simp [h0]
  · set M : ℝ := ‖A‖ + 1
    have hM : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg A) zero_lt_one
    have hcM : 0 < c * M := mul_pos hc_pos hM
    have hcA : 0 ≤ c • A := by
      rw [← algebraMap_smul ℂ c A]
      exact smul_nonneg (Complex.real_le_real.mpr hc) hA
    let E : QuantumEffect H :=
      ⟨M⁻¹ • A, inv_add_norm_smul_nonneg hA, inv_add_norm_smul_le_one hA⟩
    have hE_eq : (E : H →L[ℂ] H) = (c * M)⁻¹ • (c • A) := by
      change M⁻¹ • A = (c * M)⁻¹ • (c • A)
      rw [smul_smul]
      congr 1
      field_simp
    rw [seqPosExtend_eq_smul_of_eq seq B hcA (c * M) hcM hE_eq, mul_smul,
      ← seqPosExtend_of_nonneg seq B hA]

/-- Extension of `seq B` from `QuantumEffect H` to bounded self-adjoint operators `A`, defined via
the canonical positive decomposition `A = (A + ‖A‖ • 1) - (‖A‖ • 1)`. -/
noncomputable def seqSelfAdjointExtend
    (seq : QuantumEffect H → QuantumEffect H → QuantumEffect H)
    (B : QuantumEffect H) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  seqPosExtend seq B (A + ‖A‖ • 1) - seqPosExtend seq B (‖A‖ • 1)

private theorem norm_smul_one_nonneg (A : H →L[ℂ] H) : 0 ≤ ‖A‖ • (1 : H →L[ℂ] H) := by
  rw [← algebraMap_smul ℂ ‖A‖ (1 : H →L[ℂ] H)]
  exact smul_nonneg (Complex.real_le_real.mpr (norm_nonneg A)) (1 : QuantumEffect H).nonneg

private theorem add_norm_smul_one_nonneg {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    0 ≤ A + ‖A‖ • (1 : H →L[ℂ] H) := by
  have hneg := hA.neg_algebraMap_norm_le_self
  rw [Algebra.algebraMap_eq_smul_one] at hneg
  exact neg_le_iff_add_nonneg.mp hneg

/-- Well-definedness of `seqSelfAdjointExtend`: for any decomposition `A = A₁ - A₂` with
`0 ≤ A₁` and `0 ≤ A₂`,
`seqSelfAdjointExtend seq B A = seqPosExtend seq B A₁ - seqPosExtend seq B A₂`. -/
theorem seqSelfAdjointExtend_eq_sub {A A₁ A₂ : H →L[ℂ] H} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hA : A = A₁ - A₂) :
    seqSelfAdjointExtend seq B A = seqPosExtend seq B A₁ - seqPosExtend seq B A₂ := by
  have hA_sa : IsSelfAdjoint A :=
    hA ▸ (IsSelfAdjoint.of_nonneg hA₁).sub (IsSelfAdjoint.of_nonneg hA₂)
  have hP : 0 ≤ A + ‖A‖ • (1 : H →L[ℂ] H) := add_norm_smul_one_nonneg hA_sa
  have hQ : 0 ≤ ‖A‖ • (1 : H →L[ℂ] H) := norm_smul_one_nonneg A
  have hsum_eq : (A + ‖A‖ • (1 : H →L[ℂ] H)) + A₂ = A₁ + ‖A‖ • (1 : H →L[ℂ] H) := by
    rw [hA]
    abel
  have hpos_sum := congrArg (seqPosExtend seq B) hsum_eq
  rw [seqPosExtend_add seq B hP hA₂, seqPosExtend_add seq B hA₁ hQ] at hpos_sum
  rw [seqSelfAdjointExtend]
  exact sub_eq_sub_iff_add_eq_add.mpr hpos_sum

private theorem seqSelfAdjointExtend_of_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    seqSelfAdjointExtend seq B A = seqPosExtend seq B A := by
  have h0 : seqPosExtend seq B (0 : H →L[ℂ] H) = 0 := by
    rw [seqPosExtend_eq_smul_of_eq seq B le_rfl 1 zero_lt_one (E := 0) (by simp),
      seq_zero seq, QuantumEffect.coe_zero, smul_zero]
  rw [seqSelfAdjointExtend_eq_sub seq B hA le_rfl (sub_zero A).symm, h0, sub_zero]

/-- On `QuantumEffect H`, `seqSelfAdjointExtend seq B` agrees with `seq B`. -/
theorem seqSelfAdjointExtend_of_effect (A : QuantumEffect H) :
    seqSelfAdjointExtend seq B A = seq B A := by
  rw [seqSelfAdjointExtend_of_nonneg seq B A.nonneg,
    seqPosExtend_eq_smul_of_eq seq B A.nonneg 1 zero_lt_one (E := A) (by simp), one_smul]

omit [IsSequentialProduct seq] in
private theorem isSelfAdjoint_seqPosExtend_of_nonneg {C : H →L[ℂ] H} (hC : 0 ≤ C) :
    IsSelfAdjoint (seqPosExtend seq B C) := by
  rw [seqPosExtend_of_nonneg seq B hC, ← algebraMap_smul ℂ (‖C‖ + 1)]
  exact IsSelfAdjoint.smul (by simp [IsSelfAdjoint])
    (seq B ⟨(‖C‖ + 1)⁻¹ • C, inv_add_norm_smul_nonneg hC,
      inv_add_norm_smul_le_one hC⟩).isSelfAdjoint

omit [IsSequentialProduct seq] in
/-- `seqSelfAdjointExtend seq B` preserves self-adjointness. -/
theorem isSelfAdjoint_seqSelfAdjointExtend {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (seqSelfAdjointExtend seq B A) := by
  rw [seqSelfAdjointExtend]
  exact (isSelfAdjoint_seqPosExtend_of_nonneg seq B (add_norm_smul_one_nonneg hA)).sub
    (isSelfAdjoint_seqPosExtend_of_nonneg seq B (norm_smul_one_nonneg A))

/-- `seqSelfAdjointExtend seq B` preserves positivity. -/
theorem seqSelfAdjointExtend_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    0 ≤ seqSelfAdjointExtend seq B A := by
  rw [seqSelfAdjointExtend_of_nonneg seq B hA, seqPosExtend_of_nonneg seq B hA,
    ← algebraMap_smul ℂ (‖A‖ + 1)]
  exact smul_nonneg (Complex.real_le_real.mpr (add_nonneg (norm_nonneg A) zero_le_one))
    (seq B ⟨(‖A‖ + 1)⁻¹ • A, inv_add_norm_smul_nonneg hA,
      inv_add_norm_smul_le_one hA⟩).nonneg

/-- Additivity of `seqSelfAdjointExtend seq B` on self-adjoint operators:
`seqSelfAdjointExtend seq B (A₁ + A₂) =`
`seqSelfAdjointExtend seq B A₁ + seqSelfAdjointExtend seq B A₂`. -/
theorem seqSelfAdjointExtend_add {A₁ A₂ : H →L[ℂ] H}
    (hA₁ : IsSelfAdjoint A₁) (hA₂ : IsSelfAdjoint A₂) :
    seqSelfAdjointExtend seq B (A₁ + A₂) =
      seqSelfAdjointExtend seq B A₁ + seqSelfAdjointExtend seq B A₂ := by
  have hP₁ : 0 ≤ A₁ + ‖A₁‖ • (1 : H →L[ℂ] H) := add_norm_smul_one_nonneg hA₁
  have hQ₁ : 0 ≤ ‖A₁‖ • (1 : H →L[ℂ] H) := norm_smul_one_nonneg A₁
  have hP₂ : 0 ≤ A₂ + ‖A₂‖ • (1 : H →L[ℂ] H) := add_norm_smul_one_nonneg hA₂
  have hQ₂ : 0 ≤ ‖A₂‖ • (1 : H →L[ℂ] H) := norm_smul_one_nonneg A₂
  have hdecomp : A₁ + A₂ =
      ((A₁ + ‖A₁‖ • (1 : H →L[ℂ] H)) + (A₂ + ‖A₂‖ • (1 : H →L[ℂ] H))) -
        (‖A₁‖ • (1 : H →L[ℂ] H) + ‖A₂‖ • (1 : H →L[ℂ] H)) := by
    abel
  rw [seqSelfAdjointExtend_eq_sub seq B (add_nonneg hP₁ hP₂) (add_nonneg hQ₁ hQ₂) hdecomp,
    seqPosExtend_add seq B hP₁ hP₂, seqPosExtend_add seq B hQ₁ hQ₂,
    seqSelfAdjointExtend, seqSelfAdjointExtend]
  abel

/-- Real homogeneity of `seqSelfAdjointExtend seq B` on self-adjoint operators:
`seqSelfAdjointExtend seq B (a • A) = a • seqSelfAdjointExtend seq B A`. -/
theorem seqSelfAdjointExtend_smul {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (a : ℝ) :
    seqSelfAdjointExtend seq B (a • A) = a • seqSelfAdjointExtend seq B A := by
  have hP : 0 ≤ A + ‖A‖ • (1 : H →L[ℂ] H) := add_norm_smul_one_nonneg hA
  have hQ : 0 ≤ ‖A‖ • (1 : H →L[ℂ] H) := norm_smul_one_nonneg A
  rcases le_total 0 a with ha | ha
  · have hP' : 0 ≤ a • (A + ‖A‖ • (1 : H →L[ℂ] H)) := by
      rw [← algebraMap_smul ℂ a]
      exact smul_nonneg (Complex.real_le_real.mpr ha) hP
    have hQ' : 0 ≤ a • (‖A‖ • (1 : H →L[ℂ] H)) := by
      rw [← algebraMap_smul ℂ a]
      exact smul_nonneg (Complex.real_le_real.mpr ha) hQ
    have hdecomp : a • A = a • (A + ‖A‖ • (1 : H →L[ℂ] H)) - a • (‖A‖ • (1 : H →L[ℂ] H)) := by
      rw [smul_add, add_sub_cancel_right]
    rw [seqSelfAdjointExtend_eq_sub seq B hP' hQ' hdecomp,
      seqPosExtend_smul seq B hP a ha, seqPosExtend_smul seq B hQ a ha,
      seqSelfAdjointExtend, smul_sub]
  · have hna : 0 ≤ -a := neg_nonneg.mpr ha
    have hQ' : 0 ≤ (-a) • (‖A‖ • (1 : H →L[ℂ] H)) := by
      rw [← algebraMap_smul ℂ (-a)]
      exact smul_nonneg (Complex.real_le_real.mpr hna) hQ
    have hP' : 0 ≤ (-a) • (A + ‖A‖ • (1 : H →L[ℂ] H)) := by
      rw [← algebraMap_smul ℂ (-a)]
      exact smul_nonneg (Complex.real_le_real.mpr hna) hP
    have hdecomp : a • A =
        (-a) • (‖A‖ • (1 : H →L[ℂ] H)) - (-a) • (A + ‖A‖ • (1 : H →L[ℂ] H)) := by
      rw [← smul_sub, add_comm A (‖A‖ • (1 : H →L[ℂ] H)), sub_add_cancel_left,
        smul_neg, neg_smul, neg_neg]
    rw [seqSelfAdjointExtend_eq_sub seq B hQ' hP' hdecomp,
      seqPosExtend_smul seq B hQ (-a) hna, seqPosExtend_smul seq B hP (-a) hna,
      seqSelfAdjointExtend, neg_smul, neg_smul, smul_sub]
    abel

/-- For each quantum effect `B`, extending `seq B` to self-adjoint bounded operators defines
a real-linear map `selfAdjoint (H →L[ℂ] H) →ₗ[ℝ] selfAdjoint (H →L[ℂ] H)`. -/
@[expose] noncomputable def seqSelfAdjointLinearMap :
    selfAdjoint (H →L[ℂ] H) →ₗ[ℝ] selfAdjoint (H →L[ℂ] H) where
  toFun A := ⟨seqSelfAdjointExtend seq B A, isSelfAdjoint_seqSelfAdjointExtend seq B A.2⟩
  map_add' A₁ A₂ := Subtype.ext (seqSelfAdjointExtend_add seq B A₁.2 A₂.2)
  map_smul' a A := Subtype.ext (seqSelfAdjointExtend_smul seq B A.2 a)

@[simp]
theorem coe_seqSelfAdjointLinearMap (A : selfAdjoint (H →L[ℂ] H)) :
    ((seqSelfAdjointLinearMap seq B A : selfAdjoint (H →L[ℂ] H)) : H →L[ℂ] H) =
      seqSelfAdjointExtend seq B A :=
  rfl

end SelfAdjointExtension

end

end Papers.arxiv_0812_0630
