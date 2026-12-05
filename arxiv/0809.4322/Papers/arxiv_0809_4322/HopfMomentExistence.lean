module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Berger, "Non-Standard Analysis,
   Multiplication of Schwartz Distributions and Delta-Like Solution of Hopf's Equation",
   arXiv:0809.4322, https://arxiv.org/abs/0809.4322. Original paper copyright (c) 2008 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Radyna–Berger Schwartz Moment Class and Translation Invariance

This module formalizes the standard real-analysis foundations of Section 14 of Guy Berger's
paper (`arXiv:0809.4322`), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* `hopfMomentSet m`: the Radyna–Berger class $S_m \subset \mathcal{S}(\mathbb{R}, \mathbb{R})$ of
  nonzero Schwartz functions $f$ satisfying
  $\int f(x) x^n\,dx = \bigl(\int f(x)^2 x^n\,dx\bigr) / \bigl(\int f(x)^2\,dx\bigr)$ for all
  $0 \le n \le m$.
* `hopfMoment_translate_invariant` and `translateSchwartz_mem_hopfMomentSet`: translation
  invariance of the moment identities by binomial expansion under $y = x - k$.
* `erratum_hopfMoment_translate_single_n`: explicit counterexample showing that the single-$n$
  hypothesis in the paper's translation-invariance lemma fails when $j < n$ moments are omitted.
* `exists_mem_hopfMomentSet_zero_at_origin`: constructive proof that for every $m \in \mathbb{N}$
  there exists a compactly supported $f \in S_m$ with $f(0) = 0$ and
  $1/2 \le \int f(x)^2\,dx \le 2$, using shifted smooth bumps, triangular–Vandermonde
  invertibility, and Banach's contraction mapping theorem.
-/

public section

namespace Papers.arxiv_0809_4322

open MeasureTheory Set Filter
open scoped SchwartzMap Topology NNReal Matrix ContDiff

/-! ### 1. The Radyna–Berger Moment Class -/

/-- The Radyna–Berger Schwartz moment class $S_m$ of nonzero real-valued Schwartz functions
$f \in \mathcal{S}(\mathbb{R}, \mathbb{R})$ satisfying
$\int f(x) x^n\,dx = \bigl(\int f(x)^2 x^n\,dx\bigr) / \bigl(\int f(x)^2\,dx\bigr)$ for all
$0 \le n \le m$. -/
@[expose] def hopfMomentSet (m : ℕ) : Set 𝓢(ℝ, ℝ) :=
  {f : 𝓢(ℝ, ℝ) | f ≠ 0 ∧ ∀ n ≤ m,
    ∫ x : ℝ, f x * x ^ n = (∫ x : ℝ, f x ^ 2 * x ^ n) / ∫ x : ℝ, f x ^ 2}

/-- Definitional unfolding of `hopfMomentSet`. -/
theorem hopfMomentSet_def (m : ℕ) :
    hopfMomentSet m = {f : 𝓢(ℝ, ℝ) | f ≠ 0 ∧ ∀ n ≤ m,
      ∫ x : ℝ, f x * x ^ n = (∫ x : ℝ, f x ^ 2 * x ^ n) / ∫ x : ℝ, f x ^ 2} :=
  rfl

/-- Membership characterization for `hopfMomentSet`. -/
@[simp]
theorem mem_hopfMomentSet_iff {m : ℕ} {f : 𝓢(ℝ, ℝ)} :
    f ∈ hopfMomentSet m ↔ f ≠ 0 ∧ ∀ n ≤ m,
      ∫ x : ℝ, f x * x ^ n = (∫ x : ℝ, f x ^ 2 * x ^ n) / ∫ x : ℝ, f x ^ 2 :=
  Iff.rfl

/-- The moment classes $S_m$ form a nested descending chain $S_{m_2} \subseteq S_{m_1}$ for
$m_1 \le m_2$. -/
theorem hopfMomentSet_antitone {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    hopfMomentSet m₂ ⊆ hopfMomentSet m₁ :=
  fun _ hf ↦ ⟨hf.1, fun n hn ↦ hf.2 n (hn.trans h)⟩

/-- Any $f \in S_m$ has strictly positive $L^2$ energy $\int f(x)^2\,dx > 0$. -/
theorem hopfMomentSet_integral_sq_pos {m : ℕ} {f : 𝓢(ℝ, ℝ)} (hf : f ∈ hopfMomentSet m) :
    0 < ∫ x : ℝ, f x ^ 2 := by
  have hnonneg : 0 ≤ ∫ x : ℝ, f x ^ 2 := integral_nonneg fun x ↦ sq_nonneg (f x)
  refine lt_of_le_of_ne hnonneg fun heq ↦ hf.1 ?_
  have hnorm : ∫ x : ℝ, ‖f x‖ ^ 2 = 0 := by
    simpa only [Real.norm_eq_abs, sq_abs] using heq.symm
  exact f.integral_norm_sq_eq_zero_iff.mp hnorm

/-- Every $f \in S_m$ has unit total mass $\int f(x)\,dx = 1$. -/
theorem hopfMomentSet_integral_eq_one {m : ℕ} {f : 𝓢(ℝ, ℝ)} (hf : f ∈ hopfMomentSet m) :
    ∫ x : ℝ, f x = 1 := by
  have h0 := hf.2 0 (Nat.zero_le m)
  simp only [pow_zero, mul_one] at h0
  rw [h0, div_self (hopfMomentSet_integral_sq_pos hf).ne']

/-! ### 2. Translation Invariance and Erratum Counterexample -/

/-- Translate a Schwartz function $f \in \mathcal{S}(\mathbb{R}, \mathbb{R})$ by $k \in \mathbb{R}$,
producing $x \mapsto f(x - k)$. -/
@[expose] noncomputable def translateSchwartz (k : ℝ) (f : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℝ) :=
  SchwartzMap.compSubConstCLM ℝ k f

/-- Definitional unfolding of `translateSchwartz`. -/
theorem translateSchwartz_def (k : ℝ) (f : 𝓢(ℝ, ℝ)) :
    translateSchwartz k f = SchwartzMap.compSubConstCLM ℝ k f :=
  rfl

/-- Pointwise evaluation of `translateSchwartz`. -/
@[simp]
theorem translateSchwartz_apply (k : ℝ) (f : 𝓢(ℝ, ℝ)) (x : ℝ) :
    translateSchwartz k f x = f (x - k) :=
  rfl

private lemma integrable_finset_sum_vol {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_vol {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ x : ℝ, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_vol s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma hasCompactSupport_const_mul {f : ℝ → ℝ} (hf : HasCompactSupport f) (c : ℝ) :
    HasCompactSupport (fun x : ℝ ↦ c * f x) :=
  hf.comp_left (g := fun y : ℝ ↦ c * y) (mul_zero c)

private lemma hasCompactSupport_sq {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x : ℝ ↦ f x ^ 2) :=
  hf.comp_left (g := fun y : ℝ ↦ y ^ 2) (by norm_num)

private lemma integrable_mul_pow (f : 𝓢(ℝ, ℝ)) (j : ℕ) :
    Integrable (fun x : ℝ ↦ f x * x ^ j) := by
  refine ((f.integrable_pow_mul_norm_iteratedFDeriv (μ := volume) j 0).mono'
    (f.continuous.mul (continuous_pow j)).aestronglyMeasurable (.of_forall fun x ↦ ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_pow, norm_iteratedFDeriv_zero, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_comm]

private lemma integrable_sq_mul_pow (f : 𝓢(ℝ, ℝ)) (j : ℕ) :
    Integrable (fun x : ℝ ↦ f x ^ 2 * x ^ j) := by
  refine ((f.integrable_norm_pow_mul_norm_sq (μ := volume) j).mono'
    ((f.continuous.pow 2).mul (continuous_pow j)).aestronglyMeasurable (.of_forall fun x ↦ ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]

/-- Translation invariance of the moment identity (`L: invariance under translation`): if
$(\int f^2)(\int f(x) x^j) = \int f(x)^2 x^j$ holds for all $0 \le j \le n$, then the same
identity holds at degree $n$ for $g(x) = f(x - k)$. -/
theorem hopfMoment_translate_invariant {n : ℕ} {f : 𝓢(ℝ, ℝ)} (k : ℝ)
    (hf : ∀ j ≤ n, (∫ x : ℝ, f x ^ 2) * (∫ x : ℝ, f x * x ^ j) = ∫ x : ℝ, f x ^ 2 * x ^ j) :
    (∫ x : ℝ, translateSchwartz k f x ^ 2) * (∫ x : ℝ, translateSchwartz k f x * x ^ n) =
      ∫ x : ℝ, translateSchwartz k f x ^ 2 * x ^ n := by
  have hsq : (∫ x : ℝ, translateSchwartz k f x ^ 2) = ∫ y : ℝ, f y ^ 2 := by
    simpa [translateSchwartz_apply] using
      integral_sub_right_eq_self (μ := volume) (fun y : ℝ ↦ f y ^ 2) k
  have hm1 : (∫ x : ℝ, translateSchwartz k f x * x ^ n) =
      ∫ y : ℝ, f y * (y + k) ^ n := by
    have hsub := integral_sub_right_eq_self (μ := volume) (fun y : ℝ ↦ f y * (y + k) ^ n) k
    simpa [translateSchwartz_apply, sub_add_cancel] using hsub
  have hm2 : (∫ x : ℝ, translateSchwartz k f x ^ 2 * x ^ n) =
      ∫ y : ℝ, f y ^ 2 * (y + k) ^ n := by
    have hsub := integral_sub_right_eq_self (μ := volume) (fun y : ℝ ↦ f y ^ 2 * (y + k) ^ n) k
    simpa [translateSchwartz_apply, sub_add_cancel] using hsub
  rw [hsq, hm1, hm2]
  have hexp1 : (fun y : ℝ ↦ f y * (y + k) ^ n) =
      fun y ↦ ∑ j ∈ Finset.range (n + 1), (k ^ (n - j) * (n.choose j : ℝ)) * (f y * y ^ j) := by
    ext y
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hexp2 : (fun y : ℝ ↦ f y ^ 2 * (y + k) ^ n) =
      fun y ↦ ∑ j ∈ Finset.range (n + 1),
        (k ^ (n - j) * (n.choose j : ℝ)) * (f y ^ 2 * y ^ j) := by
    ext y
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexp1, hexp2, integral_finset_sum_vol _ _ fun j _ ↦ (integrable_mul_pow f j).const_mul _,
    integral_finset_sum_vol _ _ fun j _ ↦ (integrable_sq_mul_pow f j).const_mul _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_const_mul, integral_const_mul]
  have hfj := hf j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  calc
    (∫ y : ℝ, f y ^ 2) * (k ^ (n - j) * (n.choose j : ℝ) * ∫ y : ℝ, f y * y ^ j)
      = k ^ (n - j) * (n.choose j : ℝ) * ((∫ y : ℝ, f y ^ 2) * ∫ y : ℝ, f y * y ^ j) := by ring
    _ = k ^ (n - j) * (n.choose j : ℝ) * ∫ y : ℝ, f y ^ 2 * y ^ j := by rw [hfj]

/-- Translation preserves membership in the Radyna–Berger class $S_m$. -/
theorem translateSchwartz_mem_hopfMomentSet {m : ℕ} {f : 𝓢(ℝ, ℝ)}
    (hf : f ∈ hopfMomentSet m) (k : ℝ) :
    translateSchwartz k f ∈ hopfMomentSet m := by
  refine ⟨fun h0 ↦ hf.1 (SchwartzMap.ext fun x ↦ ?_), fun n hn ↦ ?_⟩
  · have hx := DFunLike.congr_fun h0 (x + k)
    simpa [translateSchwartz_apply, add_sub_cancel_right] using hx
  · have hpos : 0 < ∫ x : ℝ, translateSchwartz k f x ^ 2 := by
      have hsq : (∫ x : ℝ, translateSchwartz k f x ^ 2) = ∫ y : ℝ, f y ^ 2 := by
        simpa [translateSchwartz_apply] using
          integral_sub_right_eq_self (μ := volume) (fun y : ℝ ↦ f y ^ 2) k
      rw [hsq]
      exact hopfMomentSet_integral_sq_pos hf
    rw [eq_div_iff hpos.ne', mul_comm]
    exact hopfMoment_translate_invariant k fun j hj ↦ by
      rw [mul_comm, ← eq_div_iff (hopfMomentSet_integral_sq_pos hf).ne']
      exact hf.2 j (hj.trans hn)

private lemma integral_comp_neg_vol (g : ℝ → ℝ) : (∫ x : ℝ, g (-x)) = ∫ x : ℝ, g x := by
  have hemb : MeasurableEmbedding (fun x : ℝ ↦ -x) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  rw [← hemb.integral_map, Measure.map_neg_eq_self (volume : Measure ℝ)]

/-- Erratum counterexample: the single-$n$ version of the translation lemma fails at $n = 1$,
$k = 1$. An even Schwartz bump $f$ normalized to $\int f = 2$ has $\int f(x)x\,dx = 0$ and
$\int f(x)^2 x\,dx = 0$ (so the $n = 1$ identity holds trivially), whereas $g(x) = f(x - 1)$
satisfies $(\int g^2)(\int g(x)x\,dx) = 2\int f^2 \ne \int f^2 = \int g(x)^2 x\,dx$. -/
theorem erratum_hopfMoment_translate_single_n :
    ∃ (f : 𝓢(ℝ, ℝ)) (k : ℝ),
      (∫ x : ℝ, f x ^ 2) * (∫ x : ℝ, f x * x ^ 1) = (∫ x : ℝ, f x ^ 2 * x ^ 1) ∧
      (∫ x : ℝ, translateSchwartz k f x ^ 2) * (∫ x : ℝ, translateSchwartz k f x * x ^ 1) ≠
        ∫ x : ℝ, translateSchwartz k f x ^ 2 * x ^ 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb_pos : 0 < ∫ x : ℝ, b x :=
    b.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero b.hasCompactSupport
      b.nonneg' (x := 0) (by
        have hb0 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b.rIn_pos.le])
        simp [hb0])
  let c : ℝ := 2 / ∫ x : ℝ, b x
  have hc_pos : 0 < c := div_pos two_pos hb_pos
  have hcomp : HasCompactSupport (fun x : ℝ ↦ c * b x) :=
    hasCompactSupport_const_mul b.hasCompactSupport c
  have hsmooth : ContDiff ℝ ∞ (fun x : ℝ ↦ c * b x) := contDiff_const.mul b.contDiff
  let f : 𝓢(ℝ, ℝ) := hcomp.toSchwartzMap hsmooth
  have hf_eval : ∀ x : ℝ, f x = c * b x := fun _ ↦ rfl
  refine ⟨f, 1, ?_, ?_⟩
  · have hodd1 : (∫ x : ℝ, f x * x ^ 1) = 0 := by
      have hneg : (∫ x : ℝ, f (-x) * (-x) ^ 1) = ∫ x : ℝ, f x * x ^ 1 :=
        integral_comp_neg_vol (fun x : ℝ ↦ f x * x ^ 1)
      have hsym : (fun x : ℝ ↦ f (-x) * (-x) ^ 1) = fun x : ℝ ↦ -(f x * x ^ 1) := by
        ext x
        simp only [hf_eval, b.neg, pow_one]
        ring
      rw [hsym, integral_neg] at hneg
      linarith
    have hodd2 : (∫ x : ℝ, f x ^ 2 * x ^ 1) = 0 := by
      have hneg : (∫ x : ℝ, f (-x) ^ 2 * (-x) ^ 1) = ∫ x : ℝ, f x ^ 2 * x ^ 1 :=
        integral_comp_neg_vol (fun x : ℝ ↦ f x ^ 2 * x ^ 1)
      have hsym : (fun x : ℝ ↦ f (-x) ^ 2 * (-x) ^ 1) = fun x : ℝ ↦ -(f x ^ 2 * x ^ 1) := by
        ext x
        simp only [hf_eval, b.neg, pow_one]
        ring
      rw [hsym, integral_neg] at hneg
      linarith
    rw [hodd1, hodd2, mul_zero]
  · have hf_int : (∫ x : ℝ, f x) = 2 := by
      simp only [hf_eval, integral_const_mul, c]
      exact div_mul_cancel₀ 2 hb_pos.ne'
    have hf_sq_pos : 0 < ∫ x : ℝ, f x ^ 2 := by
      refine lt_of_le_of_ne (integral_nonneg fun x ↦ sq_nonneg (f x)) fun heq ↦ ?_
      have hnorm : ∫ x : ℝ, ‖f x‖ ^ 2 = 0 := by
        simpa only [Real.norm_eq_abs, sq_abs] using heq.symm
      have hf0 : f 0 = 0 := DFunLike.congr_fun (f.integral_norm_sq_eq_zero_iff.mp hnorm) 0
      have hb0 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b.rIn_pos.le])
      simp only [hf_eval, hb0, mul_one] at hf0
      linarith
    have hodd1 : (∫ x : ℝ, f x * x) = 0 := by
      have hneg : (∫ x : ℝ, f (-x) * (-x)) = ∫ x : ℝ, f x * x :=
        integral_comp_neg_vol (fun x : ℝ ↦ f x * x)
      have hsym : (fun x : ℝ ↦ f (-x) * (-x)) = fun x : ℝ ↦ -(f x * x) := by
        ext x
        simp only [hf_eval, b.neg]
        ring
      rw [hsym, integral_neg] at hneg
      linarith
    have hodd2 : (∫ x : ℝ, f x ^ 2 * x) = 0 := by
      have hneg : (∫ x : ℝ, f (-x) ^ 2 * (-x)) = ∫ x : ℝ, f x ^ 2 * x :=
        integral_comp_neg_vol (fun x : ℝ ↦ f x ^ 2 * x)
      have hsym : (fun x : ℝ ↦ f (-x) ^ 2 * (-x)) = fun x : ℝ ↦ -(f x ^ 2 * x) := by
        ext x
        simp only [hf_eval, b.neg]
        ring
      rw [hsym, integral_neg] at hneg
      linarith
    have hsq : (∫ x : ℝ, translateSchwartz 1 f x ^ 2) = ∫ y : ℝ, f y ^ 2 := by
      simpa [translateSchwartz_apply] using
        integral_sub_right_eq_self (μ := volume) (fun y : ℝ ↦ f y ^ 2) 1
    have hm1 : (∫ x : ℝ, translateSchwartz 1 f x * x ^ 1) = 2 := by
      have hsub := integral_sub_right_eq_self (μ := volume) (fun y : ℝ ↦ f y * (y + 1)) 1
      simp only [sub_add_cancel] at hsub
      have hlin : (fun y : ℝ ↦ f y * (y + 1)) = fun y ↦ f y * y + f y := by ext y; ring
      have hint1 : Integrable (fun y : ℝ ↦ f y * y) := by
        simpa using integrable_mul_pow f 1
      rw [show (fun x : ℝ ↦ translateSchwartz 1 f x * x ^ 1) = fun x ↦ f (x - 1) * x by
        ext x; simp [translateSchwartz_apply], hsub, hlin, integral_add hint1 f.integrable,
        hodd1, hf_int, zero_add]
    have hm2 : (∫ x : ℝ, translateSchwartz 1 f x ^ 2 * x ^ 1) = ∫ y : ℝ, f y ^ 2 := by
      have hsub := integral_sub_right_eq_self (μ := volume) (fun y : ℝ ↦ f y ^ 2 * (y + 1)) 1
      simp only [sub_add_cancel] at hsub
      have hlin : (fun y : ℝ ↦ f y ^ 2 * (y + 1)) = fun y ↦ f y ^ 2 * y + f y ^ 2 := by
        ext y; ring
      have hint1 : Integrable (fun y : ℝ ↦ f y ^ 2 * y) := by
        simpa using integrable_sq_mul_pow f 1
      have hint2 : Integrable (fun y : ℝ ↦ f y ^ 2) := by
        simpa using integrable_sq_mul_pow f 0
      rw [show (fun x : ℝ ↦ translateSchwartz 1 f x ^ 2 * x ^ 1) = fun x ↦ f (x - 1) ^ 2 * x by
        ext x; simp [translateSchwartz_apply], hsub, hlin, integral_add hint1 hint2,
        hodd2, zero_add]
    rw [hsq, hm1, hm2]
    linarith

/-! ### 3. Constructive Non-Emptiness of $S_m$ with $f(0) = 0$ -/

private noncomputable def baseBump0 : ContDiffBump (0 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private lemma baseBump0_integral_pos : 0 < ∫ x : ℝ, baseBump0 x :=
  baseBump0.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    baseBump0.hasCompactSupport baseBump0.nonneg' (x := 0) (by
      have hb0 : baseBump0 0 = 1 := baseBump0.one_of_mem_closedBall (by simp [baseBump0.rIn_pos.le])
      simp [hb0])

private noncomputable def unitBump (x : ℝ) : ℝ :=
  (∫ t : ℝ, baseBump0 t)⁻¹ * baseBump0 x

private lemma unitBump_contDiff : ContDiff ℝ ∞ unitBump :=
  contDiff_const.mul baseBump0.contDiff

private lemma unitBump_hasCompactSupport : HasCompactSupport unitBump :=
  hasCompactSupport_const_mul baseBump0.hasCompactSupport _

private lemma unitBump_nonneg (x : ℝ) : 0 ≤ unitBump x :=
  mul_nonneg (inv_nonneg.mpr baseBump0_integral_pos.le) baseBump0.nonneg

private lemma unitBump_eq_zero_of_quarter_le {x : ℝ} (hx : 1 / 4 ≤ |x|) : unitBump x = 0 := by
  have hz : baseBump0 x = 0 := baseBump0.zero_of_le_dist (by
    dsimp [baseBump0]
    simpa [Real.dist_eq] using hx)
  simp [unitBump, hz]

private lemma unitBump_integral : ∫ x : ℝ, unitBump x = 1 := by
  simp only [unitBump, integral_const_mul]
  exact inv_mul_cancel₀ baseBump0_integral_pos.ne'

private noncomputable def unitBumpSqIntegral : ℝ :=
  ∫ x : ℝ, unitBump x ^ 2

private lemma unitBumpSqIntegral_pos : 0 < unitBumpSqIntegral := by
  have hcont : Continuous (fun x : ℝ ↦ unitBump x ^ 2) := unitBump_contDiff.continuous.pow 2
  have hcomp : HasCompactSupport (fun x : ℝ ↦ unitBump x ^ 2) :=
    hasCompactSupport_sq unitBump_hasCompactSupport
  refine hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcomp
    (fun x ↦ sq_nonneg (unitBump x)) (x := 0) ?_
  have hb0 : baseBump0 0 = 1 := baseBump0.one_of_mem_closedBall (by simp [baseBump0.rIn_pos.le])
  have h0 : unitBump 0 ≠ 0 := by
    simp [unitBump, hb0, baseBump0_integral_pos.ne']
  exact pow_ne_zero 2 h0

private noncomputable def shiftCenter {m : ℕ} (j : Fin (m + 1)) : ℝ :=
  (j : ℝ) + 3

private noncomputable def shiftBump {m : ℕ} (j : Fin (m + 1)) (x : ℝ) : ℝ :=
  unitBump (x - shiftCenter j)

private lemma shiftBump_contDiff {m : ℕ} (j : Fin (m + 1)) : ContDiff ℝ ∞ (shiftBump j) :=
  unitBump_contDiff.comp (contDiff_id.sub contDiff_const)

private lemma shiftBump_hasCompactSupport {m : ℕ} (j : Fin (m + 1)) :
    HasCompactSupport (shiftBump j) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := shiftCenter j - 1 / 4) (b := shiftCenter j + 1 / 4)) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  by_contra hnot
  have habs : 1 / 4 ≤ |x - shiftCenter j| := by
    simp only [mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with hlt | hgt
    · linarith [neg_le_abs (x - shiftCenter j)]
    · linarith [le_abs_self (x - shiftCenter j)]
  exact hx (unitBump_eq_zero_of_quarter_le habs)

private lemma shiftBump_eq_zero_of_le_two {m : ℕ} (j : Fin (m + 1)) {x : ℝ} (hx : x ≤ 2) :
    shiftBump j x = 0 := by
  refine unitBump_eq_zero_of_quarter_le ?_
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have hle : x - shiftCenter j ≤ -(1 / 4) := by
    simp only [shiftCenter]
    linarith
  have habs := neg_le_abs (x - shiftCenter j)
  linarith

private lemma shiftBump_zero {m : ℕ} (j : Fin (m + 1)) : shiftBump j 0 = 0 :=
  shiftBump_eq_zero_of_le_two j (by norm_num)

private lemma shiftBump_mul_eq_zero {m : ℕ} {i j : Fin (m + 1)} (hij : i ≠ j) (x : ℝ) :
    shiftBump i x * shiftBump j x = 0 := by
  by_cases hi : 1 / 4 ≤ |x - shiftCenter i|
  · simp [shiftBump, unitBump_eq_zero_of_quarter_le hi]
  · push Not at hi
    have hj : 1 / 4 ≤ |x - shiftCenter j| := by
      have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hcast : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hlt
        have hlt1 : x - shiftCenter j ≤ -(1 / 4) := by
          have := (abs_lt.mp hi).2
          simp only [shiftCenter] at *
          linarith
        linarith [neg_le_abs (x - shiftCenter j)]
      · have hcast : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hgt
        have hgt1 : 1 / 4 ≤ x - shiftCenter j := by
          have := (abs_lt.mp hi).1
          simp only [shiftCenter] at *
          linarith
        linarith [le_abs_self (x - shiftCenter j)]
    simp [shiftBump, unitBump_eq_zero_of_quarter_le hj]

private lemma shiftBump_integral_sq {m : ℕ} (j : Fin (m + 1)) :
    (∫ x : ℝ, shiftBump j x ^ 2) = unitBumpSqIntegral := by
  simpa [shiftBump, unitBumpSqIntegral] using
    integral_sub_right_eq_self (μ := volume) (fun y : ℝ ↦ unitBump y ^ 2) (shiftCenter j)

private lemma shiftBump_integral_mul_pow {m : ℕ} (j : Fin (m + 1)) (n : ℕ) :
    (∫ x : ℝ, shiftBump j x * x ^ n) =
      ∫ y : ℝ, unitBump y * (shiftCenter j + y) ^ n := by
  have hsub := integral_sub_right_eq_self (μ := volume)
    (fun y : ℝ ↦ unitBump y * (y + shiftCenter j) ^ n) (shiftCenter j)
  simpa [shiftBump, sub_add_cancel, add_comm] using hsub

private noncomputable def momentMat (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun n j : Fin (m + 1) ↦ ∫ x : ℝ, shiftBump j x * x ^ (n : ℕ)

private noncomputable def triMat (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun n r : Fin (m + 1) ↦
    if (r : ℕ) ≤ (n : ℕ) then
      ((n : ℕ).choose (r : ℕ) : ℝ) * (∫ y : ℝ, unitBump y * y ^ ((n : ℕ) - (r : ℕ)))
    else 0

private noncomputable def vanMat (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (Matrix.vandermonde (shiftCenter (m := m)))ᵀ

private lemma momentMat_eq_tri_mul_van (m : ℕ) :
    momentMat m = triMat m * vanMat m := by
  ext n j
  simp only [momentMat, triMat, vanMat, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vandermonde_apply, shiftBump_integral_mul_pow]
  have hsum_fin : (∑ r : Fin (m + 1),
      (if (r : ℕ) ≤ (n : ℕ) then
        ((n : ℕ).choose (r : ℕ) : ℝ) * (∫ y : ℝ, unitBump y * y ^ ((n : ℕ) - (r : ℕ)))
      else 0) * shiftCenter j ^ (r : ℕ)) =
      ∑ r ∈ Finset.range ((n : ℕ) + 1),
        ((n : ℕ).choose r : ℝ) * (∫ y : ℝ, unitBump y * y ^ ((n : ℕ) - r)) *
          shiftCenter j ^ r := by
    rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦
      (if r ≤ (n : ℕ) then
        ((n : ℕ).choose r : ℝ) * (∫ y : ℝ, unitBump y * y ^ ((n : ℕ) - r))
      else 0) * shiftCenter j ^ r) (m + 1)]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) (fun r ↦ r ≤ (n : ℕ))]
    have hzero : (∑ r ∈ Finset.filter (fun r ↦ ¬r ≤ (n : ℕ)) (Finset.range (m + 1)),
        (if r ≤ (n : ℕ) then
          ((n : ℕ).choose r : ℝ) * (∫ y : ℝ, unitBump y * y ^ ((n : ℕ) - r))
        else 0) * shiftCenter j ^ r) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2]
    rw [hzero, add_zero]
    have hfilt : Finset.filter (fun r ↦ r ≤ (n : ℕ)) (Finset.range (m + 1)) =
        Finset.range ((n : ℕ) + 1) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans (Nat.lt_succ_iff.mp n.2), h⟩⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrle : r ≤ (n : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp [hrle]
  rw [hsum_fin]
  have hint_unit : ∀ r : ℕ, Integrable (fun y : ℝ ↦ unitBump y * y ^ r) := fun r ↦
    ((unitBump_contDiff.continuous.mul (continuous_pow r)).integrable_of_hasCompactSupport
      unitBump_hasCompactSupport.mul_right)
  have hpull : (∑ r ∈ Finset.range ((n : ℕ) + 1),
      ((n : ℕ).choose r : ℝ) * (∫ y : ℝ, unitBump y * y ^ ((n : ℕ) - r)) * shiftCenter j ^ r) =
      ∫ y : ℝ, ∑ r ∈ Finset.range ((n : ℕ) + 1),
        (((n : ℕ).choose r : ℝ) * shiftCenter j ^ r) * (unitBump y * y ^ ((n : ℕ) - r)) := by
    rw [integral_finset_sum_vol _ _ fun r _ ↦ (hint_unit _).const_mul _]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_const_mul]
    ring
  rw [hpull]
  congr 1
  ext y
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private lemma momentMat_isUnit (m : ℕ) : IsUnit (momentMat m) := by
  rw [Matrix.isUnit_iff_isUnit_det, momentMat_eq_tri_mul_van, Matrix.det_mul, isUnit_iff_ne_zero,
    mul_ne_zero_iff]
  refine ⟨?_, ?_⟩
  · have htri_T : (triMat m)ᵀ.IsUpperUnitriangular := by
      rw [Matrix.isUpperUnitriangular_def]
      refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · have hlt : (j : ℕ) < (i : ℕ) := hij
        simp only [triMat, Matrix.transpose_apply, Matrix.of_apply, not_le.mpr hlt, ↓reduceIte]
      · simp only [triMat, Matrix.transpose_apply, Matrix.of_apply, le_refl, ↓reduceIte,
          Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, unitBump_integral]
    rw [← Matrix.det_transpose, htri_T.det_eq_one]
    exact one_ne_zero
  · simp only [vanMat, Matrix.det_transpose]
    refine Matrix.det_vandermonde_ne_zero_iff.mpr fun i j hij ↦ ?_
    simp only [shiftCenter, add_left_inj, Nat.cast_inj] at hij
    exact Fin.ext hij

private noncomputable def midBump (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 2 - δ, 1 / 2, by linarith, by linarith⟩

private lemma midBump_eq_zero_of_not_mem_Icc {δ : ℝ} {hδ0 : 0 < δ} {hδ1 : δ ≤ 1 / 4}
    {x : ℝ} (hx : x ∉ Icc (1 : ℝ) 2) :
    midBump δ hδ0 hδ1 x = 0 := by
  refine (midBump δ hδ0 hδ1).zero_of_le_dist ?_
  rw [Real.dist_eq]
  dsimp [midBump]
  simp only [mem_Icc, not_and_or, not_le] at hx
  rcases hx with hlt | hgt
  · linarith [neg_le_abs (x - 3 / 2)]
  · linarith [le_abs_self (x - 3 / 2)]

private lemma midBump_eq_one_of_mem_Icc {δ : ℝ} {hδ0 : 0 < δ} {hδ1 : δ ≤ 1 / 4}
    {x : ℝ} (hx : x ∈ Icc (1 + δ) (2 - δ)) :
    midBump δ hδ0 hδ1 x = 1 := by
  refine (midBump δ hδ0 hδ1).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  simp only [midBump, mem_Icc] at hx ⊢
  constructor <;> linarith

private lemma midBump_integral_sq_le_one {δ : ℝ} {hδ0 : 0 < δ} {hδ1 : δ ≤ 1 / 4} :
    (∫ x : ℝ, midBump δ hδ0 hδ1 x ^ 2) ≤ 1 := by
  let g := midBump δ hδ0 hδ1
  have hset : (∫ x : ℝ, g x ^ 2) = ∫ x in Icc (1 : ℝ) 2, g x ^ 2 := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    simp [g, midBump_eq_zero_of_not_mem_Icc hx]
  have hle : (∫ x in Icc (1 : ℝ) 2, g x ^ 2) ≤ ∫ _ in Icc (1 : ℝ) 2, (1 : ℝ) := by
    refine setIntegral_mono_on ((g.continuous.pow 2).integrableOn_Icc)
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun x _ ↦ ?_
    nlinarith [g.nonneg' x, g.le_one (x := x)]
  have hvol : (∫ _ in Icc (1 : ℝ) 2, (1 : ℝ)) = 1 := by
    simp
    norm_num
  linarith

private lemma midBump_one_sub_two_mul_le_integral_sq {δ : ℝ} {hδ0 : 0 < δ} {hδ1 : δ ≤ 1 / 4} :
    1 - 2 * δ ≤ ∫ x : ℝ, midBump δ hδ0 hδ1 x ^ 2 := by
  let g := midBump δ hδ0 hδ1
  have hcomp2 : HasCompactSupport (fun x : ℝ ↦ g x ^ 2) :=
    hasCompactSupport_sq g.hasCompactSupport
  have hint : Integrable (fun x : ℝ ↦ g x ^ 2) :=
    (g.continuous.pow 2).integrable_of_hasCompactSupport hcomp2
  have hset : (∫ x in Icc (1 + δ) (2 - δ), g x ^ 2) ≤ ∫ x : ℝ, g x ^ 2 :=
    setIntegral_le_integral hint (.of_forall fun x ↦ sq_nonneg (g x))
  have heq : (∫ x in Icc (1 + δ) (2 - δ), g x ^ 2) = 1 - 2 * δ := by
    have hcongr : EqOn (fun x : ℝ ↦ g x ^ 2) (fun _ ↦ (1 : ℝ)) (Icc (1 + δ) (2 - δ)) :=
      fun x hx ↦ by simp [g, midBump_eq_one_of_mem_Icc hx]
    rw [setIntegral_congr_fun measurableSet_Icc hcongr]
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
      Real.volume_real_Icc, smul_eq_mul, mul_one]
    have hsub : 1 + δ ≤ 2 - δ := by linarith
    rw [max_eq_left (sub_nonneg.mpr hsub)]
    ring
  linarith

private lemma midBump_integral_mul_pow_bounds {δ : ℝ} {hδ0 : 0 < δ} {hδ1 : δ ≤ 1 / 4} (n : ℕ) :
    0 ≤ (∫ x : ℝ, midBump δ hδ0 hδ1 x * x ^ n) ∧
      (∫ x : ℝ, midBump δ hδ0 hδ1 x * x ^ n) ≤ 2 ^ n := by
  let g := midBump δ hδ0 hδ1
  have hset : (∫ x : ℝ, g x * x ^ n) = ∫ x in Icc (1 : ℝ) 2, g x * x ^ n := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    simp [g, midBump_eq_zero_of_not_mem_Icc hx]
  rw [hset]
  refine ⟨setIntegral_nonneg measurableSet_Icc fun x hx ↦ ?_, ?_⟩
  · exact mul_nonneg (g.nonneg' x) (pow_nonneg (by linarith [hx.1]) n)
  · have hle : (∫ x in Icc (1 : ℝ) 2, g x * x ^ n) ≤
        ∫ _ in Icc (1 : ℝ) 2, (2 : ℝ) ^ n := by
      refine setIntegral_mono_on ((g.continuous.mul (continuous_pow n)).integrableOn_Icc)
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun x hx ↦ ?_
      have hx0 : 0 ≤ x := by linarith [hx.1]
      calc
        g x * x ^ n ≤ 1 * x ^ n := mul_le_mul_of_nonneg_right g.le_one (pow_nonneg hx0 n)
        _ = x ^ n := one_mul _
        _ ≤ 2 ^ n := pow_le_pow_left₀ hx0 hx.2 n
    have hvol : (∫ _ in Icc (1 : ℝ) 2, (2 : ℝ) ^ n) = (2 : ℝ) ^ n := by
      simp
      norm_num
    linarith

private lemma midBump_moment_diff_le {δ : ℝ} {hδ0 : 0 < δ} {hδ1 : δ ≤ 1 / 4} (n : ℕ) :
    |(∫ x : ℝ, midBump δ hδ0 hδ1 x ^ 2 * x ^ n) - (∫ x : ℝ, midBump δ hδ0 hδ1 x * x ^ n)| ≤
      2 ^ (n + 1) * δ := by
  let g := midBump δ hδ0 hδ1
  let S : Set ℝ := Icc (1 : ℝ) 2 \ Icc (1 + δ) (2 - δ)
  have hcomp2 : HasCompactSupport (fun x : ℝ ↦ g x ^ 2) :=
    hasCompactSupport_sq g.hasCompactSupport
  have hint1 : Integrable (fun x : ℝ ↦ g x ^ 2 * x ^ n) :=
    ((g.continuous.pow 2).mul (continuous_pow n)).integrable_of_hasCompactSupport
      hcomp2.mul_right
  have hint2 : Integrable (fun x : ℝ ↦ g x * x ^ n) :=
    (g.continuous.mul (continuous_pow n)).integrable_of_hasCompactSupport
      g.hasCompactSupport.mul_right
  rw [← integral_sub hint1 hint2]
  have hset : (∫ x : ℝ, (g x ^ 2 * x ^ n - g x * x ^ n)) =
      ∫ x in S, (g x ^ 2 * x ^ n - g x * x ^ n) := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    simp only [S, Set.mem_sdiff, not_and, Classical.not_not] at hx
    by_cases hx12 : x ∈ Icc (1 : ℝ) 2
    · have hxδ := hx hx12
      simp [g, midBump_eq_one_of_mem_Icc hxδ]
    · simp [g, midBump_eq_zero_of_not_mem_Icc hx12]
  rw [hset]
  have hS_lt : volume S < ⊤ := (measure_mono Set.sdiff_subset).trans_lt measure_Icc_lt_top
  have hnorm : ‖∫ x in S, (g x ^ 2 * x ^ n - g x * x ^ n)‖ ≤
      (2 : ℝ) ^ n * volume.real S := by
    refine norm_setIntegral_le_of_norm_le_const (hs := hS_lt) fun x hx ↦ ?_
    have hx12 : x ∈ Icc (1 : ℝ) 2 := hx.1
    have hx0 : 0 ≤ x := by linarith [hx12.1]
    have hg0 : 0 ≤ g x := g.nonneg' x
    have hg1 : g x ≤ 1 := g.le_one
    rw [Real.norm_eq_abs, show g x ^ 2 * x ^ n - g x * x ^ n = (g x ^ 2 - g x) * x ^ n by ring,
      abs_mul, abs_of_nonneg (pow_nonneg hx0 n), abs_of_nonpos (by nlinarith)]
    calc
      -(g x ^ 2 - g x) * x ^ n ≤ 1 * x ^ n := by nlinarith [pow_nonneg hx0 n]
      _ ≤ 2 ^ n := by simpa using pow_le_pow_left₀ hx0 hx12.2 n
  have hvolS : volume.real S = 2 * δ := by
    have hsub : Icc (1 + δ) (2 - δ) ⊆ Icc (1 : ℝ) 2 := fun x hx ↦ ⟨by linarith [hx.1],
      by linarith [hx.2]⟩
    rw [measureReal_sdiff hsub measurableSet_Icc (measure_Icc_lt_top.ne)]
    simp only [Real.volume_real_Icc]
    have h12 : (1 : ℝ) ≤ 2 := by norm_num
    have hδ12 : 1 + δ ≤ 2 - δ := by linarith
    rw [max_eq_left (sub_nonneg.mpr h12), max_eq_left (sub_nonneg.mpr hδ12)]
    ring
  rw [Real.norm_eq_abs, hvolS] at hnorm
  calc
    |(∫ x in S, (g x ^ 2 * x ^ n - g x * x ^ n))| ≤ 2 ^ n * (2 * δ) := hnorm
    _ = 2 ^ (n + 1) * δ := by ring

private lemma mulVec_norm_le {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (v : Fin (m + 1) → ℝ) :
    ‖A *ᵥ v‖ ≤ (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), |A i j|) * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
    (norm_nonneg v))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc
    |∑ j : Fin (m + 1), A i j * v j|
      ≤ ∑ j : Fin (m + 1), |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin (m + 1), |A i j| * ‖v j‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, Real.norm_eq_abs]
    _ ≤ ∑ j : Fin (m + 1), |A i j| * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j : Fin (m + 1), |A i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i' : Fin (m + 1), ∑ j : Fin (m + 1), |A i' j|) * ‖v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
        exact Finset.single_le_sum
          (f := fun i' : Fin (m + 1) ↦ ∑ j : Fin (m + 1), |A i' j|)
          (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)

private lemma rat_sub_abs_le {a₁ b₁ a₂ b₂ B : ℝ}
    (hb₁ : 1 / 2 ≤ b₁) (hb₂ : 1 / 2 ≤ b₂) (ha₂ : |a₂| ≤ B) :
    |a₁ / b₁ - a₂ / b₂| ≤ 4 * (|a₁ - a₂| * b₂ + B * |b₂ - b₁|) := by
  have hb₁_pos : 0 < b₁ := by linarith
  have hb₂_pos : 0 < b₂ := by linarith
  have hprod : 1 / 4 ≤ b₁ * b₂ := by nlinarith
  have hdiff : a₁ / b₁ - a₂ / b₂ = ((a₁ - a₂) * b₂ + a₂ * (b₂ - b₁)) / (b₁ * b₂) := by
    field_simp
    ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hb₁_pos hb₂_pos), div_le_iff₀ (mul_pos hb₁_pos hb₂_pos)]
  have hnum : |(a₁ - a₂) * b₂ + a₂ * (b₂ - b₁)| ≤ |a₁ - a₂| * b₂ + B * |b₂ - b₁| := by
    calc
      |(a₁ - a₂) * b₂ + a₂ * (b₂ - b₁)|
        ≤ |(a₁ - a₂) * b₂| + |a₂ * (b₂ - b₁)| := abs_add_le _ _
      _ = |a₁ - a₂| * b₂ + |a₂| * |b₂ - b₁| := by
          rw [abs_mul, abs_mul, abs_of_pos hb₂_pos]
      _ ≤ |a₁ - a₂| * b₂ + B * |b₂ - b₁| := by
          gcongr
  have hB : 0 ≤ B := (abs_nonneg a₂).trans ha₂
  have hnonneg : 0 ≤ 4 * (|a₁ - a₂| * b₂ + B * |b₂ - b₁|) :=
    mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (abs_nonneg _) hb₂_pos.le)
      (mul_nonneg hB (abs_nonneg _)))
  calc
    |(a₁ - a₂) * b₂ + a₂ * (b₂ - b₁)|
      ≤ |a₁ - a₂| * b₂ + B * |b₂ - b₁| := hnum
    _ = 4 * (|a₁ - a₂| * b₂ + B * |b₂ - b₁|) * (1 / 4) := by ring
    _ ≤ 4 * (|a₁ - a₂| * b₂ + B * |b₂ - b₁|) * (b₁ * b₂) :=
        mul_le_mul_of_nonneg_left hprod hnonneg

/-- Constructive existence of an element $f \in S_m$ vanishing at the origin with
$1/2 \le \int f(x)^2\,dx \le 2$ and compact support (`arXiv:0809.4322`, Section 14). -/
theorem exists_mem_hopfMomentSet_zero_at_origin (m : ℕ) :
    ∃ f : 𝓢(ℝ, ℝ),
      f ∈ hopfMomentSet m ∧
      f 0 = 0 ∧
      (1 / 2 : ℝ) ≤ (∫ x : ℝ, f x ^ 2) ∧
      (∫ x : ℝ, f x ^ 2) ≤ 2 ∧
      HasCompactSupport (f : ℝ → ℝ) := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := momentMat m
  have hM : IsUnit M := momentMat_isUnit m
  let Minv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := M⁻¹
  let Cinv : ℝ := ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), |Minv i j|
  have hCinv : 0 ≤ Cinv :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  let Smom : ℝ := 1 + ∑ n : Fin (m + 1), ∑ j : Fin (m + 1),
    |∫ x : ℝ, shiftBump j x ^ 2 * x ^ (n : ℕ)|
  have hSmom : 1 ≤ Smom := by
    have : 0 ≤ ∑ n : Fin (m + 1), ∑ j : Fin (m + 1),
        |∫ x : ℝ, shiftBump j x ^ 2 * x ^ (n : ℕ)| :=
      Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    linarith
  let S0 : ℝ := (m + 1 : ℝ) * unitBumpSqIntegral + 1
  have hS0 : 1 ≤ S0 := by
    have : 0 ≤ (m + 1 : ℝ) * unitBumpSqIntegral :=
      mul_nonneg (by positivity) unitBumpSqIntegral_pos.le
    linarith
  let Nmax : ℝ := 2 ^ m + Smom
  have hNmax : 0 ≤ Nmax := by positivity
  let L0 : ℝ := 8 * (Smom * (1 + S0) + Nmax * S0) + 1
  have hL0 : 0 < L0 := by positivity
  let r : ℝ := min 1 (min (1 / (2 * (Cinv + 1) * L0)) (1 / S0))
  have hr_pos : 0 < r := by
    refine lt_min zero_lt_one (lt_min (div_pos zero_lt_one (by positivity))
      (div_pos zero_lt_one (by linarith)))
  have hr_le_one : r ≤ 1 := min_le_left _ _
  have hr_lip : Cinv * (r * L0) ≤ 1 / 2 := by
    have hr1 : r ≤ 1 / (2 * (Cinv + 1) * L0) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hden : 0 < 2 * (Cinv + 1) * L0 := by positivity
    have hmul : r * (2 * (Cinv + 1) * L0) ≤ 1 := (le_div_iff₀ hden).mp hr1
    nlinarith
  have hr_energy : r ≤ 1 / S0 := (min_le_right _ _).trans (min_le_right _ _)
  let δ : ℝ := min (1 / 4) (r / (2 * (Cinv + 1) * 2 ^ (m + 3)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hr_pos (by positivity))
  have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
  let g := midBump δ hδ0 hδ1
  let num : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun c n ↦
    (∫ x : ℝ, g x ^ 2 * x ^ (n : ℕ)) +
      ∑ j : Fin (m + 1), (c j) ^ 2 * (∫ x : ℝ, shiftBump j x ^ 2 * x ^ (n : ℕ))
  let den : (Fin (m + 1) → ℝ) → ℝ := fun c ↦
    (∫ x : ℝ, g x ^ 2) + ∑ j : Fin (m + 1), (c j) ^ 2 * unitBumpSqIntegral
  let rhs : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun c n ↦
    num c n / den c - ∫ x : ℝ, g x * x ^ (n : ℕ)
  let Φ : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun c ↦ Minv *ᵥ rhs c
  have hden_ge : ∀ c : Fin (m + 1) → ℝ, 1 / 2 ≤ den c := fun c ↦ by
    have hg_low := midBump_one_sub_two_mul_le_integral_sq (hδ0 := hδ0) (hδ1 := hδ1)
    have hsum : 0 ≤ ∑ j : Fin (m + 1), (c j) ^ 2 * unitBumpSqIntegral :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) unitBumpSqIntegral_pos.le
    dsimp [den, g]
    linarith
  have hden_le : ∀ {c : Fin (m + 1) → ℝ}, ‖c‖ ≤ 1 → den c ≤ 1 + S0 := fun {c} hc ↦ by
    have hg_hi := midBump_integral_sq_le_one (hδ0 := hδ0) (hδ1 := hδ1)
    have hsum : (∑ j : Fin (m + 1), (c j) ^ 2 * unitBumpSqIntegral) ≤ S0 := by
      calc
        (∑ j : Fin (m + 1), (c j) ^ 2 * unitBumpSqIntegral)
          ≤ ∑ _ : Fin (m + 1), (1 * unitBumpSqIntegral) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hcj : |c j| ≤ 1 := (Real.norm_eq_abs (c j) ▸ norm_le_pi_norm c j).trans hc
            have hsq : (c j) ^ 2 ≤ 1 := by nlinarith [abs_nonneg (c j), sq_abs (c j)]
            exact mul_le_mul_of_nonneg_right hsq unitBumpSqIntegral_pos.le
        _ = (m + 1 : ℝ) * unitBumpSqIntegral := by simp
        _ ≤ S0 := by dsimp [S0]; linarith
    dsimp [den, g]
    linarith
  have hnum_le : ∀ {c : Fin (m + 1) → ℝ}, ‖c‖ ≤ 1 → ∀ n : Fin (m + 1), |num c n| ≤ Nmax :=
    fun {c} hc n ↦ by
      have hg_mom := midBump_integral_mul_pow_bounds (hδ0 := hδ0) (hδ1 := hδ1) (n : ℕ)
      have hg_sq_le : (∫ x : ℝ, g x ^ 2 * x ^ (n : ℕ)) ≤ 2 ^ m := by
        have hle : (∫ x : ℝ, g x ^ 2 * x ^ (n : ℕ)) ≤ ∫ x : ℝ, g x * x ^ (n : ℕ) := by
          refine integral_mono_of_nonneg (.of_forall fun x ↦ ?_)
            ((g.continuous.mul (continuous_pow (n : ℕ))).integrable_of_hasCompactSupport
              g.hasCompactSupport.mul_right)
            (.of_forall fun x ↦ ?_)
          · by_cases hx : 1 ≤ x
            · exact mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) _)
            · have hnot : x ∉ Icc (1 : ℝ) 2 := fun h ↦ hx h.1
              simp [g, midBump_eq_zero_of_not_mem_Icc hnot]
          · by_cases hx : x ∈ Icc (1 : ℝ) 2
            · have hx0 : 0 ≤ x := by linarith [hx.1]
              have hg_sq : g x ^ 2 ≤ g x := by nlinarith [g.nonneg' x, g.le_one (x := x)]
              exact mul_le_mul_of_nonneg_right hg_sq (pow_nonneg hx0 (n : ℕ))
            · simp [g, midBump_eq_zero_of_not_mem_Icc hx]
        have h2n : (2 : ℝ) ^ (n : ℕ) ≤ 2 ^ m :=
          pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.mp n.2)
        dsimp [g] at hle ⊢
        linarith [hg_mom.2]
      have hg_sq_nonneg : 0 ≤ ∫ x : ℝ, g x ^ 2 * x ^ (n : ℕ) :=
        integral_nonneg fun x ↦ by
          by_cases hx : x ∈ Icc (1 : ℝ) 2
          · exact mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith [hx.1]) _)
          · simp [g, midBump_eq_zero_of_not_mem_Icc hx]
      have hsum : |∑ j : Fin (m + 1), (c j) ^ 2 * (∫ x : ℝ, shiftBump j x ^ 2 * x ^ (n : ℕ))| ≤
          Smom := by
        calc
          |∑ j : Fin (m + 1), (c j) ^ 2 * (∫ x : ℝ, shiftBump j x ^ 2 * x ^ (n : ℕ))|
            ≤ ∑ j : Fin (m + 1),
                |(c j) ^ 2 * (∫ x : ℝ, shiftBump j x ^ 2 * x ^ (n : ℕ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin (m + 1), |∫ x : ℝ, shiftBump j x ^ 2 * x ^ (n : ℕ)| := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
              have hcj : |c j| ≤ 1 := (Real.norm_eq_abs (c j) ▸ norm_le_pi_norm c j).trans hc
              have hsq : (c j) ^ 2 ≤ 1 := by nlinarith [abs_nonneg (c j), sq_abs (c j)]
              exact mul_le_of_le_one_left (abs_nonneg _) hsq
          _ ≤ ∑ n' : Fin (m + 1), ∑ j : Fin (m + 1),
                |∫ x : ℝ, shiftBump j x ^ 2 * x ^ (n' : ℕ)| :=
              Finset.single_le_sum
                (f := fun n' : Fin (m + 1) ↦
                  ∑ j : Fin (m + 1), |∫ x : ℝ, shiftBump j x ^ 2 * x ^ (n' : ℕ)|)
                (fun n' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ n)
          _ ≤ Smom := by dsimp [Smom]; linarith
      dsimp [num]
      calc
        |(∫ x : ℝ, g x ^ 2 * x ^ (n : ℕ)) +
            ∑ j : Fin (m + 1), (c j) ^ 2 * (∫ x : ℝ, shiftBump j x ^ 2 * x ^ (n : ℕ))|
          ≤ |∫ x : ℝ, g x ^ 2 * x ^ (n : ℕ)| +
              |∑ j : Fin (m + 1), (c j) ^ 2 * (∫ x : ℝ, shiftBump j x ^ 2 * x ^ (n : ℕ))| :=
            abs_add_le _ _
        _ ≤ 2 ^ m + Smom := by
            rw [abs_of_nonneg hg_sq_nonneg]
            linarith
  have hlip_ball : ∀ c₁ ∈ Metric.closedBall (0 : Fin (m + 1) → ℝ) r,
      ∀ c₂ ∈ Metric.closedBall (0 : Fin (m + 1) → ℝ) r,
        ‖Φ c₁ - Φ c₂‖ ≤ (1 / 2 : ℝ) * ‖c₁ - c₂‖ := by
    intro c₁ hc₁ c₂ hc₂
    rw [Metric.mem_closedBall, dist_zero_right] at hc₁ hc₂
    have hc₁_1 : ‖c₁‖ ≤ 1 := hc₁.trans hr_le_one
    have hc₂_1 : ‖c₂‖ ≤ 1 := hc₂.trans hr_le_one
    have hsq_diff : ∀ j : Fin (m + 1), |(c₁ j) ^ 2 - (c₂ j) ^ 2| ≤ 2 * r * ‖c₁ - c₂‖ := fun j ↦ by
      rw [show (c₁ j) ^ 2 - (c₂ j) ^ 2 = (c₁ j + c₂ j) * (c₁ j - c₂ j) by ring, abs_mul]
      have h1 : |c₁ j| ≤ r := (Real.norm_eq_abs (c₁ j) ▸ norm_le_pi_norm c₁ j).trans hc₁
      have h2 : |c₂ j| ≤ r := (Real.norm_eq_abs (c₂ j) ▸ norm_le_pi_norm c₂ j).trans hc₂
      have hd : |c₁ j - c₂ j| ≤ ‖c₁ - c₂‖ :=
        Real.norm_eq_abs (c₁ j - c₂ j) ▸ norm_le_pi_norm (c₁ - c₂) j
      have hsum : |c₁ j + c₂ j| ≤ 2 * r := (abs_add_le _ _).trans (by linarith)
      calc
        |c₁ j + c₂ j| * |c₁ j - c₂ j| ≤ (2 * r) * ‖c₁ - c₂‖ :=
          mul_le_mul hsum hd (abs_nonneg _) (by positivity)
        _ = 2 * r * ‖c₁ - c₂‖ := by ring
    have hrhs : ‖rhs c₁ - rhs c₂‖ ≤ r * L0 * ‖c₁ - c₂‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun n ↦ ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      dsimp [rhs]
      rw [sub_sub_sub_cancel_right]
      have hnum_diff : |num c₁ n - num c₂ n| ≤ 2 * r * Smom * ‖c₁ - c₂‖ := by
        dsimp [num]
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        calc
          |∑ j : Fin (m + 1), ((c₁ j) ^ 2 * (∫ x : ℝ, shiftBump j x ^ 2 * x ^ (n : ℕ)) -
              (c₂ j) ^ 2 * (∫ x : ℝ, shiftBump j x ^ 2 * x ^ (n : ℕ)))|
            ≤ ∑ j : Fin (m + 1), |((c₁ j) ^ 2 - (c₂ j) ^ 2) *
                (∫ x : ℝ, shiftBump j x ^ 2 * x ^ (n : ℕ))| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              ring_nf
              exact le_rfl
          _ ≤ ∑ j : Fin (m + 1), (2 * r * ‖c₁ - c₂‖) *
                |∫ x : ℝ, shiftBump j x ^ 2 * x ^ (n : ℕ)| := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hsq_diff j) (abs_nonneg _)
          _ = (2 * r * ‖c₁ - c₂‖) * ∑ j : Fin (m + 1),
                |∫ x : ℝ, shiftBump j x ^ 2 * x ^ (n : ℕ)| := (Finset.mul_sum _ _ _).symm
          _ ≤ (2 * r * ‖c₁ - c₂‖) * Smom := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc
                (∑ j : Fin (m + 1), |∫ x : ℝ, shiftBump j x ^ 2 * x ^ (n : ℕ)|)
                  ≤ ∑ n' : Fin (m + 1), ∑ j : Fin (m + 1),
                      |∫ x : ℝ, shiftBump j x ^ 2 * x ^ (n' : ℕ)| :=
                    Finset.single_le_sum
                      (f := fun n' : Fin (m + 1) ↦
                        ∑ j : Fin (m + 1), |∫ x : ℝ, shiftBump j x ^ 2 * x ^ (n' : ℕ)|)
                      (fun n' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ n)
                _ ≤ Smom := by dsimp [Smom]; linarith
          _ = 2 * r * Smom * ‖c₁ - c₂‖ := by ring
      have hden_diff : |den c₂ - den c₁| ≤ 2 * r * S0 * ‖c₁ - c₂‖ := by
        dsimp [den]
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        calc
          |∑ j : Fin (m + 1), ((c₂ j) ^ 2 * unitBumpSqIntegral -
              (c₁ j) ^ 2 * unitBumpSqIntegral)|
            ≤ ∑ j : Fin (m + 1), |((c₂ j) ^ 2 - (c₁ j) ^ 2) * unitBumpSqIntegral| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              ring_nf
              exact le_rfl
          _ ≤ ∑ j : Fin (m + 1), (2 * r * ‖c₁ - c₂‖) * unitBumpSqIntegral := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, abs_of_pos unitBumpSqIntegral_pos, abs_sub_comm]
              exact mul_le_mul_of_nonneg_right (hsq_diff j) unitBumpSqIntegral_pos.le
          _ = (2 * r * ‖c₁ - c₂‖) * ((m + 1 : ℝ) * unitBumpSqIntegral) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_add, Nat.cast_one]
              ring
          _ ≤ (2 * r * ‖c₁ - c₂‖) * S0 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              dsimp [S0]; linarith
          _ = 2 * r * S0 * ‖c₁ - c₂‖ := by ring
      have hrat := rat_sub_abs_le (a₁ := num c₁ n) (hden_ge c₁) (hden_ge c₂) (hnum_le hc₂_1 n)
      have hden2 := hden_le hc₂_1
      calc
        |num c₁ n / den c₁ - num c₂ n / den c₂|
          ≤ 4 * (|num c₁ n - num c₂ n| * den c₂ + Nmax * |den c₂ - den c₁|) := hrat
        _ ≤ 4 * ((2 * r * Smom * ‖c₁ - c₂‖) * (1 + S0) +
              Nmax * (2 * r * S0 * ‖c₁ - c₂‖)) := by
            have hterm1 : |num c₁ n - num c₂ n| * den c₂ ≤
                (2 * r * Smom * ‖c₁ - c₂‖) * (1 + S0) :=
              mul_le_mul hnum_diff hden2 (by linarith [hden_ge c₂]) (by positivity)
            have hterm2 : Nmax * |den c₂ - den c₁| ≤ Nmax * (2 * r * S0 * ‖c₁ - c₂‖) :=
              mul_le_mul_of_nonneg_left hden_diff hNmax
            linarith
        _ ≤ r * L0 * ‖c₁ - c₂‖ := by
            dsimp [L0]
            nlinarith [norm_nonneg (c₁ - c₂)]
    have hmulv : Φ c₁ - Φ c₂ = Minv *ᵥ (rhs c₁ - rhs c₂) := by
      dsimp [Φ]
      rw [Matrix.mulVec_sub]
    rw [hmulv]
    calc
      ‖Minv *ᵥ (rhs c₁ - rhs c₂)‖ ≤ Cinv * ‖rhs c₁ - rhs c₂‖ := mulVec_norm_le Minv _
      _ ≤ Cinv * (r * L0 * ‖c₁ - c₂‖) := mul_le_mul_of_nonneg_left hrhs hCinv
      _ = (Cinv * (r * L0)) * ‖c₁ - c₂‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖c₁ - c₂‖ :=
          mul_le_mul_of_nonneg_right hr_lip (norm_nonneg _)
  have hΦ0 : ‖Φ 0‖ ≤ r / 2 := by
    have hrhs0 : ‖rhs 0‖ ≤ 2 ^ (m + 3) * δ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun n ↦ ?_
      rw [Real.norm_eq_abs]
      dsimp [rhs, num, den]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        Finset.sum_const_zero, add_zero]
      have hg_low := midBump_one_sub_two_mul_le_integral_sq (hδ0 := hδ0) (hδ1 := hδ1)
      have hden0_pos : 0 < ∫ x : ℝ, g x ^ 2 := by
        dsimp [g]
        linarith
      have hden0_half : 1 / 2 ≤ ∫ x : ℝ, g x ^ 2 := by
        dsimp [g]
        linarith
      have hden0_one : (∫ x : ℝ, g x ^ 2) ≤ 1 :=
        midBump_integral_sq_le_one (hδ0 := hδ0) (hδ1 := hδ1)
      have hdiff := midBump_moment_diff_le (hδ0 := hδ0) (hδ1 := hδ1) (n : ℕ)
      have hmom := midBump_integral_mul_pow_bounds (hδ0 := hδ0) (hδ1 := hδ1) (n : ℕ)
      have h2n : (2 : ℝ) ^ (n : ℕ) ≤ 2 ^ m :=
        pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.mp n.2)
      have hrewrite :
          (∫ x : ℝ, g x ^ 2 * x ^ (n : ℕ)) / (∫ x : ℝ, g x ^ 2) - (∫ x : ℝ, g x * x ^ (n : ℕ)) =
            (((∫ x : ℝ, g x ^ 2 * x ^ (n : ℕ)) - (∫ x : ℝ, g x * x ^ (n : ℕ))) +
              (∫ x : ℝ, g x * x ^ (n : ℕ)) * (1 - ∫ x : ℝ, g x ^ 2)) / (∫ x : ℝ, g x ^ 2) := by
        field_simp
        ring
      rw [hrewrite, abs_div, abs_of_pos hden0_pos, div_le_iff₀ hden0_pos]
      have hnum_bound :
          |((∫ x : ℝ, g x ^ 2 * x ^ (n : ℕ)) - (∫ x : ℝ, g x * x ^ (n : ℕ))) +
            (∫ x : ℝ, g x * x ^ (n : ℕ)) * (1 - ∫ x : ℝ, g x ^ 2)| ≤
            2 ^ ((n : ℕ) + 1) * δ + 2 ^ m * (2 * δ) := by
        have habs1 : |(∫ x : ℝ, g x ^ 2 * x ^ (n : ℕ)) - (∫ x : ℝ, g x * x ^ (n : ℕ))| ≤
            2 ^ ((n : ℕ) + 1) * δ := hdiff
        have habs2 : |(∫ x : ℝ, g x * x ^ (n : ℕ)) * (1 - ∫ x : ℝ, g x ^ 2)| ≤
            2 ^ m * (2 * δ) := by
          have h1sub_nonneg : 0 ≤ 1 - ∫ x : ℝ, g x ^ 2 := sub_nonneg.mpr hden0_one
          have h1sub_le : 1 - ∫ x : ℝ, g x ^ 2 ≤ 2 * δ := by
            dsimp [g] at hg_low ⊢
            linarith
          rw [abs_mul, abs_of_nonneg hmom.1, abs_of_nonneg h1sub_nonneg]
          exact mul_le_mul (hmom.2.trans h2n) h1sub_le h1sub_nonneg (by positivity)
        exact (abs_add_le _ _).trans (add_le_add habs1 habs2)
      have h2np1 : (2 : ℝ) ^ ((n : ℕ) + 1) ≤ 2 ^ (m + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (Nat.lt_succ_iff.mp n.2) 1)
      have hpow_id : (2 : ℝ) ^ (m + 3) = 2 * (2 ^ (m + 1) + 2 ^ m * 2) := by
        rw [pow_add, pow_add]
        ring
      calc
        |((∫ x : ℝ, g x ^ 2 * x ^ (n : ℕ)) - (∫ x : ℝ, g x * x ^ (n : ℕ))) +
            (∫ x : ℝ, g x * x ^ (n : ℕ)) * (1 - ∫ x : ℝ, g x ^ 2)|
          ≤ 2 ^ ((n : ℕ) + 1) * δ + 2 ^ m * (2 * δ) := hnum_bound
        _ ≤ (2 ^ (m + 1) + 2 ^ m * 2) * δ := by
            have : 2 ^ ((n : ℕ) + 1) * δ ≤ 2 ^ (m + 1) * δ :=
              mul_le_mul_of_nonneg_right h2np1 hδ0.le
            linarith
        _ = (2 ^ (m + 3) * δ) * (1 / 2) := by rw [hpow_id]; ring
        _ ≤ (2 ^ (m + 3) * δ) * ∫ x : ℝ, g x ^ 2 :=
            mul_le_mul_of_nonneg_left hden0_half (by positivity)
    calc
      ‖Φ 0‖ ≤ Cinv * ‖rhs 0‖ := mulVec_norm_le Minv _
      _ ≤ Cinv * (2 ^ (m + 3) * δ) := mul_le_mul_of_nonneg_left hrhs0 hCinv
      _ ≤ r / 2 := by
          have hδ_le : δ ≤ r / (2 * (Cinv + 1) * 2 ^ (m + 3)) := min_le_right _ _
          have hden_pos : 0 < 2 * (Cinv + 1) * 2 ^ (m + 3) := by positivity
          have hmul := (le_div_iff₀ hden_pos).mp hδ_le
          nlinarith
  have hmaps : MapsTo Φ (Metric.closedBall (0 : Fin (m + 1) → ℝ) r)
      (Metric.closedBall (0 : Fin (m + 1) → ℝ) r) := by
    intro c hc
    have hc_mem : c ∈ Metric.closedBall (0 : Fin (m + 1) → ℝ) r := hc
    rw [Metric.mem_closedBall, dist_zero_right] at hc ⊢
    calc
      ‖Φ c‖ = ‖(Φ c - Φ 0) + Φ 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖Φ c - Φ 0‖ + ‖Φ 0‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖c - 0‖ + r / 2 :=
          add_le_add (hlip_ball c hc_mem 0 (Metric.mem_closedBall_self hr_pos.le)) hΦ0
      _ ≤ r := by
          rw [sub_zero]
          linarith
  have hcontr : ContractingWith (1 / 2 : ℝ≥0)
      (hmaps.restrict Φ (Metric.closedBall 0 r) (Metric.closedBall 0 r)) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change ‖Φ x.1 - Φ y.1‖ ≤ (1 / 2 : ℝ) * dist x.1 y.1
    rw [dist_eq_norm]
    exact hlip_ball x.1 x.2 y.1 y.2
  obtain ⟨c, hc_mem, hc_fix, _, _⟩ := hcontr.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps
    (Metric.mem_closedBall_self hr_pos.le) (edist_ne_top _ _)
  have hc_norm : ‖c‖ ≤ r := by simpa [dist_zero_right] using hc_mem
  have hMc : M *ᵥ c = rhs c := by
    have hinv : M * Minv = 1 :=
      Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
    have hfix : Φ c = c := hc_fix
    calc
      M *ᵥ c = M *ᵥ (Φ c) := by rw [hfix]
      _ = M *ᵥ (Minv *ᵥ rhs c) := rfl
      _ = (M * Minv) *ᵥ rhs c := Matrix.mulVec_mulVec _ _ _
      _ = 1 *ᵥ rhs c := by rw [hinv]
      _ = rhs c := Matrix.one_mulVec _
  let fFun : ℝ → ℝ := fun x ↦ g x + ∑ j : Fin (m + 1), c j * shiftBump j x
  have hf_comp : HasCompactSupport fFun := by
    have hsum_eq : (fun x : ℝ ↦ ∑ j : Fin (m + 1), c j * shiftBump j x) =
        ∑ j ∈ Finset.univ, fun x : ℝ ↦ c j * shiftBump j x := by
      ext x
      simp only [Finset.sum_apply]
    have hsum_comp : HasCompactSupport (fun x : ℝ ↦ ∑ j : Fin (m + 1), c j * shiftBump j x) := by
      rw [hsum_eq]
      exact HasCompactSupport.finset_sum fun j _ ↦
        hasCompactSupport_const_mul (shiftBump_hasCompactSupport j) (c j)
    exact g.hasCompactSupport.add hsum_comp
  have hf_smooth : ContDiff ℝ ∞ fFun :=
    g.contDiff.add (ContDiff.sum fun j _ ↦ contDiff_const.mul (shiftBump_contDiff j))
  let f : 𝓢(ℝ, ℝ) := hf_comp.toSchwartzMap hf_smooth
  have hf_eval : ∀ x : ℝ, f x = g x + ∑ j : Fin (m + 1), c j * shiftBump j x := fun _ ↦ rfl
  have hf_sq_ptwise : ∀ x : ℝ,
      f x ^ 2 = g x ^ 2 + ∑ j : Fin (m + 1), (c j) ^ 2 * shiftBump j x ^ 2 := by
    intro x
    rw [hf_eval]
    have hcross1 : g x * (∑ j : Fin (m + 1), c j * shiftBump j x) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hx : x ≤ 2
      · simp [shiftBump_eq_zero_of_le_two j hx]
      · push Not at hx
        simp [g, midBump_eq_zero_of_not_mem_Icc (x := x) (by simp [not_le.mpr hx])]
    have hcross2 : (∑ j : Fin (m + 1), c j * shiftBump j x) ^ 2 =
        ∑ j : Fin (m + 1), (c j) ^ 2 * shiftBump j x ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · ring
      · intro j _ hji
        have hmul0 := shiftBump_mul_eq_zero hji.symm x
        calc
          c i * shiftBump i x * (c j * shiftBump j x)
            = (c i * c j) * (shiftBump i x * shiftBump j x) := by ring
          _ = 0 := by rw [hmul0, mul_zero]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    calc
      (g x + ∑ j : Fin (m + 1), c j * shiftBump j x) ^ 2
        = g x ^ 2 + 2 * (g x * ∑ j : Fin (m + 1), c j * shiftBump j x) +
            (∑ j : Fin (m + 1), c j * shiftBump j x) ^ 2 := by ring
      _ = g x ^ 2 + ∑ j : Fin (m + 1), (c j) ^ 2 * shiftBump j x ^ 2 := by
          rw [hcross1, hcross2]
          ring
  have hf_int_sq : (∫ x : ℝ, f x ^ 2) = den c := by
    have hfun : (fun x : ℝ ↦ f x ^ 2) =
        fun x ↦ g x ^ 2 + ∑ j : Fin (m + 1), (c j) ^ 2 * shiftBump j x ^ 2 :=
      funext hf_sq_ptwise
    have hcomp_g : HasCompactSupport (fun x : ℝ ↦ g x ^ 2) :=
      hasCompactSupport_sq g.hasCompactSupport
    have hint_g : Integrable (fun x : ℝ ↦ g x ^ 2) :=
      (g.continuous.pow 2).integrable_of_hasCompactSupport hcomp_g
    have hint_s : ∀ j : Fin (m + 1), Integrable (fun x : ℝ ↦ (c j) ^ 2 * shiftBump j x ^ 2) := by
      intro j
      have hcomp_s : HasCompactSupport (fun x : ℝ ↦ shiftBump j x ^ 2) :=
        hasCompactSupport_sq (shiftBump_hasCompactSupport j)
      exact (((shiftBump_contDiff j).continuous.pow 2).integrable_of_hasCompactSupport
        hcomp_s).const_mul _
    rw [hfun, integral_add hint_g (integrable_finset_sum_vol _ _ fun j _ ↦ hint_s j),
      integral_finset_sum_vol _ _ fun j _ ↦ hint_s j]
    dsimp [den]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, shiftBump_integral_sq]
  have hf_sq_low : (1 / 2 : ℝ) ≤ ∫ x : ℝ, f x ^ 2 := by
    rw [hf_int_sq]
    exact hden_ge c
  have hf_sq_high : (∫ x : ℝ, f x ^ 2) ≤ 2 := by
    rw [hf_int_sq]
    dsimp [den]
    have hg_hi := midBump_integral_sq_le_one (hδ0 := hδ0) (hδ1 := hδ1)
    have hsum : (∑ j : Fin (m + 1), (c j) ^ 2 * unitBumpSqIntegral) ≤ 1 := by
      calc
        (∑ j : Fin (m + 1), (c j) ^ 2 * unitBumpSqIntegral)
          ≤ ∑ _ : Fin (m + 1), (r * unitBumpSqIntegral) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hcj : |c j| ≤ r := (Real.norm_eq_abs (c j) ▸ norm_le_pi_norm c j).trans hc_norm
            have hsq : (c j) ^ 2 ≤ r := by
              have hsq' : (c j) ^ 2 ≤ r ^ 2 := by nlinarith [abs_nonneg (c j), sq_abs (c j)]
              nlinarith
            exact mul_le_mul_of_nonneg_right hsq unitBumpSqIntegral_pos.le
        _ = r * ((m + 1 : ℝ) * unitBumpSqIntegral) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one]
            ring
        _ ≤ r * S0 := by
            refine mul_le_mul_of_nonneg_left ?_ hr_pos.le
            dsimp [S0]; linarith
        _ ≤ 1 := (le_div_iff₀ (by linarith)).mp hr_energy
    dsimp [g]
    linarith
  have hf_ne_zero : f ≠ 0 := fun h0 ↦ by
    simp [h0] at hf_sq_low
    linarith
  refine ⟨f, ⟨hf_ne_zero, fun n hn ↦ ?_⟩, ?_, hf_sq_low, hf_sq_high, hf_comp⟩
  · let idx : Fin (m + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
    have hidx := congrFun hMc idx
    have hint_g1 : Integrable (fun x : ℝ ↦ g x * x ^ n) :=
      (g.continuous.mul (continuous_pow n)).integrable_of_hasCompactSupport
        g.hasCompactSupport.mul_right
    have hint_s1 : ∀ j : Fin (m + 1), Integrable (fun x : ℝ ↦ (c j * shiftBump j x) * x ^ n) := by
      intro j
      exact (((shiftBump_contDiff j).continuous.mul
        (continuous_pow n)).integrable_of_hasCompactSupport
        (shiftBump_hasCompactSupport j).mul_right).const_mul (c j) |>.congr
        (.of_forall fun x ↦ by simp only [Pi.mul_apply]; ring)
    have hm1 : (∫ x : ℝ, f x * x ^ n) = (∫ x : ℝ, g x * x ^ n) + (M *ᵥ c) idx := by
      have hfun : (fun x : ℝ ↦ f x * x ^ n) =
          fun x ↦ g x * x ^ n + ∑ j : Fin (m + 1), (c j * shiftBump j x) * x ^ n := by
        ext x
        rw [hf_eval, add_mul, Finset.sum_mul]
      rw [hfun, integral_add hint_g1 (integrable_finset_sum_vol _ _ fun j _ ↦ hint_s1 j),
        integral_finset_sum_vol _ _ fun j _ ↦ hint_s1 j]
      congr 1
      simp only [M, momentMat, Matrix.mulVec, dotProduct, Matrix.of_apply, idx]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hrw : (fun x : ℝ ↦ (c j * shiftBump j x) * x ^ n) =
          fun x ↦ c j * (shiftBump j x * x ^ n) := by ext x; ring
      rw [hrw, integral_const_mul, mul_comm]
    have hcomp_g2 : HasCompactSupport (fun x : ℝ ↦ g x ^ 2) :=
      hasCompactSupport_sq g.hasCompactSupport
    have hint_g2 : Integrable (fun x : ℝ ↦ g x ^ 2 * x ^ n) :=
      ((g.continuous.pow 2).mul (continuous_pow n)).integrable_of_hasCompactSupport
        hcomp_g2.mul_right
    have hint_s2 : ∀ j : Fin (m + 1),
        Integrable (fun x : ℝ ↦ (c j) ^ 2 * shiftBump j x ^ 2 * x ^ n) := by
      intro j
      have hcomp_s : HasCompactSupport (fun x : ℝ ↦ shiftBump j x ^ 2) :=
        hasCompactSupport_sq (shiftBump_hasCompactSupport j)
      exact ((((shiftBump_contDiff j).continuous.pow 2).mul
        (continuous_pow n)).integrable_of_hasCompactSupport
        hcomp_s.mul_right).const_mul ((c j) ^ 2) |>.congr
        (.of_forall fun x ↦ by simp only [Pi.mul_apply, Pi.pow_apply]; ring)
    have hm2 : (∫ x : ℝ, f x ^ 2 * x ^ n) = num c idx := by
      have hfun : (fun x : ℝ ↦ f x ^ 2 * x ^ n) =
          fun x ↦ g x ^ 2 * x ^ n + ∑ j : Fin (m + 1), (c j) ^ 2 * shiftBump j x ^ 2 * x ^ n := by
        ext x
        rw [hf_sq_ptwise x, add_mul, Finset.sum_mul]
      rw [hfun, integral_add hint_g2 (integrable_finset_sum_vol _ _ fun j _ ↦ hint_s2 j),
        integral_finset_sum_vol _ _ fun j _ ↦ hint_s2 j]
      dsimp [num, idx]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hrw : (fun x : ℝ ↦ (c j) ^ 2 * shiftBump j x ^ 2 * x ^ n) =
          fun x ↦ (c j) ^ 2 * (shiftBump j x ^ 2 * x ^ n) := by ext x; ring
      rw [hrw, integral_const_mul]
    rw [hm1, hm2, hf_int_sq, hidx]
    dsimp [rhs]
    ring
  · simp [hf_eval, g, midBump_eq_zero_of_not_mem_Icc (x := 0) (by norm_num), shiftBump_zero]

end Papers.arxiv_0809_4322
