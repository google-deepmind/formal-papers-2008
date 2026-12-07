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
public import Papers.arxiv_0809_4322.HopfDeltaSolution
public import Papers.arxiv_0809_4322.HopfMomentExistence
public import Papers.arxiv_0809_4322.InternalSetsAndSaturation
public import Papers.arxiv_0809_4322.NonstandardNumbers
public import Papers.arxiv_0809_4322.NonstandardSmooth
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Weak Hopf Solution via Taylor Remainder Estimates

Formalization of the remainder estimate and weak Hopf PDE solution in Section 14
(`main.tex:2232-2247`, `2069-2075`, `arXiv:0809.4322v2`) of Guy Berger's paper, proved entirely
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `abs_nonstdLog_lt_inv`, `nonstdAbsMoment_lt_inv_of_mem_hopfInternalMomentSet`, and
  `nonstdAbsSqMoment_lt_inv_of_mem_hopfInternalMomentSet`: logarithmic and moment growth bounds for
  $\Theta \in \overline{S}_m$.
* `hopfTaylorRemainder_abs_lt_zpow`: uniform bound
  $|R_m(\tau)| < \rho^{m - K}$ on the $(m+1)$-st Taylor remainder for $\rho$-moderate parameters
  $u_0, v, A$.
* `hopfWave_residual_pairing_abs_lt_pow` and `hopfWave_satisfies_weak_hopf_eq`: proof that
  $u(x, t) = u_0 + \frac{A}{\rho}\Theta\bigl(\frac{x - vt}{\rho}\bigr)$ satisfies
  $u_t + u u_x \overset{\rho}{\simeq} 0$ and $u_t + u u_x \approxeq 0$ for every $t \in \mathbb{R}$
  and $\Theta \in \bigcap_{m=0}^\infty \overline{S}_m$.
-/

public section

namespace Papers.arxiv_0809_4322

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions SchwartzMap Topology

/-! ### 1. Logarithm and Moment Growth Bounds -/

private lemma one_le_abs_ofReal_of_pos_infinitesimal {ρ : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) (M : ℝ) :
    ofReal (d := 1) M < |nonstdLog ρ| := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp |M|)
  have hN_pos : 0 < N := by
    have hexp : (0 : ℝ) < Real.exp |M| := Real.exp_pos |M|
    exact_mod_cast (hexp.trans hN)
  have hρ_lt : ρ < (N : NonstdReal 1)⁻¹ := by
    simpa [abs_of_pos hρ0] using hρ N hN_pos
  induction ρ using Filter.Germ.inductionOn with | h ρ_φ =>
  rw [ofReal_apply, nonstdLog_coe, Filter.Germ.abs_def, Filter.Germ.map_coe]
  change ((fun _ : TestSpace 1 ↦ M) : NonstdReal 1) <
    ((fun φ ↦ |Real.log (ρ_φ φ)| : TestSpace 1 → ℝ) : NonstdReal 1)
  rw [Filter.Germ.coe_lt]
  rw [Filter.Germ.coe_pos] at hρ0
  have hN_coe : ((N : NonstdReal 1)⁻¹) =
      ((fun _ : TestSpace 1 ↦ (N : ℝ)⁻¹) : NonstdReal 1) := rfl
  rw [hN_coe, Filter.Germ.coe_lt] at hρ_lt
  filter_upwards [hρ0, hρ_lt] with φ h0φ hltφ
  have hlt_exp : ρ_φ φ < Real.exp (-|M|) := by
    rw [Real.exp_neg]
    exact hltφ.trans (inv_strictAnti₀ (Real.exp_pos |M|) hN)
  have hlog_lt : Real.log (ρ_φ φ) < -|M| := by
    have := Real.log_lt_log h0φ hlt_exp
    rwa [Real.log_exp] at this
  exact (le_abs_self M).trans_lt ((by linarith : |M| < -Real.log (ρ_φ φ)).trans_le (neg_le_abs _))

/-- For any positive infinitesimal $\rho > 0$, $|\ln \rho| < \rho^{-1}$. -/
theorem abs_nonstdLog_lt_inv {ρ : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) :
    |nonstdLog ρ| < ρ⁻¹ := by
  have hρ1 : ρ < 1 := by simpa [abs_of_pos hρ0] using hρ 1 zero_lt_one
  induction ρ using Filter.Germ.inductionOn with | h ρ_φ =>
  rw [Filter.Germ.coe_pos] at hρ0
  have h1_coe : (1 : NonstdReal 1) = ((fun _ : TestSpace 1 ↦ (1 : ℝ)) : NonstdReal 1) := rfl
  rw [h1_coe, Filter.Germ.coe_lt] at hρ1
  rw [nonstdLog_coe, Filter.Germ.abs_def, Filter.Germ.map_coe, ← Filter.Germ.coe_inv,
    Filter.Germ.coe_lt]
  filter_upwards [hρ0, hρ1] with φ h0φ h1φ
  have hneg : Real.log (ρ_φ φ) < 0 := Real.log_neg h0φ h1φ
  simp only [Function.comp_apply, Pi.inv_apply]
  rw [abs_of_neg hneg, ← Real.log_inv]
  have hinv_gt : 1 < (ρ_φ φ)⁻¹ := (one_lt_inv₀ h0φ).mpr h1φ
  have hlog := Real.log_lt_sub_one_of_pos (inv_pos.mpr h0φ) hinv_gt.ne'
  linarith

/-- For $\Theta \in \overline{S}_m$ and $n \le m$, $\int |\Theta(y) y^n|\,dy < |\ln \rho| <
\rho^{-1}$. -/
theorem nonstdAbsMoment_lt_inv_of_mem_hopfInternalMomentSet {ρ : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) {m n : ℕ} {Θ : NonstdSchwartz 1}
    (hΘ : Θ ∈ hopfInternalMomentSet ρ m) (hn : n ≤ m) :
    nonstdAbsMoment n Θ < ρ⁻¹ := by
  have hlog_pos : 0 < |nonstdLog ρ| :=
    zero_lt_one.trans (one_le_abs_ofReal_of_pos_infinitesimal hρ0 hρ 1)
  have h1 := ((mem_hopfInternalMomentSet_iff.mp hΘ).2.2 n hn).1
  have hlt_log : nonstdAbsMoment n Θ < |nonstdLog ρ| := by
    have hm := mul_lt_mul_of_pos_left h1 hlog_pos
    rwa [← mul_assoc, mul_inv_cancel₀ hlog_pos.ne', one_mul, mul_one] at hm
  exact hlt_log.trans (abs_nonstdLog_lt_inv hρ0 hρ)

/-- For $\Theta \in \overline{S}_m$ and $n \le m$, $\int |\Theta^2(y) y^n|\,dy < |\ln \rho| <
\rho^{-1}$. -/
theorem nonstdAbsSqMoment_lt_inv_of_mem_hopfInternalMomentSet {ρ : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) {m n : ℕ} {Θ : NonstdSchwartz 1}
    (hΘ : Θ ∈ hopfInternalMomentSet ρ m) (hn : n ≤ m) :
    nonstdAbsSqMoment n Θ < ρ⁻¹ := by
  have hlog_pos : 0 < |nonstdLog ρ| :=
    zero_lt_one.trans (one_le_abs_ofReal_of_pos_infinitesimal hρ0 hρ 1)
  have h2 := ((mem_hopfInternalMomentSet_iff.mp hΘ).2.2 n hn).2
  have hlt_log : nonstdAbsSqMoment n Θ < |nonstdLog ρ| := by
    have hm := mul_lt_mul_of_pos_left h2 hlog_pos
    rwa [← mul_assoc, mul_inv_cancel₀ hlog_pos.ne', one_mul, mul_one] at hm
  exact hlt_log.trans (abs_nonstdLog_lt_inv hρ0 hρ)

/-! ### 2. Taylor Remainder Bound and Weak Hopf Solution -/

private lemma real_integral_hopfKernel_abs_mul_pow (r u₀ v a : ℝ) (θ : 𝓢(ℝ, ℝ)) (n : ℕ) :
    (∫ y : ℝ, |hopfKernel r u₀ v a θ y * y ^ n|) ≤
      |v - u₀| * |a| * (∫ y : ℝ, |θ y * y ^ n|) +
        |a ^ 2 / (2 * r)| * (∫ y : ℝ, |θ y ^ 2 * y ^ n|) := by
  have hi1 : Integrable (fun y : ℝ ↦ |v - u₀| * |a| * |θ y * y ^ n|) :=
    ((θ.integrable_pow_mul (μ := volume) n).mono'
      (θ.continuous.mul (continuous_pow n)).abs.aestronglyMeasurable (.of_forall fun y ↦ by
        simp only [Real.norm_eq_abs, abs_abs, Pi.mul_apply, abs_mul, abs_pow, mul_comm, le_rfl]))
      |>.const_mul (|v - u₀| * |a|)
  have hi2 : Integrable (fun y : ℝ ↦ |a ^ 2 / (2 * r)| * |θ y ^ 2 * y ^ n|) :=
    ((θ.integrable_norm_pow_mul_norm_sq (μ := volume) n).mono'
      ((θ.continuous.pow 2).mul (continuous_pow n)).abs.aestronglyMeasurable (.of_forall fun y ↦ by
        simp only [Real.norm_eq_abs, abs_abs, Pi.mul_apply, Pi.pow_apply, abs_mul, abs_pow,
          mul_comm, le_rfl])).const_mul
      |a ^ 2 / (2 * r)|
  have hpt : ∀ y : ℝ, |hopfKernel r u₀ v a θ y * y ^ n| ≤
      |v - u₀| * |a| * |θ y * y ^ n| + |a ^ 2 / (2 * r)| * |θ y ^ 2 * y ^ n| := fun y ↦ by
    rw [hopfKernel_apply, sub_mul]
    calc
      |((v - u₀) * a * θ y) * y ^ n - (a ^ 2 / (2 * r) * θ y ^ 2) * y ^ n|
        ≤ |((v - u₀) * a * θ y) * y ^ n| + |(a ^ 2 / (2 * r) * θ y ^ 2) * y ^ n| :=
          abs_sub _ _
      _ = |v - u₀| * |a| * |θ y * y ^ n| + |a ^ 2 / (2 * r)| * |θ y ^ 2 * y ^ n| := by
          rw [mul_assoc ((v - u₀) * a), mul_assoc (a ^ 2 / (2 * r)), abs_mul, abs_mul, abs_mul,
            abs_mul]
  have hi_lhs : Integrable (fun y : ℝ ↦ |hopfKernel r u₀ v a θ y * y ^ n|) := by
    refine ((hi1.add hi2).mono' ?_ (.of_forall fun y ↦ ?_))
    · have hkf : (fun y : ℝ ↦ |hopfKernel r u₀ v a θ y * y ^ n|) =
          fun y ↦ |((v - u₀) * a * θ y - a ^ 2 / (2 * r) * θ y ^ 2) * y ^ n| := by
        ext y; rw [hopfKernel_apply]
      rw [hkf]
      exact ((((continuous_const.mul θ.continuous).sub
        (continuous_const.mul (θ.continuous.pow 2))).mul
          (continuous_pow n)).abs).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_abs]
      exact hpt y
  calc
    (∫ y : ℝ, |hopfKernel r u₀ v a θ y * y ^ n|)
      ≤ ∫ y : ℝ, (|v - u₀| * |a| * |θ y * y ^ n| +
          |a ^ 2 / (2 * r)| * |θ y ^ 2 * y ^ n|) :=
        integral_mono hi_lhs (hi1.add hi2) hpt
    _ = |v - u₀| * |a| * (∫ y : ℝ, |θ y * y ^ n|) +
          |a ^ 2 / (2 * r)| * (∫ y : ℝ, |θ y ^ 2 * y ^ n|) := by
        rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]

private lemma testSpace_deriv_iteratedDeriv_bound (τ : TestSpace 1) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : ℝ,
        ‖iteratedDeriv (m + 1) (deriv fun s : ℝ ↦ τ (euclidOneEquivReal.symm s)) x‖ ≤ B := by
  let ψ : ℝ → ℂ := fun x ↦ τ (euclidOneEquivReal.symm x)
  have hψ_smooth : ContDiff ℝ ∞ ψ := τ.contDiff.comp euclidOneEquivReal.symm.contDiff
  have hψ_supp : HasCompactSupport ψ :=
    τ.hasCompactSupport.comp_homeomorph euclidOneEquivReal.symm.toHomeomorph
  let g : ℝ → ℂ := iteratedDeriv (m + 1) (deriv ψ)
  have hd_smooth : ContDiff ℝ ∞ (deriv ψ) :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.comp
      (ContDiff.fderiv_right hψ_smooth (by simp))
  have hg_cont : Continuous g := hd_smooth.continuous_iteratedDeriv (m + 1) (by simp)
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact hψ_supp.deriv.isCompact fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    by_contra hnot
    have hnf : x ∉ tsupport (iteratedFDeriv ℝ (m + 1) (deriv ψ)) :=
      fun hm ↦ hnot (tsupport_iteratedFDeriv_subset (m + 1) hm)
    have hz := image_eq_zero_of_notMem_tsupport hnf
    apply hx
    rw [← norm_eq_zero, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hz, norm_zero]
  obtain ⟨B₀, hB₀⟩ := hg_supp.isCompact.exists_bound_of_continuousOn hg_cont.continuousOn
  refine ⟨max B₀ 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport g
  · exact (hB₀ x hx).trans (le_max_left _ _)
  · rw [show ‖iteratedDeriv (m + 1) (deriv fun s : ℝ ↦ τ (euclidOneEquivReal.symm s)) x‖ =
        ‖g x‖ from rfl, image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

private lemma intervalIntegral_abs_sub_pow_eq (z₀ z : ℝ) (m : ℕ) :
    |∫ s in z₀..z, |z - s| ^ m| = |z - z₀| ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
  have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ |u| ^ m) z (a := z₀) (b := z)
  rw [sub_self] at hsub
  rw [hsub]
  rcases le_total z₀ z with hle | hle
  · have hd : ∀ u ∈ Set.uIcc 0 (z - z₀),
        HasDerivAt (fun w : ℝ ↦ w ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (u ^ m) u := fun u _ ↦
      ((hasDerivAt_pow (m + 1) u).div_const _).congr_deriv (by push_cast; field_simp [hm0])
    have hcongr : Set.EqOn (fun u : ℝ ↦ |u| ^ m) (fun u : ℝ ↦ u ^ m) (Set.uIcc 0 (z - z₀)) := by
      intro u hu
      rw [Set.uIcc_of_le (sub_nonneg.mpr hle)] at hu
      dsimp only
      rw [abs_of_nonneg hu.1]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_pow m).intervalIntegrable 0 (z - z₀)),
      zero_pow (Nat.succ_ne_zero m), zero_div, sub_zero,
      abs_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hle) _) (Nat.cast_nonneg _)),
      abs_of_nonneg (sub_nonneg.mpr hle)]
  · have hd' : ∀ u ∈ Set.uIcc 0 (z₀ - z),
        HasDerivAt (fun w : ℝ ↦ w ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (u ^ m) u := fun u _ ↦
      ((hasDerivAt_pow (m + 1) u).div_const _).congr_deriv (by push_cast; field_simp [hm0])
    have hneg : (∫ u in (0 : ℝ)..(z - z₀), |u| ^ m) = - ∫ u in (0 : ℝ)..(z₀ - z), u ^ m := by
      have h1 := intervalIntegral.integral_comp_neg (fun u : ℝ ↦ |u| ^ m) (a := z₀ - z) (b := 0)
      simp only [neg_zero, neg_sub, abs_neg] at h1
      rw [← h1, intervalIntegral.integral_symm, neg_inj]
      exact intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le (sub_nonneg.mpr hle)] at hu
        exact congrArg (· ^ m) (abs_of_nonneg hu.1)
    rw [hneg, abs_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd'
        ((continuous_pow m).intervalIntegrable 0 (z₀ - z)),
      zero_pow (Nat.succ_ne_zero m), zero_div, sub_zero,
      abs_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hle) _) (Nat.cast_nonneg _)),
      show |z - z₀| = z₀ - z from by
        rw [← abs_neg, neg_sub]; exact abs_of_nonneg (sub_nonneg.mpr hle)]

private lemma taylorWithinEval_uIcc_eq_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E) (hh : ContDiff ℝ ∞ h) (m : ℕ) {z₀ z : ℝ} (hne : z₀ ≠ z) :
    taylorWithinEval h m (Set.uIcc z₀ z) z₀ z = taylorWithinEval h m Set.univ z₀ z := by
  induction m with
  | zero => simp [taylor_within_zero_eval]
  | succ m ih =>
    rw [taylorWithinEval_succ, taylorWithinEval_succ, ih, iteratedDerivWithin_univ,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
        (hh.contDiffAt.of_le (by simp)) Set.left_mem_uIcc]

private lemma taylor_rem_norm_le {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (m : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ x : ℝ, ‖iteratedDeriv (m + 1) (deriv ψ) x‖ ≤ B) (z₀ z : ℝ) :
    ‖deriv ψ z - taylorWithinEval (deriv ψ) m Set.univ z₀ z‖ ≤
      (B / (Nat.factorial (m + 1) : ℝ)) * |z - z₀| ^ (m + 1) := by
  rcases eq_or_ne z₀ z with rfl | hne
  · simp [taylorWithinEval_self]
  have hd_smooth : ContDiff ℝ ∞ (deriv ψ) :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.comp (ContDiff.fderiv_right hψ (by simp))
  have hrem := taylor_integral_remainder (f := deriv ψ) (x := z) (x₀ := z₀) (n := m)
    ((hd_smooth.of_le (by simp)).contDiffOn)
  rw [← taylorWithinEval_uIcc_eq_univ (deriv ψ) hd_smooth m hne, hrem]
  have hnorm_le : ‖∫ t in z₀..z, ((z - t) ^ m / (m.factorial : ℝ)) •
      iteratedDerivWithin (m + 1) (deriv ψ) (Set.uIcc z₀ z) t‖ ≤
      |∫ t in z₀..z, ‖((z - t) ^ m / (m.factorial : ℝ)) •
        iteratedDerivWithin (m + 1) (deriv ψ) (Set.uIcc z₀ z) t‖| :=
    intervalIntegral.norm_integral_le_abs_integral_norm
  have hpt : ∀ t ∈ Set.uIcc z₀ z,
      ‖((z - t) ^ m / (m.factorial : ℝ)) •
        iteratedDerivWithin (m + 1) (deriv ψ) (Set.uIcc z₀ z) t‖ ≤
        (B / (m.factorial : ℝ)) * |z - t| ^ m := fun t ht ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
      Nat.abs_cast, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
        (hd_smooth.contDiffAt.of_le (by simp)) ht]
    calc
      (|z - t| ^ m / (m.factorial : ℝ)) * ‖iteratedDeriv (m + 1) (deriv ψ) t‖
        ≤ (|z - t| ^ m / (m.factorial : ℝ)) * B :=
          mul_le_mul_of_nonneg_left (hbound t) (div_nonneg (pow_nonneg (abs_nonneg _) m)
            (Nat.cast_nonneg _))
      _ = (B / (m.factorial : ℝ)) * |z - t| ^ m := by ring
  have hint_g : IntervalIntegrable (fun t : ℝ ↦ (B / (m.factorial : ℝ)) * |z - t| ^ m)
      volume z₀ z :=
    (continuous_const.mul ((continuous_const.sub continuous_id).abs.pow m)).intervalIntegrable
      z₀ z
  have hint_f : IntervalIntegrable (fun t : ℝ ↦
      ‖((z - t) ^ m / (m.factorial : ℝ)) •
        iteratedDerivWithin (m + 1) (deriv ψ) (Set.uIcc z₀ z) t‖) volume z₀ z := by
    have heq : Set.EqOn
        (fun t : ℝ ↦ (|z - t| ^ m / (m.factorial : ℝ)) * ‖iteratedDeriv (m + 1) (deriv ψ) t‖)
        (fun t : ℝ ↦ ‖((z - t) ^ m / (m.factorial : ℝ)) •
          iteratedDerivWithin (m + 1) (deriv ψ) (Set.uIcc z₀ z) t‖)
        (Set.uIcc z₀ z) := fun t ht ↦ by
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
          (hd_smooth.contDiffAt.of_le (by simp)) ht]
    have hint_cont : IntervalIntegrable (fun t : ℝ ↦
        (|z - t| ^ m / (m.factorial : ℝ)) * ‖iteratedDeriv (m + 1) (deriv ψ) t‖) volume z₀ z :=
      ((((continuous_const.sub continuous_id).abs.pow m).div_const _).mul
        (hd_smooth.continuous_iteratedDeriv (m + 1) (by simp)).norm).intervalIntegrable z₀ z
    exact hint_cont.congr (heq.mono Set.uIoc_subset_uIcc)
  have habs_int : |∫ t in z₀..z, ‖((z - t) ^ m / (m.factorial : ℝ)) •
      iteratedDerivWithin (m + 1) (deriv ψ) (Set.uIcc z₀ z) t‖| ≤
      (B / (Nat.factorial (m + 1) : ℝ)) * |z - z₀| ^ (m + 1) := by
    rcases le_total z₀ z with hle | hle
    · rw [abs_of_nonneg (intervalIntegral.integral_nonneg_of_forall hle fun _ ↦ norm_nonneg _)]
      calc
        ∫ t in z₀..z, ‖((z - t) ^ m / (m.factorial : ℝ)) •
            iteratedDerivWithin (m + 1) (deriv ψ) (Set.uIcc z₀ z) t‖
          ≤ ∫ t in z₀..z, (B / (m.factorial : ℝ)) * |z - t| ^ m :=
            intervalIntegral.integral_mono_on hle hint_f hint_g fun x hx ↦
              hpt x (by rwa [Set.uIcc_of_le hle])
        _ = (B / (m.factorial : ℝ)) * (∫ t in z₀..z, |z - t| ^ m) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (B / (m.factorial : ℝ)) * |∫ t in z₀..z, |z - t| ^ m| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg hB (Nat.cast_nonneg _))
        _ = (B / (Nat.factorial (m + 1) : ℝ)) * |z - z₀| ^ (m + 1) := by
            rw [intervalIntegral_abs_sub_pow_eq, Nat.factorial_succ, Nat.cast_mul]; ring
    · rw [intervalIntegral.integral_symm, abs_neg,
        abs_of_nonneg (intervalIntegral.integral_nonneg_of_forall hle fun _ ↦ norm_nonneg _)]
      calc
        ∫ t in z..z₀, ‖((z - t) ^ m / (m.factorial : ℝ)) •
            iteratedDerivWithin (m + 1) (deriv ψ) (Set.uIcc z₀ z) t‖
          ≤ ∫ t in z..z₀, (B / (m.factorial : ℝ)) * |z - t| ^ m :=
            intervalIntegral.integral_mono_on hle hint_f.symm hint_g.symm fun x hx ↦
              hpt x (by rwa [Set.uIcc_comm, Set.uIcc_of_le hle])
        _ = (B / (m.factorial : ℝ)) * (∫ t in z..z₀, |z - t| ^ m) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (B / (m.factorial : ℝ)) * |∫ t in z..z₀, |z - t| ^ m| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg hB (Nat.cast_nonneg _))
        _ = (B / (Nat.factorial (m + 1) : ℝ)) * |z - z₀| ^ (m + 1) := by
            rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral_abs_sub_pow_eq,
              Nat.factorial_succ, Nat.cast_mul]; ring
  exact hnorm_le.trans habs_int

private lemma ofReal_lt_inv_of_pos_infinitesimal {ρ : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) (c : ℝ) :
    ofReal (d := 1) c < ρ⁻¹ := by
  obtain ⟨N, hN⟩ := exists_nat_gt |c|
  have hN_pos : 0 < N := by
    have h0 : (0 : ℝ) ≤ |c| := abs_nonneg c
    exact_mod_cast (h0.trans_lt hN)
  have hρ_lt : ρ < (N : NonstdReal 1)⁻¹ := by
    simpa [abs_of_pos hρ0] using hρ N hN_pos
  have hinv := inv_strictAnti₀ hρ0 hρ_lt
  rw [inv_inv] at hinv
  have hc_lt : ofReal (d := 1) c < (N : NonstdReal 1) := by
    rw [ofReal_apply]
    change ((fun _ : TestSpace 1 ↦ c : TestSpace 1 → ℝ) : NonstdReal 1) <
      ((fun _ : TestSpace 1 ↦ (N : ℝ) : TestSpace 1 → ℝ) : NonstdReal 1)
    exact Filter.Germ.coe_lt.mpr (Filter.Eventually.of_forall fun _ ↦ (le_abs_self c).trans_lt hN)
  exact hc_lt.trans hinv

/-- **Taylor Remainder Growth Estimate** (`main.tex:2232-2243`):
if $u_0, v, A \in \mathcal{M}_\rho({}^*\mathbb{R})$ and $\Theta \in \bigcap_{m=0}^\infty
\overline{S}_m$ (with $\rho > 0$ infinitesimal), then there exists $K \in \mathbb{N}$
(independent of $m, t, \tau$) such that $|R_m(\tau)| < \rho^{(m : \mathbb{Z}) - K}$ for every
$m \in \mathbb{N}$, $t \in \mathbb{R}$, and $\tau \in \mathcal{D}(\mathbb{R})$. -/
theorem hopfTaylorRemainder_abs_lt_zpow {ρ u₀ v : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1)
    (hu₀ : u₀ ∈ rhoModerateReal ρ) (hv : v ∈ rhoModerateReal ρ)
    {Θ : NonstdSchwartz 1} (hΘ : Θ ∈ ⋂ m : ℕ, hopfInternalMomentSet ρ m)
    (hA : hopfAmplitude ρ u₀ v Θ ∈ rhoModerateReal ρ) :
    ∃ K : ℕ, ∀ (m : ℕ) (t : ℝ) (τ : TestSpace 1),
      nonstdAbs (hopfTaylorRemainder ρ u₀ v (ofReal (d := 1) t) Θ τ m) <
        ρ ^ ((m : ℤ) - (K : ℤ)) := by
  rw [mem_rhoModerateReal_iff] at hu₀ hv hA
  obtain ⟨k₁, hk₁⟩ := hu₀
  obtain ⟨k₂, hk₂⟩ := hv
  obtain ⟨kA, hkA⟩ := hA
  have hρ1 : ρ ≤ 1 := by simpa [abs_of_pos hρ0] using (hρ 1 zero_lt_one).le
  let K : ℕ := max k₁ k₂ + 2 * kA + 3
  refine ⟨K, fun m t τ ↦ ?_⟩
  obtain ⟨B, hB, hbound⟩ := testSpace_deriv_iteratedDeriv_bound τ m
  let C : ℝ := B / (Nat.factorial (m + 1) : ℝ)
  have hC : 0 ≤ C := div_nonneg hB (Nat.cast_nonneg _)
  have hC_lt : ofReal (d := 1) C < ρ⁻¹ := ofReal_lt_inv_of_pos_infinitesimal hρ0 hρ C
  have hΘm1 : Θ ∈ hopfInternalMomentSet ρ (m + 1) := Set.mem_iInter.mp hΘ (m + 1)
  have hm1_abs := nonstdAbsMoment_lt_inv_of_mem_hopfInternalMomentSet hρ0 hρ hΘm1 le_rfl
  have hm1_sq := nonstdAbsSqMoment_lt_inv_of_mem_hopfInternalMomentSet hρ0 hρ hΘm1 le_rfl
  have hvu : |v - u₀| ≤ 2 * (ρ ^ max k₁ k₂)⁻¹ := by
    have h1 : |u₀| ≤ (ρ ^ max k₁ k₂)⁻¹ :=
      hk₁.trans (inv_anti₀ (pow_pos hρ0 _) (pow_le_pow_of_le_one hρ0.le hρ1 (le_max_left k₁ k₂)))
    have h2 : |v| ≤ (ρ ^ max k₁ k₂)⁻¹ :=
      hk₂.trans (inv_anti₀ (pow_pos hρ0 _) (pow_le_pow_of_le_one hρ0.le hρ1 (le_max_right k₁ k₂)))
    calc
      |v - u₀| ≤ |v| + |u₀| := abs_sub v u₀
      _ ≤ (ρ ^ max k₁ k₂)⁻¹ + (ρ ^ max k₁ k₂)⁻¹ := add_le_add h2 h1
      _ = 2 * (ρ ^ max k₁ k₂)⁻¹ := by ring
  let A := hopfAmplitude ρ u₀ v Θ
  have hterm1 : |v - u₀| * |A| * nonstdAbsMoment (m + 1) Θ <
      2 * (ρ ^ (max k₁ k₂ + kA + 1))⁻¹ := by
    have hpow : (ρ ^ max k₁ k₂)⁻¹ * (ρ ^ kA)⁻¹ * ρ⁻¹ = (ρ ^ (max k₁ k₂ + kA + 1))⁻¹ := by
      rw [pow_add, pow_add, pow_one, mul_inv, mul_inv]
    rw [← hpow]
    have h12 : |v - u₀| * |A| ≤ 2 * ((ρ ^ max k₁ k₂)⁻¹ * (ρ ^ kA)⁻¹) := by
      calc
        |v - u₀| * |A| ≤ (2 * (ρ ^ max k₁ k₂)⁻¹) * (ρ ^ kA)⁻¹ :=
          mul_le_mul hvu hkA (abs_nonneg _) (by positivity)
        _ = 2 * ((ρ ^ max k₁ k₂)⁻¹ * (ρ ^ kA)⁻¹) := by ring
    by_cases hzero : |v - u₀| * |A| = 0
    · rw [hzero, zero_mul]
      have hpos : (0 : NonstdReal 1) < (ρ ^ max k₁ k₂)⁻¹ * (ρ ^ kA)⁻¹ * ρ⁻¹ := by positivity
      linarith
    · have h12_pos' : 0 < |v - u₀| * |A| :=
        lt_of_le_of_ne (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Ne.symm hzero)
      calc
        |v - u₀| * |A| * nonstdAbsMoment (m + 1) Θ
          < |v - u₀| * |A| * ρ⁻¹ := mul_lt_mul_of_pos_left hm1_abs h12_pos'
        _ ≤ (2 * ((ρ ^ max k₁ k₂)⁻¹ * (ρ ^ kA)⁻¹)) * ρ⁻¹ :=
            mul_le_mul_of_nonneg_right h12 (inv_nonneg.mpr hρ0.le)
        _ = 2 * ((ρ ^ max k₁ k₂)⁻¹ * (ρ ^ kA)⁻¹ * ρ⁻¹) := by ring
  have hterm2 : |A ^ 2 / (2 * ρ)| * nonstdAbsSqMoment (m + 1) Θ <
      (ρ ^ (2 * kA + 2))⁻¹ := by
    have hA2 : |A ^ 2 / (2 * ρ)| ≤ (ρ ^ (2 * kA + 1))⁻¹ := by
      rw [abs_div, abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : NonstdReal 1) < 2),
        abs_of_pos hρ0]
      have hhalf : (2 : NonstdReal 1)⁻¹ ≤ 1 := by norm_num
      calc
        |A| ^ 2 / (2 * ρ) = (2 : NonstdReal 1)⁻¹ * (|A| ^ 2 * ρ⁻¹) := by
          rw [div_eq_mul_inv, mul_inv]; ring
        _ ≤ 1 * (((ρ ^ kA)⁻¹) ^ 2 * ρ⁻¹) :=
          mul_le_mul hhalf (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) hkA 2) (inv_nonneg.mpr hρ0.le))
            (by positivity) zero_le_one
        _ = (ρ ^ (2 * kA + 1))⁻¹ := by
            rw [one_mul, inv_pow, ← pow_mul, mul_comm kA 2, pow_add, pow_one, mul_inv]
    by_cases hzero : |A ^ 2 / (2 * ρ)| = 0
    · rw [hzero, zero_mul]
      exact inv_pos.mpr (pow_pos hρ0 _)
    · calc
        |A ^ 2 / (2 * ρ)| * nonstdAbsSqMoment (m + 1) Θ
          < |A ^ 2 / (2 * ρ)| * ρ⁻¹ :=
            mul_lt_mul_of_pos_left hm1_sq (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hzero))
        _ ≤ (ρ ^ (2 * kA + 1))⁻¹ * ρ⁻¹ :=
            mul_le_mul_of_nonneg_right hA2 (inv_nonneg.mpr hρ0.le)
        _ = (ρ ^ (2 * kA + 2))⁻¹ := by
            rw [← mul_inv, ← pow_succ]
  have hsum_bound :
      |v - u₀| * |A| * nonstdAbsMoment (m + 1) Θ +
        |A ^ 2 / (2 * ρ)| * nonstdAbsSqMoment (m + 1) Θ <
      3 * (ρ ^ (max k₁ k₂ + 2 * kA + 2))⁻¹ := by
    have hle1 : (ρ ^ (max k₁ k₂ + kA + 1))⁻¹ ≤ (ρ ^ (max k₁ k₂ + 2 * kA + 2))⁻¹ :=
      inv_anti₀ (pow_pos hρ0 _) (pow_le_pow_of_le_one hρ0.le hρ1 (by omega))
    have hle2 : (ρ ^ (2 * kA + 2))⁻¹ ≤ (ρ ^ (max k₁ k₂ + 2 * kA + 2))⁻¹ :=
      inv_anti₀ (pow_pos hρ0 _) (pow_le_pow_of_le_one hρ0.le hρ1 (by omega))
    linarith
  have hlt_3 : (3 : NonstdReal 1) < ρ⁻¹ := ofReal_lt_inv_of_pos_infinitesimal hρ0 hρ 3
  have hfull_bound :
      ρ ^ (m + 1) * ofReal (d := 1) C *
        (|v - u₀| * |A| * nonstdAbsMoment (m + 1) Θ +
          |A ^ 2 / (2 * ρ)| * nonstdAbsSqMoment (m + 1) Θ) <
      ρ ^ ((m : ℤ) - (K : ℤ)) := by
    have hm_pos : 0 < ρ ^ (m + 1) := pow_pos hρ0 _
    have hc_pos : 0 < ρ⁻¹ := inv_pos.mpr hρ0
    have hsum_nonneg : 0 ≤ |v - u₀| * |A| * nonstdAbsMoment (m + 1) Θ +
        |A ^ 2 / (2 * ρ)| * nonstdAbsSqMoment (m + 1) Θ := by
      have hm1_nn : 0 ≤ nonstdAbsMoment (m + 1) Θ := by
        induction Θ using Filter.Germ.inductionOn with | h Θ_φ =>
        rw [nonstdAbsMoment_coe, Filter.Germ.coe_nonneg]
        exact Filter.Eventually.of_forall fun φ ↦ integral_nonneg fun _ ↦ norm_nonneg _
      have hm2_nn : 0 ≤ nonstdAbsSqMoment (m + 1) Θ := by
        induction Θ using Filter.Germ.inductionOn with | h Θ_φ =>
        rw [nonstdAbsSqMoment_coe, Filter.Germ.coe_nonneg]
        exact Filter.Eventually.of_forall fun φ ↦ integral_nonneg fun _ ↦ norm_nonneg _
      positivity
    have hinner : ofReal (d := 1) C *
        (|v - u₀| * |A| * nonstdAbsMoment (m + 1) Θ +
          |A ^ 2 / (2 * ρ)| * nonstdAbsSqMoment (m + 1) Θ) <
        ρ⁻¹ * (ρ⁻¹ * (ρ ^ (max k₁ k₂ + 2 * kA + 2))⁻¹) := by
      calc
        ofReal (d := 1) C *
            (|v - u₀| * |A| * nonstdAbsMoment (m + 1) Θ +
              |A ^ 2 / (2 * ρ)| * nonstdAbsSqMoment (m + 1) Θ)
          ≤ ρ⁻¹ * (|v - u₀| * |A| * nonstdAbsMoment (m + 1) Θ +
              |A ^ 2 / (2 * ρ)| * nonstdAbsSqMoment (m + 1) Θ) :=
            mul_le_mul_of_nonneg_right hC_lt.le hsum_nonneg
        _ < ρ⁻¹ * (3 * (ρ ^ (max k₁ k₂ + 2 * kA + 2))⁻¹) :=
            mul_lt_mul_of_pos_left hsum_bound hc_pos
        _ = (3 : NonstdReal 1) * (ρ⁻¹ * (ρ ^ (max k₁ k₂ + 2 * kA + 2))⁻¹) := by ring
        _ < ρ⁻¹ * (ρ⁻¹ * (ρ ^ (max k₁ k₂ + 2 * kA + 2))⁻¹) :=
            mul_lt_mul_of_pos_right hlt_3 (by positivity)
    have hpow_id : ρ ^ (m + 1) * (ρ⁻¹ * (ρ⁻¹ * (ρ ^ (max k₁ k₂ + 2 * kA + 2))⁻¹)) =
        ρ ^ ((m : ℤ) - (K : ℤ)) := by
      have h1 : (ρ⁻¹ * (ρ⁻¹ * (ρ ^ (max k₁ k₂ + 2 * kA + 2))⁻¹)) =
          (ρ ^ (max k₁ k₂ + 2 * kA + 4))⁻¹ := by
        rw [show max k₁ k₂ + 2 * kA + 4 = (max k₁ k₂ + 2 * kA + 2) + 1 + 1 by omega,
          pow_succ, pow_succ, mul_inv, mul_inv]
        ring
      rw [h1, ← zpow_natCast ρ (m + 1), ← zpow_natCast ρ (max k₁ k₂ + 2 * kA + 4), ← zpow_neg,
        ← zpow_add₀ hρ0.ne']
      congr 1
      have hK : K = max k₁ k₂ + 2 * kA + 3 := rfl
      rw [hK]
      push_cast
      ring
    calc
      ρ ^ (m + 1) * ofReal (d := 1) C *
          (|v - u₀| * |A| * nonstdAbsMoment (m + 1) Θ +
            |A ^ 2 / (2 * ρ)| * nonstdAbsSqMoment (m + 1) Θ)
        = ρ ^ (m + 1) * (ofReal (d := 1) C *
            (|v - u₀| * |A| * nonstdAbsMoment (m + 1) Θ +
              |A ^ 2 / (2 * ρ)| * nonstdAbsSqMoment (m + 1) Θ)) := by ring
      _ < ρ ^ (m + 1) * (ρ⁻¹ * (ρ⁻¹ * (ρ ^ (max k₁ k₂ + 2 * kA + 2))⁻¹)) :=
          mul_lt_mul_of_pos_left hinner hm_pos
      _ = ρ ^ ((m : ℤ) - (K : ℤ)) := hpow_id
  have hrem_le :
      nonstdAbs (hopfTaylorRemainder ρ u₀ v (ofReal (d := 1) t) Θ τ m) ≤
      ρ ^ (m + 1) * ofReal (d := 1) C *
        (|v - u₀| * |A| * nonstdAbsMoment (m + 1) Θ +
          |A ^ 2 / (2 * ρ)| * nonstdAbsSqMoment (m + 1) Θ) := by
    rw [hopfTaylorRemainder_def]
    have hΘm := (mem_hopfInternalMomentSet_iff.mp hΘm1).1
    dsimp only [A]
    rw [hopfAmplitude_def]
    induction ρ using Filter.Germ.inductionOn with | h ρ_φ =>
    induction u₀ using Filter.Germ.inductionOn with | h u₀_φ =>
    induction v using Filter.Germ.inductionOn with | h v_φ =>
    induction Θ using Filter.Germ.inductionOn with | h Θ_φ =>
    rw [Filter.Germ.coe_pos] at hρ0
    rw [mem_nonstdHopfMomentSet_coe] at hΘm
    have hA_coe : (2 * (ρ_φ : NonstdReal 1) * ((v_φ : NonstdReal 1) - (u₀_φ : NonstdReal 1)) /
          nonstdSchwartzSqIntegral (Θ_φ : NonstdSchwartz 1)) =
        ((fun φ ↦ 2 * ρ_φ φ * (v_φ φ - u₀_φ φ) /
          ∫ y : ℝ, (schwartzEuclidComplexToReal (Θ_φ φ) y) ^ 2 : TestSpace 1 → ℝ) :
          NonstdReal 1) := by
      rw [nonstdSchwartzSqIntegral_coe]
      refine Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ ?_
      change 2 * ρ_φ φ * (v_φ φ - u₀_φ φ) /
          ∫ x : EuclideanSpace ℝ (Fin 1), (Θ_φ φ x).re ^ 2 = _
      congr 1
      simpa [schwartzEuclidComplexToReal_apply] using
        (integral_euclidOne_eq (fun r : ℝ ↦ (Θ_φ φ (euclidOneEquivReal.symm r)).re ^ 2))
    have ht_coe : ofReal (d := 1) t = ((fun _ : TestSpace 1 ↦ t) : NonstdReal 1) := rfl
    have hC_coe : ofReal (d := 1) C = ((fun _ : TestSpace 1 ↦ C) : NonstdReal 1) := rfl
    rw [ht_coe, hC_coe, nonstdAbsMoment_coe, nonstdAbsSqMoment_coe, hA_coe]
    have hrem_coe :
        Filter.Germ.map₂
          (fun (p : ℝ × ℝ × ℝ × ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) ↦
            let θ := schwartzEuclidComplexToReal g
            let a := 2 * p.1 * (p.2.2.1 - p.2.1) / ∫ y : ℝ, θ y ^ 2
            ∫ y : ℝ, (hopfKernel p.1 p.2.1 p.2.2.1 a θ y : ℂ) *
              (deriv (fun x ↦ τ (euclidOneEquivReal.symm x)) (p.2.2.1 * p.2.2.2 + p.1 * y) -
                taylorWithinEval (deriv fun x ↦ τ (euclidOneEquivReal.symm x)) m Set.univ
                  (p.2.2.1 * p.2.2.2) (p.2.2.1 * p.2.2.2 + p.1 * y)))
          (germMap4 (fun r u w s ↦ (r, u, w, s)) (ρ_φ : NonstdReal 1) (u₀_φ : NonstdReal 1)
            (v_φ : NonstdReal 1) ((fun _ : TestSpace 1 ↦ t) : NonstdReal 1))
          (Θ_φ : NonstdSchwartz 1) =
        ((fun φ ↦
          let θ := schwartzEuclidComplexToReal (Θ_φ φ)
          let a := 2 * ρ_φ φ * (v_φ φ - u₀_φ φ) / ∫ y : ℝ, θ y ^ 2
          ∫ y : ℝ, (hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y : ℂ) *
            (deriv (fun s : ℝ ↦ τ (euclidOneEquivReal.symm s)) (v_φ φ * t + ρ_φ φ * y) -
              taylorWithinEval (deriv fun s : ℝ ↦ τ (euclidOneEquivReal.symm s)) m Set.univ
                (v_φ φ * t) (v_φ φ * t + ρ_φ φ * y)) :
          TestSpace 1 → ℂ) : NonstdComplex 1) := by
      rw [germMap4_coe]
      rfl
    rw [hrem_coe, nonstdAbs_coe]
    change ((fun φ ↦
        ‖let θ := schwartzEuclidComplexToReal (Θ_φ φ)
          let a := 2 * ρ_φ φ * (v_φ φ - u₀_φ φ) / ∫ y : ℝ, θ y ^ 2
          ∫ y : ℝ, (hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y : ℂ) *
            (deriv (fun s : ℝ ↦ τ (euclidOneEquivReal.symm s)) (v_φ φ * t + ρ_φ φ * y) -
              taylorWithinEval (deriv fun s : ℝ ↦ τ (euclidOneEquivReal.symm s)) m Set.univ
                (v_φ φ * t) (v_φ φ * t + ρ_φ φ * y))‖ :
        TestSpace 1 → ℝ) : NonstdReal 1) ≤
      ((fun φ ↦
        let a := 2 * ρ_φ φ * (v_φ φ - u₀_φ φ) /
          ∫ y : ℝ, (schwartzEuclidComplexToReal (Θ_φ φ) y) ^ 2
        ρ_φ φ ^ (m + 1) * C *
          (|v_φ φ - u₀_φ φ| * |a| *
            (∫ x : EuclideanSpace ℝ (Fin 1), ‖Θ_φ φ x * ((x 0 : ℂ) ^ (m + 1))‖) +
           |a ^ 2 / (2 * ρ_φ φ)| *
            (∫ x : EuclideanSpace ℝ (Fin 1), ‖Θ_φ φ x ^ 2 * ((x 0 : ℂ) ^ (m + 1))‖)) :
        TestSpace 1 → ℝ) : NonstdReal 1)
    rw [Filter.Germ.coe_le]
    let ψ : ℝ → ℂ := fun s ↦ τ (euclidOneEquivReal.symm s)
    have hψ : ContDiff ℝ ∞ ψ := τ.contDiff.comp euclidOneEquivReal.symm.contDiff
    filter_upwards [hρ0, hΘm] with φ hr0 hΘφ
    rw [mem_hopfMomentSetEuclid_iff] at hΘφ
    obtain ⟨him, _⟩ := hΘφ
    dsimp only
    set θ := schwartzEuclidComplexToReal (Θ_φ φ)
    set a := 2 * ρ_φ φ * (v_φ φ - u₀_φ φ) / ∫ y : ℝ, θ y ^ 2
    have hmom1 : (∫ x : EuclideanSpace ℝ (Fin 1), ‖Θ_φ φ x * ((x 0 : ℂ) ^ (m + 1))‖) =
        ∫ y : ℝ, |θ y * y ^ (m + 1)| := by
      have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖Θ_φ φ x * ((x 0 : ℂ) ^ (m + 1))‖) =
          fun x ↦ |θ (x 0) * (x 0) ^ (m + 1)| := by
        ext x
        have hre : ((θ (x 0) : ℝ) : ℂ) = Θ_φ φ x := by
          apply Complex.ext
          · simp [θ, schwartzEuclidComplexToReal_apply]
          · simp [him x]
        rw [← hre, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [heq]
      exact integral_euclidOne_eq (fun y : ℝ ↦ |θ y * y ^ (m + 1)|)
    have hmom2 : (∫ x : EuclideanSpace ℝ (Fin 1), ‖Θ_φ φ x ^ 2 * ((x 0 : ℂ) ^ (m + 1))‖) =
        ∫ y : ℝ, |θ y ^ 2 * y ^ (m + 1)| := by
      have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖Θ_φ φ x ^ 2 * ((x 0 : ℂ) ^ (m + 1))‖) =
          fun x ↦ |θ (x 0) ^ 2 * (x 0) ^ (m + 1)| := by
        ext x
        have hre : ((θ (x 0) : ℝ) : ℂ) = Θ_φ φ x := by
          apply Complex.ext
          · simp [θ, schwartzEuclidComplexToReal_apply]
          · simp [him x]
        rw [← hre, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.norm_real, Real.norm_eq_abs]
      rw [heq]
      exact integral_euclidOne_eq (fun y : ℝ ↦ |θ y ^ 2 * y ^ (m + 1)|)
    rw [hmom1, hmom2]
    have hpt_rem : ∀ y : ℝ,
        ‖(hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y : ℂ) *
            (deriv ψ (v_φ φ * t + ρ_φ φ * y) -
              taylorWithinEval (deriv ψ) m Set.univ (v_φ φ * t) (v_φ φ * t + ρ_φ φ * y))‖ ≤
          (ρ_φ φ ^ (m + 1) * C) * |hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y * y ^ (m + 1)| := by
      intro y
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have htay := taylor_rem_norm_le hψ m B hB hbound (v_φ φ * t) (v_φ φ * t + ρ_φ φ * y)
      rw [show v_φ φ * t + ρ_φ φ * y - v_φ φ * t = ρ_φ φ * y by ring,
        abs_mul, mul_pow, abs_of_pos hr0] at htay
      calc
        |hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y| *
            ‖deriv ψ (v_φ φ * t + ρ_φ φ * y) -
              taylorWithinEval (deriv ψ) m Set.univ (v_φ φ * t) (v_φ φ * t + ρ_φ φ * y)‖
          ≤ |hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y| *
              (C * (ρ_φ φ ^ (m + 1) * |y| ^ (m + 1))) :=
            mul_le_mul_of_nonneg_left htay (abs_nonneg _)
        _ = (ρ_φ φ ^ (m + 1) * C) *
            |hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y * y ^ (m + 1)| := by
            rw [abs_mul, abs_pow]; ring
    have hi_kern :
        Integrable (fun y : ℝ ↦ |hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y * y ^ (m + 1)|) := by
      have hi1 : Integrable (fun y : ℝ ↦ |v_φ φ - u₀_φ φ| * |a| * |θ y * y ^ (m + 1)|) :=
        ((θ.integrable_pow_mul (μ := volume) (m + 1)).mono'
          (θ.continuous.mul (continuous_pow (m + 1))).abs.aestronglyMeasurable
          (.of_forall fun y ↦ by
            simp only [Real.norm_eq_abs, abs_abs, Pi.mul_apply, abs_mul, abs_pow, mul_comm,
              le_rfl])).const_mul _
      have hi2 : Integrable (fun y : ℝ ↦ |a ^ 2 / (2 * ρ_φ φ)| * |θ y ^ 2 * y ^ (m + 1)|) :=
        ((θ.integrable_norm_pow_mul_norm_sq (μ := volume) (m + 1)).mono'
          ((θ.continuous.pow 2).mul (continuous_pow (m + 1))).abs.aestronglyMeasurable
          (.of_forall fun y ↦ by
            simp only [Real.norm_eq_abs, abs_abs, Pi.mul_apply, Pi.pow_apply, abs_mul, abs_pow,
              mul_comm, le_rfl])).const_mul _
      refine (hi1.add hi2).mono' ?_ (.of_forall fun y ↦ ?_)
      · have hkf : (fun y : ℝ ↦ |hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y * y ^ (m + 1)|) =
            fun y ↦ |((v_φ φ - u₀_φ φ) * a * θ y - a ^ 2 / (2 * ρ_φ φ) * θ y ^ 2) *
              y ^ (m + 1)| := by
          ext y; rw [hopfKernel_apply]
        rw [hkf]
        exact ((((continuous_const.mul θ.continuous).sub
          (continuous_const.mul (θ.continuous.pow 2))).mul
            (continuous_pow (m + 1))).abs).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_abs, hopfKernel_apply, sub_mul]
        calc
          |((v_φ φ - u₀_φ φ) * a * θ y) * y ^ (m + 1) -
              (a ^ 2 / (2 * ρ_φ φ) * θ y ^ 2) * y ^ (m + 1)|
            ≤ |((v_φ φ - u₀_φ φ) * a * θ y) * y ^ (m + 1)| +
                |(a ^ 2 / (2 * ρ_φ φ) * θ y ^ 2) * y ^ (m + 1)| := abs_sub _ _
          _ = |v_φ φ - u₀_φ φ| * |a| * |θ y * y ^ (m + 1)| +
                |a ^ 2 / (2 * ρ_φ φ)| * |θ y ^ 2 * y ^ (m + 1)| := by
              rw [mul_assoc ((v_φ φ - u₀_φ φ) * a), mul_assoc (a ^ 2 / (2 * ρ_φ φ)),
                abs_mul, abs_mul, abs_mul, abs_mul]
    calc
      ‖∫ y : ℝ, (hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y : ℂ) *
          (deriv ψ (v_φ φ * t + ρ_φ φ * y) -
            taylorWithinEval (deriv ψ) m Set.univ (v_φ φ * t) (v_φ φ * t + ρ_φ φ * y))‖
        ≤ ∫ y : ℝ, ‖(hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y : ℂ) *
            (deriv ψ (v_φ φ * t + ρ_φ φ * y) -
              taylorWithinEval (deriv ψ) m Set.univ (v_φ φ * t) (v_φ φ * t + ρ_φ φ * y))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, (ρ_φ φ ^ (m + 1) * C) *
            |hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y * y ^ (m + 1)| := by
          have hi_norm : Integrable (fun y : ℝ ↦
              ‖(hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y : ℂ) *
                (deriv ψ (v_φ φ * t + ρ_φ φ * y) -
                  taylorWithinEval (deriv ψ) m Set.univ (v_φ φ * t)
                    (v_φ φ * t + ρ_φ φ * y))‖) := by
            refine (hi_kern.const_mul (ρ_φ φ ^ (m + 1) * C)).mono' ?_ (.of_forall fun y ↦ ?_)
            · have hd_cont : Continuous (deriv ψ) :=
                ((contDiff_infty_iff_fderiv.mp hψ).2.clm_apply contDiff_const).continuous
              have htay_cont : Continuous (fun y : ℝ ↦
                  taylorWithinEval (deriv ψ) m Set.univ (v_φ φ * t)
                    (v_φ φ * t + ρ_φ φ * y)) := by
                have htay_fin (d : ℕ) (y : ℝ) :
                    taylorWithinEval (deriv ψ) d Set.univ (v_φ φ * t) (v_φ φ * t + ρ_φ φ * y) =
                      ∑ n ∈ Finset.range (d + 1),
                        (((n.factorial : ℝ)⁻¹ * (ρ_φ φ * y) ^ n) •
                          iteratedDeriv n (deriv ψ) (v_φ φ * t)) := by
                  induction d with
                  | zero => simp [taylor_within_zero_eval]
                  | succ k ih =>
                    rw [taylorWithinEval_succ, Finset.sum_range_succ, ih, iteratedDerivWithin_univ]
                    congr 1
                    rw [show v_φ φ * t + ρ_φ φ * y - v_φ φ * t = ρ_φ φ * y by ring,
                      Nat.factorial_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : ℝ), mul_inv]
                    congr 1
                    rw [Nat.cast_add, Nat.cast_one, mul_inv, mul_comm ((k.factorial : ℝ))⁻¹]
                have hsum : (fun y : ℝ ↦ taylorWithinEval (deriv ψ) m Set.univ (v_φ φ * t)
                      (v_φ φ * t + ρ_φ φ * y)) = fun y ↦ ∑ n ∈ Finset.range (m + 1),
                      (((n.factorial : ℝ)⁻¹ * (ρ_φ φ * y) ^ n) •
                        iteratedDeriv n (deriv ψ) (v_φ φ * t)) :=
                  funext (htay_fin m)
                rw [hsum]
                have hsum_cont : ∀ S : Finset ℕ, Continuous (fun y : ℝ ↦ ∑ n ∈ S,
                    (((n.factorial : ℝ)⁻¹ * (ρ_φ φ * y) ^ n) •
                      iteratedDeriv n (deriv ψ) (v_φ φ * t))) := by
                  intro S
                  induction S using Finset.induction_on with
                  | empty => simpa using continuous_const
                  | insert k S hk ih =>
                    simp_rw [Finset.sum_insert hk]
                    exact ((continuous_const.mul ((continuous_const.mul continuous_id).pow k)).smul
                      continuous_const).add ih
                exact hsum_cont _
              have hk_cont : Continuous (fun y : ℝ ↦
                  (hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y : ℂ)) := by
                have heq : (fun y : ℝ ↦ hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y) =
                    fun y ↦ (v_φ φ - u₀_φ φ) * a * θ y - a ^ 2 / (2 * ρ_φ φ) * θ y ^ 2 := by
                  ext y; rw [hopfKernel_apply]
                exact Complex.continuous_ofReal.comp (by
                  change Continuous (fun y : ℝ ↦ hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y)
                  rw [heq]; exact (continuous_const.mul θ.continuous).sub
                    (continuous_const.mul (θ.continuous.pow 2)))
              exact (hk_cont.mul ((hd_cont.comp (continuous_const.add
                (continuous_const.mul continuous_id))).sub htay_cont)).norm.aestronglyMeasurable
            · rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
              exact hpt_rem y
          exact integral_mono hi_norm (hi_kern.const_mul _) hpt_rem
      _ = (ρ_φ φ ^ (m + 1) * C) *
            (∫ y : ℝ, |hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y * y ^ (m + 1)|) :=
          integral_const_mul _ _
      _ ≤ (ρ_φ φ ^ (m + 1) * C) *
            (|v_φ φ - u₀_φ φ| * |a| * (∫ y : ℝ, |θ y * y ^ (m + 1)|) +
              |a ^ 2 / (2 * ρ_φ φ)| * (∫ y : ℝ, |θ y ^ 2 * y ^ (m + 1)|)) :=
          mul_le_mul_of_nonneg_left
            (real_integral_hopfKernel_abs_mul_pow (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ (m + 1))
            (mul_nonneg (pow_nonneg hr0.le _) hC)
  exact hrem_le.trans_lt hfull_bound

/-- **Weak $\rho$-Order Residual Bound** (`main.tex:2244-2247`, `2069-2075`):
for every $\tau \in \mathcal{D}(\mathbb{R})$, $t \in \mathbb{R}$, and $n \in \mathbb{N}$,
$$
\left| \int_{\mathbb{R}} \left[u_t(x, t) + u(x, t) u_x(x, t)\right] \tau(x)\,dx \right| < \rho^n.
$$
-/
theorem hopfWave_residual_pairing_abs_lt_pow {ρ u₀ v : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1)
    (hu₀ : u₀ ∈ rhoModerateReal ρ) (hv : v ∈ rhoModerateReal ρ)
    {Θ : NonstdSchwartz 1} (hΘ : Θ ∈ ⋂ m : ℕ, hopfInternalMomentSet ρ m)
    (hA : hopfAmplitude ρ u₀ v Θ ∈ rhoModerateReal ρ) :
    ∀ (τ : TestSpace 1) (t : ℝ) (n : ℕ),
      nonstdAbs (nonstdIntegralTop
        (hopfResidual ρ u₀ v (ofReal (d := 1) t) Θ * ofSmoothMap (TestSpace.toSmoothMap τ))) <
        ρ ^ n := by
  obtain ⟨K, hK⟩ := hopfTaylorRemainder_abs_lt_zpow hρ0 hρ hu₀ hv hΘ hA
  intro τ t n
  have hΘ_nk : Θ ∈ hopfInternalMomentSet ρ (n + K) := Set.mem_iInter.mp hΘ (n + K)
  rw [hopf_taylor_remainder_identity hρ0 hΘ_nk t τ]
  have hrem := hK (n + K) t τ
  rwa [Nat.cast_add, add_sub_cancel_right, zpow_natCast] at hrem

/-- **Delta-Like Weak Solution of Hopf's Equation** (`main.tex:2244-2247`, `2069-2075`):
for $u_0, v, A \in \mathcal{M}_\rho({}^*\mathbb{R})$ and
$\Theta \in \bigcap_{m=0}^\infty \overline{S}_m$, the delta-like wave
$u(x, t) = u_0 + \frac{A}{\rho}\Theta\bigl(\frac{x - vt}{\rho}\bigr)$ satisfies
$u_t(\cdot, t) + u(\cdot, t) u_x(\cdot, t) \overset{\rho}{\simeq} 0$ (and hence also
$u_t(\cdot, t) + u(\cdot, t) u_x(\cdot, t) \approxeq 0$) for every $t \in \mathbb{R}$. -/
theorem hopfWave_satisfies_weak_hopf_eq {ρ u₀ v : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1)
    (hu₀ : u₀ ∈ rhoModerateReal ρ) (hv : v ∈ rhoModerateReal ρ)
    {Θ : NonstdSchwartz 1} (hΘ : Θ ∈ ⋂ m : ℕ, hopfInternalMomentSet ρ m)
    (hA : hopfAmplitude ρ u₀ v Θ ∈ rhoModerateReal ρ) (t : ℝ) :
    nonstdDistRhoEqSmooth ρ (hopfResidual ρ u₀ v (ofReal (d := 1) t) Θ) 0 ∧
      nonstdDistWeakEqSmooth (hopfResidual ρ u₀ v (ofReal (d := 1) t) Θ) 0 := by
  have hrho : nonstdDistRhoEqSmooth ρ (hopfResidual ρ u₀ v (ofReal (d := 1) t) Θ) 0 := by
    rw [nonstdDistRhoEqSmooth_iff]
    intro τ
    rw [nonstdRhoEqComplex_iff, zero_mul, nonstdIntegralTop_zero, sub_zero, mem_rhoNullComplex_iff]
    exact fun n ↦ hopfWave_residual_pairing_abs_lt_pow hρ0 hρ hu₀ hv hΘ hA τ t n
  exact ⟨hrho, nonstdDistRhoEqSmooth_imp_nonstdDistWeakEqSmooth hρ0 hρ hrho⟩

end Papers.arxiv_0809_4322
