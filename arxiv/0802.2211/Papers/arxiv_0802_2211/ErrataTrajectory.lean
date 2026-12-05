module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Bambusi, A. Carati, T. Penati, "Boundary
   effects on the dynamics of chains of coupled oscillators", arXiv:0802.2211,
   https://arxiv.org/abs/0802.2211, DOI: https://doi.org/10.1088/0951-7715/22/4/013. Original
   paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0802_2211.ErrataNormalForm
public import Papers.arxiv_0802_2211.ErrataTrajectoryDecomposition

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Trajectory Counterexamples at `s = 2` for Lemma `4.2` and Theorem `2.2`

This module proves genuine trajectory counterexamples at `s = 2` on the unique exact `hamTotal`
trajectory with odd analytic datum `φ₀ = phiZeroDatumUnit 2 1` (`‖φ₀‖ = 1`):

* `Papers.«arxiv-0802.2211».erratum_lemma_4_2_s2_trajectory_blowup`: on the exact `hamTotal`
  trajectory at `s = 2`, the Lemma `4.2` (`\label{psi1}`) second-order residual `dbcZ2NF` diverges
  (`‖dbcZ2NF 1 y z ψa (π/2)‖_{2,0} → ∞` as `N → ∞`), and no `O(μ)` modification of `z₁` yields a
  bounded `z₂` in `H^{2,0}`.
* `Papers.«arxiv-0802.2211».erratum_theorem_2_2_s2_b14_trajectory_counterexample`: for `s = 2` and
  `b = 1 / 4 ≤ s - 3 / 2`, on the unique exact `hamTotal` trajectory `z`, the first-order error
  `z₁(t) = μ⁻² (z(t) - μ z^a(t))` satisfies `‖z₁(π/2) - dbcZ10(π/2)‖_{2,0} / μ^{3/4} → ∞` as
  `N → ∞`, driven by the `O(μ^{1/2})` dispersive normal-form mismatch across high odd modes
  `(N + 1) / 4 ≤ m ≤ (N + 1) / 2`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real NNReal RealInnerProductSpace ContDiff

namespace Papers.arxiv_0802_2211

private lemma odd_band_card_lower_bound (N : ℕ) (hN : 31 ≤ N) :
    let S : Finset (LatticeIdx N) :=
      Finset.univ.filter fun m : LatticeIdx N ↦
        Odd m.1 ∧ (N : ℤ) + 1 ≤ 4 * m.1 ∧ 2 * m.1 ≤ (N : ℤ) + 1
    N + 1 ≤ 16 * S.card := by
  intro S
  let lo : ℕ := (N + 1 + 7) / 8
  let hi : ℕ := (N + 1 - 2) / 4
  let I : Finset ℕ := Finset.Icc lo hi
  let g : ℕ → LatticeIdx N := fun j ↦
    if hj : 2 * j + 1 ≤ N then ⟨2 * (j : ℤ) + 1, by omega⟩ else ⟨1, by omega⟩
  have hg_mem : ∀ j ∈ I, g j ∈ S := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    have hj_le : 2 * j + 1 ≤ N := by dsimp [lo, hi] at hj; omega
    have hj_low : (N : ℤ) + 1 ≤ 4 * (2 * (j : ℤ) + 1) := by dsimp [lo, hi] at hj; omega
    have hj_hi : 2 * (2 * (j : ℤ) + 1) ≤ (N : ℤ) + 1 := by dsimp [lo, hi] at hj; omega
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, g, hj_le, ↓reduceDIte]
    exact ⟨⟨j, rfl⟩, hj_low, hj_hi⟩
  have hg_inj : ∀ j₁ ∈ I, ∀ j₂ ∈ I, g j₁ = g j₂ → j₁ = j₂ := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    rw [Finset.mem_Icc] at hj₁ hj₂
    have h1 : 2 * j₁ + 1 ≤ N := by dsimp [lo, hi] at hj₁; omega
    have h2 : 2 * j₂ + 1 ≤ N := by dsimp [lo, hi] at hj₂; omega
    have hv := congrArg LatticeIdx.val heq
    simp only [g, h1, h2, ↓reduceDIte, LatticeIdx.val_mk] at hv
    omega
  have hcard : I.card ≤ S.card := Finset.card_le_card_of_injOn g hg_mem hg_inj
  have hI_card : N + 1 ≤ 16 * I.card := by
    rw [Nat.card_Icc]
    dsimp [lo, hi]
    omega
  exact hI_card.trans (Nat.mul_le_mul_left 16 hcard)

private lemma sin_pi_div_eight_pos : 0 < Real.sin (Real.pi / 8) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private lemma mode_band_freq_bounds (N : ℕ) {m : LatticeIdx N}
    (hm_low : (N : ℤ) + 1 ≤ 4 * m.1) (hm_hi : 2 * m.1 ≤ (N : ℤ) + 1) :
    let a : ℝ := 1 / 100
    let ωm := modeFreq N a m.1
    let ω1 := modeFreq N a 1
    1 ≤ ωm ∧ ωm ≤ 11 / 10 ∧
    1 ≤ ω1 ∧ ω1 ≤ 11 / 10 ∧
    ω1 - 1 ≤ latticeSpacing N ^ 2 ∧
    (1 / 60 : ℝ) * Real.sin (Real.pi / 8) ^ 2 ≤ ωm - 1 ∧
    (1 / 2 : ℝ) ≤ Real.sin (ωm * (Real.pi / 2)) := by
  intro a ωm ω1
  have hωm_ge : 1 ≤ ωm := one_le_modeFreq N (by norm_num) m.1
  have hω1_ge : 1 ≤ ω1 := one_le_modeFreq N (by norm_num) 1
  have hle_11_10 : ∀ k : ℤ, modeFreq N a k ≤ 11 / 10 := fun k ↦ by
    calc modeFreq N a k ≤ Real.sqrt (1 + 4 * a) := modeFreq_le_sqrt N (by norm_num) k
      _ ≤ 11 / 10 := by rw [Real.sqrt_le_iff]; constructor <;> [norm_num; (dsimp [a]; norm_num)]
  have hωm_le : ωm ≤ 11 / 10 := hle_11_10 m.1
  have hω1_le : ω1 ≤ 11 / 10 := hle_11_10 1
  have hω1_sub : ω1 - 1 ≤ latticeSpacing N ^ 2 := by
    have hsq : ω1 ^ 2 = 1 + 4 * a * Real.sin ((1 : ℝ) * Real.pi / (2 * N + 2)) ^ 2 := by
      dsimp only [ω1]
      rw [modeFreq_def, Real.sq_sqrt (by positivity)]
      ring
    have hsin : |Real.sin ((1 : ℝ) * Real.pi / (2 * N + 2))| ≤ latticeSpacing N := by
      have hab : |Real.sin ((1 : ℝ) * Real.pi / (2 * N + 2))| ≤
          |(1 : ℝ) * Real.pi / (2 * N + 2)| := Real.abs_sin_le_abs
      have harg : |(1 : ℝ) * Real.pi / (2 * N + 2)| = latticeSpacing N / 2 := by
        rw [latticeSpacing_def, abs_of_pos (by positivity)]; field_simp
      linarith [latticeSpacing_pos N]
    have hsin_sq : Real.sin ((1 : ℝ) * Real.pi / (2 * N + 2)) ^ 2 ≤ latticeSpacing N ^ 2 := by
      rw [← sq_abs (Real.sin _)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    have hdiff : (ω1 - 1) * (ω1 + 1) = ω1 ^ 2 - 1 := by ring
    have h2 : (1 : ℝ) ≤ ω1 + 1 := by linarith
    calc ω1 - 1 ≤ (ω1 - 1) * (ω1 + 1) := le_mul_of_one_le_right (by linarith) h2
      _ = 4 * a * Real.sin ((1 : ℝ) * Real.pi / (2 * N + 2)) ^ 2 := by rw [hdiff, hsq]; ring
      _ ≤ 4 * a * latticeSpacing N ^ 2 := by gcongr
      _ ≤ 1 * latticeSpacing N ^ 2 := by dsimp [a]; gcongr; norm_num
      _ = latticeSpacing N ^ 2 := one_mul _
  have hωm_sub : (1 / 60 : ℝ) * Real.sin (Real.pi / 8) ^ 2 ≤ ωm - 1 := by
    have harg_low : Real.pi / 8 ≤ (m.1 : ℝ) * Real.pi / (2 * N + 2) := by
      have h1 : (N : ℝ) + 1 ≤ 4 * (m.1 : ℝ) := by exact_mod_cast hm_low
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [Real.pi_pos]
    have harg_hi : (m.1 : ℝ) * Real.pi / (2 * N + 2) ≤ Real.pi / 4 := by
      have h1 : 2 * (m.1 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hm_hi
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    have hsin_le : Real.sin (Real.pi / 8) ≤ Real.sin ((m.1 : ℝ) * Real.pi / (2 * N + 2)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) harg_low
    have hsin_sq : Real.sin (Real.pi / 8) ^ 2 ≤
        Real.sin ((m.1 : ℝ) * Real.pi / (2 * N + 2)) ^ 2 :=
      pow_le_pow_left₀ sin_pi_div_eight_pos.le hsin_le 2
    have hsq : ωm ^ 2 = 1 + 4 * a * Real.sin ((m.1 : ℝ) * Real.pi / (2 * N + 2)) ^ 2 := by
      dsimp only [ωm]
      rw [modeFreq_def, Real.sq_sqrt (by positivity)]
    have hden : ωm + 1 ≤ 24 / 10 := by linarith
    have hden_pos : 0 < ωm + 1 := by linarith
    calc (1 / 60 : ℝ) * Real.sin (Real.pi / 8) ^ 2
        = ((4 * a) / (24 / 10)) * Real.sin (Real.pi / 8) ^ 2 := by dsimp [a]; norm_num
      _ ≤ ((4 * a) / (ωm + 1)) * Real.sin ((m.1 : ℝ) * Real.pi / (2 * N + 2)) ^ 2 := by
          gcongr
      _ = (ωm ^ 2 - 1) / (ωm + 1) := by rw [hsq]; ring
      _ = ωm - 1 := by field_simp [hden_pos.ne']; ring
  have hsin_val : (1 / 2 : ℝ) ≤ Real.sin (ωm * (Real.pi / 2)) := by
    have hsin_cos : Real.sin (ωm * (Real.pi / 2)) =
        Real.cos (ωm * (Real.pi / 2) - Real.pi / 2) := by
      rw [← Real.cos_sub_pi_div_two]
    rw [hsin_cos]
    have h0 : 0 ≤ ωm * (Real.pi / 2) - Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hle : ωm * (Real.pi / 2) - Real.pi / 2 ≤ Real.pi / 3 := by nlinarith [Real.pi_pos]
    calc (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
      _ ≤ Real.cos (ωm * (Real.pi / 2) - Real.pi / 2) :=
          Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) hle
  exact ⟨hωm_ge, hωm_le, hω1_ge, hω1_le, hω1_sub, hωm_sub, hsin_val⟩

private lemma norm_mode1_main_lower_bound (N : ℕ) (hN31 : 31 ≤ N) {c_mode : ℝ}
    (hc_mode : 0 < c_mode) (main : PhaseSpace N 2 0)
    (hmode_lb : ∀ m ∈ Finset.univ.filter (fun m : LatticeIdx N ↦
        Odd m.1 ∧ (N : ℤ) + 1 ≤ 4 * m.1 ∧ 2 * m.1 ≤ (N : ℤ) + 1),
      c_mode * latticeSpacing N ^ (3 / 2 : ℝ) / (m.1 : ℝ) ^ 3 ≤ |main.1.coeff m|) :
    (c_mode / (2 * Real.sqrt Real.pi)) * latticeSpacing N ^ (5 / 2 : ℝ) ≤ ‖main‖ := by
  set μ := latticeSpacing N
  have hμ_posN : 0 < μ := latticeSpacing_pos N
  let c_main : ℝ := c_mode / (2 * Real.sqrt Real.pi)
  have hc_main : 0 < c_main := by dsimp [c_main]; positivity
  let S : Finset (LatticeIdx N) :=
    Finset.univ.filter fun m : LatticeIdx N ↦
      Odd m.1 ∧ (N : ℤ) + 1 ≤ 4 * m.1 ∧ 2 * m.1 ≤ (N : ℤ) + 1
  have hsq_norm : (c_main * μ ^ (5 / 2 : ℝ)) ^ 2 ≤ ‖main‖ ^ 2 := by
    have hsum_lb : μ * ∑ m ∈ S, sobolevWeight (2 * (2 : ℝ)) (2 * (0 : ℝ)) m.1 *
        (main.1.coeff m) ^ 2 ≤ ‖main‖ ^ 2 := by
      have h1 : ‖main.1‖ ^ 2 ≤ ‖main‖ ^ 2 := by
        rw [PhaseSpace.norm_sq_eq]; exact le_add_of_nonneg_right (sq_nonneg _)
      refine le_trans ?_ h1
      rw [WeightedSeq.norm_sq_eq]
      refine mul_le_mul_of_nonneg_left ?_ hμ_posN.le
      exact Finset.sum_le_univ_sum_of_nonneg fun m ↦
        mul_nonneg (sobolevWeight_pos _ _ _).le (sq_nonneg _)
    have hterm_lb : ∀ m ∈ S,
        (c_mode ^ 2 * μ ^ 3) * (4 / ((N : ℝ) + 1) ^ 2) ≤
          sobolevWeight (2 * (2 : ℝ)) (2 * (0 : ℝ)) m.1 * (main.1.coeff m) ^ 2 := by
      intro m hm
      have hml := hmode_lb m hm
      rw [Finset.mem_filter] at hm
      rcases hm with ⟨_, _, hm_low, hm_hi⟩
      have hm_pos : (0 : ℝ) < m.1 := by exact_mod_cast (by omega : 0 < m.1)
      have hmb : modeBracket m.1 = (m.1 : ℝ) := by
        rw [modeBracket_eq_abs (by omega), abs_of_pos hm_pos]
      have hwt : sobolevWeight (2 * (2 : ℝ)) (2 * (0 : ℝ)) m.1 = (m.1 : ℝ) ^ 4 := by
        rw [sobolevWeight_def, mul_zero, zero_mul, Real.exp_zero, mul_one, hmb]
        norm_cast
      have hsq_c : (c_mode * μ ^ (3 / 2 : ℝ) / (m.1 : ℝ) ^ 3) ^ 2 ≤ (main.1.coeff m) ^ 2 := by
        rw [← sq_abs (main.1.coeff m)]
        exact pow_le_pow_left₀ (by positivity) hml 2
      have hpow3 : (μ ^ (3 / 2 : ℝ)) ^ 2 = μ ^ 3 := by
        rw [← Real.rpow_natCast μ 3, ← Real.rpow_two, ← Real.rpow_mul hμ_posN.le]
        norm_num
      have hm_le_N : (m.1 : ℝ) ≤ ((N : ℝ) + 1) / 2 := by
        have h1 : 2 * (m.1 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hm_hi
        linarith
      have hinv_m2 : 4 / ((N : ℝ) + 1) ^ 2 ≤ 1 / (m.1 : ℝ) ^ 2 := by
        have hsq : (m.1 : ℝ) ^ 2 ≤ (((N : ℝ) + 1) / 2) ^ 2 :=
          pow_le_pow_left₀ hm_pos.le hm_le_N 2
        rw [div_pow] at hsq
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      rw [hwt]
      calc (c_mode ^ 2 * μ ^ 3) * (4 / ((N : ℝ) + 1) ^ 2)
          ≤ (c_mode ^ 2 * μ ^ 3) * (1 / (m.1 : ℝ) ^ 2) := by gcongr
        _ = (m.1 : ℝ) ^ 4 * ((c_mode * μ ^ (3 / 2 : ℝ) / (m.1 : ℝ) ^ 3) ^ 2) := by
            rw [div_pow, mul_pow, hpow3]
            field_simp [hm_pos.ne']
        _ ≤ (m.1 : ℝ) ^ 4 * (main.1.coeff m) ^ 2 := by gcongr
    have hcard := odd_band_card_lower_bound N hN31
    have hcard_R : ((N : ℝ) + 1) / 16 ≤ (S.card : ℝ) := by
      have : ((N + 1 : ℕ) : ℝ) ≤ ((16 * S.card : ℕ) : ℝ) := by exact_mod_cast hcard
      push_cast at this; linarith
    have hN_mu : ((N : ℝ) + 1) * μ = Real.pi := by
      dsimp only [μ]; rw [latticeSpacing_def, mul_div_cancel₀ _ (by positivity)]
    have hpow5 : (μ ^ (5 / 2 : ℝ)) ^ 2 = μ ^ 5 := by
      rw [← Real.rpow_natCast μ 5, ← Real.rpow_two, ← Real.rpow_mul hμ_posN.le]
      norm_num
    calc (c_main * μ ^ (5 / 2 : ℝ)) ^ 2
        = (c_mode ^ 2 / (4 * Real.pi)) * μ ^ 5 := by
          dsimp only [c_main]
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, hpow5]; ring
      _ = μ * (((N : ℝ) + 1) / 16 * ((c_mode ^ 2 * μ ^ 3) *
            (4 / ((N : ℝ) + 1) ^ 2))) := by
          have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
          calc (c_mode ^ 2 / (4 * Real.pi)) * μ ^ 5
              = (c_mode ^ 2 / (4 * (((N : ℝ) + 1) * μ))) * μ ^ 5 := by rw [hN_mu]
            _ = μ * (((N : ℝ) + 1) / 16 * ((c_mode ^ 2 * μ ^ 3) *
                  (4 / ((N : ℝ) + 1) ^ 2))) := by
                field_simp [hμ_posN.ne', hN1]; ring
      _ ≤ μ * ((S.card : ℝ) * ((c_mode ^ 2 * μ ^ 3) *
            (4 / ((N : ℝ) + 1) ^ 2))) := by gcongr
      _ = μ * ∑ _m ∈ S, (c_mode ^ 2 * μ ^ 3) * (4 / ((N : ℝ) + 1) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ μ * ∑ m ∈ S, sobolevWeight (2 * (2 : ℝ)) (2 * (0 : ℝ)) m.1 *
            (main.1.coeff m) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_lb) hμ_posN.le
      _ ≤ ‖main‖ ^ 2 := hsum_lb
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg main) two_ne_zero).1 hsq_norm

private lemma main_band_mode_lower_bound (N : ℕ) (hN6 : 6 ≤ N)
    {m : LatticeIdx N} (hm_odd : Odd m.1) (hm_low : (N : ℤ) + 1 ≤ 4 * m.1)
    (hm_hi : 2 * m.1 ≤ (N : ℤ) + 1)
    (hN_freq : latticeSpacing N ≤
      Real.sqrt ((3 / 10 : ℝ) * (1 / 60 * Real.sin (Real.pi / 8) ^ 2) / 5)) :
    let a : ℝ := 1 / 100
    let μ : ℝ := latticeSpacing N
    let φ₀_0 : AnalyticCircleSobolev 2 0 :=
      expToSobolevLift 2 2 zero_lt_one (phiZeroDatumUnit 2 1)
    let z₀ : PhaseSpace N 2 0 := μ • gridEmbed N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl φ₀_0
    let X1 : PhaseSpace N 2 0 → PhaseSpace N 2 0 :=
      (phaseSymplecticForm N 2 0).hamiltonianVectorField
        (kgGen1Skew (a := a) (by norm_num) (by norm_num) 1)
    let X10 : PhaseSpace N 2 0 → PhaseSpace N 2 0 :=
      (phaseSymplecticForm N 2 0).hamiltonianVectorField (chi10Skew 1)
    let rot : PhaseSpace N 2 0 → PhaseSpace N 2 0 :=
      fun w ↦ phaseRotation N 2 0 (fun k ↦ modeFreq N a k.1) (Real.pi / 2) w
    let z_rot : PhaseSpace N 2 0 := harmonicFlow N 2 0 (Real.pi / 2) z₀
    let main : PhaseSpace N 2 0 :=
      (fromRescaledFourier N 2 0 a (by norm_num) (X1 z_rot) - X10 z_rot) -
        (fromRescaledFourier N 2 0 a (by norm_num) (rot (X1 z₀)) - rot (X10 z₀))
    let c_mode : ℝ := ((3 / 10 : ℝ) * (1 / 60 * Real.sin (Real.pi / 8) ^ 2)) *
      (7 / (Real.sqrt 5 * Real.pi ^ (3 / 2 : ℝ))) * Real.exp (-2) * (1 / 2)
    c_mode * μ ^ (3 / 2 : ℝ) / (m.1 : ℝ) ^ 3 ≤ |main.1.coeff m| := by
  intro a μ φ₀_0 z₀ X1 X10 rot z_rot main c_mode
  have hN2 : 2 ≤ N := by omega
  have ha0 : (0 : ℝ) ≤ a := by dsimp [a]; norm_num
  have ha1 : a < 1 / 3 := by dsimp [a]; norm_num
  have hμ_posN : 0 < μ := latticeSpacing_pos N
  let k_1 : LatticeIdx N := ⟨1, by omega⟩
  have hk1_val : k_1.1 = 1 := rfl
  have hm3 : 3 ≤ m.1 := by
    have hm2 : 2 ≤ m.1 := by omega
    rcases hm_odd with ⟨t, ht⟩
    omega
  obtain ⟨hz0_1, hz0_2, hzrot_1, hzrot_2⟩ := phiZeroDatumUnit_mode1_coeffs N hN2
  have hz0_supp : ∀ r : LatticeIdx N, r ≠ k_1 → z₀.1.coeff r = 0 ∧ z₀.2.coeff r = 0 :=
    fun r hr ↦ ⟨hz0_1 r, by dsimp only [z₀, μ, φ₀_0]; rw [hz0_2 r, ite_eq_right hr]⟩
  have hzrot_supp : ∀ r : LatticeIdx N, r ≠ k_1 →
      z_rot.1.coeff r = 0 ∧ z_rot.2.coeff r = 0 :=
    fun r hr ↦
      ⟨by change (harmonicFlow N 2 0 (Real.pi / 2) z₀).1.coeff r = 0
          rw [hzrot_1 r, ite_eq_right hr],
       by change (harmonicFlow N 2 0 (Real.pi / 2) z₀).2.coeff r = 0
          rw [hzrot_2 r]⟩
  have hX1_eq : (phaseSymplecticForm N 2 0).hamiltonianVectorField
      (kgGen1Skew (a := a) (by norm_num) (by norm_num) 1) =
      (phaseSymplecticForm N 2 0).hamiltonianVectorField (chi1SkewExplicit a 1) := by
    ext w <;> rw [kgGen1Skew_eq_chi1SkewExplicit (N := N) (s := 2) (σ := 0) ha0 ha1 1]
  have hX10_eq : (phaseSymplecticForm N 2 0).hamiltonianVectorField (chi10Skew 1) =
      (phaseSymplecticForm N 2 0).hamiltonianVectorField (chi1SkewExplicit 0 1) := by
    ext w <;> rw [chi10Skew_eq_chi1SkewExplicit (N := N) (s := 2) (σ := 0) 1]
  have hrot_fst : (X1 z_rot).1.coeff m = 0 := by
    dsimp only [X1]; rw [hX1_eq]
    have h := (hamiltonianVectorField_chi1SkewExplicit_mode1 (α := 1) ha0 ha1 hk1_val
      hm3 hzrot_supp).1
    have hq0 : z_rot.2.coeff k_1 = 0 := hzrot_2 k_1
    rw [h, hq0, mul_zero, mul_zero]
  have hrot10_fst : (X10 z_rot).1.coeff m = 0 := by
    dsimp only [X10]; rw [hX10_eq]
    have h := (hamiltonianVectorField_chi1SkewExplicit_mode1 (α := 1) le_rfl (by norm_num)
      hk1_val hm3 hzrot_supp).1
    have hq0 : z_rot.2.coeff k_1 = 0 := hzrot_2 k_1
    rw [h, hq0, mul_zero, mul_zero]
  have hz0_fst : (X1 z₀).1.coeff m = 0 := by
    dsimp only [X1]; rw [hX1_eq]
    have h := (hamiltonianVectorField_chi1SkewExplicit_mode1 (α := 1) ha0 ha1 hk1_val
      hm3 hz0_supp).1
    rw [h, hz0_1 k_1, zero_mul, mul_zero]
  have hz0_10_fst : (X10 z₀).1.coeff m = 0 := by
    dsimp only [X10]; rw [hX10_eq]
    have h := (hamiltonianVectorField_chi1SkewExplicit_mode1 (α := 1) le_rfl (by norm_num)
      hk1_val hm3 hz0_supp).1
    rw [h, hz0_1 k_1, zero_mul, mul_zero]
  set ωm := modeFreq N a m.1
  set ω1 := modeFreq N a 1
  set S_m11 : ℝ := ∑ j : LatticeIdx N,
    stepSeq j.1 * fourierBasisPBC N m j * fourierBasisPBC N k_1 j * fourierBasisPBC N k_1 j
  have hq1_sq : (z₀.2.coeff k_1) ^ 2 = μ * Real.exp (-2) := by
    dsimp only [z₀, μ, φ₀_0]
    rw [hz0_2 k_1]
    split_ifs with h
    · rw [mul_pow, Real.sq_sqrt hμ_posN.le, ← Real.exp_nat_mul]; norm_num; rfl
    · exact absurd rfl h
  have hz0_snd : (X1 z₀).2.coeff m =
      -S_m11 * (μ * Real.exp (-2)) *
        (2 * ω1 ^ 2 - ωm ^ 2) /
        (ω1 * ωm * Real.sqrt ωm * (4 * ω1 ^ 2 - ωm ^ 2)) := by
    dsimp only [X1]; rw [hX1_eq]
    have h := (hamiltonianVectorField_chi1SkewExplicit_mode1 (α := 1) ha0 ha1 hk1_val
      hm3 hz0_supp).2 (hz0_1 k_1)
    dsimp only [k_1] at h ⊢
    rw [h, hq1_sq]; ring
  have hz0_10_snd : (X10 z₀).2.coeff m = -S_m11 * (μ * Real.exp (-2)) * (1 / 3) := by
    dsimp only [X10]; rw [hX10_eq]
    have h := (hamiltonianVectorField_chi1SkewExplicit_mode1 (α := 1) le_rfl (by norm_num)
      hk1_val hm3 hz0_supp).2 (hz0_1 k_1)
    have hω0m : modeFreq N 0 m.1 = 1 := by simp [modeFreq_def]
    have hω01 : modeFreq N 0 1 = 1 := by simp [modeFreq_def]
    dsimp only [k_1] at h ⊢
    rw [h, hω0m, hω01, hq1_sq]
    norm_num; ring
  obtain ⟨hωm_ge, hωm_le, hω1_ge, hω1_le, hω1_sub, hωm_sub, hsin_val⟩ :=
    mode_band_freq_bounds N hm_low hm_hi
  have hωm_pos : 0 < ωm := by linarith
  have hω1_pos : 0 < ω1 := by linarith
  have hsq_m_ne : Real.sqrt ωm ≠ 0 := (Real.sqrt_pos.2 hωm_pos).ne'
  have hωm_sq_hi : ωm ^ 2 ≤ 121 / 100 := by
    calc ωm ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hωm_pos.le hωm_le 2
      _ = 121 / 100 := by norm_num
  have hωm_sq_lo : 1 ≤ ωm ^ 2 := one_le_pow₀ hωm_ge
  have hω1_sq_hi : ω1 ^ 2 ≤ 121 / 100 := by
    calc ω1 ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hω1_pos.le hω1_le 2
      _ = 121 / 100 := by norm_num
  have hω1_sq_lo : 1 ≤ ω1 ^ 2 := one_le_pow₀ hω1_ge
  have h4m_ge : (2 : ℝ) ≤ 4 - ωm ^ 2 := by linarith
  have h4_ge : (2 : ℝ) ≤ 4 * ω1 ^ 2 - ωm ^ 2 := by linarith
  have h4_ne : 4 * ω1 ^ 2 - ωm ^ 2 ≠ 0 := by linarith
  have hmain_eq : main.1.coeff m =
      -S_m11 * (μ * Real.exp (-2)) * Real.sin (ωm * (Real.pi / 2)) *
        ((2 * ω1 ^ 2 - ωm ^ 2) / (ω1 * ωm * (4 * ω1 ^ 2 - ωm ^ 2)) - 1 / 3) := by
    dsimp only [main, rot]
    rw [PhaseSpace.sub_fst, PhaseSpace.sub_fst, PhaseSpace.sub_fst,
      WeightedSeq.sub_coeff, WeightedSeq.sub_coeff, WeightedSeq.sub_coeff,
      fromRescaledFourier_fst_coeff, fromRescaledFourier_fst_coeff,
      phaseRotation_fst_coeff, phaseRotation_fst_coeff,
      hrot_fst, hrot10_fst, hz0_fst, hz0_10_fst, hz0_snd, hz0_10_snd]
    simp only [mul_zero, zero_sub, sub_zero]
    change -(Real.sqrt ωm * -(Real.sin (ωm * (Real.pi / 2)) *
        (-S_m11 * (μ * Real.exp (-2)) * (2 * ω1 ^ 2 - ωm ^ 2) /
          (ω1 * ωm * Real.sqrt ωm * (4 * ω1 ^ 2 - ωm ^ 2)))) -
      -(Real.sin (ωm * (Real.pi / 2)) * (-S_m11 * (μ * Real.exp (-2)) * (1 / 3)))) = _
    field_simp [hsq_m_ne, hω1_pos.ne', hωm_pos.ne', h4_ne]
  have hpart1 : (2 - ωm ^ 2) / (ωm * (4 - ωm ^ 2)) - 1 / 3 ≤
      -(3 / 5 : ℝ) * (ωm - 1) := by
    have hid : (2 - ωm ^ 2) / (ωm * (4 - ωm ^ 2)) - 1 / 3 =
        -((ωm - 1) * (6 + 2 * ωm - ωm ^ 2)) / (3 * ωm * (4 - ωm ^ 2)) := by
      field_simp [hωm_pos.ne', (by linarith : 4 - ωm ^ 2 ≠ 0)]; ring
    have hnum : (6 : ℝ) ≤ 6 + 2 * ωm - ωm ^ 2 := by
      have : 0 ≤ ωm * (2 - ωm) := mul_nonneg hωm_pos.le (by linarith)
      linarith
    have hden_pos : 0 < 3 * ωm * (4 - ωm ^ 2) := by positivity
    have hden_le : 3 * ωm * (4 - ωm ^ 2) ≤ 10 := by
      have h1 : 4 - ωm ^ 2 ≤ 3 := by linarith
      calc 3 * ωm * (4 - ωm ^ 2) ≤ (3 * (11 / 10)) * 3 := by gcongr
        _ ≤ 10 := by norm_num
    rw [hid, neg_div, show -(3 / 5 : ℝ) * (ωm - 1) = -((3 / 5 : ℝ) * (ωm - 1)) by ring,
      neg_le_neg_iff]
    calc (3 / 5 : ℝ) * (ωm - 1)
        = (ωm - 1) * 6 / 10 := by ring
      _ ≤ (ωm - 1) * (6 + 2 * ωm - ωm ^ 2) / 10 := by gcongr
      _ ≤ (ωm - 1) * (6 + 2 * ωm - ωm ^ 2) / (3 * ωm * (4 - ωm ^ 2)) := by gcongr
  have hpart2 : |(2 * ω1 ^ 2 - ωm ^ 2) / (ω1 * ωm * (4 * ω1 ^ 2 - ωm ^ 2)) -
      (2 - ωm ^ 2) / (ωm * (4 - ωm ^ 2))| ≤ 5 * (ω1 - 1) := by
    have hid : (2 * ω1 ^ 2 - ωm ^ 2) / (ω1 * ωm * (4 * ω1 ^ 2 - ωm ^ 2)) -
        (2 - ωm ^ 2) / (ωm * (4 - ωm ^ 2)) =
        (ω1 - 1) * (ωm ^ 2 * (4 * ω1 ^ 2 + 2 * ω1 + 4 - ωm ^ 2) - 8 * ω1 ^ 2) /
          (ω1 * ωm * (4 * ω1 ^ 2 - ωm ^ 2) * (4 - ωm ^ 2)) := by
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_eq_div_iff (by positivity) (by positivity)]
      ring
    have hden_pos : 0 < ω1 * ωm * (4 * ω1 ^ 2 - ωm ^ 2) * (4 - ωm ^ 2) := by positivity
    have hden_ge : (4 : ℝ) ≤ ω1 * ωm * (4 * ω1 ^ 2 - ωm ^ 2) * (4 - ωm ^ 2) := by
      have h1 : 1 ≤ ω1 * ωm := one_le_mul_of_one_le_of_one_le hω1_ge hωm_ge
      have h2 : 4 ≤ (4 * ω1 ^ 2 - ωm ^ 2) * (4 - ωm ^ 2) := by
        calc (4 : ℝ) = 2 * 2 := by norm_num
          _ ≤ (4 * ω1 ^ 2 - ωm ^ 2) * (4 - ωm ^ 2) := by gcongr
      calc (4 : ℝ) = 1 * 4 := by norm_num
        _ ≤ (ω1 * ωm) * ((4 * ω1 ^ 2 - ωm ^ 2) * (4 - ωm ^ 2)) := by gcongr
        _ = ω1 * ωm * (4 * ω1 ^ 2 - ωm ^ 2) * (4 - ωm ^ 2) := by ring
    have hnum_abs : |ωm ^ 2 * (4 * ω1 ^ 2 + 2 * ω1 + 4 - ωm ^ 2) - 8 * ω1 ^ 2| ≤ 20 := by
      have hfac_lo : (8 : ℝ) ≤ 4 * ω1 ^ 2 + 2 * ω1 + 4 - ωm ^ 2 := by linarith
      have hfac_hi : 4 * ω1 ^ 2 + 2 * ω1 + 4 - ωm ^ 2 ≤ 11 := by linarith
      have hprod_lo : (8 : ℝ) ≤ ωm ^ 2 * (4 * ω1 ^ 2 + 2 * ω1 + 4 - ωm ^ 2) := by
        calc (8 : ℝ) = 1 * 8 := by norm_num
          _ ≤ ωm ^ 2 * (4 * ω1 ^ 2 + 2 * ω1 + 4 - ωm ^ 2) := by gcongr
      have hprod_hi : ωm ^ 2 * (4 * ω1 ^ 2 + 2 * ω1 + 4 - ωm ^ 2) ≤ 14 := by
        calc ωm ^ 2 * (4 * ω1 ^ 2 + 2 * ω1 + 4 - ωm ^ 2) ≤ (121 / 100) * 11 := by gcongr
          _ ≤ 14 := by norm_num
      rw [abs_le]
      constructor <;> linarith
    rw [hid, abs_div, abs_mul, abs_of_nonneg (sub_nonneg.2 hω1_ge), abs_of_pos hden_pos]
    calc (ω1 - 1) * |ωm ^ 2 * (4 * ω1 ^ 2 + 2 * ω1 + 4 - ωm ^ 2) - 8 * ω1 ^ 2| /
          (ω1 * ωm * (4 * ω1 ^ 2 - ωm ^ 2) * (4 - ωm ^ 2))
        ≤ (ω1 - 1) * 20 / (ω1 * ωm * (4 * ω1 ^ 2 - ωm ^ 2) * (4 - ωm ^ 2)) := by
          gcongr
      _ ≤ (ω1 - 1) * 20 / 4 := by gcongr
      _ = 5 * (ω1 - 1) := by ring
  have hω1_mu : 5 * (ω1 - 1) ≤ (3 / 10 : ℝ) * (1 / 60 * Real.sin (Real.pi / 8) ^ 2) := by
    have hsq : μ ^ 2 ≤
        (Real.sqrt ((3 / 10 : ℝ) * (1 / 60 * Real.sin (Real.pi / 8) ^ 2) / 5)) ^ 2 :=
      pow_le_pow_left₀ hμ_posN.le hN_freq 2
    have hmf : (Real.sqrt ((3 / 10 : ℝ) * (1 / 60 * Real.sin (Real.pi / 8) ^ 2) / 5)) ^ 2 =
        (3 / 10 : ℝ) * (1 / 60 * Real.sin (Real.pi / 8) ^ 2) / 5 :=
      Real.sq_sqrt (by have := sin_pi_div_eight_pos; positivity)
    linarith
  have hrat_neg : (2 * ω1 ^ 2 - ωm ^ 2) / (ω1 * ωm * (4 * ω1 ^ 2 - ωm ^ 2)) - 1 / 3 ≤
      -((3 / 10 : ℝ) * (1 / 60 * Real.sin (Real.pi / 8) ^ 2)) := by
    have hp2_le := (abs_le.1 hpart2).2
    have hsplit : (2 * ω1 ^ 2 - ωm ^ 2) / (ω1 * ωm * (4 * ω1 ^ 2 - ωm ^ 2)) - 1 / 3 =
        ((2 - ωm ^ 2) / (ωm * (4 - ωm ^ 2)) - 1 / 3) +
        ((2 * ω1 ^ 2 - ωm ^ 2) / (ω1 * ωm * (4 * ω1 ^ 2 - ωm ^ 2)) -
          (2 - ωm ^ 2) / (ωm * (4 - ωm ^ 2))) := by ring
    linarith
  have hrat_abs : (3 / 10 : ℝ) * (1 / 60 * Real.sin (Real.pi / 8) ^ 2) ≤
      |(2 * ω1 ^ 2 - ωm ^ 2) / (ω1 * ωm * (4 * ω1 ^ 2 - ωm ^ 2)) - 1 / 3| := by
    have hneg_lt : (2 * ω1 ^ 2 - ωm ^ 2) / (ω1 * ωm * (4 * ω1 ^ 2 - ωm ^ 2)) - 1 / 3 < 0 := by
      have hsq : 0 < Real.sin (Real.pi / 8) ^ 2 := sq_pos_of_pos sin_pi_div_eight_pos
      linarith
    rw [abs_of_neg hneg_lt]; linarith
  have hS_lb := triadSum_mode1_lower_bound N hN2 hm_odd hm3 hm_hi
  have hμ_rpow32 : Real.sqrt μ * μ = μ ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => enter [2]; rw [← Real.rpow_one μ]
    rw [← Real.rpow_add hμ_posN]
    congr 1; norm_num
  rw [hmain_eq, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_of_pos (mul_pos hμ_posN (Real.exp_pos (-2))),
    abs_of_nonneg (by linarith : 0 ≤ Real.sin (ωm * (Real.pi / 2)))]
  calc c_mode * μ ^ (3 / 2 : ℝ) / (m.1 : ℝ) ^ 3
      = ((7 / (Real.sqrt 5 * Real.pi ^ (3 / 2 : ℝ))) * Real.sqrt μ / (m.1 : ℝ) ^ 3) *
          (μ * Real.exp (-2)) * (1 / 2) *
          ((3 / 10 : ℝ) * (1 / 60 * Real.sin (Real.pi / 8) ^ 2)) := by
        dsimp only [c_mode]; rw [← hμ_rpow32]; ring
    _ ≤ |S_m11| * (μ * Real.exp (-2)) * Real.sin (ωm * (Real.pi / 2)) *
          |(2 * ω1 ^ 2 - ωm ^ 2) / (ω1 * ωm * (4 * ω1 ^ 2 - ωm ^ 2)) - 1 / 3| := by
        have := sin_pi_div_eight_pos
        gcongr

private lemma main_nf_band_mode_lower_bound (N : ℕ) (hN6 : 6 ≤ N)
    {m : LatticeIdx N} (hm_odd : Odd m.1) (hm_low : (N : ℤ) + 1 ≤ 4 * m.1)
    (hm_hi : 2 * m.1 ≤ (N : ℤ) + 1) :
    let a : ℝ := 1 / 100
    let μ : ℝ := latticeSpacing N
    let φ₀_0 : AnalyticCircleSobolev 2 0 :=
      expToSobolevLift 2 2 zero_lt_one (phiZeroDatumUnit 2 1)
    let z₀ : PhaseSpace N 2 0 := μ • gridEmbed N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl φ₀_0
    let X1 : PhaseSpace N 2 0 → PhaseSpace N 2 0 :=
      (phaseSymplecticForm N 2 0).hamiltonianVectorField
        (kgGen1Skew (a := a) (by norm_num) (by norm_num) 1)
    let X10 : PhaseSpace N 2 0 → PhaseSpace N 2 0 :=
      (phaseSymplecticForm N 2 0).hamiltonianVectorField (chi10Skew 1)
    let rot : PhaseSpace N 2 0 → PhaseSpace N 2 0 :=
      fun w ↦ phaseRotation N 2 0 (fun k ↦ modeFreq N a k.1) (Real.pi / 2) w
    let z_rot : PhaseSpace N 2 0 := harmonicFlow N 2 0 (Real.pi / 2) z₀
    let main_nf : PhaseSpace N 2 0 :=
      (fromRescaledFourier N 2 0 a (by norm_num) (X1 z_rot) - X10 z_rot) -
        (fromRescaledFourier N 2 0 a (by norm_num) (rot (X1 z₀)) - rot (X1 z₀))
    let c_mode_nf : ℝ := ((1 / 180 : ℝ) * Real.sin (Real.pi / 8) ^ 2) * (1 / 12) *
      (7 / (Real.sqrt 5 * Real.pi ^ (3 / 2 : ℝ))) * Real.exp (-2) * (1 / 2)
    c_mode_nf * μ ^ (3 / 2 : ℝ) / (m.1 : ℝ) ^ 3 ≤ |main_nf.1.coeff m| := by
  intro a μ φ₀_0 z₀ X1 X10 rot z_rot main_nf c_mode_nf
  have hN2 : 2 ≤ N := by omega
  have ha0 : (0 : ℝ) ≤ a := by dsimp [a]; norm_num
  have ha1 : a < 1 / 3 := by dsimp [a]; norm_num
  have hμ_posN : 0 < μ := latticeSpacing_pos N
  let k_1 : LatticeIdx N := ⟨1, by omega⟩
  have hk1_val : k_1.1 = 1 := rfl
  have hm3 : 3 ≤ m.1 := by
    have hm2 : 2 ≤ m.1 := by omega
    rcases hm_odd with ⟨t, ht⟩
    omega
  obtain ⟨hz0_1, hz0_2, hzrot_1, hzrot_2⟩ := phiZeroDatumUnit_mode1_coeffs N hN2
  have hz0_supp : ∀ r : LatticeIdx N, r ≠ k_1 → z₀.1.coeff r = 0 ∧ z₀.2.coeff r = 0 :=
    fun r hr ↦ ⟨hz0_1 r, by dsimp only [z₀, μ, φ₀_0]; rw [hz0_2 r, ite_eq_right hr]⟩
  have hzrot_supp : ∀ r : LatticeIdx N, r ≠ k_1 →
      z_rot.1.coeff r = 0 ∧ z_rot.2.coeff r = 0 :=
    fun r hr ↦
      ⟨by change (harmonicFlow N 2 0 (Real.pi / 2) z₀).1.coeff r = 0
          rw [hzrot_1 r, ite_eq_right hr],
       by change (harmonicFlow N 2 0 (Real.pi / 2) z₀).2.coeff r = 0
          rw [hzrot_2 r]⟩
  have hX1_eq : (phaseSymplecticForm N 2 0).hamiltonianVectorField
      (kgGen1Skew (a := a) (by norm_num) (by norm_num) 1) =
      (phaseSymplecticForm N 2 0).hamiltonianVectorField (chi1SkewExplicit a 1) := by
    ext w <;> rw [kgGen1Skew_eq_chi1SkewExplicit (N := N) (s := 2) (σ := 0) ha0 ha1 1]
  have hX10_eq : (phaseSymplecticForm N 2 0).hamiltonianVectorField (chi10Skew 1) =
      (phaseSymplecticForm N 2 0).hamiltonianVectorField (chi1SkewExplicit 0 1) := by
    ext w <;> rw [chi10Skew_eq_chi1SkewExplicit (N := N) (s := 2) (σ := 0) 1]
  have hrot_fst : (X1 z_rot).1.coeff m = 0 := by
    dsimp only [X1]; rw [hX1_eq]
    have h := (hamiltonianVectorField_chi1SkewExplicit_mode1 (α := 1) ha0 ha1 hk1_val
      hm3 hzrot_supp).1
    have hq0 : z_rot.2.coeff k_1 = 0 := hzrot_2 k_1
    rw [h, hq0, mul_zero, mul_zero]
  have hrot10_fst : (X10 z_rot).1.coeff m = 0 := by
    dsimp only [X10]; rw [hX10_eq]
    have h := (hamiltonianVectorField_chi1SkewExplicit_mode1 (α := 1) le_rfl (by norm_num)
      hk1_val hm3 hzrot_supp).1
    have hq0 : z_rot.2.coeff k_1 = 0 := hzrot_2 k_1
    rw [h, hq0, mul_zero, mul_zero]
  have hz0_fst : (X1 z₀).1.coeff m = 0 := by
    dsimp only [X1]; rw [hX1_eq]
    have h := (hamiltonianVectorField_chi1SkewExplicit_mode1 (α := 1) ha0 ha1 hk1_val
      hm3 hz0_supp).1
    rw [h, hz0_1 k_1, zero_mul, mul_zero]
  set ωm := modeFreq N a m.1
  set ω1 := modeFreq N a 1
  set S_m11 : ℝ := ∑ j : LatticeIdx N,
    stepSeq j.1 * fourierBasisPBC N m j * fourierBasisPBC N k_1 j * fourierBasisPBC N k_1 j
  have hq1_sq : (z₀.2.coeff k_1) ^ 2 = μ * Real.exp (-2) := by
    dsimp only [z₀, μ, φ₀_0]
    rw [hz0_2 k_1]
    split_ifs with h
    · rw [mul_pow, Real.sq_sqrt hμ_posN.le, ← Real.exp_nat_mul]; norm_num; rfl
    · exact absurd rfl h
  have hz0_snd : (X1 z₀).2.coeff m =
      -S_m11 * (μ * Real.exp (-2)) *
        (2 * ω1 ^ 2 - ωm ^ 2) /
        (ω1 * ωm * Real.sqrt ωm * (4 * ω1 ^ 2 - ωm ^ 2)) := by
    dsimp only [X1]; rw [hX1_eq]
    have h := (hamiltonianVectorField_chi1SkewExplicit_mode1 (α := 1) ha0 ha1 hk1_val
      hm3 hz0_supp).2 (hz0_1 k_1)
    dsimp only [k_1] at h ⊢
    rw [h, hq1_sq]; ring
  obtain ⟨hωm_ge, hωm_le, hω1_ge, hω1_le, _, hωm_sub, hsin_val⟩ :=
    mode_band_freq_bounds N hm_low hm_hi
  have hωm_pos : 0 < ωm := by linarith
  have hω1_pos : 0 < ω1 := by linarith
  have hsq_m_ge : 1 ≤ Real.sqrt ωm := Real.one_le_sqrt.2 hωm_ge
  have hsq_m_le : Real.sqrt ωm ≤ 11 / 10 := by
    rw [Real.sqrt_le_iff]; constructor <;> [norm_num; linarith]
  have hωm_sq_hi : ωm ^ 2 ≤ 121 / 100 := by
    calc ωm ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hωm_pos.le hωm_le 2
      _ = 121 / 100 := by norm_num
  have hωm_sq_lo : 1 ≤ ωm ^ 2 := one_le_pow₀ hωm_ge
  have hω1_sq_hi : ω1 ^ 2 ≤ 121 / 100 := by
    calc ω1 ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hω1_pos.le hω1_le 2
      _ = 121 / 100 := by norm_num
  have hω1_sq_lo : 1 ≤ ω1 ^ 2 := one_le_pow₀ hω1_ge
  have h4_ge : (2 : ℝ) ≤ 4 * ω1 ^ 2 - ωm ^ 2 := by linarith
  have h4_le : 4 * ω1 ^ 2 - ωm ^ 2 ≤ 4 := by linarith
  have hmain_eq : main_nf.1.coeff m =
      -S_m11 * (μ * Real.exp (-2)) * Real.sin (ωm * (Real.pi / 2)) *
        (Real.sqrt ωm - 1) *
        ((2 * ω1 ^ 2 - ωm ^ 2) / (ω1 * ωm * Real.sqrt ωm * (4 * ω1 ^ 2 - ωm ^ 2))) := by
    dsimp only [main_nf, rot]
    rw [PhaseSpace.sub_fst, PhaseSpace.sub_fst, PhaseSpace.sub_fst,
      WeightedSeq.sub_coeff, WeightedSeq.sub_coeff, WeightedSeq.sub_coeff,
      fromRescaledFourier_fst_coeff, fromRescaledFourier_fst_coeff,
      phaseRotation_fst_coeff,
      hrot_fst, hrot10_fst, hz0_fst, hz0_snd]
    simp only [mul_zero, zero_sub, sub_zero]
    ring
  have hsq_sub_lb : (1 / 180 : ℝ) * Real.sin (Real.pi / 8) ^ 2 ≤ Real.sqrt ωm - 1 := by
    have hden_pos : 0 < Real.sqrt ωm + 1 := by linarith
    have hden_le : Real.sqrt ωm + 1 ≤ 3 := by linarith
    have hmul : (Real.sqrt ωm - 1) * (Real.sqrt ωm + 1) = ωm - 1 := by
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hωm_pos.le, one_pow]
    calc (1 / 180 : ℝ) * Real.sin (Real.pi / 8) ^ 2
        = ((1 / 60 : ℝ) * Real.sin (Real.pi / 8) ^ 2) / 3 := by ring
      _ ≤ (ωm - 1) / 3 := by gcongr
      _ ≤ (ωm - 1) / (Real.sqrt ωm + 1) := by gcongr
      _ = Real.sqrt ωm - 1 := by rw [← hmul, mul_div_cancel_right₀ _ hden_pos.ne']
  have hrat_lb : (1 / 12 : ℝ) ≤
      (2 * ω1 ^ 2 - ωm ^ 2) / (ω1 * ωm * Real.sqrt ωm * (4 * ω1 ^ 2 - ωm ^ 2)) := by
    have hnum_ge : (1 / 2 : ℝ) ≤ 2 * ω1 ^ 2 - ωm ^ 2 := by linarith
    have hden_pos : 0 < ω1 * ωm * Real.sqrt ωm * (4 * ω1 ^ 2 - ωm ^ 2) := by positivity
    have hden_le : ω1 * ωm * Real.sqrt ωm * (4 * ω1 ^ 2 - ωm ^ 2) ≤ 6 := by
      calc ω1 * ωm * Real.sqrt ωm * (4 * ω1 ^ 2 - ωm ^ 2)
          ≤ (11 / 10) * (11 / 10) * (11 / 10) * 4 := by gcongr
        _ ≤ 6 := by norm_num
    calc (1 / 12 : ℝ) = (1 / 2 : ℝ) / 6 := by norm_num
      _ ≤ (2 * ω1 ^ 2 - ωm ^ 2) / 6 := by gcongr
      _ ≤ (2 * ω1 ^ 2 - ωm ^ 2) / (ω1 * ωm * Real.sqrt ωm * (4 * ω1 ^ 2 - ωm ^ 2)) := by gcongr
  have hS_lb := triadSum_mode1_lower_bound N hN2 hm_odd hm3 hm_hi
  have hμ_rpow32 : Real.sqrt μ * μ = μ ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => enter [2]; rw [← Real.rpow_one μ]
    rw [← Real.rpow_add hμ_posN]
    congr 1; norm_num
  rw [hmain_eq, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_of_pos (mul_pos hμ_posN (Real.exp_pos (-2))),
    abs_of_nonneg (by linarith : 0 ≤ Real.sin (ωm * (Real.pi / 2))),
    abs_of_nonneg (by linarith : 0 ≤ Real.sqrt ωm - 1),
    abs_of_nonneg (by linarith : 0 ≤
      (2 * ω1 ^ 2 - ωm ^ 2) / (ω1 * ωm * Real.sqrt ωm * (4 * ω1 ^ 2 - ωm ^ 2)))]
  calc c_mode_nf * μ ^ (3 / 2 : ℝ) / (m.1 : ℝ) ^ 3
      = ((7 / (Real.sqrt 5 * Real.pi ^ (3 / 2 : ℝ))) * Real.sqrt μ / (m.1 : ℝ) ^ 3) *
          (μ * Real.exp (-2)) * (1 / 2) *
          ((1 / 180 : ℝ) * Real.sin (Real.pi / 8) ^ 2) * (1 / 12) := by
        dsimp only [c_mode_nf]; rw [← hμ_rpow32]; ring
    _ ≤ |S_m11| * (μ * Real.exp (-2)) * Real.sin (ωm * (Real.pi / 2)) *
          (Real.sqrt ωm - 1) *
          ((2 * ω1 ^ 2 - ωm ^ 2) / (ω1 * ωm * Real.sqrt ωm * (4 * ω1 ^ 2 - ωm ^ 2))) := by
        have := sin_pi_div_eight_pos
        gcongr

/-- **Genuine `s = 2` trajectory blowup for Lemma `4.2` (`\label{psi1}`)**:
With `a = 1 / 100`, `α = 1`, `β = 1`, `T = π / 2`, and the unit-norm odd analytic datum
`φ₀ = phiZeroDatumUnit 2 1` (`‖φ₀‖ = 1`), on the unique exact `hamTotal` trajectory `z` and
normal-form trajectory `y`, the second-order Lemma `4.2` residual `dbcZ2NF 1 y z ψa (π/2)` has
unbounded `H^{2,0}` norm as `N → ∞`, and no `O(μ)` perturbation `z₁'` of `dbcZ1NF` yields a
bounded second-order residual `z₂'` in `H^{2,0}`. -/
theorem erratum_lemma_4_2_s2_trajectory_blowup :
    let a : ℝ := 1 / 100
    let T : ℝ := Real.pi / 2
    let φ₀ : AnalyticCircleSobolev 2 1 := phiZeroDatumUnit 2 1
    let φ₀_0 : AnalyticCircleSobolev 2 0 := expToSobolevLift 2 2 zero_lt_one φ₀
    ∃ (φ : ℝ → ℝ → ℂ) (φ_sob : ℝ → AnalyticCircleSobolev (2 + 4) 0) (μ_star : ℝ),
      0 < μ_star ∧
      IsTwoSidedPeriodicNLS (nlsGamma a 1 1) (a * T) φ ∧
      (∀ x : ℝ, φ 0 x = evalPaper (by norm_num : 1 / 2 < (2 : ℝ)) zero_le_one φ₀ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ,
        evalPaper (by norm_num : (1 / 2 : ℝ) < 2 + 4) le_rfl (φ_sob τ) x = φ τ x) ∧
      (∀ B : ℝ, ∀ N₀ : ℕ, ∃ N ≥ N₀, latticeSpacing N ≤ μ_star ∧
        let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 4) le_rfl
          (φ_sob τ)
        let z₀ : PhaseSpace N 2 0 := μ • gridEmbed N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl φ₀_0
        let w₀ : PhaseSpace N 2 0 := toRescaledFourier N 2 0 a (by norm_num) z₀
        let y₀ : PhaseSpace N 2 0 := kgTransformSkewInv (a := a) (by norm_num) (by norm_num) 1 1 w₀
        let H_nf : PhaseSpace N 2 0 → ℝ := fun w ↦
          hamH0Rescaled N 2 0 a (by norm_num) w +
            kgNormalFormSkew (a := a) (by norm_num) (by norm_num) 1 1 w +
            kgRemainderSkew (a := a) (by norm_num) (by norm_num) 1 1 w
        have hH_nf : ContDiff ℝ 2 H_nf :=
          let hle : (∞ : WithTop ℕ∞) ≤ ⊤ := le_top
          ((((contDiff_hamH0Rescaled N 2 0 a (by norm_num)).of_le hle).add
            ((isHomogHamClass_kgNormalFormSkew (a := a) (by norm_num) (by norm_num) 1
              1).contDiff.of_le hle)).add
            (contDiff_kgRemainderSkew (a := a) (by norm_num) (by norm_num) 1 1
              (theorem_3_1_dbc N (a := a) (s₁ := 0) (by norm_num : 1 / 2 < (2 : ℝ))
                (by norm_num : (2 : ℝ) < 5 / 2)
                (by norm_num) (by norm_num) le_rfl (by norm_num : 1 / 2 < (2 : ℝ) - 0) 1
                1).2.2.2.1)).of_le (by norm_num)
        let y : ℝ → PhaseSpace N 2 0 := fun t ↦
          cutoffHamFlow (phaseSymplecticForm N 2 0) hH_nf (kgRadiusDBC_pos 2 a 1 1) t y₀
        let z : ℝ → PhaseSpace N 2 0 := fun t ↦
          fromRescaledFourier N 2 0 a (by norm_num)
            (kgTransformSkew (a := a) (by norm_num) (by norm_num) 1 1 (y t))
        let ψa : ℝ → PhaseSpace N 2 0 :=
          nlsPsiApprox N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl a φ_s
        z 0 = z₀ ∧
        (∀ t ∈ Set.Icc (-T_dom) T_dom,
          IsSkewSymmetric (z t) ∧
          HasDerivAt z ((phaseSymplecticForm N 2 0).hamiltonianVectorField
            (hamTotal a 1 1) (z t)) t) ∧
        B < ‖dbcZ2NF 1 y z ψa (Real.pi / 2)‖) ∧
      (∀ C B : ℝ, 0 ≤ C → ∀ N₀ : ℕ, ∃ N ≥ N₀, latticeSpacing N ≤ μ_star ∧
        let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 4) le_rfl
          (φ_sob τ)
        let z₀ : PhaseSpace N 2 0 := μ • gridEmbed N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl φ₀_0
        let w₀ : PhaseSpace N 2 0 := toRescaledFourier N 2 0 a (by norm_num) z₀
        let y₀ : PhaseSpace N 2 0 := kgTransformSkewInv (a := a) (by norm_num) (by norm_num) 1 1 w₀
        let H_nf : PhaseSpace N 2 0 → ℝ := fun w ↦
          hamH0Rescaled N 2 0 a (by norm_num) w +
            kgNormalFormSkew (a := a) (by norm_num) (by norm_num) 1 1 w +
            kgRemainderSkew (a := a) (by norm_num) (by norm_num) 1 1 w
        have hH_nf : ContDiff ℝ 2 H_nf :=
          let hle : (∞ : WithTop ℕ∞) ≤ ⊤ := le_top
          ((((contDiff_hamH0Rescaled N 2 0 a (by norm_num)).of_le hle).add
            ((isHomogHamClass_kgNormalFormSkew (a := a) (by norm_num) (by norm_num) 1
              1).contDiff.of_le hle)).add
            (contDiff_kgRemainderSkew (a := a) (by norm_num) (by norm_num) 1 1
              (theorem_3_1_dbc N (a := a) (s₁ := 0) (by norm_num : 1 / 2 < (2 : ℝ))
                (by norm_num : (2 : ℝ) < 5 / 2)
                (by norm_num) (by norm_num) le_rfl (by norm_num : 1 / 2 < (2 : ℝ) - 0) 1
                1).2.2.2.1)).of_le (by norm_num)
        let y : ℝ → PhaseSpace N 2 0 := fun t ↦
          cutoffHamFlow (phaseSymplecticForm N 2 0) hH_nf (kgRadiusDBC_pos 2 a 1 1) t y₀
        let z : ℝ → PhaseSpace N 2 0 := fun t ↦
          fromRescaledFourier N 2 0 a (by norm_num)
            (kgTransformSkew (a := a) (by norm_num) (by norm_num) 1 1 (y t))
        let ψa : ℝ → PhaseSpace N 2 0 :=
          nlsPsiApprox N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl a φ_s
        ∀ z₁' z₂' : ℝ → PhaseSpace N 2 0,
          z (Real.pi / 2) = μ • nlsZApprox N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl a φ_s
            (Real.pi / 2) + μ ^ 2 • z₁' (Real.pi / 2) + μ ^ 3 • z₂' (Real.pi / 2) →
          ‖z₁' (Real.pi / 2) - dbcZ1NF 1 y ψa (Real.pi / 2)‖ ≤ C * μ →
          B < ‖z₂' (Real.pi / 2)‖) := by
  intro a T φ₀ φ₀_0
  obtain ⟨φ_ref, φ_sob_ref, μ_star, C_rem, hμ_pos, hμ_le1, hCrem_nn, hPDE, hφ0_eval, hEval,
    hDecomp⟩ :=
    dbc_s2_trajectory_decomposition
  have ha0 : (0 : ℝ) ≤ a := by dsimp [a]; norm_num
  have ha1 : a < 1 / 3 := by dsimp [a]; norm_num
  have hmain_lb : ∀ B : ℝ, ∀ N₀ : ℕ, ∃ N ≥ N₀, latticeSpacing N ≤ μ_star ∧
      let μ := latticeSpacing N
      let T_dom := T / μ ^ 2
      let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 4) le_rfl
        (φ_sob_ref τ)
      let z₀ : PhaseSpace N 2 0 := μ • gridEmbed N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl φ₀_0
      let w₀ : PhaseSpace N 2 0 := toRescaledFourier N 2 0 a (by norm_num) z₀
      let y₀ : PhaseSpace N 2 0 := kgTransformSkewInv (a := a) (by norm_num) (by norm_num) 1 1 w₀
      let H_nf : PhaseSpace N 2 0 → ℝ := fun w ↦
        hamH0Rescaled N 2 0 a (by norm_num) w +
          kgNormalFormSkew (a := a) (by norm_num) (by norm_num) 1 1 w +
          kgRemainderSkew (a := a) (by norm_num) (by norm_num) 1 1 w
      have hH_nf : ContDiff ℝ 2 H_nf :=
        let hle : (∞ : WithTop ℕ∞) ≤ ⊤ := le_top
        ((((contDiff_hamH0Rescaled N 2 0 a (by norm_num)).of_le hle).add
          ((isHomogHamClass_kgNormalFormSkew (a := a) (by norm_num) (by norm_num) 1
            1).contDiff.of_le hle)).add
          (contDiff_kgRemainderSkew (a := a) (by norm_num) (by norm_num) 1 1
            (theorem_3_1_dbc N (a := a) (s₁ := 0) (by norm_num : 1 / 2 < (2 : ℝ))
              (by norm_num : (2 : ℝ) < 5 / 2)
              (by norm_num) (by norm_num) le_rfl (by norm_num : 1 / 2 < (2 : ℝ) - 0) 1
              1).2.2.2.1)).of_le (by norm_num)
      let y : ℝ → PhaseSpace N 2 0 := fun t ↦
        cutoffHamFlow (phaseSymplecticForm N 2 0) hH_nf (kgRadiusDBC_pos 2 a 1 1) t y₀
      let z : ℝ → PhaseSpace N 2 0 := fun t ↦
        fromRescaledFourier N 2 0 a (by norm_num)
          (kgTransformSkew (a := a) (by norm_num) (by norm_num) 1 1 (y t))
      let ψa : ℝ → PhaseSpace N 2 0 :=
        nlsPsiApprox N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl a φ_s
      z 0 = z₀ ∧
      (∀ t ∈ Set.Icc (-T_dom) T_dom,
        IsSkewSymmetric (z t) ∧
        HasDerivAt z ((phaseSymplecticForm N 2 0).hamiltonianVectorField
          (hamTotal a 1 1) (z t)) t) ∧
      B < ‖dbcZ2NF 1 y z ψa (Real.pi / 2)‖ := by
    intro B N₀
    let c_mode_nf : ℝ := ((1 / 180 : ℝ) * Real.sin (Real.pi / 8) ^ 2) * (1 / 12) *
      (7 / (Real.sqrt 5 * Real.pi ^ (3 / 2 : ℝ))) * Real.exp (-2) * (1 / 2)
    have hc_mode_nf : 0 < c_mode_nf := by
      have := sin_pi_div_eight_pos
      dsimp [c_mode_nf]; positivity
    let c_main_nf : ℝ := c_mode_nf / (2 * Real.sqrt Real.pi)
    have hc_main_nf : 0 < c_main_nf := by dsimp [c_main_nf]; positivity
    let thresh : ℝ := (c_main_nf / (max B 0 + C_rem + 1)) ^ 4
    have hthresh : 0 < thresh := by dsimp [thresh]; positivity
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (Real.pi / min μ_star thresh)
    let N : ℕ := max (max N₀ 31) M₀
    have hN31 : 31 ≤ N := (le_max_right _ _).trans (le_max_left _ _)
    have hN_ge : N₀ ≤ N := (le_max_left _ _).trans (le_max_left _ _)
    have hμ_le_min : latticeSpacing N ≤ min μ_star thresh := by
      have hmin_pos : 0 < min μ_star thresh := lt_min hμ_pos hthresh
      rw [latticeSpacing_def, div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      have h1 : Real.pi / min μ_star thresh < (M₀ : ℝ) := hM₀
      have h2 : (M₀ : ℝ) ≤ N := by exact_mod_cast le_max_right (max N₀ 31) M₀
      have := (div_lt_iff₀ hmin_pos).1 h1
      nlinarith
    have hN_star : latticeSpacing N ≤ μ_star := hμ_le_min.trans (min_le_left _ _)
    have hN_rate : latticeSpacing N ≤ thresh := hμ_le_min.trans (min_le_right _ _)
    obtain ⟨hz0, hode, _, hnf_err⟩ := hDecomp N hN_star
    refine ⟨N, hN_ge, hN_star, hz0, hode, ?_⟩
    dsimp only
    set μ := latticeSpacing N
    have hμ_posN : 0 < μ := latticeSpacing_pos N
    have hμ1 : μ ≤ 1 := hN_star.trans hμ_le1
    set φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 4) le_rfl
      (φ_sob_ref τ)
    set z₀ : PhaseSpace N 2 0 := μ • gridEmbed N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl φ₀_0
    set w₀ : PhaseSpace N 2 0 := toRescaledFourier N 2 0 a (by norm_num) z₀
    set y₀ : PhaseSpace N 2 0 := kgTransformSkewInv (a := a) (by norm_num) (by norm_num) 1 1 w₀
    let H_nf : PhaseSpace N 2 0 → ℝ := fun w ↦
      hamH0Rescaled N 2 0 a (by norm_num) w +
        kgNormalFormSkew (a := a) (by norm_num) (by norm_num) 1 1 w +
        kgRemainderSkew (a := a) (by norm_num) (by norm_num) 1 1 w
    have hH_nf : ContDiff ℝ 2 H_nf :=
      let hle : (∞ : WithTop ℕ∞) ≤ ⊤ := le_top
      ((((contDiff_hamH0Rescaled N 2 0 a (by norm_num)).of_le hle).add
        ((isHomogHamClass_kgNormalFormSkew (a := a) (by norm_num) (by norm_num) 1
          1).contDiff.of_le hle)).add
        (contDiff_kgRemainderSkew (a := a) (by norm_num) (by norm_num) 1 1
          (theorem_3_1_dbc N (a := a) (s₁ := 0) (by norm_num : 1 / 2 < (2 : ℝ))
            (by norm_num : (2 : ℝ) < 5 / 2)
            (by norm_num) (by norm_num) le_rfl (by norm_num : 1 / 2 < (2 : ℝ) - 0) 1
            1).2.2.2.1)).of_le (by norm_num)
    set y : ℝ → PhaseSpace N 2 0 := fun t ↦
      cutoffHamFlow (phaseSymplecticForm N 2 0) hH_nf (kgRadiusDBC_pos 2 a 1 1) t y₀
    set z : ℝ → PhaseSpace N 2 0 := fun t ↦
      fromRescaledFourier N 2 0 a (by norm_num)
        (kgTransformSkew (a := a) (by norm_num) (by norm_num) 1 1 (y t))
    set ψa : ℝ → PhaseSpace N 2 0 :=
      nlsPsiApprox N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl a φ_s
    set X1 : PhaseSpace N 2 0 → PhaseSpace N 2 0 :=
      (phaseSymplecticForm N 2 0).hamiltonianVectorField
        (kgGen1Skew (a := a) (by norm_num) (by norm_num) 1)
    set X10 : PhaseSpace N 2 0 → PhaseSpace N 2 0 :=
      (phaseSymplecticForm N 2 0).hamiltonianVectorField (chi10Skew 1)
    set rot : PhaseSpace N 2 0 → PhaseSpace N 2 0 :=
      fun w ↦ phaseRotation N 2 0 (fun k ↦ modeFreq N a k.1) (Real.pi / 2) w
    set z_rot : PhaseSpace N 2 0 := harmonicFlow N 2 0 (Real.pi / 2) z₀
    set main_nf : PhaseSpace N 2 0 :=
      (fromRescaledFourier N 2 0 a (by norm_num) (X1 z_rot) - X10 z_rot) -
        (fromRescaledFourier N 2 0 a (by norm_num) (rot (X1 z₀)) - rot (X1 z₀))
    have hmode_lb : ∀ m ∈ Finset.univ.filter (fun m : LatticeIdx N ↦
          Odd m.1 ∧ (N : ℤ) + 1 ≤ 4 * m.1 ∧ 2 * m.1 ≤ (N : ℤ) + 1),
        c_mode_nf * μ ^ (3 / 2 : ℝ) / (m.1 : ℝ) ^ 3 ≤ |main_nf.1.coeff m| := by
      intro m hm
      rw [Finset.mem_filter] at hm
      rcases hm with ⟨_, hm_odd, hm_low, hm_hi⟩
      exact main_nf_band_mode_lower_bound N (by omega) hm_odd hm_low hm_hi
    have hmain_norm : c_main_nf * μ ^ (5 / 2 : ℝ) ≤ ‖main_nf‖ :=
      norm_mode1_main_lower_bound N hN31 hc_mode_nf main_nf hmode_lb
    have htri : ‖main_nf‖ - C_rem * μ ^ (11 / 4 : ℝ) ≤
        ‖μ ^ 3 • dbcZ2NF 1 y z ψa (Real.pi / 2)‖ := by
      have h1 := norm_sub_norm_le main_nf
        (main_nf - μ ^ 3 • dbcZ2NF 1 y z ψa (Real.pi / 2))
      rw [sub_sub_cancel] at h1
      have h2 : ‖main_nf - μ ^ 3 • dbcZ2NF 1 y z ψa (Real.pi / 2)‖ ≤
          C_rem * μ ^ (11 / 4 : ℝ) := by
        rw [norm_sub_rev]; exact hnf_err
      linarith
    have hnorm_z2 : ‖μ ^ 3 • dbcZ2NF 1 y z ψa (Real.pi / 2)‖ =
        μ ^ 3 * ‖dbcZ2NF 1 y z ψa (Real.pi / 2)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hμ_posN.le 3)]
    have hμ3_pos : 0 < μ ^ 3 := pow_pos hμ_posN 3
    have hdiv1 : μ ^ (5 / 2 : ℝ) / μ ^ 3 = μ ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast μ 3, ← Real.rpow_sub hμ_posN]; norm_num
    have hdiv2 : μ ^ (11 / 4 : ℝ) / μ ^ 3 = μ ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_natCast μ 3, ← Real.rpow_sub hμ_posN]; norm_num
    have hlb_final : c_main_nf * μ ^ (-(1 / 2 : ℝ)) - C_rem * μ ^ (-(1 / 4 : ℝ)) ≤
        ‖dbcZ2NF 1 y z ψa (Real.pi / 2)‖ := by
      calc c_main_nf * μ ^ (-(1 / 2 : ℝ)) - C_rem * μ ^ (-(1 / 4 : ℝ))
          = (c_main_nf * μ ^ (5 / 2 : ℝ) - C_rem * μ ^ (11 / 4 : ℝ)) / μ ^ 3 := by
            rw [sub_div, mul_div_assoc, mul_div_assoc, hdiv1, hdiv2]
        _ ≤ (‖main_nf‖ - C_rem * μ ^ (11 / 4 : ℝ)) / μ ^ 3 := by gcongr
        _ ≤ (μ ^ 3 * ‖dbcZ2NF 1 y z ψa (Real.pi / 2)‖) / μ ^ 3 := by
            rw [← hnorm_z2]; gcongr
        _ = ‖dbcZ2NF 1 y z ψa (Real.pi / 2)‖ := mul_div_cancel_left₀ _ hμ3_pos.ne'
    have hμ14_le : μ ^ (1 / 4 : ℝ) ≤ c_main_nf / (max B 0 + C_rem + 1) := by
      rw [← Real.rpow_le_rpow_iff (by positivity : 0 ≤ μ ^ (1 / 4 : ℝ)) (by positivity)
        (by norm_num : (0 : ℝ) < 4), ← Real.rpow_mul hμ_posN.le,
        show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact hN_rate
    have hden_pos : 0 < max B 0 + C_rem + 1 := by positivity
    have hmul_14 : (max B 0 + C_rem + 1) * μ ^ (1 / 4 : ℝ) ≤ c_main_nf :=
      (mul_le_mul_of_nonneg_left hμ14_le hden_pos.le).trans_eq (mul_div_cancel₀ _ hden_pos.ne')
    have hpow_m14 : μ ^ (1 / 4 : ℝ) * μ ^ (-(1 / 2 : ℝ)) = μ ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hμ_posN]; norm_num
    have hm12_pos : 0 ≤ μ ^ (-(1 / 2 : ℝ)) := (Real.rpow_pos_of_pos hμ_posN _).le
    have hmul_m14 :
        (max B 0 + C_rem + 1) * μ ^ (-(1 / 4 : ℝ)) ≤ c_main_nf * μ ^ (-(1 / 2 : ℝ)) := by
      calc (max B 0 + C_rem + 1) * μ ^ (-(1 / 4 : ℝ))
          = ((max B 0 + C_rem + 1) * μ ^ (1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ)) := by
            rw [← hpow_m14]; ring
        _ ≤ c_main_nf * μ ^ (-(1 / 2 : ℝ)) := by gcongr
    have hm14_ge1 : (1 : ℝ) ≤ μ ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg hμ_posN.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hμ_posN _)).2
        (Real.rpow_le_one hμ_posN.le hμ1 (by norm_num))
    have hmaxB_mul : max B 0 + 1 ≤ (max B 0 + 1) * μ ^ (-(1 / 4 : ℝ)) :=
      le_mul_of_one_le_right (by positivity) hm14_ge1
    rw [add_mul, add_mul] at hmul_m14
    linarith [le_max_left B 0, le_max_right B 0]
  refine ⟨φ_ref, φ_sob_ref, μ_star, hμ_pos, hPDE, hφ0_eval, hEval, hmain_lb, ?_⟩
  intro C B hC N₀
  obtain ⟨N, hN_ge, hN_star, _, _, hB_gt⟩ := hmain_lb (B + C) N₀
  refine ⟨N, hN_ge, hN_star, fun z₁' z₂' hsplit hdiff ↦ ?_⟩
  set μ := latticeSpacing N
  have hμ_posN : 0 < μ := latticeSpacing_pos N
  have hμ3_ne : μ ^ 3 ≠ 0 := pow_ne_zero 3 hμ_posN.ne'
  set φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 4) le_rfl
    (φ_sob_ref τ)
  set z₀ : PhaseSpace N 2 0 := μ • gridEmbed N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl φ₀_0
  set w₀ : PhaseSpace N 2 0 := toRescaledFourier N 2 0 a (by norm_num) z₀
  set y₀ : PhaseSpace N 2 0 := kgTransformSkewInv (a := a) (by norm_num) (by norm_num) 1 1 w₀
  let H_nf : PhaseSpace N 2 0 → ℝ := fun w ↦
    hamH0Rescaled N 2 0 a (by norm_num) w +
      kgNormalFormSkew (a := a) (by norm_num) (by norm_num) 1 1 w +
      kgRemainderSkew (a := a) (by norm_num) (by norm_num) 1 1 w
  have hH_nf : ContDiff ℝ 2 H_nf :=
    let hle : (∞ : WithTop ℕ∞) ≤ ⊤ := le_top
    ((((contDiff_hamH0Rescaled N 2 0 a (by norm_num)).of_le hle).add
      ((isHomogHamClass_kgNormalFormSkew (a := a) (by norm_num) (by norm_num) 1 1).contDiff.of_le
        hle)).add
      (contDiff_kgRemainderSkew (a := a) (by norm_num) (by norm_num) 1 1
        (theorem_3_1_dbc N (a := a) (s₁ := 0) (by norm_num : 1 / 2 < (2 : ℝ))
          (by norm_num : (2 : ℝ) < 5 / 2)
          (by norm_num) (by norm_num) le_rfl (by norm_num : 1 / 2 < (2 : ℝ) - 0) 1
          1).2.2.2.1)).of_le (by norm_num)
  set y : ℝ → PhaseSpace N 2 0 := fun t ↦
    cutoffHamFlow (phaseSymplecticForm N 2 0) hH_nf (kgRadiusDBC_pos 2 a 1 1) t y₀
  set z : ℝ → PhaseSpace N 2 0 := fun t ↦
    fromRescaledFourier N 2 0 a (by norm_num)
      (kgTransformSkew (a := a) (by norm_num) (by norm_num) 1 1 (y t))
  set ψa : ℝ → PhaseSpace N 2 0 :=
    nlsPsiApprox N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl a φ_s
  have hz_orig := dbc_secondOrder_split 1 y z ψa (Real.pi / 2)
  have hz_eq : μ ^ 3 • (dbcZ2NF 1 y z ψa (Real.pi / 2) - z₂' (Real.pi / 2)) =
      μ ^ 2 • (z₁' (Real.pi / 2) - dbcZ1NF 1 y ψa (Real.pi / 2)) := by
    rw [smul_sub, smul_sub]
    have hψa_def : ψa (Real.pi / 2) =
        μ • nlsZApprox N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl a φ_s (Real.pi / 2) :=
      nlsPsiApprox_def N _ le_rfl a φ_s (Real.pi / 2)
    rw [← hψa_def] at hsplit
    rw [show latticeSpacing N = μ from rfl] at hz_orig hsplit
    rw [hsplit] at hz_orig
    have hz_diff := congrArg (fun v : PhaseSpace N 2 0 ↦
      v - (ψa (Real.pi / 2) + μ ^ 2 • dbcZ1NF 1 y ψa (Real.pi / 2) +
        μ ^ 3 • z₂' (Real.pi / 2))) hz_orig
    abel_nf at hz_diff ⊢
    exact hz_diff.symm
  have hdiff_z2 : ‖dbcZ2NF 1 y z ψa (Real.pi / 2) - z₂' (Real.pi / 2)‖ ≤ C := by
    have hnorm_eq := congrArg norm hz_eq
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hμ_posN.le 3),
      Real.norm_of_nonneg (sq_nonneg μ)] at hnorm_eq
    have hle : μ ^ 3 * ‖dbcZ2NF 1 y z ψa (Real.pi / 2) - z₂' (Real.pi / 2)‖ ≤ μ ^ 3 * C := by
      calc μ ^ 3 * ‖dbcZ2NF 1 y z ψa (Real.pi / 2) - z₂' (Real.pi / 2)‖
          = μ ^ 2 * ‖z₁' (Real.pi / 2) - dbcZ1NF 1 y ψa (Real.pi / 2)‖ := hnorm_eq
        _ ≤ μ ^ 2 * (C * μ) := mul_le_mul_of_nonneg_left hdiff (sq_nonneg μ)
        _ = μ ^ 3 * C := by ring
    exact le_of_mul_le_mul_left hle (pow_pos hμ_posN 3)
  have htri := norm_sub_norm_le (dbcZ2NF 1 y z ψa (Real.pi / 2))
    (dbcZ2NF 1 y z ψa (Real.pi / 2) - z₂' (Real.pi / 2))
  rw [sub_sub_cancel] at htri
  linarith

/-- **Genuine `s = 2, b = 1 / 4` trajectory counterexample for Theorem `2.2` (`\label{t.22.1}`)**:
For `s = 2` and `b = 1 / 4 ≤ s - 3 / 2`, with `a = 1 / 100`, `α = 1`, `β = 1`, `T = π / 2`, and
`φ₀ = phiZeroDatumUnit 2 1` (`‖φ₀‖ = 1`), for every `C : ℝ` and `μ₀ > 0`, there exists `N ≥ N₀` with
`μ = latticeSpacing N ≤ μ₀` and `|π/2| ≤ T / μ^{1/4}` such that on **any** NLS solution `(φ, φ_sob)`
and **any** exact `hamTotal` trajectory `z` starting from `z₀`, the first-order error
`z₁(t) = μ⁻² (z(t) - μ z^a(t))` satisfies `C * μ^{3/4} < ‖z₁(π/2) - dbcZ10(π/2)‖_{2,0}`. -/
theorem erratum_theorem_2_2_s2_b14_trajectory_counterexample :
    let s : ℝ := 2
    let b : ℝ := 1 / 4
    let a : ℝ := 1 / 100
    let T : ℝ := Real.pi / 2
    let φ₀ : AnalyticCircleSobolev s 1 := phiZeroDatumUnit s 1
    let φ₀_0 : AnalyticCircleSobolev s 0 := expToSobolevLift s s zero_lt_one φ₀
    b ≤ s - 3 / 2 ∧
    ∀ C μ₀ : ℝ, 0 < μ₀ → ∀ N₀ : ℕ, ∃ N ≥ N₀, latticeSpacing N ≤ μ₀ ∧
      let μ := latticeSpacing N
      let T_dom := T / μ ^ 2
      |Real.pi / 2| ≤ T / μ ^ b ∧
      ∀ (φ : ℝ → ℝ → ℂ) (φ_sob : ℝ → AnalyticCircleSobolev (s + 4) 0),
        IsTwoSidedPeriodicNLS (nlsGamma a 1 1) (a * T) φ →
        (∀ x : ℝ, φ 0 x = evalPaper (by norm_num : 1 / 2 < s) zero_le_one φ₀ x) →
        (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ,
          evalPaper (by norm_num : (1 / 2 : ℝ) < s + 4) le_rfl (φ_sob τ) x = φ τ x) →
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by norm_num : s ≤ s + 4) le_rfl
          (φ_sob τ)
        let z₀ : PhaseSpace N s 0 := μ • gridEmbed N (by norm_num : 1 / 2 < s) le_rfl φ₀_0
        ∀ z z₁ : ℝ → PhaseSpace N s 0,
          z 0 = z₀ →
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (hamTotal a 1 1) (z t)) t ∧
            z t = μ • nlsZApprox N (by norm_num : 1 / 2 < s) le_rfl a φ_s t + μ ^ 2 • z₁ t) →
          C * μ ^ (1 - b) < ‖z₁ (Real.pi / 2) -
            dbcZ10 N (by norm_num : 1 / 2 < s) a 1 φ₀_0 (Real.pi / 2)‖ := by
  refine ⟨by norm_num, fun C μ₀ hμ₀ N₀ ↦ ?_⟩
  let a : ℝ := 1 / 100
  let T : ℝ := Real.pi / 2
  let φ₀ : AnalyticCircleSobolev 2 1 := phiZeroDatumUnit 2 1
  let φ₀_0 : AnalyticCircleSobolev 2 0 := expToSobolevLift 2 2 zero_lt_one φ₀
  obtain ⟨φ_ref, φ_sob_ref, μ_star, C_rem, hμ_pos, hμ_le1, hCrem_nn, hPDE_ref, hφ0_ref,
    hEval_ref, hDecomp⟩ := dbc_s2_trajectory_decomposition
  have ha_pos : (0 : ℝ) < a := by dsimp [a]; norm_num
  have ha0 : (0 : ℝ) ≤ a := ha_pos.le
  have ha1 : a < 1 / 3 := by dsimp [a]; norm_num
  let c_mode : ℝ := ((3 / 10 : ℝ) * (1 / 60 * Real.sin (Real.pi / 8) ^ 2)) *
    (7 / (Real.sqrt 5 * Real.pi ^ (3 / 2 : ℝ))) * Real.exp (-2) * (1 / 2)
  have hc_mode : 0 < c_mode := by
    have := sin_pi_div_eight_pos
    dsimp [c_mode]; positivity
  let c_main : ℝ := c_mode / (2 * Real.sqrt Real.pi)
  have hc_main : 0 < c_main := by dsimp [c_main]; positivity
  let μ_freq : ℝ := Real.sqrt ((3 / 10 : ℝ) * (1 / 60 * Real.sin (Real.pi / 8) ^ 2) / 5)
  have hμ_freq : 0 < μ_freq := by
    have := sin_pi_div_eight_pos
    dsimp [μ_freq]; positivity
  let μ_rate : ℝ := (c_main / (max C 0 + C_rem + 1)) ^ 4
  have hμ_rate : 0 < μ_rate := by dsimp [μ_rate]; positivity
  let μ_cap : ℝ := min (min μ_star μ₀) (min μ_freq μ_rate)
  have hμ_cap : 0 < μ_cap := lt_min (lt_min hμ_pos hμ₀) (lt_min hμ_freq hμ_rate)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (Real.pi / μ_cap)
  let N : ℕ := max (max N₀ 31) M₀
  have hN31 : 31 ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hN2 : 2 ≤ N := by omega
  have hN_ge : N₀ ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hμ_le_cap : latticeSpacing N ≤ μ_cap := by
    rw [latticeSpacing_def, div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
    have h1 : Real.pi / μ_cap < (M₀ : ℝ) := hM₀
    have h2 : (M₀ : ℝ) ≤ N := by exact_mod_cast le_max_right (max N₀ 31) M₀
    have := (div_lt_iff₀ hμ_cap).1 h1
    nlinarith
  have hN_star : latticeSpacing N ≤ μ_star :=
    hμ_le_cap.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hN_μ₀ : latticeSpacing N ≤ μ₀ :=
    hμ_le_cap.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hN_freq : latticeSpacing N ≤ μ_freq :=
    hμ_le_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hN_rate : latticeSpacing N ≤ μ_rate :=
    hμ_le_cap.trans ((min_le_right _ _).trans (min_le_right _ _))
  set μ := latticeSpacing N
  have hμ_posN : 0 < μ := latticeSpacing_pos N
  have hμ1 : μ ≤ 1 := hN_star.trans hμ_le1
  have htb : |Real.pi / 2| ≤ T / μ ^ (1 / 4 : ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    exact le_div_self (by positivity) (Real.rpow_pos_of_pos hμ_posN _)
      (Real.rpow_le_one hμ_posN.le hμ1 (by norm_num))
  obtain ⟨hz0_ref, hode_ref, hz_err_ref, _⟩ := hDecomp N hN_star
  refine ⟨N, hN_ge, hN_μ₀, htb, fun φ φ_sob hPDE hφ0 hEval z z₁ hz0 hprop ↦ ?_⟩
  set T_dom := T / μ ^ 2
  have hT_dom : 0 ≤ T_dom := div_nonneg (by positivity) (sq_nonneg _)
  have hpi2_dom : Real.pi / 2 ∈ Set.Icc (-T_dom) T_dom := by
    have hle : Real.pi / 2 ≤ T / μ ^ (1 / 4 : ℝ) := by
      simpa only [abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2)] using htb
    have hb2 : T / μ ^ (1 / 4 : ℝ) ≤ T_dom := by
      dsimp only [T_dom]
      refine div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hμ_posN) ?_
      rw [← Real.rpow_natCast μ 2]
      exact Real.rpow_le_rpow_of_exponent_ge hμ_posN hμ1 (by norm_num)
    exact ⟨by linarith [Real.pi_pos], hle.trans hb2⟩
  set φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 4) le_rfl
    (φ_sob τ)
  set φ_s_ref := fun τ ↦ AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 4) le_rfl
    (φ_sob_ref τ)
  set z₀ : PhaseSpace N 2 0 := μ • gridEmbed N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl φ₀_0
  set w₀ : PhaseSpace N 2 0 := toRescaledFourier N 2 0 a (by norm_num) z₀
  set y₀ : PhaseSpace N 2 0 := kgTransformSkewInv (a := a) (by norm_num) (by norm_num) 1 1 w₀
  let H_nf : PhaseSpace N 2 0 → ℝ := fun w ↦
    hamH0Rescaled N 2 0 a (by norm_num) w +
      kgNormalFormSkew (a := a) (by norm_num) (by norm_num) 1 1 w +
      kgRemainderSkew (a := a) (by norm_num) (by norm_num) 1 1 w
  have hH_nf : ContDiff ℝ 2 H_nf :=
    let hle : (∞ : WithTop ℕ∞) ≤ ⊤ := le_top
    ((((contDiff_hamH0Rescaled N 2 0 a (by norm_num)).of_le hle).add
      ((isHomogHamClass_kgNormalFormSkew (a := a) (by norm_num) (by norm_num) 1 1).contDiff.of_le
        hle)).add
      (contDiff_kgRemainderSkew (a := a) (by norm_num) (by norm_num) 1 1
        (theorem_3_1_dbc N (a := a) (s₁ := 0) (by norm_num : 1 / 2 < (2 : ℝ))
          (by norm_num : (2 : ℝ) < 5 / 2)
          (by norm_num) (by norm_num) le_rfl (by norm_num : 1 / 2 < (2 : ℝ) - 0) 1
          1).2.2.2.1)).of_le (by norm_num)
  set y : ℝ → PhaseSpace N 2 0 := fun t ↦
    cutoffHamFlow (phaseSymplecticForm N 2 0) hH_nf (kgRadiusDBC_pos 2 a 1 1) t y₀
  set z_ref : ℝ → PhaseSpace N 2 0 := fun t ↦
    fromRescaledFourier N 2 0 a (by norm_num)
      (kgTransformSkew (a := a) (by norm_num) (by norm_num) 1 1 (y t))
  have hz_eq_ref : z (Real.pi / 2) = z_ref (Real.pi / 2) :=
    unique_hamTotal_traj hT_dom (hz0.trans hz0_ref.symm)
      (fun t ht ↦ (hode_ref t ht).2) (fun t ht ↦ (hprop t ht).1) (Real.pi / 2) hpi2_dom
  have hφ_eq_ref : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), φ_s τ = φ_s_ref τ := fun τ hτ ↦ by
    have hp := hPDE.eq_of_init_eq hPDE_ref fun x ↦ (hφ0 x).trans (hφ0_ref x).symm
    have hsob : φ_sob τ = φ_sob_ref τ := by
      apply evalPaper_injective (by norm_num : (1 / 2 : ℝ) < 2 + 4) le_rfl
      ext x
      rw [hEval τ hτ x, hEval_ref τ hτ x, hp τ hτ x]
    ext k; simp [φ_s, φ_s_ref, hsob]
  have hτ_pi2 : a * μ ^ 2 * (Real.pi / 2) ∈ Set.Icc (-(a * T)) (a * T) :=
    scaled_time_mem_Icc ha_pos hμ_posN
      (show Real.pi / 2 ∈ Set.Icc (-((a * T) / (a * μ ^ 2))) ((a * T) / (a * μ ^ 2)) by
        convert hpi2_dom using 2 <;> rw [mul_div_mul_left _ _ ha_pos.ne'])
  have hza_eq_ref : nlsZApprox N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl a φ_s (Real.pi / 2) =
      nlsZApprox N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl a φ_s_ref (Real.pi / 2) := by
    rw [nlsZApprox_def, nlsZApprox_def, hφ_eq_ref _ hτ_pi2]
  have hz1_eq : μ ^ 2 • z₁ (Real.pi / 2) =
      z_ref (Real.pi / 2) -
        nlsPsiApprox N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl a φ_s_ref (Real.pi / 2) := by
    have hsp := (hprop (Real.pi / 2) hpi2_dom).2
    rw [hz_eq_ref, hza_eq_ref] at hsp
    rw [nlsPsiApprox_def]
    have hsp' := congrArg (fun v : PhaseSpace N 2 0 ↦
      v - μ • nlsZApprox N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl a φ_s_ref (Real.pi / 2)) hsp
    rw [add_sub_cancel_left] at hsp'
    exact hsp'.symm
  set X1 : PhaseSpace N 2 0 → PhaseSpace N 2 0 :=
    (phaseSymplecticForm N 2 0).hamiltonianVectorField
      (kgGen1Skew (a := a) (by norm_num) (by norm_num) 1)
  set X10 : PhaseSpace N 2 0 → PhaseSpace N 2 0 :=
    (phaseSymplecticForm N 2 0).hamiltonianVectorField (chi10Skew 1)
  set rot : PhaseSpace N 2 0 → PhaseSpace N 2 0 :=
    fun w ↦ phaseRotation N 2 0 (fun k ↦ modeFreq N a k.1) (Real.pi / 2) w
  set z_rot : PhaseSpace N 2 0 := harmonicFlow N 2 0 (Real.pi / 2) z₀
  set main : PhaseSpace N 2 0 :=
    (fromRescaledFourier N 2 0 a (by norm_num) (X1 z_rot) - X10 z_rot) -
      (fromRescaledFourier N 2 0 a (by norm_num) (rot (X1 z₀)) - rot (X10 z₀))
  have hmode_lb : ∀ m ∈ Finset.univ.filter (fun m : LatticeIdx N ↦
        Odd m.1 ∧ (N : ℤ) + 1 ≤ 4 * m.1 ∧ 2 * m.1 ≤ (N : ℤ) + 1),
      c_mode * μ ^ (3 / 2 : ℝ) / (m.1 : ℝ) ^ 3 ≤ |main.1.coeff m| := by
    intro m hm
    rw [Finset.mem_filter] at hm
    rcases hm with ⟨_, hm_odd, hm_low, hm_hi⟩
    exact main_band_mode_lower_bound N (by omega) hm_odd hm_low hm_hi hN_freq
  have hmain_norm : c_main * μ ^ (5 / 2 : ℝ) ≤ ‖main‖ :=
    norm_mode1_main_lower_bound N hN31 hc_mode main hmode_lb
  set diff := z₁ (Real.pi / 2) -
    dbcZ10 N (by norm_num : 1 / 2 < (2 : ℝ)) a 1 φ₀_0 (Real.pi / 2)
  have hsub_bd : ‖main - μ ^ 2 • diff‖ ≤ C_rem * μ ^ (11 / 4 : ℝ) := by
    dsimp only [diff]
    rw [norm_sub_rev, smul_sub, hz1_eq]
    exact hz_err_ref
  have htri : ‖main‖ - C_rem * μ ^ (11 / 4 : ℝ) ≤ ‖μ ^ 2 • diff‖ := by
    have h1 := norm_sub_norm_le main (main - μ ^ 2 • diff)
    rw [sub_sub_cancel] at h1
    linarith
  have hnorm_diff : ‖μ ^ 2 • diff‖ = μ ^ 2 * ‖diff‖ := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg μ)]
  have hμ2_pos : 0 < μ ^ 2 := sq_pos_of_pos hμ_posN
  have hdiv1 : μ ^ (5 / 2 : ℝ) / μ ^ 2 = μ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast μ 2, ← Real.rpow_sub hμ_posN]; norm_num
  have hdiv2 : μ ^ (11 / 4 : ℝ) / μ ^ 2 = μ ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast μ 2, ← Real.rpow_sub hμ_posN]; norm_num
  have hdiff_lb : c_main * μ ^ (1 / 2 : ℝ) - C_rem * μ ^ (3 / 4 : ℝ) ≤ ‖diff‖ := by
    calc c_main * μ ^ (1 / 2 : ℝ) - C_rem * μ ^ (3 / 4 : ℝ)
        = (c_main * μ ^ (5 / 2 : ℝ) - C_rem * μ ^ (11 / 4 : ℝ)) / μ ^ 2 := by
          rw [sub_div, mul_div_assoc, mul_div_assoc, hdiv1, hdiv2]
      _ ≤ (‖main‖ - C_rem * μ ^ (11 / 4 : ℝ)) / μ ^ 2 := by gcongr
      _ ≤ (μ ^ 2 * ‖diff‖) / μ ^ 2 := by
          rw [← hnorm_diff]; gcongr
      _ = ‖diff‖ := mul_div_cancel_left₀ _ hμ2_pos.ne'
  have hμ14_le : μ ^ (1 / 4 : ℝ) ≤ c_main / (max C 0 + C_rem + 1) := by
    rw [← Real.rpow_le_rpow_iff (by positivity : 0 ≤ μ ^ (1 / 4 : ℝ)) (by positivity)
      (by norm_num : (0 : ℝ) < 4), ← Real.rpow_mul hμ_posN.le,
      show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hN_rate
  have hden_pos : 0 < max C 0 + C_rem + 1 := by positivity
  have hmul_14 : (max C 0 + C_rem + 1) * μ ^ (1 / 4 : ℝ) ≤ c_main :=
    (mul_le_mul_of_nonneg_left hμ14_le hden_pos.le).trans_eq (mul_div_cancel₀ _ hden_pos.ne')
  have hpow34 : μ ^ (1 / 4 : ℝ) * μ ^ (1 / 2 : ℝ) = μ ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hμ_posN]; norm_num
  have hmul_34 : (max C 0 + C_rem + 1) * μ ^ (3 / 4 : ℝ) ≤ c_main * μ ^ (1 / 2 : ℝ) := by
    calc (max C 0 + C_rem + 1) * μ ^ (3 / 4 : ℝ)
        = ((max C 0 + C_rem + 1) * μ ^ (1 / 4 : ℝ)) * μ ^ (1 / 2 : ℝ) := by
          rw [← hpow34]; ring
      _ ≤ c_main * μ ^ (1 / 2 : ℝ) := by gcongr
  have hμ34_pos : 0 < μ ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hμ_posN _
  have hC_le : C * μ ^ (3 / 4 : ℝ) ≤ max C 0 * μ ^ (3 / 4 : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) hμ34_pos.le
  have hexp_eq : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  change C * μ ^ ((1 : ℝ) - 1 / 4) < ‖diff‖
  rw [hexp_eq]
  rw [add_mul, add_mul, one_mul] at hmul_34
  linarith

end Papers.arxiv_0802_2211

end
