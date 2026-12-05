module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojun Tang, Ruoheng Liu, Predrag
   Spasojevic, H. Vincent Poor, "Interference-Assisted Secret Communication", arXiv:0804.1382
   (v1), https://arxiv.org/abs/0804.1382, DOI: https://doi.org/10.1109/TIT.2011.2121450.
   Original paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0804_1382.GaussianChannel
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.Positivity

/-!
# Optimal Power Control, Unconstrained Secrecy Limits, and Numerical Examples

Formalization of Sections V-B, V-C, and VI
of `arXiv:0804.1382v1` under standard Lean axioms (`IASC_v10.tex`):
- **V-B** (`566–605`): `optimalPowerControl` (Eqs. (18)–(20)),
  `optimalSecrecyRate`, `optimalPowerControl_feasible`, Theorem 3
  (`gaussianSecrecyRate_le_optimalPowerControl`, `optimalSecrecyRate_isGreatest`), and wiretap /
  no-control remarks (`gaussianWiretapCapacity_le_optimalSecrecyRate`, strict improvement lemmas).
- **V-C** (`607–639`): GWT limits (Eq. (21): `tendsto_gaussianWiretapCapacity_atTop`,
  `tendsto_gaussianWiretapCapacity_zero_atTop`), `unconstrainedGaussianSecrecyRate`, Theorem 4
  (Eq. (22): `tendsto_optimalSecrecyRate_atTop{_strong,_weak,_zero}`), doubling & relay remarks.
- **VI** (`640–661`, Figs. 6–7): `optimalPowerControl_ex1`,
  `optimalPowerControl_ex2`, `optimalSecrecyRate_ex_two_two_eq_zero_of_three_le`, GWT / WT-HI
  monotonicity on `[0, 1]`, `[1, √3]`, `[√3, 3]`, `optimalSecrecyRate_ex_two_two_strong_eq`,
  and exact maximum `isMaxOn_optimalSecrecyRate_ex_two_two_sqrt_three` (`1.73 < √3 < 1.74`).
-/

public section

noncomputable section

namespace Papers.arxiv_0804_1382

open Filter Topology Real

/-! ### Optimal power control scheme and Theorem 3 -/

/-- Optimal power allocation `(P₁*, P₂*)` maximizing `gaussianSecrecyRate P₁ P₂ a` subject to
`0 ≤ P₁ ≤ Pbar₁` and `0 ≤ P₂ ≤ Pbar₂` (Eqs. (18)–(20)). -/
def optimalPowerControl (Pbar₁ Pbar₂ a : ℝ) : ℝ × ℝ :=
  if 1 ≤ a then if a - 1 < Pbar₂ then (min Pbar₁ (a - 1), Pbar₂) else (0, 0)
  else (Pbar₁, min Pbar₂ ((Real.sqrt (1 + (1 + a) * Pbar₁) - 1) / (1 + a)))

theorem optimalPowerControl_def (Pbar₁ Pbar₂ a : ℝ) : optimalPowerControl Pbar₁ Pbar₂ a =
    if 1 ≤ a then if a - 1 < Pbar₂ then (min Pbar₁ (a - 1), Pbar₂) else (0, 0)
    else (Pbar₁, min Pbar₂ ((Real.sqrt (1 + (1 + a) * Pbar₁) - 1) / (1 + a))) := by rfl

@[simp, grind =] theorem optimalPowerControl_apply (Pbar₁ Pbar₂ a : ℝ) :
    optimalPowerControl Pbar₁ Pbar₂ a =
      if 1 ≤ a then if a - 1 < Pbar₂ then (min Pbar₁ (a - 1), Pbar₂) else (0, 0)
      else (Pbar₁, min Pbar₂ ((Real.sqrt (1 + (1 + a) * Pbar₁) - 1) / (1 + a))) := by rfl

theorem optimalPowerControl_strong_of_lt {Pbar₁ Pbar₂ a : ℝ} (ha : 1 ≤ a) (hP₂ : a - 1 < Pbar₂) :
    optimalPowerControl Pbar₁ Pbar₂ a = (min Pbar₁ (a - 1), Pbar₂) := by
  rw [optimalPowerControl_def, ite_eq_left_iff.mpr (fun nh ↦ absurd ha nh),
    ite_eq_left_iff.mpr (fun nh ↦ absurd hP₂ nh)]

theorem optimalPowerControl_strong_of_le {Pbar₁ Pbar₂ a : ℝ} (ha : 1 ≤ a) (hP₂ : Pbar₂ ≤ a - 1) :
    optimalPowerControl Pbar₁ Pbar₂ a = (0, 0) := by
  rw [optimalPowerControl_def, ite_eq_left_iff.mpr (fun nh ↦ absurd ha nh),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hP₂))]

theorem optimalPowerControl_weak {Pbar₁ Pbar₂ a : ℝ} (ha : a < 1) :
    optimalPowerControl Pbar₁ Pbar₂ a =
      (Pbar₁, min Pbar₂ ((Real.sqrt (1 + (1 + a) * Pbar₁) - 1) / (1 + a))) := by
  rw [optimalPowerControl_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ha))]

/-- Maximum Gaussian secrecy rate achieved under `optimalPowerControl Pbar₁ Pbar₂ a`. -/
def optimalSecrecyRate (Pbar₁ Pbar₂ a : ℝ) : ℝ :=
  gaussianSecrecyRate
    (optimalPowerControl Pbar₁ Pbar₂ a).1 (optimalPowerControl Pbar₁ Pbar₂ a).2 a

theorem optimalSecrecyRate_def (Pbar₁ Pbar₂ a : ℝ) : optimalSecrecyRate Pbar₁ Pbar₂ a =
    gaussianSecrecyRate
      (optimalPowerControl Pbar₁ Pbar₂ a).1 (optimalPowerControl Pbar₁ Pbar₂ a).2 a := by rfl

@[simp, grind =] theorem optimalSecrecyRate_apply (Pbar₁ Pbar₂ a : ℝ) :
    optimalSecrecyRate Pbar₁ Pbar₂ a = gaussianSecrecyRate
      (optimalPowerControl Pbar₁ Pbar₂ a).1 (optimalPowerControl Pbar₁ Pbar₂ a).2 a := by rfl

private lemma p2Star_nonneg {Pbar₁ a : ℝ} (hP₁ : 0 ≤ Pbar₁) (ha : 0 ≤ a) :
    0 ≤ (Real.sqrt (1 + (1 + a) * Pbar₁) - 1) / (1 + a) :=
  div_nonneg (sub_nonneg.mpr (Real.one_le_sqrt.mpr (by nlinarith))) (by linarith)

private lemma p2Star_pos {Pbar₁ a : ℝ} (hP₁ : 0 < Pbar₁) (ha : 0 ≤ a) :
    0 < (Real.sqrt (1 + (1 + a) * Pbar₁) - 1) / (1 + a) :=
  div_pos (sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by nlinarith : (1 : ℝ) ^ 2 < 1 + (1 + a) * Pbar₁)))
    (by linarith)

private lemma p2Star_sq_eq {Pbar₁ a : ℝ} (hP₁ : 0 ≤ Pbar₁) (ha : 0 ≤ a) :
    let q := (Real.sqrt (1 + (1 + a) * Pbar₁) - 1) / (1 + a)
    (1 + a) * q ^ 2 + 2 * q = Pbar₁ := by
  intro q
  have ha1 : 0 < 1 + a := by linarith
  have hq : (1 + a) * q + 1 = Real.sqrt (1 + (1 + a) * Pbar₁) := by
    dsimp only [q]; field_simp [ha1.ne']; ring
  have hsq : ((1 + a) * q + 1) ^ 2 = 1 + (1 + a) * Pbar₁ := by
    rw [hq, Real.sq_sqrt (by positivity)]
  exact mul_left_cancel₀ ha1.ne' (by linarith)

private lemma p2Star_le {Pbar₁ a : ℝ} (hP₁ : 0 ≤ Pbar₁) (ha : 0 ≤ a) :
    (Real.sqrt (1 + (1 + a) * Pbar₁) - 1) / (1 + a) ≤ Pbar₁ := by
  have h0 := p2Star_nonneg hP₁ ha; have hsq := p2Star_sq_eq hP₁ ha
  nlinarith [sq_nonneg ((Real.sqrt (1 + (1 + a) * Pbar₁) - 1) / (1 + a))]

private lemma p2Star_lt {Pbar₁ a : ℝ} (hP₁ : 0 < Pbar₁) (ha : 0 ≤ a) :
    (Real.sqrt (1 + (1 + a) * Pbar₁) - 1) / (1 + a) < Pbar₁ := by
  have hpos := p2Star_pos hP₁ ha; have hsq := p2Star_sq_eq hP₁.le ha
  nlinarith [sq_nonneg ((Real.sqrt (1 + (1 + a) * Pbar₁) - 1) / (1 + a))]

/-- Feasibility of `optimalPowerControl Pbar₁ Pbar₂ a`: `0 ≤ P₁* ≤ Pbar₁` and
`0 ≤ P₂* ≤ Pbar₂` for all `0 ≤ Pbar₁`, `0 ≤ Pbar₂`, and `0 ≤ a`. -/
theorem optimalPowerControl_feasible {Pbar₁ Pbar₂ a : ℝ}
    (hP₁ : 0 ≤ Pbar₁) (hP₂ : 0 ≤ Pbar₂) (ha : 0 ≤ a) :
    (0 ≤ (optimalPowerControl Pbar₁ Pbar₂ a).1 ∧
      (optimalPowerControl Pbar₁ Pbar₂ a).1 ≤ Pbar₁) ∧
    (0 ≤ (optimalPowerControl Pbar₁ Pbar₂ a).2 ∧
      (optimalPowerControl Pbar₁ Pbar₂ a).2 ≤ Pbar₂) := by
  by_cases ha1 : 1 ≤ a
  · by_cases hlt : a - 1 < Pbar₂
    · rw [optimalPowerControl_strong_of_lt ha1 hlt]
      exact ⟨⟨le_min hP₁ (by linarith), min_le_left _ _⟩, ⟨hP₂, le_rfl⟩⟩
    · rw [optimalPowerControl_strong_of_le ha1 (not_lt.mp hlt)]
      exact ⟨⟨le_rfl, hP₁⟩, ⟨le_rfl, hP₂⟩⟩
  · rw [optimalPowerControl_weak (not_le.mp ha1)]
    exact ⟨⟨hP₁, le_rfl⟩, ⟨le_min hP₂ (p2Star_nonneg hP₁ ha), min_le_left _ _⟩⟩

/-- Nonnegativity of `optimalSecrecyRate Pbar₁ Pbar₂ a`. -/
theorem optimalSecrecyRate_nonneg {Pbar₁ Pbar₂ a : ℝ}
    (hP₁ : 0 ≤ Pbar₁) (hP₂ : 0 ≤ Pbar₂) (ha : 0 ≤ a) :
    0 ≤ optimalSecrecyRate Pbar₁ Pbar₂ a :=
  let hf := optimalPowerControl_feasible hP₁ hP₂ ha
  gaussianSecrecyRate_nonneg hf.1.1 hf.2.1 ha

private lemma gaussianSecrecyRate_zero_zero (a : ℝ) : gaussianSecrecyRate 0 0 a = 0 := by
  rw [gaussianSecrecyRate_def]; split_ifs <;> simp [gaussianRateGain_zero]

/-- At `a = 1`, `optimalSecrecyRate Pbar₁ Pbar₂ 1 = 0` for all `0 ≤ Pbar₁` and `Pbar₂`. -/
theorem optimalSecrecyRate_at_one {Pbar₁ : ℝ} (hP₁ : 0 ≤ Pbar₁) (Pbar₂ : ℝ) :
    optimalSecrecyRate Pbar₁ Pbar₂ 1 = 0 := by
  rw [optimalSecrecyRate_def]
  by_cases hlt : (1 : ℝ) - 1 < Pbar₂
  · rw [optimalPowerControl_strong_of_lt le_rfl hlt]
    exact gaussianSecrecyRate_at_one (le_min hP₁ (by norm_num)) Pbar₂
  · rw [optimalPowerControl_strong_of_le le_rfl (not_lt.mp hlt), gaussianSecrecyRate_zero_zero]

/-- Under very strong interference `Pbar₂ ≤ a - 1` (`1 ≤ a`), `optimalSecrecyRate = 0`. -/
theorem optimalSecrecyRate_of_veryStrong {Pbar₁ Pbar₂ a : ℝ} (ha : 1 ≤ a) (hP₂ : Pbar₂ ≤ a - 1) :
    optimalSecrecyRate Pbar₁ Pbar₂ a = 0 := by
  rw [optimalSecrecyRate_def, optimalPowerControl_strong_of_le ha hP₂,
    gaussianSecrecyRate_zero_zero]

private lemma gaussianSecrecyRate_strong_gt {P₁ P₂ a : ℝ} (hvs : a < 1 + P₂)
    (ha1 : 1 ≤ a) (h12 : P₁ < P₂) (h1a : 1 + P₁ < a) :
    gaussianSecrecyRate P₁ P₂ a = gaussianRateGain P₁ - gaussianRateGain (a * P₁ / (1 + P₂)) := by
  rw [gaussianSecrecyRate_def]; split_ifs <;> first | rfl | exfalso; linarith

private lemma gaussianSecrecyRate_strong_le {P₁ P₂ a : ℝ} (hvs : a < 1 + P₂)
    (ha1 : 1 ≤ a) (h12 : P₁ < P₂) (h1a : a ≤ 1 + P₁) : gaussianSecrecyRate P₁ P₂ a =
      gaussianRateGain (P₁ + a * P₂) - gaussianRateGain (a * P₁ + P₂) := by
  rw [gaussianSecrecyRate_def]; split_ifs <;> first | rfl | exfalso; linarith

private lemma gaussianSecrecyRate_weak_gt {P₁ P₂ a : ℝ} (hP₂ : 0 ≤ P₂) (ha1 : a < 1)
    (h21 : P₂ < P₁) : gaussianSecrecyRate P₁ P₂ a =
      gaussianRateGain (P₁ / (1 + a * P₂)) - gaussianRateGain (a * P₁ / (1 + P₂)) := by
  rw [gaussianSecrecyRate_def]; split_ifs <;> first | rfl | exfalso; linarith

private lemma gaussianSecrecyRate_weak_le {P₁ P₂ a : ℝ} (hP₂ : 0 ≤ P₂) (ha1 : a < 1)
    (h12 : P₁ ≤ P₂) :
    gaussianSecrecyRate P₁ P₂ a = gaussianRateGain P₁ - gaussianRateGain (a * P₁) := by
  rw [gaussianSecrecyRate_def]; split_ifs <;> first | rfl | exfalso; linarith

private lemma rateGain_sub_eq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gaussianRateGain x - gaussianRateGain y = (1 / 2 : ℝ) * Real.logb 2 ((1 + x) / (1 + y)) :=
  gaussianRateGain_sub_eq (by linarith) (by linarith)

private lemma rateGain_diff_le {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (h : (1 + x) * (1 + w) ≤ (1 + z) * (1 + y)) :
    gaussianRateGain x - gaussianRateGain y ≤ gaussianRateGain z - gaussianRateGain w := by
  rw [rateGain_sub_eq_of_nonneg hx hy, rateGain_sub_eq_of_nonneg hz hw]
  refine mul_le_mul_of_nonneg_left ((Real.logb_le_logb (by norm_num)
    (div_pos (by linarith) (by linarith)) (div_pos (by linarith) (by linarith))).mpr
    ((div_le_div_iff₀ (by linarith) (by linarith)).mpr h)) (by norm_num)

private lemma rateGain_diff_lt {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (h : (1 + x) * (1 + w) < (1 + z) * (1 + y)) :
    gaussianRateGain x - gaussianRateGain y < gaussianRateGain z - gaussianRateGain w := by
  rw [rateGain_sub_eq_of_nonneg hx hy, rateGain_sub_eq_of_nonneg hz hw]
  refine mul_lt_mul_of_pos_left ((Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2)
    (div_pos (by linarith) (by linarith)) (div_pos (by linarith) (by linarith))).mpr
    ((div_lt_div_iff₀ (by linarith) (by linarith)).mpr h)) (by norm_num)

private lemma strong_mono_snd {P₁ P₂ Pbar₂ a : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (h2 : P₂ ≤ Pbar₂) (ha : 1 ≤ a) :
    gaussianSecrecyRate P₁ P₂ a ≤ gaussianSecrecyRate P₁ Pbar₂ a := by
  have hPbar₂ : 0 ≤ Pbar₂ := hP₂.trans h2
  by_cases hvs : 1 + P₂ ≤ a
  · rw [gaussianSecrecyRate_of_veryStrong hvs]
    exact gaussianSecrecyRate_nonneg hP₁ hPbar₂ (by linarith)
  have hvs₁ : a < 1 + P₂ := not_le.mp hvs
  have hvs₂ : a < 1 + Pbar₂ := by linarith
  by_cases h12 : P₁ < P₂
  · have h12' : P₁ < Pbar₂ := h12.trans_le h2
    by_cases h1a : 1 + P₁ < a
    · rw [gaussianSecrecyRate_strong_gt hvs₁ ha h12 h1a,
        gaussianSecrecyRate_strong_gt hvs₂ ha h12' h1a]
      have haP1 : 0 ≤ a * P₁ / (1 + Pbar₂) := by positivity
      have haP2 : 0 ≤ a * P₁ / (1 + P₂) := by positivity
      have hdiv : a * P₁ / (1 + Pbar₂) ≤ a * P₁ / (1 + P₂) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      linarith [(gaussianRateGain_le_iff (by linarith) (by linarith)).mpr hdiv]
    · have h1a' : a ≤ 1 + P₁ := not_lt.mp h1a
      rw [gaussianSecrecyRate_strong_le hvs₁ ha h12 h1a',
        gaussianSecrecyRate_strong_le hvs₂ ha h12' h1a']
      refine rateGain_diff_le (by positivity) (by positivity) (by positivity) (by positivity) ?_
      have hpos : 0 ≤ (Pbar₂ - P₂) * ((a - 1) + (a ^ 2 - 1) * P₁) :=
        mul_nonneg (by linarith) (add_nonneg (by linarith) (mul_nonneg (by nlinarith) hP₁))
      linarith [show (1 + (P₁ + a * Pbar₂)) * (1 + (a * P₁ + P₂)) -
        (1 + (P₁ + a * P₂)) * (1 + (a * P₁ + Pbar₂)) =
        (Pbar₂ - P₂) * ((a - 1) + (a ^ 2 - 1) * P₁) by ring]
  · rw [gaussianSecrecyRate_eq_zero_of_le ha (not_lt.mp h12)]
    exact gaussianSecrecyRate_nonneg hP₁ hPbar₂ (by linarith)

private lemma strong_eq_lower_branch {x Pbar₂ a : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a - 1)
    (ha : 1 ≤ a) (hP₂ : a - 1 < Pbar₂) :
    gaussianSecrecyRate x Pbar₂ a =
      gaussianRateGain x - gaussianRateGain (a * x / (1 + Pbar₂)) := by
  have hvs : a < 1 + Pbar₂ := by linarith
  have hxP₂ : x < Pbar₂ := hxa.trans_lt hP₂
  rcases hxa.lt_or_eq with hlt | rfl
  · exact gaussianSecrecyRate_strong_gt hvs ha hxP₂ (by linarith)
  · have ha0 : 0 ≤ a - 1 := by linarith
    have hP₂0 : 0 ≤ Pbar₂ := by linarith
    rw [gaussianSecrecyRate_strong_le hvs ha hxP₂ (by linarith),
      rateGain_sub_eq_of_nonneg (by positivity) (by positivity),
      rateGain_sub_eq_of_nonneg hx (by positivity)]
    have hden : 0 < 1 + Pbar₂ := by linarith
    congr 2; rw [div_eq_div_iff (by positivity) (by positivity)]; field_simp [hden.ne']; ring

private lemma strong_opt_fst {P₁ Pbar₁ Pbar₂ a : ℝ} (hP₁ : 0 ≤ P₁) (h1 : P₁ ≤ Pbar₁)
    (ha : 1 ≤ a) (hP₂ : a - 1 < Pbar₂) :
    gaussianSecrecyRate P₁ Pbar₂ a ≤ gaussianSecrecyRate (min Pbar₁ (a - 1)) Pbar₂ a := by
  have hPbar₂ : 0 ≤ Pbar₂ := by linarith
  have hq0 : 0 ≤ min Pbar₁ (a - 1) := le_min (hP₁.trans h1) (by linarith)
  by_cases h12 : Pbar₂ ≤ P₁
  · rw [gaussianSecrecyRate_eq_zero_of_le ha h12]
    exact gaussianSecrecyRate_nonneg hq0 hPbar₂ (by linarith)
  have hP₁P₂ : P₁ < Pbar₂ := not_le.mp h12
  have hvs : a < 1 + Pbar₂ := by linarith
  by_cases hxa : P₁ ≤ a - 1
  · let q := min Pbar₁ (a - 1); have hPq : P₁ ≤ q := le_min h1 hxa
    rw [strong_eq_lower_branch hP₁ hxa ha hP₂,
      strong_eq_lower_branch hq0 (min_le_right _ _) ha hP₂]
    refine rateGain_diff_le (by positivity) (by positivity) (by positivity) (by positivity) ?_
    have hden : 0 < 1 + Pbar₂ := by linarith
    have hpos : 0 ≤ (q - P₁) * (1 + Pbar₂ - a) := by nlinarith
    refine le_of_mul_le_mul_right ?_ hden
    field_simp [hden.ne']
    linarith [show (1 + q) * (1 + Pbar₂ + a * P₁) - (1 + P₁) * (1 + Pbar₂ + a * q) =
      (q - P₁) * (1 + Pbar₂ - a) by ring]
  · have hax : a - 1 < P₁ := not_le.mp hxa
    rw [min_eq_right (by linarith : a - 1 ≤ Pbar₁),
      gaussianSecrecyRate_strong_le hvs ha hP₁P₂ (by linarith),
      gaussianSecrecyRate_strong_le hvs ha hP₂ (by linarith)]
    refine rateGain_diff_le (by positivity) (by positivity) (by positivity) (by positivity) ?_
    have hpos : 0 ≤ (P₁ - (a - 1)) * (a - 1) * (1 + (a + 1) * Pbar₂) := by positivity
    linarith [show (1 + ((a - 1) + a * Pbar₂)) * (1 + (a * P₁ + Pbar₂)) -
      (1 + (P₁ + a * Pbar₂)) * (1 + (a * (a - 1) + Pbar₂)) =
      (P₁ - (a - 1)) * (a - 1) * (1 + (a + 1) * Pbar₂) by ring]

private lemma weak_eq_upper_branch {P₁ P₂ a : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (ha : 0 ≤ a) (ha1 : a < 1) (h21 : P₂ ≤ P₁) :
    gaussianSecrecyRate P₁ P₂ a =
      gaussianRateGain (P₁ / (1 + a * P₂)) - gaussianRateGain (a * P₁ / (1 + P₂)) := by
  rcases h21.lt_or_eq with hlt | rfl
  · exact gaussianSecrecyRate_weak_gt hP₂ ha1 hlt
  · rw [gaussianSecrecyRate_weak_le hP₂ ha1 le_rfl,
      rateGain_sub_eq_of_nonneg hP₂ (by positivity),
      rateGain_sub_eq_of_nonneg (by positivity) (by positivity)]
    have h1 : 1 + a * P₂ ≠ 0 := by positivity
    have h2 : 1 + P₂ ≠ 0 := by linarith
    congr 2; rw [div_eq_div_iff h1 (by positivity)]; field_simp [h1, h2]; ring

private lemma weak_mono_fst {P₁ Pbar₁ P₂ a : ℝ} (hP₁ : 0 ≤ P₁) (h1 : P₁ ≤ Pbar₁)
    (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) (ha1 : a < 1) :
    gaussianSecrecyRate P₁ P₂ a ≤ gaussianSecrecyRate Pbar₁ P₂ a := by
  have weak_lo : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ P₂ →
      gaussianSecrecyRate x P₂ a ≤ gaussianSecrecyRate y P₂ a := fun {x y} hx hxy hy ↦ by
    have hy0 : 0 ≤ y := hx.trans hxy
    rw [gaussianSecrecyRate_weak_le hP₂ ha1 (hxy.trans hy),
      gaussianSecrecyRate_weak_le hP₂ ha1 hy]
    exact rateGain_diff_le (by positivity) (by positivity) (by positivity) (by positivity)
      (by nlinarith)
  have weak_hi : ∀ {x y : ℝ}, P₂ ≤ x → x ≤ y →
      gaussianSecrecyRate x P₂ a ≤ gaussianSecrecyRate y P₂ a := fun {x y} hx hxy ↦ by
    have hx0 : 0 ≤ x := hP₂.trans hx; have hy0 : 0 ≤ y := hx0.trans hxy
    rw [weak_eq_upper_branch hx0 hP₂ ha ha1 hx,
      weak_eq_upper_branch hy0 hP₂ ha ha1 (hx.trans hxy)]
    refine rateGain_diff_le (by positivity) (by positivity) (by positivity) (by positivity) ?_
    have h1 : 0 < 1 + a * P₂ := by positivity
    have h2 : 0 < 1 + P₂ := by linarith
    have hpos : 0 ≤ (y - x) * (1 - a) * (1 + (1 + a) * P₂) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    refine le_of_mul_le_mul_right ?_ (mul_pos h1 h2)
    field_simp [h1.ne', h2.ne']
    linarith [show (1 + a * P₂ + y) * (1 + P₂ + a * x) -
      (1 + a * P₂ + x) * (1 + P₂ + a * y) = (y - x) * (1 - a) * (1 + (1 + a) * P₂) by ring]
  rcases le_or_gt Pbar₁ P₂ with h_hi | h_hi
  · exact weak_lo hP₁ h1 h_hi
  rcases le_or_gt P₂ P₁ with h_lo | h_lo
  · exact weak_hi h_lo h1
  exact (weak_lo hP₁ h_lo.le le_rfl).trans (weak_hi le_rfl h_hi.le)

private lemma weak_at_zero (P₁ : ℝ) {P₂ : ℝ} (hP₂ : 0 ≤ P₂) :
    gaussianSecrecyRate P₁ P₂ 0 = gaussianRateGain P₁ := by
  by_cases h21 : P₂ < P₁
  · rw [gaussianSecrecyRate_weak_gt hP₂ zero_lt_one h21]; simp [gaussianRateGain_zero]
  · rw [gaussianSecrecyRate_weak_le hP₂ zero_lt_one (not_lt.mp h21)]; simp [gaussianRateGain_zero]

private lemma weak_snd_min_eq {Pbar₁ P₂ a : ℝ} (hP₁ : 0 ≤ Pbar₁) (hP₂ : 0 ≤ P₂) (ha1 : a < 1) :
    gaussianSecrecyRate Pbar₁ P₂ a = gaussianSecrecyRate Pbar₁ (min P₂ Pbar₁) a := by
  rcases le_or_gt P₂ Pbar₁ with hle | hgt
  · rw [min_eq_left hle]
  · rw [min_eq_right hgt.le, gaussianSecrecyRate_weak_le hP₂ ha1 hgt.le,
      gaussianSecrecyRate_weak_le hP₁ ha1 le_rfl]

private lemma weak_snd_ratio_eq {Pbar₁ x a : ℝ} (hP₁ : 0 ≤ Pbar₁) (hx : 0 ≤ x)
    (hx1 : x ≤ Pbar₁) (ha : 0 ≤ a) (ha1 : a < 1) :
    gaussianSecrecyRate Pbar₁ x a = (1 / 2 : ℝ) * Real.logb 2
      (((1 + x) * (1 + a * x + Pbar₁)) / ((1 + a * x) * (1 + x + a * Pbar₁))) := by
  rw [weak_eq_upper_branch hP₁ hx ha ha1 hx1,
    rateGain_sub_eq_of_nonneg (by positivity) (by positivity)]
  have h1 : 1 + a * x ≠ 0 := by positivity
  have h2 : 1 + x ≠ 0 := by linarith
  congr 2; rw [div_eq_div_iff (by positivity) (by positivity)]; field_simp [h1, h2]

private lemma weak_snd_poly (Pbar₁ a p q : ℝ) :
    (1 + q) * (1 + a * q + Pbar₁) * ((1 + a * p) * (1 + p + a * Pbar₁)) -
      (1 + p) * (1 + a * p + Pbar₁) * ((1 + a * q) * (1 + q + a * Pbar₁)) =
      a * (1 - a) * Pbar₁ * (q - p) * (Pbar₁ - (p + q) - (1 + a) * p * q) := by
  ring

private lemma weak_snd_strict_aux {Pbar₁ Pbar₂ p a : ℝ} (hP₁ : 0 < Pbar₁) (hP₂ : 0 ≤ Pbar₂)
    (hp0 : 0 ≤ p) (hp1 : p ≤ Pbar₁) (hp2 : p ≤ Pbar₂) (ha0 : 0 < a) (ha1 : a < 1)
    (hne : p ≠ min Pbar₂ ((Real.sqrt (1 + (1 + a) * Pbar₁) - 1) / (1 + a))) :
    gaussianSecrecyRate Pbar₁ p a <
      gaussianSecrecyRate Pbar₁
        (min Pbar₂ ((Real.sqrt (1 + (1 + a) * Pbar₁) - 1) / (1 + a))) a := by
  let pStar := (Real.sqrt (1 + (1 + a) * Pbar₁) - 1) / (1 + a)
  let q := min Pbar₂ pStar
  have hq0 : 0 ≤ q := le_min hP₂ (p2Star_nonneg hP₁.le ha0.le)
  have hq1 : q ≤ Pbar₁ := (min_le_right _ _).trans (p2Star_le hP₁.le ha0.le)
  have hsq := p2Star_sq_eq hP₁.le ha0.le
  rw [weak_snd_ratio_eq hP₁.le hp0 hp1 ha0.le ha1, weak_snd_ratio_eq hP₁.le hq0 hq1 ha0.le ha1]
  refine mul_lt_mul_of_pos_left ((Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2)
    (div_pos (by positivity) (by positivity)) (div_pos (by positivity) (by positivity))).mpr
    ((div_lt_div_iff₀ (by positivity) (by positivity)).mpr ?_)) (by norm_num)
  have hquad : 0 < (q - p) * (Pbar₁ - (p + q) - (1 + a) * p * q) := by
    by_cases hcase : pStar ≤ Pbar₂
    · have hid : Pbar₁ - (p + q) - (1 + a) * p * q = (q - p) * (1 + (1 + a) * q) := by
        rw [show q = pStar from min_eq_right hcase]; linarith
      rw [hid, ← mul_assoc]
      exact mul_pos (mul_self_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))) (by positivity)
    · have hqPbar₂ : q = Pbar₂ := min_eq_left (not_le.mp hcase).le
      have hlt_qp : p < q := lt_of_le_of_ne (hqPbar₂ ▸ hp2) hne
      have hq_lt_star : q < pStar := hqPbar₂ ▸ (not_le.mp hcase)
      have hmul : (1 + a) * p * q < (1 + a) * pStar ^ 2 := by
        nlinarith [mul_lt_mul'' (hlt_qp.trans hq_lt_star) hq_lt_star hp0 hq0]
      exact mul_pos (sub_pos.mpr hlt_qp) (by linarith)
  linarith [weak_snd_poly Pbar₁ a p q,
    mul_pos (mul_pos (mul_pos ha0 (by linarith : 0 < 1 - a)) hP₁) hquad]

private lemma weak_snd_le_opt {Pbar₁ Pbar₂ P₂ a : ℝ} (hP₁ : 0 ≤ Pbar₁) (hP₂ : 0 ≤ P₂)
    (h2 : P₂ ≤ Pbar₂) (ha : 0 ≤ a) (ha1 : a < 1) :
    let q := min Pbar₂ ((Real.sqrt (1 + (1 + a) * Pbar₁) - 1) / (1 + a))
    gaussianSecrecyRate Pbar₁ P₂ a ≤ gaussianSecrecyRate Pbar₁ q a := by
  intro q
  let p := min P₂ Pbar₁
  have hp0 : 0 ≤ p := le_min hP₂ hP₁; have hp1 : p ≤ Pbar₁ := min_le_right _ _
  have hp2 : p ≤ Pbar₂ := (min_le_left _ _).trans h2
  have hPbar₂ : 0 ≤ Pbar₂ := hP₂.trans h2
  have hq0 : 0 ≤ q := le_min hPbar₂ (p2Star_nonneg hP₁ ha)
  have hq1 : q ≤ Pbar₁ := (min_le_right _ _).trans (p2Star_le hP₁ ha)
  rw [weak_snd_min_eq hP₁ hP₂ ha1]
  rcases eq_or_lt_of_le hP₁ with rfl | hP₁pos
  · rw [show min P₂ 0 = 0 from le_antisymm hp1 hp0, show q = 0 from le_antisymm hq1 hq0]
  rcases eq_or_lt_of_le ha with rfl | ha0
  · rw [weak_at_zero _ hp0, weak_at_zero _ hq0]
  rcases eq_or_ne p q with hpq | hne
  · exact hpq ▸ le_rfl
  · exact (weak_snd_strict_aux hP₁pos hPbar₂ hp0 hp1 hp2 ha0 ha1 hne).le

/-- **Theorem 3** (Eqs. (18)–(20)): for all `0 ≤ a`,
`0 ≤ P₁ ≤ Pbar₁`, and `0 ≤ P₂ ≤ Pbar₂`, `gaussianSecrecyRate P₁ P₂ a` is bounded above by
`optimalSecrecyRate Pbar₁ Pbar₂ a`. -/
theorem gaussianSecrecyRate_le_optimalPowerControl {P₁ P₂ Pbar₁ Pbar₂ a : ℝ}
    (hP₁ : 0 ≤ P₁) (h1 : P₁ ≤ Pbar₁) (hP₂ : 0 ≤ P₂) (h2 : P₂ ≤ Pbar₂) (ha : 0 ≤ a) :
    gaussianSecrecyRate P₁ P₂ a ≤ optimalSecrecyRate Pbar₁ Pbar₂ a := by
  rw [optimalSecrecyRate_def]
  by_cases ha1 : 1 ≤ a
  · by_cases hlt : a - 1 < Pbar₂
    · rw [optimalPowerControl_strong_of_lt ha1 hlt]
      exact (strong_mono_snd hP₁ hP₂ h2 ha1).trans (strong_opt_fst hP₁ h1 ha1 hlt)
    · rw [optimalPowerControl_strong_of_le ha1 (not_lt.mp hlt), gaussianSecrecyRate_zero_zero]
      exact (gaussianSecrecyRate_of_veryStrong (by linarith : 1 + P₂ ≤ a)).le
  · have ha1' : a < 1 := not_le.mp ha1
    rw [optimalPowerControl_weak ha1']
    exact (weak_mono_fst hP₁ h1 hP₂ ha ha1').trans
      (weak_snd_le_opt (hP₁.trans h1) hP₂ h2 ha ha1')

/-- **Theorem 3** (`IsGreatest` formulation): `optimalSecrecyRate Pbar₁ Pbar₂ a` is the exact
maximum of `gaussianSecrecyRate P₁ P₂ a` on `[0, Pbar₁] × [0, Pbar₂]`. -/
theorem optimalSecrecyRate_isGreatest {Pbar₁ Pbar₂ a : ℝ}
    (hP₁ : 0 ≤ Pbar₁) (hP₂ : 0 ≤ Pbar₂) (ha : 0 ≤ a) :
    IsGreatest ((fun p : ℝ × ℝ ↦ gaussianSecrecyRate p.1 p.2 a) ''
      (Set.Icc 0 Pbar₁ ×ˢ Set.Icc 0 Pbar₂)) (optimalSecrecyRate Pbar₁ Pbar₂ a) := by
  have hf := optimalPowerControl_feasible hP₁ hP₂ ha
  refine ⟨⟨optimalPowerControl Pbar₁ Pbar₂ a, ⟨hf.1, hf.2⟩, rfl⟩, ?_⟩
  rintro _ ⟨⟨P₁, P₂⟩, ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, rfl⟩
  exact gaussianSecrecyRate_le_optimalPowerControl h1a h1b h2a h2b ha

/-- Power-controlled Gaussian WT-HI secrecy rate dominates the Gaussian wiretap capacity
`R_s^WT(Pbar₁) ≤ optimalSecrecyRate Pbar₁ Pbar₂ a` (`IASC_v10.tex:602-605`). -/
theorem gaussianWiretapCapacity_le_optimalSecrecyRate {Pbar₁ Pbar₂ a : ℝ}
    (hP₁ : 0 ≤ Pbar₁) (hP₂ : 0 ≤ Pbar₂) (ha : 0 ≤ a) :
    gaussianWiretapCapacity Pbar₁ a ≤ optimalSecrecyRate Pbar₁ Pbar₂ a :=
  (gaussianWiretapCapacity_le_gaussianSecrecyRate hP₁ hP₂ ha).trans
    (gaussianSecrecyRate_le_optimalPowerControl hP₁ le_rfl hP₂ le_rfl ha)

/-- At `a = 0`, `gaussianWiretapCapacity Pbar₁ 0 = optimalSecrecyRate Pbar₁ Pbar₂ 0`. -/
theorem gaussianWiretapCapacity_eq_optimalSecrecyRate_zero {Pbar₁ Pbar₂ : ℝ}
    (hP₁ : 0 ≤ Pbar₁) (hP₂ : 0 ≤ Pbar₂) :
    gaussianWiretapCapacity Pbar₁ 0 = optimalSecrecyRate Pbar₁ Pbar₂ 0 := by
  rw [gaussianWiretapCapacity_def, ite_eq_left_iff.mpr (fun nh ↦ absurd zero_lt_one nh),
    zero_mul, gaussianRateGain_zero, sub_zero, optimalSecrecyRate_def,
    optimalPowerControl_weak zero_lt_one]
  exact (weak_at_zero Pbar₁ (le_min hP₂ (p2Star_nonneg hP₁ le_rfl))).symm

/-- Under weak interference `0 < a < 1` with `0 < Pbar₁` and `0 < Pbar₂`, optimal power control
strictly improves over the Gaussian wiretap capacity. -/
theorem gaussianWiretapCapacity_lt_optimalSecrecyRate_weak {Pbar₁ Pbar₂ a : ℝ}
    (hP₁ : 0 < Pbar₁) (hP₂ : 0 < Pbar₂) (ha0 : 0 < a) (ha1 : a < 1) :
    gaussianWiretapCapacity Pbar₁ a < optimalSecrecyRate Pbar₁ Pbar₂ a := by
  have hgwt : gaussianWiretapCapacity Pbar₁ a = gaussianSecrecyRate Pbar₁ 0 a := by
    rw [gaussianWiretapCapacity_def, ite_eq_left_iff.mpr (fun nh ↦ absurd ha1 nh),
      gaussianSecrecyRate_weak_gt le_rfl ha1 hP₁]; simp
  rw [hgwt, optimalSecrecyRate_def, optimalPowerControl_weak ha1]
  exact weak_snd_strict_aux hP₁ hP₂.le le_rfl hP₁.le hP₂.le ha0 ha1
    (ne_of_lt (lt_min hP₂ (p2Star_pos hP₁ ha0.le)))

/-- Under strong interference `1 < a < 1 + Pbar₂` with `0 < Pbar₁`, optimal power control
achieves a strictly positive rate, strictly beating the zero Gaussian wiretap capacity. -/
theorem gaussianWiretapCapacity_lt_optimalSecrecyRate_strong {Pbar₁ Pbar₂ a : ℝ}
    (hP₁ : 0 < Pbar₁) (ha1 : 1 < a) (ha2 : a < 1 + Pbar₂) :
    gaussianWiretapCapacity Pbar₁ a < optimalSecrecyRate Pbar₁ Pbar₂ a := by
  rw [gaussianWiretapCapacity_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr ha1.le)),
    optimalSecrecyRate_def, optimalPowerControl_strong_of_lt ha1.le (by linarith)]
  exact gaussianSecrecyRate_pos_of_lt (lt_min hP₁ (by linarith)) (by linarith)
    ((min_le_right _ _).trans_lt (by linarith)) (by linarith) ha1.ne' ha2

/-- Under weak interference `0 < a < 1` with `P₂* < Pbar₂`, interferer power control strictly
beats full-power transmission `(Pbar₁, Pbar₂)` (`IASC_v10.tex:602-605`). -/
theorem gaussianSecrecyRate_lt_optimalSecrecyRate_weak {Pbar₁ Pbar₂ a : ℝ}
    (hP₁ : 0 < Pbar₁) (ha0 : 0 < a) (ha1 : a < 1)
    (hcut : (Real.sqrt (1 + (1 + a) * Pbar₁) - 1) / (1 + a) < Pbar₂) :
    gaussianSecrecyRate Pbar₁ Pbar₂ a < optimalSecrecyRate Pbar₁ Pbar₂ a := by
  have hP₂ : 0 ≤ Pbar₂ := (p2Star_nonneg hP₁.le ha0.le).trans hcut.le
  rw [weak_snd_min_eq hP₁.le hP₂ ha1, optimalSecrecyRate_def, optimalPowerControl_weak ha1]
  refine weak_snd_strict_aux hP₁ hP₂ (le_min hP₂ hP₁.le) (min_le_right _ _)
    (min_le_left _ _) ha0 ha1 (ne_of_gt ?_)
  rw [min_eq_right hcut.le]; exact lt_min hcut (p2Star_lt hP₁ ha0.le)

/-- Under strong interference `1 < a < 1 + Pbar₂` with `a - 1 < Pbar₁`, transmitter power
control strictly beats full-power transmission `(Pbar₁, Pbar₂)` (`IASC_v10.tex:602-605`). -/
theorem gaussianSecrecyRate_lt_optimalSecrecyRate_strong {Pbar₁ Pbar₂ a : ℝ}
    (ha1 : 1 < a) (ha2 : a < 1 + Pbar₂) (hcut : a - 1 < Pbar₁) :
    gaussianSecrecyRate Pbar₁ Pbar₂ a < optimalSecrecyRate Pbar₁ Pbar₂ a := by
  rw [optimalSecrecyRate_def, optimalPowerControl_strong_of_lt ha1.le (by linarith),
    min_eq_right hcut.le]
  dsimp only
  by_cases h12 : Pbar₂ ≤ Pbar₁
  · rw [gaussianSecrecyRate_eq_zero_of_le ha1.le h12]
    exact gaussianSecrecyRate_pos_of_lt (by linarith) (by linarith) (by linarith)
      (by linarith) ha1.ne' ha2
  · have ha0 : 0 ≤ a - 1 := by linarith
    have hP₂0 : 0 ≤ Pbar₂ := by linarith
    have hP₁0 : 0 ≤ Pbar₁ := by linarith
    rw [gaussianSecrecyRate_strong_le ha2 ha1.le (not_le.mp h12) (by linarith),
      gaussianSecrecyRate_strong_le ha2 ha1.le (by linarith : a - 1 < Pbar₂)
        (by linarith : a ≤ 1 + (a - 1))]
    refine rateGain_diff_lt (by positivity) (by positivity) (by positivity) (by positivity) ?_
    linarith [show (1 + ((a - 1) + a * Pbar₂)) * (1 + (a * Pbar₁ + Pbar₂)) -
      (1 + (Pbar₁ + a * Pbar₂)) * (1 + (a * (a - 1) + Pbar₂)) =
      (Pbar₁ - (a - 1)) * (a - 1) * (1 + (a + 1) * Pbar₂) by ring,
      mul_pos (mul_pos (by linarith : 0 < Pbar₁ - (a - 1)) (by linarith : 0 < a - 1))
        (by positivity : 0 < 1 + (a + 1) * Pbar₂)]

/-! ### Section V-C: Power-unconstrained secrecy rate and Theorem 4 -/

private lemma tendsto_logb_two_at (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ Real.logb 2 x) (nhds c) (nhds (Real.logb 2 c)) := by
  simpa [Real.logb] using (Real.continuousAt_log hc.ne').tendsto.div_const (Real.log 2)

private lemma tendsto_logb_two_atTop : Tendsto (fun x : ℝ ↦ Real.logb 2 x) atTop atTop := by
  simpa [Real.logb] using
    Real.tendsto_log_atTop.atTop_div_const (Real.log_pos (by norm_num : (1 : ℝ) < 2))

/-- Power-unconstrained secrecy capacity limit of the Gaussian wiretap channel (Eq. (21)):
`(1 / 2) * log₂(1 / a)` for `0 < a < 1`, and `0` for `1 ≤ a`. -/
theorem tendsto_gaussianWiretapCapacity_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun Pbar₁ ↦ gaussianWiretapCapacity Pbar₁ a) atTop
      (nhds (if a < 1 then (1 / 2 : ℝ) * Real.logb 2 (1 / a) else 0)) := by
  by_cases ha1 : a < 1
  · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd ha1 nh)]
    have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    have hlim : Tendsto (fun Pbar₁ : ℝ ↦ (Pbar₁⁻¹ + 1) / (Pbar₁⁻¹ + a)) atTop (nhds (1 / a)) := by
      convert (hinv.add (tendsto_const_nhds (x := (1 : ℝ)))).div
        (hinv.add (tendsto_const_nhds (x := a))) (by linarith : (0 : ℝ) + a ≠ 0) using 2; simp
    refine (((tendsto_logb_two_at (1 / a) (div_pos one_pos ha)).comp hlim).const_mul
      (1 / 2 : ℝ)).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun P₁ hP₁ ↦ by
      dsimp only [Function.comp_apply]
      rw [gaussianWiretapCapacity_def, ite_eq_left_iff.mpr (fun nh ↦ absurd ha1 nh),
        gaussianRateGain_sub_eq (by linarith) (by nlinarith)]
      congr 2; field_simp [hP₁.ne'])
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha1)]
    refine tendsto_const_nhds.congr fun P₁ ↦ ?_
    rw [gaussianWiretapCapacity_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ha1)]

/-- At `a = 0`, the Gaussian wiretap capacity diverges to `atTop` as `Pbar₁ → atTop`. -/
theorem tendsto_gaussianWiretapCapacity_zero_atTop :
    Tendsto (fun Pbar₁ ↦ gaussianWiretapCapacity Pbar₁ 0) atTop atTop := by
  refine ((tendsto_logb_two_atTop.comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 2)).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun P₁ _ ↦ by
    dsimp only [Function.comp_apply, id_eq]
    rw [gaussianWiretapCapacity_def, ite_eq_left_iff.mpr (fun nh ↦ absurd zero_lt_one nh),
      zero_mul, gaussianRateGain_zero, sub_zero, gaussianRateGain_def])

/-- Power-unconstrained secrecy rate of the symmetric Gaussian WT-HI (Theorem 4, Eq. (22)):
`(1 / 2) * log₂(a)` for `1 ≤ a`, and `log₂(1 / a)` for `0 < a < 1`. -/
def unconstrainedGaussianSecrecyRate (a : ℝ) : ℝ :=
  if 1 ≤ a then (1 / 2 : ℝ) * Real.logb 2 a else if 0 < a then Real.logb 2 (1 / a) else 0

theorem unconstrainedGaussianSecrecyRate_def (a : ℝ) : unconstrainedGaussianSecrecyRate a =
    if 1 ≤ a then (1 / 2 : ℝ) * Real.logb 2 a else if 0 < a then Real.logb 2 (1 / a) else 0 := by
  rfl

@[simp, grind =] theorem unconstrainedGaussianSecrecyRate_apply (a : ℝ) :
    unconstrainedGaussianSecrecyRate a =
      if 1 ≤ a then (1 / 2 : ℝ) * Real.logb 2 a else
        if 0 < a then Real.logb 2 (1 / a) else 0 := by rfl

/-- At `a = 1`, `unconstrainedGaussianSecrecyRate 1 = 0`. -/
theorem unconstrainedGaussianSecrecyRate_at_one :
    unconstrainedGaussianSecrecyRate 1 = 0 := by rw [unconstrainedGaussianSecrecyRate_def]; simp

/-- Nonnegativity of `unconstrainedGaussianSecrecyRate a` for `0 < a`. -/
theorem unconstrainedGaussianSecrecyRate_nonneg {a : ℝ} (ha : 0 < a) :
    0 ≤ unconstrainedGaussianSecrecyRate a := by
  rw [unconstrainedGaussianSecrecyRate_def]
  split_ifs with ha1
  · exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) ha1)
  · exact Real.logb_nonneg (by norm_num) ((one_le_div ha).mpr (not_le.mp ha1).le)

/-- **Theorem 4 (strong interference, Eq. (22))**: for `1 ≤ a`,
`optimalSecrecyRate Pbar₁ Pbar₂ a → (1 / 2) * log₂(a)` along `atTop ×ˢ atTop`. -/
theorem tendsto_optimalSecrecyRate_atTop_strong {a : ℝ} (ha : 1 ≤ a) :
    Tendsto (fun p : ℝ × ℝ ↦ optimalSecrecyRate p.1 p.2 a) (atTop ×ˢ atTop)
      (nhds ((1 / 2 : ℝ) * Real.logb 2 a)) := by
  have hinv : Tendsto (fun p : ℝ × ℝ ↦ p.2⁻¹) (atTop ×ˢ atTop) (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_snd
  have hlim : Tendsto (fun p : ℝ × ℝ ↦
      (a * (p.2⁻¹ + 1)) / ((a * (a - 1) + 1) * p.2⁻¹ + 1)) (atTop ×ˢ atTop) (nhds a) := by
    convert ((hinv.add (tendsto_const_nhds (x := (1 : ℝ)))).const_mul a).div
      ((hinv.const_mul (a * (a - 1) + 1)).add (tendsto_const_nhds (x := (1 : ℝ))))
      (by norm_num : (a * (a - 1) + 1) * 0 + 1 ≠ 0) using 2; simp
  refine (((tendsto_logb_two_at a (by linarith)).comp hlim).const_mul (1 / 2 : ℝ)).congr'
    ((((tendsto_fst.eventually (eventually_ge_atTop (a - 1))).and
      (tendsto_snd.eventually (eventually_gt_atTop (a - 1)))).and
      (tendsto_snd.eventually (eventually_gt_atTop 0))).mono fun p ⟨⟨hp1, hp2⟩, hp2pos⟩ ↦ by
      dsimp only [Function.comp_apply]
      rw [optimalSecrecyRate_def, optimalPowerControl_strong_of_lt ha hp2, min_eq_right hp1]
      dsimp only
      rw [gaussianSecrecyRate_strong_le (by linarith) ha hp2 (by linarith),
        gaussianRateGain_sub_eq (by nlinarith) (by nlinarith)]
      congr 2; field_simp [hp2pos.ne']; ring)

private lemma tendsto_min_atTop {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l atTop) (hg : Tendsto g l atTop) :
    Tendsto (fun x ↦ min (f x) (g x)) l atTop :=
  tendsto_atTop.mpr fun b ↦ ((hf.eventually (eventually_ge_atTop b)).and
    (hg.eventually (eventually_ge_atTop b))).mono fun _ h ↦ le_min h.1 h.2

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  tendsto_atTop.mpr fun b ↦ (eventually_ge_atTop (max b 0 ^ 2)).mono fun _ hx ↦
    (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)

/-- **Theorem 4 (weak interference, Eq. (22))**: for `0 < a < 1`,
`optimalSecrecyRate Pbar₁ Pbar₂ a → log₂(1 / a)` along `atTop ×ˢ atTop`. -/
theorem tendsto_optimalSecrecyRate_atTop_weak {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Tendsto (fun p : ℝ × ℝ ↦ optimalSecrecyRate p.1 p.2 a) (atTop ×ˢ atTop)
      (nhds (Real.logb 2 (1 / a))) := by
  let pStar : ℝ → ℝ := fun P₁ ↦ (Real.sqrt (1 + (1 + a) * P₁) - 1) / (1 + a)
  let q : ℝ × ℝ → ℝ := fun p ↦ min p.2 (pStar p.1)
  have ha1pos : 0 < 1 + a := by linarith
  have harg : Tendsto (fun p : ℝ × ℝ ↦ 1 + (1 + a) * p.1) (atTop ×ˢ atTop) atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_fst.const_mul_atTop ha1pos)
  have hpStar_atTop : Tendsto (fun p : ℝ × ℝ ↦ pStar p.1) (atTop ×ˢ atTop) atTop := by
    have hsub := tendsto_atTop_add_const_right _ (-1) (tendsto_sqrt_atTop.comp harg)
    simpa [pStar, sub_eq_add_neg, div_eq_mul_inv] using hsub.atTop_mul_const (inv_pos.mpr ha1pos)
  have hq_inv : Tendsto (fun p ↦ (q p)⁻¹) (atTop ×ˢ atTop) (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_min_atTop tendsto_snd hpStar_atTop)
  have hp1_inv : Tendsto (fun p : ℝ × ℝ ↦ p.1⁻¹) (atTop ×ˢ atTop) (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_fst
  have hpStar_div : Tendsto (fun p : ℝ × ℝ ↦ pStar p.1 / p.1) (atTop ×ˢ atTop) (nhds 0) := by
    refine (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 (tendsto_sqrt_atTop.comp harg))).congr'
      ((tendsto_fst.eventually (eventually_gt_atTop 0)).mono fun p hp1 ↦ ?_)
    dsimp only [pStar, Function.comp_apply]
    have hsq := Real.sq_sqrt (show 0 ≤ 1 + (1 + a) * p.1 by positivity)
    have hpos_den : 0 < Real.sqrt (1 + (1 + a) * p.1) + 1 := by positivity
    field_simp [ha1pos.ne', hp1.ne', hpos_den.ne']; linarith
  have hq_div : Tendsto (fun p ↦ q p / p.1) (atTop ×ˢ atTop) (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpStar_div
      (((tendsto_fst.eventually (eventually_gt_atTop 0)).and
        (tendsto_snd.eventually (eventually_ge_atTop 0))).mono fun p ⟨hp1, hp2⟩ ↦
        div_nonneg (le_min hp2 (p2Star_nonneg hp1.le ha0.le)) hp1.le)
      ((tendsto_fst.eventually (eventually_gt_atTop 0)).mono fun p hp1 ↦
        div_le_div_of_nonneg_right (min_le_right _ _) hp1.le)
  have hfrac : Tendsto (fun p : ℝ × ℝ ↦
      (((q p)⁻¹ + 1) * (p.1⁻¹ + a * (q p / p.1) + 1)) /
        (((q p)⁻¹ + a) * (p.1⁻¹ + q p / p.1 + a))) (atTop ×ˢ atTop) (nhds (1 / a ^ 2)) := by
    have hnum := (hq_inv.add (tendsto_const_nhds (x := (1 : ℝ)))).mul
      ((hp1_inv.add (hq_div.const_mul a)).add (tendsto_const_nhds (x := (1 : ℝ))))
    have hden := (hq_inv.add (tendsto_const_nhds (x := a))).mul
      ((hp1_inv.add hq_div).add (tendsto_const_nhds (x := a)))
    convert hnum.div hden (by positivity : (0 + a) * (0 + 0 + a) ≠ 0) using 2; ring
  have hlog :=
    ((tendsto_logb_two_at (1 / a ^ 2) (by positivity)).comp hfrac).const_mul (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * Real.logb 2 (1 / a ^ 2) = Real.logb 2 (1 / a) by
    rw [show (1 / a ^ 2 : ℝ) = (1 / a) * (1 / a) by ring,
      Real.logb_mul (one_div_ne_zero ha0.ne') (one_div_ne_zero ha0.ne')]; ring] at hlog
  refine hlog.congr' (((tendsto_fst.eventually (eventually_gt_atTop 0)).and
      (tendsto_snd.eventually (eventually_gt_atTop 0))).mono fun p ⟨hp1, hp2⟩ ↦ by
    dsimp only [Function.comp_apply]
    have hqpos : 0 < q p := lt_min hp2 (p2Star_pos hp1 ha0.le)
    have hqle : q p ≤ p.1 := (min_le_right _ _).trans (p2Star_le hp1.le ha0.le)
    rw [optimalSecrecyRate_def, optimalPowerControl_weak ha1]
    change _ = gaussianSecrecyRate p.1 (q p) a
    rw [weak_snd_ratio_eq hp1.le hqpos.le hqle ha0.le ha1]
    congr 2; field_simp [hqpos.ne', hp1.ne'])

/-- **Theorem 4 (combined positive-gain case, Eq. (22))**: for all `0 < a`,
`optimalSecrecyRate Pbar₁ Pbar₂ a → unconstrainedGaussianSecrecyRate a` along `atTop ×ˢ atTop`. -/
theorem tendsto_optimalSecrecyRate_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun p : ℝ × ℝ ↦ optimalSecrecyRate p.1 p.2 a) (atTop ×ˢ atTop)
      (nhds (unconstrainedGaussianSecrecyRate a)) := by
  rw [unconstrainedGaussianSecrecyRate_def]
  split_ifs with ha1
  · exact tendsto_optimalSecrecyRate_atTop_strong ha1
  · exact tendsto_optimalSecrecyRate_atTop_weak ha (not_le.mp ha1)

/-- At `a = 0`, `optimalSecrecyRate Pbar₁ Pbar₂ 0` diverges to `atTop` along `atTop ×ˢ atTop`. -/
theorem tendsto_optimalSecrecyRate_atTop_zero :
    Tendsto (fun p : ℝ × ℝ ↦ optimalSecrecyRate p.1 p.2 0) (atTop ×ˢ atTop) atTop := by
  refine ((tendsto_logb_two_atTop.comp (tendsto_atTop_add_const_left (atTop ×ˢ atTop) 1
      tendsto_fst)).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr'
    (((tendsto_fst.eventually (eventually_ge_atTop 0)).and
      (tendsto_snd.eventually (eventually_ge_atTop 0))).mono fun p ⟨hp1, hp2⟩ ↦ by
    dsimp only [Function.comp_apply]
    rw [← gaussianWiretapCapacity_eq_optimalSecrecyRate_zero hp1 hp2, gaussianWiretapCapacity_def,
      ite_eq_left_iff.mpr (fun nh ↦ absurd zero_lt_one nh), zero_mul, gaussianRateGain_zero,
      sub_zero, gaussianRateGain_def])

/-- Weak-interference doubling remark (`IASC_v10.tex:638`): for `0 < a < 1`, the unconstrained
WT-HI secrecy rate limit equals twice the unconstrained GWT secrecy rate limit
`(1 / 2) * log₂(1 / a)`. -/
theorem unconstrainedGaussianSecrecyRate_weak_eq_two_mul {a : ℝ} (ha0 : 0 < a) (ha : a < 1) :
    Tendsto (fun Pbar₁ ↦ gaussianWiretapCapacity Pbar₁ a) atTop
        (nhds ((1 / 2 : ℝ) * Real.logb 2 (1 / a))) ∧
      Tendsto (fun p : ℝ × ℝ ↦ optimalSecrecyRate p.1 p.2 a) (atTop ×ˢ atTop)
        (nhds (unconstrainedGaussianSecrecyRate a)) ∧
      unconstrainedGaussianSecrecyRate a = 2 * ((1 / 2 : ℝ) * Real.logb 2 (1 / a)) := by
  have hwt := tendsto_gaussianWiretapCapacity_atTop ha0
  rw [ite_eq_left_iff.mpr (fun nh ↦ absurd ha nh)] at hwt
  have hlim := tendsto_optimalSecrecyRate_atTop ha0
  refine ⟨hwt, hlim, ?_⟩
  rw [unconstrainedGaussianSecrecyRate_def, ite_eq_right_iff.mpr (fun nh ↦ absurd nh ha.not_ge),
    ite_eq_left_iff.mpr (fun nh ↦ absurd ha0 nh)]
  ring

/-- Helper-relay comparison remark (`IASC_v10.tex:637-639`): for `1 < a`, a direct wiretap
channel from the interferer (`X₂` with power `P₂`, receiver SNR `a * P₂`, eavesdropper SNR `P₂`)
has secrecy rate `gaussianRateGain (a * P₂) - gaussianRateGain P₂`. -/
theorem interfererWiretapCapacity_eq {a P₂ : ℝ} (ha : 1 < a) :
    gaussianWiretapCapacity (a * P₂) (1 / a) =
      gaussianRateGain (a * P₂) - gaussianRateGain P₂ := by
  have h1a : 1 / a < 1 := (div_lt_one (by linarith)).mpr ha
  rw [gaussianWiretapCapacity_def, ite_eq_left_iff.mpr (fun nh ↦ absurd h1a nh),
    one_div, inv_mul_cancel_left₀ (by linarith : a ≠ 0)]

/-- As `P₂ → atTop`, the direct interferer-to-receiver wiretap capacity converges to
`(1 / 2) * log₂(a) = unconstrainedGaussianSecrecyRate a` (`IASC_v10.tex:637-639`), even though
no source-interferer relaying link exists. -/
theorem tendsto_interfererWiretapCapacity_atTop {a : ℝ} (ha : 1 < a) :
    Tendsto (fun P₂ ↦ gaussianWiretapCapacity (a * P₂) (1 / a)) atTop
      (nhds (unconstrainedGaussianSecrecyRate a)) := by
  have h1a : 1 / a < 1 := (div_lt_one (by linarith)).mpr ha
  have ha0 : 0 < a := by linarith
  have hlim := (tendsto_gaussianWiretapCapacity_atTop (div_pos one_pos ha0)).comp
    (tendsto_id.const_mul_atTop ha0)
  rwa [show (if 1 / a < 1 then (1 / 2 : ℝ) * Real.logb 2 (1 / (1 / a)) else 0) =
      unconstrainedGaussianSecrecyRate a by
    rw [ite_eq_left_iff.mpr (fun nh ↦ absurd h1a nh), one_div_one_div,
      unconstrainedGaussianSecrecyRate_def,
      ite_eq_left_iff.mpr (fun nh ↦ absurd ha.le nh)]] at hlim

/-! ### Section VI: Numerical examples and qualitative monotonicity (Figs. 6–7) -/

/-- Section VI (Fig. 6): for `Pbar₁ = 2`, `a = 2`,
and `1 < Pbar₂`, optimal power control caps source power at `P₁* = 1`. -/
theorem optimalPowerControl_ex1 {Pbar₂ : ℝ} (hP₂ : 1 < Pbar₂) :
    optimalPowerControl 2 Pbar₂ 2 = (1, Pbar₂) := by
  rw [optimalPowerControl_strong_of_lt (by norm_num) (by linarith)]; ext <;> norm_num

/-- For `Pbar₁ = 2`, `a = 2`, and `1 < Pbar₂ ≤ 2`, full-power rate is `0` while optimal power
control achieves a strictly positive rate. -/
theorem gaussianSecrecyRate_ex1_eq_zero_lt_optimal {Pbar₂ : ℝ}
    (hP₂ : 1 < Pbar₂) (h2 : Pbar₂ ≤ 2) :
    gaussianSecrecyRate 2 Pbar₂ 2 = 0 ∧ 0 < optimalSecrecyRate 2 Pbar₂ 2 := by
  refine ⟨gaussianSecrecyRate_eq_zero_of_le (by norm_num) h2, ?_⟩
  rw [optimalSecrecyRate_def, optimalPowerControl_ex1 hP₂]
  exact gaussianSecrecyRate_pos_of_lt one_pos (by linarith) hP₂ (by norm_num) (by norm_num)
    (by linarith)

/-- Section VI (Fig. 6): for `Pbar₁ = 2`, `a = 1 / 2`,
optimal power control caps interferer power at `P₂* = 2 / 3`. -/
theorem optimalPowerControl_ex2 (Pbar₂ : ℝ) :
    optimalPowerControl 2 Pbar₂ (1 / 2) = (2, min Pbar₂ (2 / 3)) := by
  rw [optimalPowerControl_weak (by norm_num),
    show (1 + (1 + 1 / 2 : ℝ) * 2) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- For `Pbar₁ = 2`, `a = 1 / 2`, and `2 / 3 ≤ Pbar₂`, optimal power control selects `(2, 2 / 3)`
and achieves `log₂(5 / 4)`. -/
theorem optimalPowerControl_ex2_of_le {Pbar₂ : ℝ} (hP₂ : 2 / 3 ≤ Pbar₂) :
    optimalPowerControl 2 Pbar₂ (1 / 2) = (2, 2 / 3) ∧
      optimalSecrecyRate 2 Pbar₂ (1 / 2) = Real.logb 2 (5 / 4) := by
  refine ⟨by rw [optimalPowerControl_ex2, min_eq_right hP₂], ?_⟩
  rw [optimalSecrecyRate_def, optimalPowerControl_ex2, min_eq_right hP₂,
    gaussianSecrecyRate_weak_gt (by norm_num) (by norm_num) (by norm_num),
    gaussianRateGain_sub_eq (by norm_num) (by norm_num),
    show (1 + (2 : ℝ) / (1 + 1 / 2 * (2 / 3))) / (1 + 1 / 2 * 2 / (1 + 2 / 3)) =
      (5 / 4 : ℝ) * (5 / 4) by norm_num, Real.logb_mul (by norm_num) (by norm_num)]
  ring

/-- For `1 ≤ a`, `gaussianWiretapCapacity Pbar₁ a = 0` (`IASC_v10.tex:652`). -/
theorem gaussianWiretapCapacity_eq_zero_of_one_le (Pbar₁ : ℝ) {a : ℝ} (ha : 1 ≤ a) :
    gaussianWiretapCapacity Pbar₁ a = 0 := by
  rw [gaussianWiretapCapacity_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr ha))]

/-- For `0 < Pbar₁`, `gaussianWiretapCapacity Pbar₁` is strictly decreasing on `[0, 1]`
(`IASC_v10.tex:652`, Fig. 7). -/
theorem strictAntiOn_gaussianWiretapCapacity_Icc_zero_one {Pbar₁ : ℝ} (hP₁ : 0 < Pbar₁) :
    StrictAntiOn (fun a ↦ gaussianWiretapCapacity Pbar₁ a) (Set.Icc 0 1) := by
  intro a₁ ha₁ a₂ ha₂ h12; dsimp only
  rcases ha₂.2.lt_or_eq with ha2_lt | rfl
  · rw [gaussianWiretapCapacity_def, ite_eq_left_iff.mpr (fun nh ↦ absurd ha2_lt nh),
      gaussianWiretapCapacity_def, ite_eq_left_iff.mpr (fun nh ↦ absurd (h12.trans ha2_lt) nh)]
    linarith [(gaussianRateGain_lt_iff (by nlinarith [ha₁.1]) (by nlinarith [ha₁.1])).mpr
      (mul_lt_mul_of_pos_right h12 hP₁)]
  · rw [gaussianWiretapCapacity_eq_zero_of_one_le Pbar₁ le_rfl]
    exact (gaussianWiretapCapacity_pos_iff hP₁ ha₁.1).mpr h12

/-- For `Pbar₁ = Pbar₂ = 2`, `optimalSecrecyRate 2 2 a = 0` for all `3 ≤ a`. -/
theorem optimalSecrecyRate_ex_two_two_eq_zero_of_three_le {a : ℝ} (ha : 3 ≤ a) :
    optimalSecrecyRate 2 2 a = 0 :=
  optimalSecrecyRate_of_veryStrong (by linarith) (by linarith)

/-- For `Pbar₁ = Pbar₂ = 2`, `optimalSecrecyRate 2 2` is strictly decreasing on `[0, 1]`. -/
theorem strictAntiOn_optimalSecrecyRate_ex_two_two_Icc_zero_one :
    StrictAntiOn (fun a ↦ optimalSecrecyRate 2 2 a) (Set.Icc 0 1) := by
  intro a₁ ha₁ a₂ ha₂ h12; dsimp only
  have ha1 : 0 ≤ a₁ := ha₁.1; have ha2 : 0 ≤ a₂ := ha₁.1.trans h12.le
  rcases ha₂.2.lt_or_eq with ha2_lt | rfl
  · have ha1_lt : a₁ < 1 := h12.trans ha2_lt
    let q₂ := min (2 : ℝ) ((Real.sqrt (1 + (1 + a₂) * 2) - 1) / (1 + a₂))
    have hq2_nonneg : 0 ≤ q₂ := le_min (by norm_num) (p2Star_nonneg (by norm_num) ha2)
    have hq2_lt2 : q₂ < 2 := (min_le_right _ _).trans_lt (p2Star_lt (by norm_num) ha2)
    have hstep : gaussianSecrecyRate 2 q₂ a₂ < gaussianSecrecyRate 2 q₂ a₁ := by
      rw [gaussianSecrecyRate_weak_gt hq2_nonneg ha2_lt hq2_lt2,
        gaussianSecrecyRate_weak_gt hq2_nonneg ha1_lt hq2_lt2]
      refine rateGain_diff_lt (by positivity) (by positivity) (by positivity) (by positivity) ?_
      have hfst : 2 / (1 + a₂ * q₂) ≤ 2 / (1 + a₁ * q₂) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      have hsnd : a₁ * 2 / (1 + q₂) < a₂ * 2 / (1 + q₂) :=
        div_lt_div_of_pos_right (by linarith) (by linarith)
      exact (mul_lt_mul_of_pos_left (by linarith : 1 + a₁ * 2 / (1 + q₂) < 1 + a₂ * 2 / (1 + q₂))
        (by positivity)).trans_le (mul_le_mul_of_nonneg_right
          (by linarith : 1 + 2 / (1 + a₂ * q₂) ≤ 1 + 2 / (1 + a₁ * q₂)) (by positivity))
    rw [optimalSecrecyRate_def, optimalPowerControl_weak ha2_lt]
    exact hstep.trans_le (gaussianSecrecyRate_le_optimalPowerControl (by norm_num) le_rfl
      hq2_nonneg (min_le_left _ _) ha1)
  · rw [optimalSecrecyRate_at_one (by norm_num), optimalSecrecyRate_def,
      optimalPowerControl_weak h12]
    exact (gaussianSecrecyRate_pos_iff (by norm_num)
      (le_min (by norm_num) (p2Star_nonneg (by norm_num) ha1)) ha1).mpr (Or.inl h12)

/-- Closed form on `[1, 3]` for `Pbar₁ = Pbar₂ = 2`:
`optimalSecrecyRate 2 2 a = (1 / 2) * log₂(3 * a / (a ^ 2 - a + 3))`. -/
theorem optimalSecrecyRate_ex_two_two_strong_eq {a : ℝ} (ha1 : 1 ≤ a) (ha3 : a ≤ 3) :
    optimalSecrecyRate 2 2 a = (1 / 2 : ℝ) * Real.logb 2 (3 * a / (a ^ 2 - a + 3)) := by
  rcases ha3.lt_or_eq with ha3_lt | rfl
  · rw [optimalSecrecyRate_def, optimalPowerControl_strong_of_lt ha1 (by linarith)]; dsimp only
    rw [min_eq_right (by linarith : a - 1 ≤ 2),
      gaussianSecrecyRate_strong_le (by linarith) ha1 (by linarith) (by linarith),
      gaussianRateGain_sub_eq (by nlinarith) (by nlinarith)]
    congr 2; ring_nf
  · rw [optimalSecrecyRate_ex_two_two_eq_zero_of_three_le le_rfl]; norm_num

private lemma ex_two_two_ratio_diff (a₁ a₂ : ℝ) :
    (3 * a₂) / (a₂ ^ 2 - a₂ + 3) - (3 * a₁) / (a₁ ^ 2 - a₁ + 3) =
      3 * (a₂ - a₁) * (3 - a₁ * a₂) / ((a₁ ^ 2 - a₁ + 3) * (a₂ ^ 2 - a₂ + 3)) := by
  rw [div_sub_div _ _ (by nlinarith) (by nlinarith),
    div_eq_div_iff (mul_ne_zero (by nlinarith) (by nlinarith))
      (mul_ne_zero (by nlinarith) (by nlinarith))]; ring

private lemma ex_two_two_strong_lt_of_mul_pos {a₁ a₂ : ℝ} (ha1 : 1 ≤ a₁) (ha1' : a₁ ≤ 3)
    (ha2 : 1 ≤ a₂) (ha2' : a₂ ≤ 3) (hpos : 0 < (a₂ - a₁) * (3 - a₁ * a₂)) :
    optimalSecrecyRate 2 2 a₁ < optimalSecrecyRate 2 2 a₂ := by
  rw [optimalSecrecyRate_ex_two_two_strong_eq ha1 ha1',
    optimalSecrecyRate_ex_two_two_strong_eq ha2 ha2']
  have hd1 : 0 < a₁ ^ 2 - a₁ + 3 := by nlinarith
  have hd2 : 0 < a₂ ^ 2 - a₂ + 3 := by nlinarith
  have hdiff : 0 < (3 * a₂) / (a₂ ^ 2 - a₂ + 3) - (3 * a₁) / (a₁ ^ 2 - a₁ + 3) := by
    rw [ex_two_two_ratio_diff, mul_assoc]
    exact div_pos (mul_pos (by norm_num) hpos) (mul_pos hd1 hd2)
  exact mul_lt_mul_of_pos_left ((Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2)
    (div_pos (by linarith) hd1) (div_pos (by linarith) hd2)).mpr (sub_pos.mp hdiff))
    (by norm_num)

private lemma sqrt_three_bounds : 1 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 3 :=
  ⟨Real.one_le_sqrt.mpr (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

/-- For `Pbar₁ = Pbar₂ = 2`, `optimalSecrecyRate 2 2` is strictly increasing on `[1, √3]`. -/
theorem strictMonoOn_optimalSecrecyRate_ex_two_two_Icc_one_sqrt_three :
    StrictMonoOn (fun a ↦ optimalSecrecyRate 2 2 a) (Set.Icc 1 (Real.sqrt 3)) := by
  intro a₁ ha₁ a₂ ha₂ h12; dsimp only
  have hs := sqrt_three_bounds
  have h1 := (mul_le_mul_of_nonneg_left ha₂.2 (by linarith [ha₁.1])).trans_lt
    (mul_lt_mul_of_pos_right (h12.trans_le ha₂.2) (by positivity : (0 : ℝ) < Real.sqrt 3))
  have hprod : a₁ * a₂ < 3 := by rwa [Real.mul_self_sqrt (by norm_num)] at h1
  exact ex_two_two_strong_lt_of_mul_pos ha₁.1 (ha₁.2.trans hs.2) ha₂.1 (ha₂.2.trans hs.2)
    (mul_pos (sub_pos.mpr h12) (sub_pos.mpr hprod))

/-- For `Pbar₁ = Pbar₂ = 2`, `optimalSecrecyRate 2 2` is strictly decreasing on `[√3, 3]`. -/
theorem strictAntiOn_optimalSecrecyRate_ex_two_two_Icc_sqrt_three_three :
    StrictAntiOn (fun a ↦ optimalSecrecyRate 2 2 a) (Set.Icc (Real.sqrt 3) 3) := by
  intro a₁ ha₁ a₂ ha₂ h12; dsimp only
  have hs := sqrt_three_bounds
  have h1 := (mul_le_mul_of_nonneg_right ha₁.1 (Real.sqrt_nonneg 3)).trans_lt
    (mul_lt_mul_of_pos_left (ha₁.1.trans_lt h12) (by linarith [hs.1, ha₁.1]))
  have hprod : 3 < a₁ * a₂ := by rwa [Real.mul_self_sqrt (by norm_num)] at h1
  refine ex_two_two_strong_lt_of_mul_pos (hs.1.trans ha₂.1) ha₂.2 (hs.1.trans ha₁.1) ha₁.2 ?_
  exact (by ring : (a₁ - a₂) * (3 - a₂ * a₁) = (a₂ - a₁) * (a₁ * a₂ - 3)) ▸
    mul_pos (sub_pos.mpr h12) (sub_pos.mpr hprod)

/-- On `[1, 3]`, `optimalSecrecyRate 2 2` attains its exact global maximum at `a = √3`. -/
theorem isMaxOn_optimalSecrecyRate_ex_two_two_sqrt_three :
    IsMaxOn (fun a ↦ optimalSecrecyRate 2 2 a) (Set.Icc 1 3) (Real.sqrt 3) := by
  intro a ha
  have hs := sqrt_three_bounds
  rcases le_total a (Real.sqrt 3) with hle | hge
  · exact strictMonoOn_optimalSecrecyRate_ex_two_two_Icc_one_sqrt_three.monotoneOn
      ⟨ha.1, hle⟩ ⟨hs.1, le_rfl⟩ hle
  · exact strictAntiOn_optimalSecrecyRate_ex_two_two_Icc_sqrt_three_three.antitoneOn
      ⟨le_rfl, hs.2⟩ ⟨hge, ha.2⟩ hge

/-- Numerical bracket `1.73 < √3 < 1.74` clarifying `1.73` in `IASC_v10.tex:652`. -/
theorem sqrt_three_approx_bounds : (1.73 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.74 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- Strict gap between `a = 1.73` (`IASC_v10.tex:652`) and the exact peak `a = √3`. -/
theorem optimalSecrecyRate_ex_two_two_approx_lt_peak :
    optimalSecrecyRate 2 2 1.73 < optimalSecrecyRate 2 2 (Real.sqrt 3) :=
  strictMonoOn_optimalSecrecyRate_ex_two_two_Icc_one_sqrt_three
    ⟨by norm_num, sqrt_three_approx_bounds.1.le⟩ ⟨sqrt_three_bounds.1, le_rfl⟩
    sqrt_three_approx_bounds.1

end Papers.arxiv_0804_1382

end
