module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. V. Petrov, A. M. Vershik, "Uncountable
   Graphs and Invariant Measures on the Set of Universal Countable Graphs", arXiv:0804.3386v3,
   https://arxiv.org/abs/0804.3386. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_0804_3386.Defs

import PaperLib.Combinatorics.DenseGraphLimits.Quasirandom

/-!
# Shift-Invariant Continuous Universal Graphs and the Gaussian Example

Formalization of Section 3.1 (Theorem 5, Part 1) and the standard Gaussian vertex-randomization
base results (Section 3.2) of F. V. Petrov and A. M. Vershik, *Uncountable Graphs and Invariant
Measures on the Set of Universal Countable Graphs*, `arXiv:0804.3386v3` (manuscript dated
`30.06.09`).

## Main declarations

- **Shift-invariant universal graphs**: `shiftUniversalRatSet`, `shiftUniversalRatGraph`,
  `shiftUniversalSet`, `shiftUniversalGraph`, and `theorem5_part1_universal`.
- **Shift-invariant triangle-free universal graphs**: `shiftTriangleFreeRatSet`,
  `shiftTriangleFreeRatGraph`, `shiftTriangleFreeSet`, `shiftTriangleFreeGraph`,
  `shiftTriangleFreeSet_sum_free`, and `theorem5_part1_triangle_free`.
- **Disjoint open rectangle witnesses**: `shiftUniversalGraph_rect` and
  `shiftTriangleFreeGraph_rect` inside `[0, 3] × [0, 3]`.
- **Standard Gaussian vertex randomization**: `isOpenPosMeasure_gaussianReal_zero_one`,
  `nullSingletonClass_gaussianReal_zero_one`, `gaussianUniversalMeasurableGraph`,
  `gaussianTriangleFreeMeasurableGraph`, `topologicalGraph_vertexMeasure_ne_erdosRenyi`, and
  `gaussian_topologicalGraph_vertexMeasure_ne_erdosRenyi`.

## Source correspondence

- `main.tex:580-730` (Theorem 5, Part 1, shift-invariant ordinary and triangle-free continuous
  universal graphs): `shiftUniversalRatSet`, `shiftUniversalRatGraph`, `shiftUniversalGraph`,
  `shiftTriangleFreeRatSet`, `shiftTriangleFreeRatGraph`, `shiftTriangleFreeGraph`,
  `theorem5_part1_universal`, `theorem5_part1_triangle_free`
- `main.tex:785-804, 819-820` (standard Gaussian example and non-coincidence with Erdős–Rényi
  measures): `isOpenPosMeasure_gaussianReal_zero_one`, `gaussianUniversalMeasurableGraph`,
  `gaussianTriangleFreeMeasurableGraph`, `gaussian_topologicalGraph_vertexMeasure_ne_erdosRenyi`

## Formalization notes

In `main.tex:691`, the inductive lower bound on `c` in step `n` requires the future upper bound
`M_n` to exceed not only `max (Z_n)` and `2 * M_{n-1}` (for the triangle-free case) but also
`c + ε - min_j b_j` so that later intervals `Z_{>n}` cannot hit `|c' - y|` for black points
`y ∈ [b_j, b'_j]`; the inductive construction here maintains `M_n = c + R + 2` covering all three
bounds simultaneously.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology unitInterval

namespace Papers.arxiv_0804_3386

open TauCeti.DenseGraphLimits DenseGraphLimits

/-! ### 1. Unified Inductive Pattern Construction on `ℚ` and Closure in `ℝ` -/

section InductiveConstruction

private abbrev RatPattern : Type := List (ℚ × ℚ) × List (ℚ × ℚ)

private def patSeq : ℕ → RatPattern :=
  Classical.choose ((countable_iff_exists_surjective (α := RatPattern)).mp inferInstance)

private lemma patSeq_surjective : Function.Surjective patSeq :=
  Classical.choose_spec ((countable_iff_exists_surjective (α := RatPattern)).mp inferInstance)

private def ValidIntervals (L : List (ℚ × ℚ)) : Prop :=
  (∀ p ∈ L, p.1 < p.2) ∧ L.Pairwise (fun p q ↦ p.2 < q.1 ∨ q.2 < p.1)

private def ValidPattern (P : RatPattern) : Prop :=
  ValidIntervals (P.1 ++ P.2)

private def NoDiffIn (acc W : List (ℚ × ℚ)) : Prop :=
  ∀ p ∈ W, ∀ q ∈ W, ∀ r ∈ acc, p.2 - q.1 < r.1 ∨ r.2 < p.1 - q.2

private def StepReady (tf : Bool) (acc : List (ℚ × ℚ)) (P : RatPattern) : Prop :=
  ValidPattern P ∧ (tf = true → NoDiffIn acc P.1)

private lemma list_exists_pos_lt (L : List ℚ) (hL : ∀ x ∈ L, 0 < x) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ x ∈ L, ε < x := by
  induction L with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons a t ih =>
    obtain ⟨ε, hε, hmem⟩ := ih fun x hx ↦ hL x (List.mem_cons_of_mem a hx)
    have ha : 0 < a := hL a List.mem_cons_self
    refine ⟨min (a / 2) ε, lt_min (half_pos ha) hε, fun x hx ↦ ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (min_le_left _ _).trans_lt (half_lt_self ha)
    · exact (min_le_right _ _).trans_lt (hmem x hx)

private def pairGap (p q : ℚ × ℚ) : ℚ :=
  if p.2 < q.1 then (q.1 - p.2) / 3 else if q.2 < p.1 then (p.1 - q.2) / 3 else 1

private lemma pairGap_pos (p q : ℚ × ℚ) : 0 < pairGap p q := by
  dsimp [pairGap]; split_ifs <;> linarith

private lemma pairGap_sep {p q : ℚ × ℚ} {ε : ℚ} (h : p.2 < q.1 ∨ q.2 < p.1)
    (hε : ε < pairGap p q) : p.2 + ε < q.1 - ε ∨ q.2 + ε < p.1 - ε := by
  dsimp [pairGap] at hε
  split_ifs at hε with h1 h2
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · exact h.elim (fun h1' ↦ absurd h1' h1) (fun h2' ↦ absurd h2' h2)

private def diffGap (p q r : ℚ × ℚ) : ℚ :=
  if p.2 - q.1 < r.1 then (r.1 - (p.2 - q.1)) / 3
  else if r.2 < p.1 - q.2 then (p.1 - q.2 - r.2) / 3 else 1

private lemma diffGap_pos (p q r : ℚ × ℚ) : 0 < diffGap p q r := by
  dsimp [diffGap]; split_ifs <;> linarith

private lemma diffGap_sep {p q r : ℚ × ℚ} {ε : ℚ} (h : p.2 - q.1 < r.1 ∨ r.2 < p.1 - q.2)
    (hε : ε < diffGap p q r) :
    (p.2 + ε) - (q.1 - ε) < r.1 ∨ r.2 < (p.1 - ε) - (q.2 + ε) := by
  dsimp [diffGap] at hε
  split_ifs at hε with h1 h2
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · exact h.elim (fun h1' ↦ absurd h1' h1) (fun h2' ↦ absurd h2' h2)

private def StepEpsCond (tf : Bool) (acc : List (ℚ × ℚ)) (P : RatPattern) (ε : ℚ) : Prop :=
  0 < ε ∧ ε < 1 / 4 ∧
    (P.1 ++ P.2).Pairwise (fun p q ↦ p.2 + ε < q.1 - ε ∨ q.2 + ε < p.1 - ε) ∧
    (tf = true → ∀ p ∈ P.1, ∀ q ∈ P.1, ∀ r ∈ acc,
      (p.2 + ε) - (q.1 - ε) < r.1 ∨ r.2 < (p.1 - ε) - (q.2 + ε))

private lemma exists_stepEps {tf : Bool} {acc : List (ℚ × ℚ)} {P : RatPattern}
    (h : StepReady tf acc P) : ∃ ε : ℚ, StepEpsCond tf acc P ε := by
  let L₁ := (P.1 ++ P.2).flatMap fun p ↦ (P.1 ++ P.2).map fun q ↦ pairGap p q
  let L₂ := P.1.flatMap fun p ↦ P.1.flatMap fun q ↦ acc.map fun r ↦ diffGap p q r
  have hpos : ∀ x ∈ (1 / 4 : ℚ) :: (L₁ ++ L₂), 0 < x := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · norm_num
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨p, _, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨q, _, rfl⟩ := List.mem_map.1 hx; exact pairGap_pos p q
      · obtain ⟨p, _, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨q, _, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨r, _, rfl⟩ := List.mem_map.1 hx; exact diffGap_pos p q r
  obtain ⟨ε, hε, hlt⟩ := list_exists_pos_lt ((1 / 4 : ℚ) :: (L₁ ++ L₂)) hpos
  refine ⟨ε, hε, hlt (1 / 4) List.mem_cons_self, ?_, ?_⟩
  · refine h.1.2.imp_of_mem fun {p q} hp hq hpq ↦ pairGap_sep hpq ?_
    exact hlt _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨q, hq, rfl⟩⟩)))
  · intro htf p hp q hq r hr
    exact diffGap_sep (h.2 htf p hp q hq r hr) (hlt _ (List.mem_cons_of_mem _
      (List.mem_append_right _
        (List.mem_flatMap.2 ⟨p, hp, List.mem_flatMap.2 ⟨q, hq, List.mem_map.2 ⟨r, hr, rfl⟩⟩⟩))))

private def listMaxAbs (L : List (ℚ × ℚ)) : ℚ :=
  1 + L.foldl (fun m p ↦ max m (max |p.1| |p.2|)) 0

private lemma foldl_maxAbs_le_self (L : List (ℚ × ℚ)) (m : ℚ) :
    m ≤ L.foldl (fun a p ↦ max a (max |p.1| |p.2|)) m := by
  induction L generalizing m with
  | nil => exact le_rfl
  | cons p t ih => exact (le_max_left _ _).trans (ih _)

private lemma mem_le_foldl_maxAbs (L : List (ℚ × ℚ)) (m : ℚ) {p : ℚ × ℚ} (hp : p ∈ L) :
    max |p.1| |p.2| ≤ L.foldl (fun a q ↦ max a (max |q.1| |q.2|)) m := by
  induction L generalizing m with
  | nil => cases hp
  | cons q t ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · exact (le_max_right m _).trans (foldl_maxAbs_le_self t _)
    · exact ih _ hp

private lemma one_le_listMaxAbs (L : List (ℚ × ℚ)) : 1 ≤ listMaxAbs L := by
  dsimp [listMaxAbs]; linarith [foldl_maxAbs_le_self L 0]

private lemma abs_le_listMaxAbs {L : List (ℚ × ℚ)} {p : ℚ × ℚ} (hp : p ∈ L) :
    |p.1| ≤ listMaxAbs L ∧ |p.2| ≤ listMaxAbs L := by
  have hm := mem_le_foldl_maxAbs L 0 hp
  dsimp [listMaxAbs]
  exact ⟨by linarith [le_max_left |p.1| |p.2|], by linarith [le_max_right |p.1| |p.2|]⟩

private structure BuildState where
  acc : List (ℚ × ℚ)
  bound : ℚ
  layer : List (ℚ × ℚ)

private def stepLayer (tf : Bool) (st : BuildState) (P : RatPattern)
    (h : StepReady tf st.acc P) : List (ℚ × ℚ) :=
  let ε := Classical.choose (exists_stepEps h)
  let c := 2 * st.bound + 4 * listMaxAbs (P.1 ++ P.2) + 10
  P.1.map fun p ↦ (c - p.2 - ε, c - p.1 + ε)

private def stepBuild (tf : Bool) (st : BuildState) (P : RatPattern) : BuildState := by
  classical
  exact if h : StepReady tf st.acc P then
    let R := listMaxAbs (P.1 ++ P.2)
    let c := 2 * st.bound + 4 * R + 10
    ⟨st.acc ++ stepLayer tf st P h, c + R + 2, stepLayer tf st P h⟩
  else ⟨st.acc, st.bound + 1, []⟩

private lemma stepBuild_pos {tf : Bool} {st : BuildState} {P : RatPattern}
    (h : StepReady tf st.acc P) :
    let R := listMaxAbs (P.1 ++ P.2)
    let c := 2 * st.bound + 4 * R + 10
    stepBuild tf st P = ⟨st.acc ++ stepLayer tf st P h, c + R + 2, stepLayer tf st P h⟩ := by
  dsimp [stepBuild]; split_ifs; rfl

private lemma stepBuild_neg {tf : Bool} {st : BuildState} {P : RatPattern}
    (h : ¬ StepReady tf st.acc P) :
    stepBuild tf st P = ⟨st.acc, st.bound + 1, []⟩ := by
  dsimp [stepBuild]; split_ifs; rfl

private def buildState (tf : Bool) : ℕ → BuildState
  | 0 => ⟨[(2, 3)], 4, [(2, 3)]⟩
  | n + 1 => stepBuild tf (buildState tf n) (patSeq n)

private def layerSeq (tf : Bool) (n : ℕ) : List (ℚ × ℚ) :=
  (buildState tf n).layer

private lemma mem_acc_iff_exists_layer (tf : Bool) (n : ℕ) (r : ℚ × ℚ) :
    r ∈ (buildState tf n).acc ↔ ∃ k ≤ n, r ∈ layerSeq tf k := by
  induction n with
  | zero => simp only [buildState, layerSeq, Nat.le_zero, exists_eq_left]
  | succ n ih =>
    by_cases h : StepReady tf (buildState tf n).acc (patSeq n)
    · have hs : buildState tf (n + 1) = _ := stepBuild_pos h
      have hl : layerSeq tf (n + 1) = stepLayer tf (buildState tf n) (patSeq n) h := by
        simp [layerSeq, hs]
      rw [hs]; dsimp; rw [List.mem_append, ih]
      refine ⟨?_, ?_⟩
      · rintro (⟨k, hk, hm⟩ | hm)
        · exact ⟨k, Nat.le_succ_of_le hk, hm⟩
        · exact ⟨n + 1, le_rfl, hl.symm ▸ hm⟩
      · rintro ⟨k, hk, hm⟩
        rcases Nat.lt_or_eq_of_le hk with hlt | rfl
        · exact Or.inl ⟨k, Nat.lt_succ_iff.1 hlt, hm⟩
        · exact Or.inr (hl ▸ hm)
    · have hs : buildState tf (n + 1) = _ := stepBuild_neg h
      have hl : layerSeq tf (n + 1) = [] := by simp [layerSeq, hs]
      rw [hs]; dsimp; rw [ih]
      refine ⟨fun ⟨k, hk, hm⟩ ↦ ⟨k, Nat.le_succ_of_le hk, hm⟩, fun ⟨k, hk, hm⟩ ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact ⟨k, Nat.lt_succ_iff.1 hlt, hm⟩
      · rw [hl] at hm; cases hm

private lemma bound_ge_four_add (tf : Bool) (n : ℕ) :
    (n : ℚ) + 4 ≤ (buildState tf n).bound := by
  induction n with
  | zero => simp [buildState]
  | succ n ih =>
    by_cases h : StepReady tf (buildState tf n).acc (patSeq n)
    · rw [buildState, stepBuild_pos h]
      have hR := one_le_listMaxAbs ((patSeq n).1 ++ (patSeq n).2)
      push_cast; linarith
    · rw [buildState, stepBuild_neg h]; push_cast; linarith

private lemma bound_lt_succ (tf : Bool) (n : ℕ) :
    (buildState tf n).bound < (buildState tf (n + 1)).bound := by
  have hb := bound_ge_four_add tf n
  by_cases h : StepReady tf (buildState tf n).acc (patSeq n)
  · rw [buildState, stepBuild_pos h]
    have hR := one_le_listMaxAbs ((patSeq n).1 ++ (patSeq n).2); linarith
  · rw [buildState, stepBuild_neg h]; linarith

private lemma bound_mono {tf : Bool} {m n : ℕ} (hmn : m ≤ n) :
    (buildState tf m).bound ≤ (buildState tf n).bound := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (bound_lt_succ tf _).le

private lemma acc_interval_bounds (tf : Bool) (n : ℕ) :
    ∀ r ∈ (buildState tf n).acc,
      2 ≤ r.1 ∧ r.1 < r.2 ∧ r.2 < (buildState tf n).bound := by
  induction n with
  | zero =>
    intro r hr; simp only [buildState, List.mem_singleton] at hr ⊢; subst hr; norm_num
  | succ n ih =>
    have hb := bound_ge_four_add tf n
    intro r hr
    by_cases h : StepReady tf (buildState tf n).acc (patSeq n)
    · rw [buildState, stepBuild_pos h] at hr ⊢
      have hR := one_le_listMaxAbs ((patSeq n).1 ++ (patSeq n).2)
      have hε := Classical.choose_spec (exists_stepEps h)
      rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨h1, h2, h3⟩ := ih r hr; exact ⟨h1, h2, by linarith⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
        have hp_mem : p ∈ (patSeq n).1 ++ (patSeq n).2 := List.mem_append_left _ hp
        have hp_lt := h.1.1 p hp_mem
        have ⟨hp1, hp2⟩ := abs_le_listMaxAbs hp_mem
        have h_abs1 := abs_le.1 hp1; have h_abs2 := abs_le.1 hp2
        have hε1 := hε.1; have hε2 := hε.2.1
        exact ⟨by linarith, by linarith, by linarith⟩
    · rw [buildState, stepBuild_neg h] at hr ⊢
      obtain ⟨h1, h2, h3⟩ := ih r hr; exact ⟨h1, h2, by linarith⟩

private lemma layer_succ_gt_bound (tf : Bool) (n : ℕ) {r : ℚ × ℚ}
    (hr : r ∈ layerSeq tf (n + 1)) :
    2 * (buildState tf n).bound < r.1 := by
  by_cases h : StepReady tf (buildState tf n).acc (patSeq n)
  · simp only [layerSeq, buildState, stepBuild_pos h] at hr
    have hε := Classical.choose_spec (exists_stepEps h)
    have hR := one_le_listMaxAbs ((patSeq n).1 ++ (patSeq n).2)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    have h_abs2 := abs_le.1 (abs_le_listMaxAbs (List.mem_append_left (patSeq n).2 hp)).2
    have hε2 := hε.2.1
    linarith
  · simp only [layerSeq, buildState, stepBuild_neg h] at hr; cases hr

private lemma layer_bounds (tf : Bool) (n : ℕ) {r : ℚ × ℚ} (hr : r ∈ layerSeq tf n) :
    2 ≤ r.1 ∧ r.1 < r.2 ∧ r.2 < (buildState tf n).bound ∧ (n : ℚ) + 2 ≤ r.1 := by
  obtain ⟨h2, hlt, hbd⟩ :=
    acc_interval_bounds tf n r ((mem_acc_iff_exists_layer tf n r).2 ⟨n, le_rfl, hr⟩)
  refine ⟨h2, hlt, hbd, ?_⟩
  cases n with
  | zero => simpa using h2
  | succ n =>
    have hb := bound_ge_four_add tf n; have hgt := layer_succ_gt_bound tf n hr
    push_cast; linarith

private lemma sum_free_step_cross {n : ℕ} (h : StepReady true (buildState true n).acc (patSeq n))
    {x y z : ℝ} {r₁ : ℚ × ℚ} (hr₁ : r₁ ∈ (buildState true n).acc)
    (hx : x ∈ Set.Icc (r₁.1 : ℝ) (r₁.2 : ℝ))
    {p q : ℚ × ℚ} (hp : p ∈ (patSeq n).1) (hq : q ∈ (patSeq n).1) :
    let ε := Classical.choose (exists_stepEps h)
    let c := 2 * (buildState true n).bound + 4 * listMaxAbs ((patSeq n).1 ++ (patSeq n).2) + 10
    y ∈ Set.Icc ((c - p.2 - ε : ℚ) : ℝ) ((c - p.1 + ε : ℚ) : ℝ) →
    z ∈ Set.Icc ((c - q.2 - ε : ℚ) : ℝ) ((c - q.1 + ε : ℚ) : ℝ) →
    x + y ≠ z := by
  intro ε c hy hz hsum
  have hε := Classical.choose_spec (exists_stepEps h)
  have hx1 := hx.1; have hx2 := hx.2
  have hy1 : ((c - p.2 - ε : ℚ) : ℝ) ≤ y := hy.1
  have hy2 : y ≤ ((c - p.1 + ε : ℚ) : ℝ) := hy.2
  have hz1 : ((c - q.2 - ε : ℚ) : ℝ) ≤ z := hz.1
  have hz2 : z ≤ ((c - q.1 + ε : ℚ) : ℝ) := hz.2
  rcases hε.2.2.2 rfl p hp q hq r₁ hr₁ with hlt | hgt
  · have hltR : ((p.2 + ε - (q.1 - ε) : ℚ) : ℝ) < (r₁.1 : ℝ) := by exact_mod_cast hlt
    push_cast at hy1 hz2 hltR; linarith
  · have hgtR : (r₁.2 : ℝ) < ((p.1 - ε - (q.2 + ε) : ℚ) : ℝ) := by exact_mod_cast hgt
    push_cast at hy2 hz1 hgtR; linarith

private lemma acc_true_sum_free (n : ℕ) :
    ∀ x y z : ℝ,
      (∃ r ∈ (buildState true n).acc, x ∈ Set.Icc (r.1 : ℝ) (r.2 : ℝ)) →
      (∃ r ∈ (buildState true n).acc, y ∈ Set.Icc (r.1 : ℝ) (r.2 : ℝ)) →
      (∃ r ∈ (buildState true n).acc, z ∈ Set.Icc (r.1 : ℝ) (r.2 : ℝ)) →
      x + y ≠ z := by
  induction n with
  | zero =>
    intro x y z ⟨r₁, hr₁, hx⟩ ⟨r₂, hr₂, hy⟩ ⟨r₃, hr₃, hz⟩
    simp only [buildState, List.mem_singleton] at hr₁ hr₂ hr₃
    subst hr₁; subst hr₂; subst hr₃; norm_num at hx hy hz; linarith
  | succ n ih =>
    intro x y z hx hy hz hsum
    have hb := bound_ge_four_add true n
    have hacc_b : ∀ w : ℝ, ∀ r ∈ (buildState true n).acc,
        w ∈ Set.Icc (r.1 : ℝ) (r.2 : ℝ) → 2 ≤ w ∧ w < ((buildState true n).bound : ℝ) := by
      intro w r hr hw
      obtain ⟨h1, _, h3⟩ := acc_interval_bounds true n r hr
      exact ⟨le_trans (by exact_mod_cast h1) hw.1, hw.2.trans_lt (by exact_mod_cast h3)⟩
    by_cases h : StepReady true (buildState true n).acc (patSeq n)
    · rw [buildState, stepBuild_pos h] at hx hy hz
      set ε := Classical.choose (exists_stepEps h)
      set R := listMaxAbs ((patSeq n).1 ++ (patSeq n).2)
      set c := 2 * (buildState true n).bound + 4 * R + 10
      have hε := Classical.choose_spec (exists_stepEps h)
      have hR' : (1 : ℝ) ≤ R := by
        exact_mod_cast one_le_listMaxAbs ((patSeq n).1 ++ (patSeq n).2)
      have hε2 : (ε : ℝ) < 1 / 4 := by simpa using (Rat.cast_lt (K := ℝ)).2 hε.2.1
      have hc' : (c : ℝ) = 2 * (buildState true n).bound + 4 * R + 10 := by
        dsimp [c]; push_cast; ring
      have hb' : (0 : ℝ) ≤ (buildState true n).bound := by
        exact_mod_cast show (0 : ℚ) ≤ _ by linarith
      have hL_range : ∀ w : ℝ, ∀ r ∈ stepLayer true (buildState true n) (patSeq n) h,
          w ∈ Set.Icc (r.1 : ℝ) (r.2 : ℝ) →
          (c : ℝ) - R - ε ≤ w ∧ w ≤ (c : ℝ) + R + ε ∧
          2 * ((buildState true n).bound : ℝ) < w := by
        intro w r hr hw
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
        have ⟨hp1, hp2⟩ := abs_le_listMaxAbs (List.mem_append_left (patSeq n).2 hp)
        have h1 : -(R : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (abs_le.1 hp1).1
        have h2 : (p.2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (abs_le.1 hp2).2
        rw [Set.mem_Icc] at hw; push_cast at hw
        exact ⟨by linarith, by linarith, by linarith⟩
      rcases hx with ⟨r₁, hr₁, hx⟩; rcases hy with ⟨r₂, hr₂, hy⟩; rcases hz with ⟨r₃, hr₃, hz⟩
      rw [List.mem_append] at hr₁ hr₂ hr₃
      rcases hr₃ with hr₃ | hr₃
      · have := hacc_b z r₃ hr₃ hz
        rcases hr₁ with hr₁ | hr₁ <;> rcases hr₂ with hr₂ | hr₂
        · exact ih x y z ⟨r₁, hr₁, hx⟩ ⟨r₂, hr₂, hy⟩ ⟨r₃, hr₃, hz⟩ hsum
        · have := hacc_b x r₁ hr₁ hx; have := hL_range y r₂ hr₂ hy; linarith
        · have := hL_range x r₁ hr₁ hx; have := hacc_b y r₂ hr₂ hy; linarith
        · have := hL_range x r₁ hr₁ hx; have := hL_range y r₂ hr₂ hy; linarith
      · have := hL_range z r₃ hr₃ hz
        rcases hr₁ with hr₁ | hr₁ <;> rcases hr₂ with hr₂ | hr₂
        · have := hacc_b x r₁ hr₁ hx; have := hacc_b y r₂ hr₂ hy; linarith
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr₂
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr₃
          exact sum_free_step_cross h hr₁ hx hp hq hy hz hsum
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr₁
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr₃
          exact sum_free_step_cross h hr₂ hy hp hq hx hz (by linarith)
        · have := hL_range x r₁ hr₁ hx; have := hL_range y r₂ hr₂ hy; linarith
    · rw [buildState, stepBuild_neg h] at hx hy hz; exact ih x y z hx hy hz hsum

private def realIntervalsSet (tf : Bool) : Set ℝ :=
  ⋃ n : ℕ, ⋃ r ∈ layerSeq tf n, Set.Icc (r.1 : ℝ) (r.2 : ℝ)

private def ratIntervalsSet (tf : Bool) : Set ℚ :=
  {q : ℚ | ∃ n : ℕ, ∃ r ∈ layerSeq tf n, q ∈ Set.Icc r.1 r.2}

private lemma ratIntervalsSet_eq_preimage (tf : Bool) :
    ratIntervalsSet tf = {q : ℚ | (q : ℝ) ∈ realIntervalsSet tf} := by
  ext q
  simp only [ratIntervalsSet, realIntervalsSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Icc]
  exact exists_congr fun n ↦ exists_congr fun r ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by exact_mod_cast h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by exact_mod_cast h2⟩⟩

private lemma isClosed_realIntervalsSet (tf : Bool) : IsClosed (realIntervalsSet tf) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨N, hN⟩ := exists_nat_gt x
  let S : Set ℝ :=
    ⋃ n ∈ Finset.range (N + 1), ⋃ r ∈ (layerSeq tf n).toFinset, Set.Icc (r.1 : ℝ) (r.2 : ℝ)
  have hS_closed : IsClosed S :=
    isClosed_biUnion_finset fun n _ ↦ isClosed_biUnion_finset fun r _ ↦ isClosed_Icc
  have hxS : x ∉ S := by
    intro hmem; apply hx
    simp only [S, Set.mem_iUnion, List.mem_toFinset] at hmem
    obtain ⟨n, _, r, hr, hrx⟩ := hmem
    exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion₂.2 ⟨r, hr, hrx⟩⟩
  refine ⟨Sᶜ ∩ Set.Iio ((N : ℝ) + 2), ?_, hS_closed.isOpen_compl.inter isOpen_Iio,
    ⟨hxS, by change x < (N : ℝ) + 2; linarith⟩⟩
  intro y ⟨hyS, hyN⟩ hyZ
  simp only [realIntervalsSet, Set.mem_iUnion] at hyZ
  obtain ⟨n, r, hr, hyr⟩ := hyZ
  by_cases hn : n ≤ N
  · apply hyS; simp only [S, Set.mem_iUnion, Finset.mem_range, List.mem_toFinset]
    exact ⟨n, Nat.lt_succ_of_le hn, r, hr, hyr⟩
  · have hlowR : (n : ℝ) + 2 ≤ (r.1 : ℝ) := by exact_mod_cast (layer_bounds tf n hr).2.2.2
    have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.lt_of_not_le hn).le
    have hyN' : y < (N : ℝ) + 2 := hyN; linarith [hyr.1]

private lemma realIntervalsSet_eq_closure (tf : Bool) :
    closure ((Rat.cast : ℚ → ℝ) '' ratIntervalsSet tf) = realIntervalsSet tf := by
  refine subset_antisymm ?_ ?_
  · refine (isClosed_realIntervalsSet tf).closure_subset_iff.2 ?_
    rintro _ ⟨q, hq, rfl⟩; rw [ratIntervalsSet_eq_preimage tf] at hq; exact hq
  · intro x hx
    simp only [realIntervalsSet, Set.mem_iUnion] at hx
    obtain ⟨n, r, hr, hx1, hx2⟩ := hx
    have hrlt : (r.1 : ℝ) < (r.2 : ℝ) := by exact_mod_cast (layer_bounds tf n hr).2.1
    rw [Metric.mem_closure_iff]; intro δ hδ
    have hlo_lt_hi : max (r.1 : ℝ) (x - δ) < min (r.2 : ℝ) (x + δ) := by
      simp only [lt_min_iff, max_lt_iff]; exact ⟨⟨hrlt, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo_lt_hi
    refine ⟨(q : ℝ), ⟨q, ⟨n, r, hr,
      by exact_mod_cast (le_max_left (r.1 : ℝ) (x - δ)).trans hq1.le,
      by exact_mod_cast hq2.le.trans (min_le_left (r.2 : ℝ) (x + δ))⟩, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hq2.trans_le (min_le_right (r.2 : ℝ) (x + δ))],
      by linarith [(le_max_right (r.1 : ℝ) (x - δ)).trans_lt hq1]⟩

private lemma realIntervalsSet_ge_two (tf : Bool) {x : ℝ} (hx : x ∈ realIntervalsSet tf) :
    2 ≤ x := by
  simp only [realIntervalsSet, Set.mem_iUnion] at hx
  obtain ⟨n, r, hr, hx1, _⟩ := hx
  exact (by exact_mod_cast (layer_bounds tf n hr).1 : (2 : ℝ) ≤ r.1).trans hx1

private lemma zero_not_mem_realIntervalsSet (tf : Bool) : (0 : ℝ) ∉ realIntervalsSet tf :=
  fun h ↦ by linarith [realIntervalsSet_ge_two tf h]

private lemma disjoint_sq_of_diam_le_two (tf : Bool) {a b : ℝ} (hab : b - a ≤ 2) :
    (Set.Ioo a b ×ˢ Set.Ioo a b) ∩ {p : ℝ × ℝ | |p.1 - p.2| ∈ realIntervalsSet tf} = ∅ := by
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioo, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ hmem
  have h2 := realIntervalsSet_ge_two tf hmem
  have hlt : |x - y| < 2 := abs_lt.2 ⟨by linarith, by linarith⟩; linarith

private lemma realIntervalsSet_rect (tf : Bool) :
    Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (5 / 2 : ℝ) (11 / 4) ⊆
        {p : ℝ × ℝ | |p.1 - p.2| ∈ realIntervalsSet tf} ∧
      (Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2)) ∩
        {p : ℝ × ℝ | |p.1 - p.2| ∈ realIntervalsSet tf} = ∅ ∧
      (Set.Ioo (5 / 2 : ℝ) (11 / 4) ×ˢ Set.Ioo (5 / 2 : ℝ) (11 / 4)) ∩
        {p : ℝ × ℝ | |p.1 - p.2| ∈ realIntervalsSet tf} = ∅ := by
  refine ⟨?_, disjoint_sq_of_diam_le_two tf (by norm_num),
    disjoint_sq_of_diam_le_two tf (by norm_num)⟩
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  refine Set.mem_iUnion.2 ⟨0, Set.mem_iUnion₂.2 ⟨(2, 3), by simp [layerSeq, buildState], ?_⟩⟩
  rw [Set.mem_Icc, abs_sub_comm, abs_of_pos (by linarith)]
  norm_num; exact ⟨by linarith, by linarith⟩

private lemma finset_exists_pos_lt {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ s ∈ S, 0 < f s) : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ S, δ < f s := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨δ, hδ, hs⟩ := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have ha' : 0 < f a := hf a (Finset.mem_insert_self a s)
    refine ⟨min (f a / 2) δ, lt_min (half_pos ha') hδ, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact (min_le_left _ _).trans_lt (half_lt_self ha')
    · exact (min_le_right _ _).trans_lt (hs x hx)

private lemma exists_rat_pair_around (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℚ × ℚ, p.1 < p.2 ∧ x - δ < (p.1 : ℝ) ∧ (p.1 : ℝ) < x ∧
      x < (p.2 : ℝ) ∧ (p.2 : ℝ) < x + δ := by
  obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (sub_lt_self x hδ)
  obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ)
  exact ⟨(q₁, q₂), Rat.cast_lt.1 (hq₁b.trans hq₂a), hq₁a, hq₁b, hq₂a, hq₂b⟩

private lemma realIntervalsSet_commonWindow_nonempty_interior (tf : Bool)
    (A B : Finset ℝ) (hAB : Disjoint A B)
    (htf : tf = true → ∀ x ∈ A, ∀ y ∈ A, |x - y| ∉ realIntervalsSet true) :
    (interior {z : ℝ | (∀ x ∈ A, |x - z| ∈ realIntervalsSet tf) ∧
      ∀ y ∈ B, |y - z| ∉ realIntervalsSet tf}).Nonempty := by
  classical
  have hS1 : ∀ p ∈ (A ∪ B).offDiag, (0 : ℝ) < |p.1 - p.2| / 3 := fun p hp ↦ by
    rw [Finset.mem_offDiag] at hp; exact div_pos (abs_pos.2 (sub_ne_zero.2 hp.2.2)) (by norm_num)
  obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := finset_exists_pos_lt (A ∪ B).offDiag _ hS1
  have hclosed := (isClosed_realIntervalsSet true).isOpen_compl
  have hr : ∀ p : ℝ × ℝ, ∃ r : ℝ, 0 < r ∧
      (tf = true → p.1 ∈ A → p.2 ∈ A → Metric.ball |p.1 - p.2| r ⊆ (realIntervalsSet true)ᶜ) := by
    intro p
    by_cases hp : tf = true ∧ p.1 ∈ A ∧ p.2 ∈ A
    · obtain ⟨r, hr0, hsub⟩ := Metric.isOpen_iff.1 hclosed |p.1 - p.2|
        (htf hp.1 p.1 hp.2.1 p.2 hp.2.2)
      exact ⟨r, hr0, fun _ _ _ ↦ hsub⟩
    · exact ⟨1, one_pos, fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hp⟩
  choose rad hrad_pos hrad_sub using hr
  obtain ⟨δ₂, hδ₂, hδ₂_lt⟩ := finset_exists_pos_lt (A ×ˢ A) (fun p ↦ rad p / 3)
    fun p _ ↦ div_pos (hrad_pos p) (by norm_num)
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let approx : ℝ → ℚ × ℚ := fun x ↦ Classical.choose (exists_rat_pair_around x hδ)
  have happrox : ∀ x : ℝ, (approx x).1 < (approx x).2 ∧
      x - δ < ((approx x).1 : ℝ) ∧ ((approx x).1 : ℝ) < x ∧
      x < ((approx x).2 : ℝ) ∧ ((approx x).2 : ℝ) < x + δ :=
    fun x ↦ Classical.choose_spec (exists_rat_pair_around x hδ)
  let W : List (ℚ × ℚ) := A.toList.map approx
  let Bl : List (ℚ × ℚ) := B.toList.map approx
  have hW_mem : ∀ p ∈ W, ∃ x ∈ A, p = approx x := by
    intro p hp; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp; exact ⟨x, Finset.mem_toList.1 hx, rfl⟩
  have hBl_mem : ∀ p ∈ Bl, ∃ y ∈ B, p = approx y := by
    intro p hp; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp; exact ⟨y, Finset.mem_toList.1 hy, rfl⟩
  have hvalid : ValidPattern (W, Bl) := by
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨x, _, rfl⟩ := hW_mem p hp; exact (happrox x).1
      · obtain ⟨y, _, rfl⟩ := hBl_mem p hp; exact (happrox y).1
    · have hnodup : (A.toList ++ B.toList).Nodup := by
        refine List.nodup_append.2 ⟨A.nodup_toList, B.nodup_toList, fun u hu v hv heq ↦ ?_⟩
        subst heq
        exact Finset.disjoint_left.1 hAB (Finset.mem_toList.1 hu) (Finset.mem_toList.1 hv)
      dsimp [ValidIntervals]; rw [← List.map_append, List.pairwise_map]
      refine hnodup.imp_of_mem fun {u v} hu hv huv ↦ ?_
      have huAB : u ∈ A ∪ B := Finset.mem_union.2 (by simpa [Finset.mem_toList] using hu)
      have hvAB : v ∈ A ∪ B := Finset.mem_union.2 (by simpa [Finset.mem_toList] using hv)
      have hsep := hδ₁_lt (u, v) (Finset.mem_offDiag.2 ⟨huAB, hvAB, huv⟩)
      have hδle : δ ≤ δ₁ := min_le_left _ _
      have hau := happrox u; have hav := happrox v
      rcases lt_or_gt_of_ne huv with hlt | hlt
      · rw [abs_of_neg (sub_neg.2 hlt)] at hsep
        have h_lt : ((approx u).2 : ℝ) < ((approx v).1 : ℝ) := by
          linarith [hδ₁, hδle, hau.2.2.2.2, hav.2.1]
        exact Or.inl (Rat.cast_lt.1 h_lt)
      · rw [abs_of_pos (sub_pos.2 hlt)] at hsep
        have h_lt : ((approx v).2 : ℝ) < ((approx u).1 : ℝ) := by
          linarith [hδ₁, hδle, hav.2.2.2.2, hau.2.1]
        exact Or.inr (Rat.cast_lt.1 h_lt)
  obtain ⟨n, hn⟩ := patSeq_surjective (W, Bl)
  have hready : StepReady tf (buildState tf n).acc (patSeq n) := by
    rw [hn]
    refine ⟨hvalid, ?_⟩
    rintro rfl p hp q hq r hr
    obtain ⟨x, hxA, rfl⟩ := hW_mem p hp; obtain ⟨y, hyA, rfl⟩ := hW_mem q hq
    obtain ⟨n₀, _, hr_layer⟩ := (mem_acc_iff_exists_layer true n r).1 hr
    have hr_bounds := layer_bounds true n₀ hr_layer
    have hr_pos : (0 : ℝ) < (r.1 : ℝ) := by
      have : (2 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast hr_bounds.1
      linarith
    have hr_le : (r.1 : ℝ) ≤ (r.2 : ℝ) := by exact_mod_cast hr_bounds.2.1.le
    by_contra hcon; push Not at hcon
    have h1 : (r.1 : ℝ) ≤ ((approx x).2 : ℝ) - ((approx y).1 : ℝ) := by exact_mod_cast hcon.1
    have h2 : ((approx x).1 : ℝ) - ((approx y).2 : ℝ) ≤ (r.2 : ℝ) := by exact_mod_cast hcon.2
    let t : ℝ := max (((approx x).1 : ℝ) - ((approx y).2 : ℝ)) (r.1 : ℝ)
    have htr : t ∈ Set.Icc (r.1 : ℝ) (r.2 : ℝ) := ⟨le_max_right _ _, max_le h2 hr_le⟩
    have hx_lt : ((approx x).1 : ℝ) < ((approx x).2 : ℝ) := by exact_mod_cast (happrox x).1
    have hy_lt : ((approx y).1 : ℝ) < ((approx y).2 : ℝ) := by exact_mod_cast (happrox y).1
    have ht1 : ((approx x).1 : ℝ) - ((approx y).2 : ℝ) ≤ t := le_max_left _ _
    have ht2 : t ≤ ((approx x).2 : ℝ) - ((approx y).1 : ℝ) := max_le (by linarith) h1
    let u : ℝ := max ((approx x).1 : ℝ) (((approx y).1 : ℝ) + t)
    let v : ℝ := u - t
    have hu_mem : u ∈ Set.Icc ((approx x).1 : ℝ) ((approx x).2 : ℝ) :=
      ⟨le_max_left _ _, max_le hx_lt.le (by linarith)⟩
    have hv_mem : v ∈ Set.Icc ((approx y).1 : ℝ) ((approx y).2 : ℝ) := by
      have hmr := le_max_right ((approx x).1 : ℝ) (((approx y).1 : ℝ) + t)
      refine ⟨by dsimp [v, u]; linarith, ?_⟩
      dsimp [v, u]
      rcases max_cases ((approx x).1 : ℝ) (((approx y).1 : ℝ) + t) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
        [rw [hm]; rw [hm]] <;> linarith
    have hδle : δ ≤ δ₂ := min_le_right _ _
    have hdist : dist |u - v| |x - y| < rad (x, y) := by
      rw [Real.dist_eq]
      have htri : abs (|u - v| - |x - y|) ≤ |(u - v) - (x - y)| := abs_abs_sub_abs_le _ _
      have heq : (u - v) - (x - y) = (u - x) - (v - y) := by ring
      have htri2 : |(u - v) - (x - y)| ≤ |u - x| + |v - y| := by rw [heq]; exact abs_sub _ _
      have hux := happrox x; have hvy := happrox y
      have hux' : |u - x| < δ₂ := abs_lt.2 ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩
      have hvy' : |v - y| < δ₂ := abs_lt.2 ⟨by linarith [hv_mem.1], by linarith [hv_mem.2]⟩
      have hlt := hδ₂_lt (x, y) (Finset.mem_product.2 ⟨hxA, hyA⟩); linarith
    have huv_mem : |u - v| ∈ realIntervalsSet true := by
      have huv_t : u - v = t := by dsimp [v]; ring
      rw [huv_t, abs_of_pos (hr_pos.trans_le htr.1)]
      exact Set.mem_iUnion.2 ⟨n₀, Set.mem_iUnion₂.2 ⟨r, hr_layer, htr⟩⟩
    exact hrad_sub (x, y) rfl hxA hyA hdist huv_mem
  let ε := Classical.choose (exists_stepEps hready)
  let R := listMaxAbs ((patSeq n).1 ++ (patSeq n).2)
  let c := 2 * (buildState tf n).bound + 4 * R + 10
  have hε := Classical.choose_spec (exists_stepEps hready)
  have hR := one_le_listMaxAbs ((patSeq n).1 ++ (patSeq n).2)
  have hεpos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε.1
  have hεlt : (ε : ℝ) < 1 / 4 := by simpa using (Rat.cast_lt (K := ℝ)).2 hε.2.1
  have hc_eq : (c : ℝ) = 2 * (buildState tf n).bound + 4 * R + 10 := by
    dsimp [c]; push_cast; ring
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hb4 : (4 : ℝ) ≤ (buildState tf n).bound := by
    exact_mod_cast show (4 : ℚ) ≤ _ by linarith [bound_ge_four_add tf n]
  refine ⟨(c : ℝ), mem_interior.2 ⟨Set.Ioo ((c : ℝ) - ε) ((c : ℝ) + ε), ?_, isOpen_Ioo,
    ⟨by linarith, by linarith⟩⟩⟩
  intro z ⟨hz1, hz2⟩
  refine ⟨fun x hxA ↦ ?_, fun y hyB ↦ ?_⟩
  · have hax : approx x ∈ (patSeq n).1 := by
      rw [hn]; exact List.mem_map.2 ⟨x, Finset.mem_toList.2 hxA, rfl⟩
    have hR2 := abs_le.1 (abs_le_listMaxAbs (List.mem_append_left (patSeq n).2 hax)).2
    have hax_x := happrox x
    have hxR : x ≤ (R : ℝ) :=
      hax_x.2.2.2.1.le.trans (by exact_mod_cast hR2.2 : ((approx x).2 : ℝ) ≤ R)
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    refine Set.mem_iUnion.2 ⟨n + 1, Set.mem_iUnion₂.2
      ⟨(c - (approx x).2 - ε, c - (approx x).1 + ε), ?_, ?_⟩⟩
    · simp only [layerSeq, buildState, stepBuild_pos hready]
      exact List.mem_map.2 ⟨approx x, hax, rfl⟩
    · rw [Set.mem_Icc]; push_cast; exact ⟨by linarith [hax_x.2.2.2.1], by linarith [hax_x.2.2.1]⟩
  · intro hmem
    have hby : approx y ∈ (patSeq n).2 := by
      rw [hn]; exact List.mem_map.2 ⟨y, Finset.mem_toList.2 hyB, rfl⟩
    have ⟨hby1, hby2⟩ := abs_le_listMaxAbs (List.mem_append_right (patSeq n).1 hby)
    have hby_y := happrox y
    have hyR1 : -(R : ℝ) ≤ y :=
      (by exact_mod_cast (abs_le.1 hby1).1 : -(R : ℝ) ≤ (approx y).1).trans hby_y.2.2.1.le
    have hyR2 : y ≤ (R : ℝ) :=
      hby_y.2.2.2.1.le.trans (by exact_mod_cast (abs_le.1 hby2).2 : ((approx y).2 : ℝ) ≤ R)
    have hsub_pos : ((buildState tf n).bound : ℝ) < z - y := by linarith
    rw [abs_sub_comm, abs_of_pos (by linarith)] at hmem
    simp only [realIntervalsSet, Set.mem_iUnion] at hmem
    obtain ⟨k, r, hr, hrmem⟩ := hmem
    rcases lt_trichotomy k (n + 1) with hk | rfl | hk
    · have hr_acc := (mem_acc_iff_exists_layer tf n r).2 ⟨k, Nat.lt_succ_iff.1 hk, hr⟩
      have hr_lt : (r.2 : ℝ) < ((buildState tf n).bound : ℝ) := by
        exact_mod_cast (acc_interval_bounds tf n r hr_acc).2.2
      linarith [hrmem.2]
    · simp only [layerSeq, buildState, stepBuild_pos hready] at hr
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
      rcases (List.pairwise_append.1 hε.2.2.1).2.2 a ha (approx y) hby with hlt | hgt
      · have hltR : (a.2 : ℝ) + ε < (approx y).1 - ε := by exact_mod_cast hlt
        have hr1 := hrmem.1; push_cast at hr1; linarith [hby_y.2.2.1]
      · have hgtR : (approx y).2 + ε < (a.1 : ℝ) - ε := by exact_mod_cast hgt
        have hr2 := hrmem.2; push_cast at hr2; linarith [hby_y.2.2.2.1]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hgt_bd := layer_succ_gt_bound tf k' hr
      have hmono := bound_mono (tf := tf) (show n + 1 ≤ k' by omega)
      have hbd_n1 : ((buildState tf (n + 1)).bound : ℝ) = (c : ℝ) + R + 2 := by
        simp only [buildState, stepBuild_pos hready]; dsimp [c, R]; push_cast; rfl
      have hupper : ((buildState tf (n + 1)).bound : ℝ) ≤ (r.1 : ℝ) := by
        have hb0 : (0 : ℚ) ≤ (buildState tf k').bound := by linarith [bound_ge_four_add tf k']
        exact_mod_cast show (buildState tf (n + 1)).bound ≤ r.1 by linarith
      linarith [hrmem.1]

end InductiveConstruction

/-! ### 2. Shift-Invariant Universal and Triangle-Free Graphs (Theorem 5, Part 1) -/

section ShiftInvariantGraphs

private lemma shiftRatGraph_adj_iff (tf : Bool) (x y : ℚ) :
    (SimpleGraph.fromRel fun a b : ℚ ↦ |a - b| ∈ ratIntervalsSet tf).Adj x y ↔
      |x - y| ∈ ratIntervalsSet tf := by
  rw [SimpleGraph.fromRel_adj]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim id fun h' ↦ by simpa [abs_sub_comm] using h',
    fun h ↦ ⟨?_, Or.inl h⟩⟩
  rintro rfl; rw [sub_self, abs_zero] at h
  exact zero_not_mem_realIntervalsSet tf (by simpa [ratIntervalsSet_eq_preimage] using h)

/-- The rational distance set `Z_ℚ ⊆ (0, ∞)` generating the shift-invariant universal graph
on `ℚ` (Section 3.1, Theorem 5, Part 1). -/
def shiftUniversalRatSet : Set ℚ :=
  ratIntervalsSet false

/-- The countable shift-invariant universal graph on `ℚ` with edges `x ~ y ↔ |x - y| ∈ Z_ℚ`. -/
def shiftUniversalRatGraph : SimpleGraph ℚ :=
  SimpleGraph.fromRel fun x y ↦ |x - y| ∈ shiftUniversalRatSet

/-- Definitional formula for `shiftUniversalRatGraph`. -/
theorem shiftUniversalRatGraph_def :
    shiftUniversalRatGraph =
      SimpleGraph.fromRel fun x y ↦ |x - y| ∈ shiftUniversalRatSet := by rfl

/-- Adjacency characterization for `shiftUniversalRatGraph`. -/
@[simp]
theorem shiftUniversalRatGraph_adj (x y : ℚ) :
    shiftUniversalRatGraph.Adj x y ↔ |x - y| ∈ shiftUniversalRatSet :=
  shiftRatGraph_adj_iff false x y

/-- The closed real distance set `Z_ℝ = closure ((↑) '' Z_ℚ) ⊆ (0, ∞)` generating the
shift-invariant topologically universal graph on `ℝ`. -/
def shiftUniversalSet : Set ℝ :=
  realIntervalsSet false

/-- `shiftUniversalSet` is closed in `ℝ`. -/
theorem isClosed_shiftUniversalSet : IsClosed shiftUniversalSet :=
  isClosed_realIntervalsSet false

/-- `shiftUniversalSet` coincides with the closure of `shiftUniversalRatSet` in `ℝ`. -/
theorem shiftUniversalSet_eq_closure :
    closure ((Rat.cast : ℚ → ℝ) '' shiftUniversalRatSet) = shiftUniversalSet :=
  realIntervalsSet_eq_closure false

/-- `shiftUniversalRatSet` is the preimage of `shiftUniversalSet` under `ℚ ↪ ℝ`. -/
theorem shiftUniversalRatSet_eq_preimage :
    shiftUniversalRatSet = {q : ℚ | (q : ℝ) ∈ shiftUniversalSet} :=
  ratIntervalsSet_eq_preimage false

/-- `shiftUniversalSet` lies strictly in `(0, ∞)`. -/
theorem shiftUniversalSet_subset_Ioi : shiftUniversalSet ⊆ Set.Ioi 0 :=
  fun _ hx ↦ lt_of_lt_of_le zero_lt_two (realIntervalsSet_ge_two false hx)

/-- The shift-invariant topologically universal graph `(ℝ, E)` of Theorem 5, Part 1. -/
def shiftUniversalGraph : TopologicalGraph ℝ where
  edgeSet := {p : ℝ × ℝ | |p.1 - p.2| ∈ shiftUniversalSet}
  isClosed_edgeSet :=
    isClosed_shiftUniversalSet.preimage (continuous_abs.comp (continuous_fst.sub continuous_snd))
  nonempty_interior := ⟨(1 / 4, 21 / 8), mem_interior.2
    ⟨Set.Ioo 0 (1 / 2) ×ˢ Set.Ioo (5 / 2) (11 / 4), (realIntervalsSet_rect false).1,
      isOpen_Ioo.prod isOpen_Ioo, ⟨by norm_num, by norm_num⟩⟩⟩
  symm := fun x y h ↦ by simpa [abs_sub_comm] using h
  loopless := fun x h ↦ by
    simp only [Set.mem_ofPred_eq, sub_self, abs_zero] at h
    exact zero_not_mem_realIntervalsSet false h

/-- Definitional formula for `shiftUniversalGraph`. -/
theorem shiftUniversalGraph_def :
    shiftUniversalGraph.edgeSet = {p : ℝ × ℝ | |p.1 - p.2| ∈ shiftUniversalSet} := by rfl

/-- Membership in `shiftUniversalGraph.edgeSet`. -/
@[simp]
theorem mem_shiftUniversalGraph_edgeSet (p : ℝ × ℝ) :
    p ∈ shiftUniversalGraph.edgeSet ↔ |p.1 - p.2| ∈ shiftUniversalSet := Iff.rfl

/-- `shiftUniversalGraph` is shift-invariant. -/
theorem shiftUniversalGraph_isShiftInvariant :
    IsShiftInvariantRel shiftUniversalGraph.edgeSet := by
  rw [isShiftInvariantRel_iff]; exact ⟨shiftUniversalSet, shiftUniversalGraph_def⟩

private lemma commonWindow_eq_setOf (T : TopologicalGraph ℝ) (Z : Set ℝ)
    (hE : ∀ p : ℝ × ℝ, p ∈ T.edgeSet ↔ |p.1 - p.2| ∈ Z) (A B : Finset ℝ) :
    T.commonWindow A B =
      {z : ℝ | (∀ x ∈ A, |x - z| ∈ Z) ∧ ∀ y ∈ B, |y - z| ∉ Z} := by
  ext z; simp only [TopologicalGraph.mem_commonWindow, Set.mem_ofPred_eq, hE]

/-- `shiftUniversalGraph` is topologically universal. -/
theorem shiftUniversalGraph_isTopologicallyUniversal :
    shiftUniversalGraph.IsTopologicallyUniversal := by
  rw [TopologicalGraph.isTopologicallyUniversal_iff, TopologicalGraph.isPure_iff]
  have hwin : ∀ A B : Finset ℝ, Disjoint A B →
      (interior (shiftUniversalGraph.commonWindow A B)).Nonempty := by
    intro A B hAB
    rw [commonWindow_eq_setOf shiftUniversalGraph shiftUniversalSet
      mem_shiftUniversalGraph_edgeSet]
    exact realIntervalsSet_commonWindow_nonempty_interior false A B hAB (by simp)
  refine ⟨fun x y hxy ↦ ?_, hwin⟩
  by_contra hne
  obtain ⟨z, hz⟩ := hwin {x} {y} (Finset.disjoint_singleton.2 hne)
  have hmem := (shiftUniversalGraph.mem_commonWindow {x} {y} z).1 (interior_subset hz)
  have hzx : z ∈ shiftUniversalGraph.nbrs x :=
    (shiftUniversalGraph.mem_nbrs x z).2 (hmem.1 x (Finset.mem_singleton_self x))
  have hzy : z ∉ shiftUniversalGraph.nbrs y := by
    rw [TopologicalGraph.mem_nbrs]; exact hmem.2 y (Finset.mem_singleton_self y)
  exact hzy (hxy ▸ hzx)

private lemma exists_rat_mem_of_isOpen_nonempty_diff_finset {U : Set ℝ} (hUo : IsOpen U)
    (hUne : U.Nonempty) (S : Finset ℝ) : ∃ q : ℚ, (q : ℝ) ∈ U ∧ (q : ℝ) ∉ S := by
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hUo x hx
  have hIoo_ne : (Set.Ioo (x - r) (x + r) \ (S : Set ℝ)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact Set.Ioo_infinite (by linarith) (S.finite_toSet.subset hemp)
  obtain ⟨y₀, hy₀⟩ := hIoo_ne
  obtain ⟨ε, hε, hball'⟩ := Metric.isOpen_iff.1
    (isOpen_Ioo.inter S.finite_toSet.isClosed.isOpen_compl) y₀ hy₀
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right y₀ hε)
  have hqV : (q : ℝ) ∈ Set.Ioo (x - r) (x + r) ∩ (S : Set ℝ)ᶜ :=
    hball' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
  have hqU : (q : ℝ) ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hqV.1.1], by linarith [hqV.1.2]⟩)
  exact ⟨q, hqU, hqV.2⟩

private lemma rat_commonWindow_extend (T : TopologicalGraph ℝ) {G : SimpleGraph ℚ}
    (hG : ∀ x y : ℚ, G.Adj x y ↔ ((x : ℝ), (y : ℝ)) ∈ T.edgeSet) {A B : Finset ℚ}
    (hwin : (interior (T.commonWindow (A.map ⟨Rat.cast, Rat.cast_injective⟩)
      (B.map ⟨Rat.cast, Rat.cast_injective⟩))).Nonempty) :
    ∃ z : ℚ, z ∉ B ∧ (∀ u ∈ A, G.Adj z u) ∧ ∀ w ∈ B, ¬ G.Adj z w := by
  let emb : ℚ ↪ ℝ := ⟨Rat.cast, Rat.cast_injective⟩
  obtain ⟨z, hzU, hzB⟩ := exists_rat_mem_of_isOpen_nonempty_diff_finset isOpen_interior hwin
    (B.map emb)
  have hz_mem := (T.mem_commonWindow (A.map emb) (B.map emb) z).1 (interior_subset hzU)
  refine ⟨z, fun hzB' ↦ hzB (Finset.mem_map.2 ⟨z, hzB', rfl⟩), fun u hu ↦ ?_, fun w hw ↦ ?_⟩
  · exact (hG z u).2 (T.symm (hz_mem.1 (u : ℝ) (Finset.mem_map.2 ⟨u, hu, rfl⟩)))
  · exact fun h ↦ hz_mem.2 (w : ℝ) (Finset.mem_map.2 ⟨w, hw, rfl⟩) (T.symm ((hG z w).1 h))

/-- `shiftUniversalRatGraph` is countably universal. -/
theorem shiftUniversalRatGraph_isCountablyUniversal :
    shiftUniversalRatGraph.IsCountablyUniversal := by
  rw [SimpleGraph.isCountablyUniversal_iff_hasExtensionProperty,
    SimpleGraph.hasExtensionProperty_def]
  intro A B hAB
  refine rat_commonWindow_extend shiftUniversalGraph (fun x y ↦ ?_) ?_
  · rw [shiftUniversalRatGraph_adj, shiftUniversalRatSet_eq_preimage, Set.mem_ofPred_eq,
      mem_shiftUniversalGraph_edgeSet]; push_cast; rfl
  · exact ((TopologicalGraph.isTopologicallyUniversal_iff shiftUniversalGraph).1
      shiftUniversalGraph_isTopologicallyUniversal).2 _ _
      ((Finset.disjoint_map ⟨Rat.cast, Rat.cast_injective⟩).2 hAB)

/-- **Theorem 5, Part 1 (ordinary universal case)**: `shiftUniversalGraph` is a shift-invariant
topologically universal graph on `ℝ` extending the countably universal graph
`shiftUniversalRatGraph` on `ℚ`. -/
theorem theorem5_part1_universal :
    IsShiftInvariantRel shiftUniversalGraph.edgeSet ∧
      shiftUniversalGraph.IsTopologicallyUniversal ∧
      shiftUniversalRatGraph.IsCountablyUniversal :=
  ⟨shiftUniversalGraph_isShiftInvariant,
    shiftUniversalGraph_isTopologicallyUniversal,
    shiftUniversalRatGraph_isCountablyUniversal⟩

/-- The rational distance set `Z_{tf, ℚ} ⊆ (0, ∞)` generating the shift-invariant triangle-free
universal graph on `ℚ`. -/
def shiftTriangleFreeRatSet : Set ℚ :=
  ratIntervalsSet true

/-- The countable shift-invariant triangle-free universal graph on `ℚ`. -/
def shiftTriangleFreeRatGraph : SimpleGraph ℚ :=
  SimpleGraph.fromRel fun x y ↦ |x - y| ∈ shiftTriangleFreeRatSet

/-- Definitional formula for `shiftTriangleFreeRatGraph`. -/
theorem shiftTriangleFreeRatGraph_def :
    shiftTriangleFreeRatGraph =
      SimpleGraph.fromRel fun x y ↦ |x - y| ∈ shiftTriangleFreeRatSet := by rfl

/-- Adjacency characterization for `shiftTriangleFreeRatGraph`. -/
@[simp]
theorem shiftTriangleFreeRatGraph_adj (x y : ℚ) :
    shiftTriangleFreeRatGraph.Adj x y ↔ |x - y| ∈ shiftTriangleFreeRatSet :=
  shiftRatGraph_adj_iff true x y

/-- The closed real distance set `Z_{tf, ℝ} = closure ((↑) '' Z_{tf, ℚ}) ⊆ (0, ∞)` generating the
shift-invariant topologically triangle-free universal graph on `ℝ`. -/
def shiftTriangleFreeSet : Set ℝ :=
  realIntervalsSet true

/-- `shiftTriangleFreeSet` is closed in `ℝ`. -/
theorem isClosed_shiftTriangleFreeSet : IsClosed shiftTriangleFreeSet :=
  isClosed_realIntervalsSet true

/-- `shiftTriangleFreeSet` coincides with the closure of `shiftTriangleFreeRatSet` in `ℝ`. -/
theorem shiftTriangleFreeSet_eq_closure :
    closure ((Rat.cast : ℚ → ℝ) '' shiftTriangleFreeRatSet) = shiftTriangleFreeSet :=
  realIntervalsSet_eq_closure true

/-- `shiftTriangleFreeRatSet` is the preimage of `shiftTriangleFreeSet` under `ℚ ↪ ℝ`. -/
theorem shiftTriangleFreeRatSet_eq_preimage :
    shiftTriangleFreeRatSet = {q : ℚ | (q : ℝ) ∈ shiftTriangleFreeSet} :=
  ratIntervalsSet_eq_preimage true

/-- `shiftTriangleFreeSet` lies strictly in `(0, ∞)`. -/
theorem shiftTriangleFreeSet_subset_Ioi : shiftTriangleFreeSet ⊆ Set.Ioi 0 :=
  fun _ hx ↦ lt_of_lt_of_le zero_lt_two (realIntervalsSet_ge_two true hx)

/-- `shiftTriangleFreeSet` is sum-free (`x + y ≠ z` for all `x, y, z ∈ shiftTriangleFreeSet`). -/
theorem shiftTriangleFreeSet_sum_free :
    ∀ x ∈ shiftTriangleFreeSet, ∀ y ∈ shiftTriangleFreeSet,
      ∀ z ∈ shiftTriangleFreeSet, x + y ≠ z := by
  intro x hx y hy z hz
  simp only [shiftTriangleFreeSet, realIntervalsSet, Set.mem_iUnion] at hx hy hz
  obtain ⟨k₁, r₁, hr₁, hxr⟩ := hx; obtain ⟨k₂, r₂, hr₂, hyr⟩ := hy
  obtain ⟨k₃, r₃, hr₃, hzr⟩ := hz
  let N := max k₁ (max k₂ k₃)
  refine acc_true_sum_free N x y z
    ⟨r₁, (mem_acc_iff_exists_layer true N r₁).2 ⟨k₁, le_max_left _ _, hr₁⟩, hxr⟩
    ⟨r₂, (mem_acc_iff_exists_layer true N r₂).2
      ⟨k₂, (le_max_left _ _).trans (le_max_right _ _), hr₂⟩, hyr⟩
    ⟨r₃, (mem_acc_iff_exists_layer true N r₃).2
      ⟨k₃, (le_max_right _ _).trans (le_max_right _ _), hr₃⟩, hzr⟩

/-- The shift-invariant topologically triangle-free universal graph `(ℝ, E_{tf})` of Theorem 5,
Part 1. -/
def shiftTriangleFreeGraph : TopologicalGraph ℝ where
  edgeSet := {p : ℝ × ℝ | |p.1 - p.2| ∈ shiftTriangleFreeSet}
  isClosed_edgeSet := isClosed_shiftTriangleFreeSet.preimage
    (continuous_abs.comp (continuous_fst.sub continuous_snd))
  nonempty_interior := ⟨(1 / 4, 21 / 8), mem_interior.2
    ⟨Set.Ioo 0 (1 / 2) ×ˢ Set.Ioo (5 / 2) (11 / 4), (realIntervalsSet_rect true).1,
      isOpen_Ioo.prod isOpen_Ioo, ⟨by norm_num, by norm_num⟩⟩⟩
  symm := fun x y h ↦ by simpa [abs_sub_comm] using h
  loopless := fun x h ↦ by
    simp only [Set.mem_ofPred_eq, sub_self, abs_zero] at h
    exact zero_not_mem_realIntervalsSet true h

/-- Definitional formula for `shiftTriangleFreeGraph`. -/
theorem shiftTriangleFreeGraph_def :
    shiftTriangleFreeGraph.edgeSet = {p : ℝ × ℝ | |p.1 - p.2| ∈ shiftTriangleFreeSet} := by rfl

/-- Membership in `shiftTriangleFreeGraph.edgeSet`. -/
@[simp]
theorem mem_shiftTriangleFreeGraph_edgeSet (p : ℝ × ℝ) :
    p ∈ shiftTriangleFreeGraph.edgeSet ↔ |p.1 - p.2| ∈ shiftTriangleFreeSet := Iff.rfl

/-- `shiftTriangleFreeGraph` is shift-invariant. -/
theorem shiftTriangleFreeGraph_isShiftInvariant :
    IsShiftInvariantRel shiftTriangleFreeGraph.edgeSet := by
  rw [isShiftInvariantRel_iff]; exact ⟨shiftTriangleFreeSet, shiftTriangleFreeGraph_def⟩

private lemma shiftTriangleFreeGraph_cliqueFree :
    shiftTriangleFreeGraph.toSimpleGraph.CliqueFree 3 := by
  intro t ht
  rw [SimpleGraph.is3Clique_iff] at ht
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := ht
  have check_sorted : ∀ u v w : ℝ, u < v → v < w →
      ¬ (shiftTriangleFreeGraph.toSimpleGraph.Adj u v ∧
         shiftTriangleFreeGraph.toSimpleGraph.Adj v w ∧
         shiftTriangleFreeGraph.toSimpleGraph.Adj u w) := by
    intro u v w huv hvw ⟨h1, h2, h3⟩
    rw [TopologicalGraph.toSimpleGraph_adj, mem_shiftTriangleFreeGraph_edgeSet,
      abs_sub_comm, abs_of_pos (sub_pos.2 huv)] at h1
    rw [TopologicalGraph.toSimpleGraph_adj, mem_shiftTriangleFreeGraph_edgeSet,
      abs_sub_comm, abs_of_pos (sub_pos.2 hvw)] at h2
    rw [TopologicalGraph.toSimpleGraph_adj, mem_shiftTriangleFreeGraph_edgeSet,
      abs_sub_comm, abs_of_pos (sub_pos.2 (huv.trans hvw))] at h3
    exact shiftTriangleFreeSet_sum_free (v - u) h1 (w - v) h2 (w - u) h3 (by ring)
  rcases lt_trichotomy a b with hab_lt | rfl | hba_lt
  · rcases lt_trichotomy b c with hbc_lt | rfl | hcb_lt
    · exact check_sorted a b c hab_lt hbc_lt ⟨hab, hbc, hac⟩
    · exact hbc.ne rfl
    · rcases lt_trichotomy a c with hac_lt | rfl | hca_lt
      · exact check_sorted a c b hac_lt hcb_lt ⟨hac, hbc.symm, hab⟩
      · exact hac.ne rfl
      · exact check_sorted c a b hca_lt hab_lt ⟨hac.symm, hab, hbc.symm⟩
  · exact hab.ne rfl
  · rcases lt_trichotomy a c with hac_lt | rfl | hca_lt
    · exact check_sorted b a c hba_lt hac_lt ⟨hab.symm, hac, hbc⟩
    · exact hac.ne rfl
    · rcases lt_trichotomy b c with hbc_lt | rfl | hcb_lt
      · exact check_sorted b c a hbc_lt hca_lt ⟨hbc, hac.symm, hab.symm⟩
      · exact hbc.ne rfl
      · exact check_sorted c b a hcb_lt hba_lt ⟨hbc.symm, hab.symm, hac.symm⟩

/-- `shiftTriangleFreeGraph` is topologically `3`-clique-free (triangle-free) universal. -/
theorem shiftTriangleFreeGraph_isTopologicallyCliqueFreeUniversal :
    shiftTriangleFreeGraph.IsTopologicallyCliqueFreeUniversal 3 := by
  rw [TopologicalGraph.isTopologicallyCliqueFreeUniversal_iff]
  refine ⟨shiftTriangleFreeGraph_cliqueFree, fun A B hAB hcf ↦ ?_⟩
  have hno : ∀ x ∈ A, ∀ y ∈ A, |x - y| ∉ realIntervalsSet true := by
    intro x hx y hy hmem
    by_cases hxy : x = y
    · subst hxy; rw [sub_self, abs_zero] at hmem; exact zero_not_mem_realIntervalsSet true hmem
    · change |x - y| ∈ shiftTriangleFreeSet at hmem
      have hadj : (shiftTriangleFreeGraph.toSimpleGraph.induce A).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
        simpa [TopologicalGraph.toSimpleGraph_adj] using hmem
      refine hcf {⟨x, hx⟩, ⟨y, hy⟩} ((SimpleGraph.isNClique_iff _).2 ⟨fun u hu v hv huv ↦ ?_,
        Finset.card_pair (by simpa using hxy)⟩)
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl huv
  rw [commonWindow_eq_setOf shiftTriangleFreeGraph shiftTriangleFreeSet
    mem_shiftTriangleFreeGraph_edgeSet]
  exact realIntervalsSet_commonWindow_nonempty_interior true A B hAB (fun _ ↦ hno)

private lemma shiftTriangleFreeRatGraph_cliqueFree :
    shiftTriangleFreeRatGraph.CliqueFree 3 := by
  classical
  intro t ht
  rw [SimpleGraph.is3Clique_iff] at ht
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := ht
  refine shiftTriangleFreeGraph_cliqueFree {(a : ℝ), (b : ℝ), (c : ℝ)} ?_
  rw [SimpleGraph.is3Clique_iff]
  refine ⟨(a : ℝ), (b : ℝ), (c : ℝ), ?_, ?_, ?_, rfl⟩
  all_goals
    rw [TopologicalGraph.toSimpleGraph_adj, mem_shiftTriangleFreeGraph_edgeSet]
    rw [shiftTriangleFreeRatGraph_adj, shiftTriangleFreeRatSet_eq_preimage, Set.mem_ofPred_eq]
      at *
  · rw [← Rat.cast_sub, ← Rat.cast_abs]; exact hab
  · rw [← Rat.cast_sub, ← Rat.cast_abs]; exact hac
  · rw [← Rat.cast_sub, ← Rat.cast_abs]; exact hbc

/-- `shiftTriangleFreeRatGraph` is countably `3`-clique-free (triangle-free) universal. -/
theorem shiftTriangleFreeRatGraph_isCountablyUniversal :
    shiftTriangleFreeRatGraph.IsCountablyUniversalCliqueFree 3 := by
  rw [SimpleGraph.isCountablyUniversalCliqueFree_iff_hasCliqueFreeExtensionProperty
      (by omega : 3 ≤ 3) shiftTriangleFreeRatGraph_cliqueFree,
    SimpleGraph.hasCliqueFreeExtensionProperty_three_iff]
  intro A B hAB hindep
  let emb : ℚ ↪ ℝ := ⟨Rat.cast, Rat.cast_injective⟩
  have hcf' : (shiftTriangleFreeGraph.toSimpleGraph.induce (A.map emb)).CliqueFree (3 - 1) := by
    intro t ht
    rw [SimpleGraph.isNClique_iff, Finset.card_eq_two] at ht
    obtain ⟨hpair, ⟨u, v, huv, rfl⟩⟩ := ht
    have hadj : (shiftTriangleFreeGraph.toSimpleGraph.induce (A.map emb)).Adj u v :=
      hpair (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) huv
    obtain ⟨u₀, hu₀, hu_eq⟩ := Finset.mem_map.1 u.2
    obtain ⟨v₀, hv₀, hv_eq⟩ := Finset.mem_map.1 v.2
    refine hindep u₀ hu₀ v₀ hv₀ ?_
    rw [shiftTriangleFreeRatGraph_adj, shiftTriangleFreeRatSet_eq_preimage, Set.mem_ofPred_eq]
    rw [SimpleGraph.comap_adj, TopologicalGraph.toSimpleGraph_adj,
      mem_shiftTriangleFreeGraph_edgeSet] at hadj
    push_cast
    rw [show (u₀ : ℝ) = u.1 from hu_eq, show (v₀ : ℝ) = v.1 from hv_eq]
    exact hadj
  refine rat_commonWindow_extend shiftTriangleFreeGraph (fun x y ↦ ?_) ?_
  · rw [shiftTriangleFreeRatGraph_adj, shiftTriangleFreeRatSet_eq_preimage, Set.mem_ofPred_eq,
      mem_shiftTriangleFreeGraph_edgeSet]; push_cast; rfl
  · exact ((TopologicalGraph.isTopologicallyCliqueFreeUniversal_iff shiftTriangleFreeGraph 3).1
      shiftTriangleFreeGraph_isTopologicallyCliqueFreeUniversal).2 _ _
      ((Finset.disjoint_map emb).2 hAB) hcf'

/-- **Theorem 5, Part 1 (triangle-free case)**: `shiftTriangleFreeGraph` is a shift-invariant
topologically triangle-free universal graph on `ℝ` extending the countably triangle-free
universal graph `shiftTriangleFreeRatGraph` on `ℚ`. -/
theorem theorem5_part1_triangle_free :
    IsShiftInvariantRel shiftTriangleFreeGraph.edgeSet ∧
      shiftTriangleFreeGraph.IsTopologicallyCliqueFreeUniversal 3 ∧
      shiftTriangleFreeRatGraph.IsCountablyUniversalCliqueFree 3 :=
  ⟨shiftTriangleFreeGraph_isShiftInvariant,
    shiftTriangleFreeGraph_isTopologicallyCliqueFreeUniversal,
    shiftTriangleFreeRatGraph_isCountablyUniversal⟩

/-- Disjoint open rectangle witness inside `[0, 3] × [0, 3]` for `shiftUniversalGraph`:
`(0, 1/2) × (5/2, 11/4) ⊆ E` while `(0, 1/2)^2` and `(5/2, 11/4)^2` are disjoint from `E`. -/
theorem shiftUniversalGraph_rect :
    Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (5 / 2 : ℝ) (11 / 4) ⊆
        shiftUniversalGraph.edgeSet ∧
      (Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2)) ∩
        shiftUniversalGraph.edgeSet = ∅ ∧
      (Set.Ioo (5 / 2 : ℝ) (11 / 4) ×ˢ Set.Ioo (5 / 2 : ℝ) (11 / 4)) ∩
        shiftUniversalGraph.edgeSet = ∅ :=
  realIntervalsSet_rect false

/-- Disjoint open rectangle witness inside `[0, 3] × [0, 3]` for `shiftTriangleFreeGraph`:
`(0, 1/2) × (5/2, 11/4) ⊆ E_{tf}` while `(0, 1/2)^2` and `(5/2, 11/4)^2` are disjoint from
`E_{tf}`. -/
theorem shiftTriangleFreeGraph_rect :
    Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (5 / 2 : ℝ) (11 / 4) ⊆
        shiftTriangleFreeGraph.edgeSet ∧
      (Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2)) ∩
        shiftTriangleFreeGraph.edgeSet = ∅ ∧
      (Set.Ioo (5 / 2 : ℝ) (11 / 4) ×ˢ Set.Ioo (5 / 2 : ℝ) (11 / 4)) ∩
        shiftTriangleFreeGraph.edgeSet = ∅ :=
  realIntervalsSet_rect true

end ShiftInvariantGraphs

/-! ### 3. Standard Gaussian Example and Non-Erdős–Rényi Property -/

section GaussianExample

/-- The standard normal distribution `gaussianReal 0 1` on `ℝ` is atomless. -/
theorem nullSingletonClass_gaussianReal_zero_one :
    NullSingletonClass (gaussianReal 0 1) :=
  ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero

/-- The standard normal distribution `gaussianReal 0 1` on `ℝ` is nondegenerate (gives positive
measure to every nonempty open set). -/
theorem isOpenPosMeasure_gaussianReal_zero_one :
    Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
  (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure

scoped instance instNullSingletonClassGaussianRealZeroOne :
    NullSingletonClass (gaussianReal 0 1) :=
  nullSingletonClass_gaussianReal_zero_one

scoped instance instIsOpenPosMeasureGaussianRealZeroOne :
    Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
  isOpenPosMeasure_gaussianReal_zero_one

/-- Measurable graph on `(ℝ, gaussianReal 0 1)` induced by `shiftUniversalGraph`
(Section 3.2). -/
def gaussianUniversalMeasurableGraph : MeasurableGraph ℝ (gaussianReal 0 1) :=
  shiftUniversalGraph.toMeasurableGraph (gaussianReal 0 1)

/-- Definitional formula for `gaussianUniversalMeasurableGraph`. -/
theorem gaussianUniversalMeasurableGraph_def :
    gaussianUniversalMeasurableGraph = shiftUniversalGraph.toMeasurableGraph (gaussianReal 0 1) :=
  by rfl

/-- Measurable graph on `(ℝ, gaussianReal 0 1)` induced by `shiftTriangleFreeGraph`
(Section 3.2). -/
def gaussianTriangleFreeMeasurableGraph : MeasurableGraph ℝ (gaussianReal 0 1) :=
  shiftTriangleFreeGraph.toMeasurableGraph (gaussianReal 0 1)

/-- Definitional formula for `gaussianTriangleFreeMeasurableGraph`. -/
theorem gaussianTriangleFreeMeasurableGraph_def :
    gaussianTriangleFreeMeasurableGraph =
      shiftTriangleFreeGraph.toMeasurableGraph (gaussianReal 0 1) := by rfl

/-- The vertex-randomization measure of `gaussianUniversalMeasurableGraph` is
permutation-invariant and ergodic. -/
theorem gaussianUniversalMeasurableGraph_isPermErgodic :
    IsPermErgodic gaussianUniversalMeasurableGraph.vertexMeasure := by
  rw [gaussianUniversalMeasurableGraph_def, MeasurableGraph.vertexMeasure_def]
  exact isPermErgodic_infiniteSampleLaw _

/-- The vertex-randomization measure of `gaussianTriangleFreeMeasurableGraph` is
permutation-invariant and ergodic. -/
theorem gaussianTriangleFreeMeasurableGraph_isPermErgodic :
    IsPermErgodic gaussianTriangleFreeMeasurableGraph.vertexMeasure := by
  rw [gaussianTriangleFreeMeasurableGraph_def, MeasurableGraph.vertexMeasure_def]
  exact isPermErgodic_infiniteSampleLaw _

private lemma isOpenPosMeasure_prod_self' {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (m : Measure Y) [Measure.IsOpenPosMeasure m] [SFinite m] :
    Measure.IsOpenPosMeasure (m.prod m) := by
  refine ⟨fun U hUo hUne ↦ ?_⟩
  obtain ⟨⟨a, b⟩, hab⟩ := hUne
  obtain ⟨u, v, huo, hvo, hau, hbv, huv⟩ := isOpen_prod_iff.1 hUo a b hab
  have hpos : 0 < (m.prod m) (u ×ˢ v) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (huo.measure_ne_zero m ⟨a, hau⟩) (hvo.measure_ne_zero m ⟨b, hbv⟩)
  exact (hpos.trans_le (measure_mono huv)).ne'

/-- For any topological graph `T` on `ℝ` and any nondegenerate atomless Borel probability measure
`m` on `ℝ`, the vertex-randomization measure `(T.toMeasurableGraph m).vertexMeasure` cannot equal
any Erdős–Rényi Bernoulli graph measure `infiniteSampleLaw (Graphon.const μ' p)`. -/
theorem topologicalGraph_vertexMeasure_ne_erdosRenyi (T : TopologicalGraph ℝ)
    (m : Measure ℝ) [IsProbabilityMeasure m] [NullSingletonClass m] [Measure.IsOpenPosMeasure m]
    {Ω' : Type*} [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ'] (p : I) :
    (T.toMeasurableGraph m).vertexMeasure ≠ infiniteSampleLaw (Graphon.const μ' p) := by
  intro h
  let M : MeasurableGraph ℝ m := T.toMeasurableGraph m
  have hdist : cutDist M.toGraphon (Graphon.const μ' p) = 0 := by
    rw [MeasurableGraph.vertexMeasure_def] at h
    exact cutDist_eq_zero_of_infiniteSampleLaw_eq h
  have hhom :=
    (cutDist_const_eq_zero_iff_homDensity_top_two_and_cycleGraph_four M.toGraphon μ' p).1 hdist
  have hnorm : cutNorm m (M.toGraphon.toSymmKernel - (Graphon.const m p).toSymmKernel) = 0 :=
    (cutNorm_sub_const_eq_zero_iff_homDensity_top_two_and_cycleGraph_four M.toGraphon p).2 hhom
  have hae : ∀ᵐ q ∂(m.prod m), M.toGraphon q.1 q.2 = (p : ℝ) :=
    ae_eq_const_of_cutNorm_sub_const_eq_zero hnorm
  have hnull : (m.prod m) {q : ℝ × ℝ | M.toGraphon q.1 q.2 ≠ (p : ℝ)} = 0 := ae_iff.1 hae
  have hMe : M.edgeSet = T.edgeSet := T.toMeasurableGraph_edgeSet m
  have hposE : ∃ q₁ ∈ T.edgeSet, M.toGraphon q₁.1 q₁.2 = (p : ℝ) := by
    by_contra hnone; push Not at hnone
    have hsub : M.edgeSet ⊆ {q : ℝ × ℝ | M.toGraphon q.1 q.2 ≠ (p : ℝ)} :=
      fun q hq ↦ hnone q (hMe ▸ hq)
    exact M.pos_measure.ne' (measure_mono_null hsub hnull)
  have hposEc : ∃ q₂ ∈ T.edgeSetᶜ, M.toGraphon q₂.1 q₂.2 = (p : ℝ) := by
    have _ : Measure.IsOpenPosMeasure (m.prod m) := isOpenPosMeasure_prod_self' m
    have hposc : 0 < (m.prod m) T.edgeSetᶜ :=
      T.isClosed_edgeSet.isOpen_compl.measure_pos (m.prod m) ⟨(0, 0), T.loopless 0⟩
    by_contra hnone; push Not at hnone
    exact hposc.ne' (measure_mono_null (fun q hq ↦ hnone q hq) hnull)
  obtain ⟨q₁, hq₁E, hq₁p⟩ := hposE
  obtain ⟨q₂, hq₂Ec, hq₂p⟩ := hposEc
  have hp1 : (p : ℝ) = 1 := by
    rw [← hq₁p, M.toGraphon_apply, hMe]; exact Set.indicator_of_mem hq₁E _
  have hp0 : (p : ℝ) = 0 := by
    rw [← hq₂p, M.toGraphon_apply, hMe]; exact Set.indicator_of_notMem hq₂Ec _
  linarith

/-- For any topological graph `T` on `ℝ` equipped with the standard Gaussian vertex measure
`gaussianReal 0 1`, `(T.toMeasurableGraph (gaussianReal 0 1)).vertexMeasure` is distinct from
every Erdős–Rényi random graph law `infiniteSampleLaw (Graphon.const μ' p)` (`main.tex:785-804`,
`819-820`). -/
theorem gaussian_topologicalGraph_vertexMeasure_ne_erdosRenyi (T : TopologicalGraph ℝ)
    {Ω' : Type*} [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ'] (p : I) :
    (T.toMeasurableGraph (gaussianReal 0 1)).vertexMeasure ≠
      infiniteSampleLaw (Graphon.const μ' p) :=
  topologicalGraph_vertexMeasure_ne_erdosRenyi T (gaussianReal 0 1) μ' p

/-- `gaussianUniversalMeasurableGraph.vertexMeasure` is not an Erdős–Rényi measure. -/
theorem gaussianUniversalMeasurableGraph_ne_erdosRenyi
    {Ω' : Type*} [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ'] (p : I) :
    gaussianUniversalMeasurableGraph.vertexMeasure ≠ infiniteSampleLaw (Graphon.const μ' p) := by
  rw [gaussianUniversalMeasurableGraph_def]
  exact gaussian_topologicalGraph_vertexMeasure_ne_erdosRenyi shiftUniversalGraph μ' p

/-- `gaussianTriangleFreeMeasurableGraph.vertexMeasure` is not an Erdős–Rényi measure. -/
theorem gaussianTriangleFreeMeasurableGraph_ne_erdosRenyi
    {Ω' : Type*} [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ'] (p : I) :
    gaussianTriangleFreeMeasurableGraph.vertexMeasure ≠
      infiniteSampleLaw (Graphon.const μ' p) := by
  rw [gaussianTriangleFreeMeasurableGraph_def]
  exact gaussian_topologicalGraph_vertexMeasure_ne_erdosRenyi shiftTriangleFreeGraph μ' p

end GaussianExample

end Papers.arxiv_0804_3386

end
end
