module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Wu, Yue-Jin Tan, Hong-Zhong Deng, Yong
   Li, Bin Liu, Xin Lv, "Spectral Measure of Robustness in Complex Networks", arXiv:0802.2564
   (v1), https://arxiv.org/abs/0802.2564. Original paper copyright (c) 2008 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_0802_2564.Basic
public import PaperLib.Combinatorics.SpectralGraph.AlgebraicConnectivity.FiedlerInequality

import PaperLib.Combinatorics.SpectralGraph.ConnectivityBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FinCases

/-!
# Figure 1 Comparison Graphs: Edge, Algebraic, and Natural Connectivity

This module formalizes the two six-vertex comparison graphs from Figure 1 of Wu, Tan, Deng, Li,
Liu, and Lv, *"Spectral Measure of Robustness in Complex Networks"* (`arXiv:0802.2564v1`,
`prl_wu.tex:109-116`), under standard Lean axioms:

1. **Concrete six-vertex graphs `fig1a` and `fig1b`**: `fig1a` consists of a 4-cycle `(0,1,2,3)`
   joined at vertex `0` to a triangle `(0,4,5)`, and `fig1b` is obtained by adding the chord
   `{1, 3}`. Both graphs have minimum degree `2`, while having `7` and `8` edges respectively.
2. **Identical edge connectivity (`κ_E = 2`)**: `fig1a_edgeConnectivity` and
   `fig1b_edgeConnectivity` prove `fig1a.edgeConnectivity = 2` and `fig1b.edgeConnectivity = 2`.
3. **Identical algebraic connectivity (`a = 3 - √5 ≈ 0.763932`)**:
   `fig1a_algebraicConnectivity` and `fig1b_algebraicConnectivity` prove that both graphs share
   exact algebraic connectivity `3 - Real.sqrt 5 ∈ (0.7639, 0.7640)` (confirming that `0.7369` in
   `prl_wu.tex:109` is a digit-transposition erratum), and verify Fiedler's inequality
   `a(G) ≤ κ(G) ≤ κ_E(G) ≤ δ(G)` on both graphs.
4. **Natural connectivity separation**: `fig1a_naturalConnectivity_bounds`,
   `fig1b_naturalConnectivity_bounds`, and `fig1_naturalConnectivity_lt` establish
   `1.0878 < naturalConnectivity fig1a < 1.0879 < 1.3508 < naturalConnectivity fig1b < 1.3509`.
-/

public section

namespace Papers.arxiv_0802_2564

open scoped Matrix

/-! ### 1. Concrete Six-Vertex Comparison Graphs `fig1a` and `fig1b` -/

section Graphs

private def fig1aRel (i j : Fin 6) : Bool :=
  (i == 0 && (j == 1 || j == 3 || j == 4 || j == 5)) ||
  (i == 1 && (j == 0 || j == 2)) ||
  (i == 2 && (j == 1 || j == 3)) ||
  (i == 3 && (j == 2 || j == 0)) ||
  (i == 4 && (j == 0 || j == 5)) ||
  (i == 5 && (j == 4 || j == 0))

private def fig1bRel (i j : Fin 6) : Bool :=
  fig1aRel i j || (i == 1 && j == 3) || (i == 3 && j == 1)

/-- First six-vertex comparison graph, consisting of a 4-cycle `(0, 1, 2, 3)` and a triangle
`(0, 4, 5)` sharing the central vertex `0`. -/
def fig1a : SimpleGraph (Fin 6) where
  Adj u v := fig1aRel u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Explicit edge characterization for `fig1a`. -/
@[simp]
theorem fig1a_adj (u v : Fin 6) :
    fig1a.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
        s(u, v) = s(3, 0) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(4, 5) ∨
        s(u, v) = s(5, 0) := by
  change fig1aRel u v = true ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
        s(u, v) = s(3, 0) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(4, 5) ∨
        s(u, v) = s(5, 0)
  fin_cases u <;> fin_cases v <;> decide

/-- Decidable adjacency for `fig1a`. -/
instance instDecidableRelFig1aAdj : DecidableRel fig1a.Adj :=
  fun u v ↦ decidable_of_iff' _ (fig1a_adj u v)

/-- Second six-vertex comparison graph, obtained from `fig1a` by adding the edge `{1, 3}`. -/
def fig1b : SimpleGraph (Fin 6) where
  Adj u v := fig1bRel u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Explicit edge characterization for `fig1b`. -/
@[simp]
theorem fig1b_adj (u v : Fin 6) :
    fig1b.Adj u v ↔ fig1a.Adj u v ∨ s(u, v) = s(1, 3) := by
  change fig1bRel u v = true ↔ fig1a.Adj u v ∨ s(u, v) = s(1, 3)
  fin_cases u <;> fin_cases v <;> decide

/-- Decidable adjacency for `fig1b`. -/
instance instDecidableRelFig1bAdj : DecidableRel fig1b.Adj :=
  fun u v ↦ decidable_of_iff' _ (fig1b_adj u v)

/-- Vertices `1` and `3` are not adjacent in `fig1a`. -/
theorem fig1a_not_adj_one_three : ¬ fig1a.Adj 1 3 := by decide

/-- Vertices `1` and `3` are adjacent in `fig1b`. -/
theorem fig1b_adj_one_three : fig1b.Adj 1 3 := by decide

/-- `fig1a` is strictly contained in `fig1b`. -/
theorem fig1a_lt_fig1b : fig1a < fig1b := by
  refine lt_iff_le_and_ne.mpr ⟨fun u v h ↦ (fig1b_adj u v).mpr (Or.inl h), fun h ↦ ?_⟩
  exact fig1a_not_adj_one_three (h ▸ fig1b_adj_one_three)

/-- `fig1b` is obtained from `fig1a` by adding the single edge `s(1, 3)`. -/
theorem fig1b_eq_sup : fig1b = fig1a ⊔ SimpleGraph.fromEdgeSet {s(1, 3)} := by
  ext u v
  rw [fig1b_adj, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · refine Or.inr ⟨h, fun huv ↦ ?_⟩
      subst huv
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  · rintro (h | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr h

/-- `fig1a` is not the complete graph on 6 vertices. -/
theorem fig1a_ne_top : fig1a ≠ ⊤ := by
  intro h
  have : fig1a.Adj 1 3 := by rw [h]; decide
  exact fig1a_not_adj_one_three this

/-- `fig1b` is not the complete graph on 6 vertices. -/
theorem fig1b_ne_top : fig1b ≠ ⊤ := by
  intro h
  have h24 : fig1b.Adj 2 4 := by rw [h]; decide
  have hnot : ¬ fig1b.Adj 2 4 := by decide
  exact hnot h24

/-- `fig1a` has exactly `7` edges. -/
theorem fig1a_card_edgeFinset : fig1a.edgeFinset.card = 7 := by
  have hsum : ∑ v : Fin 6, fig1a.degree v = 14 := by decide
  have h2 := fig1a.sum_degrees_eq_twice_card_edges
  omega

/-- `fig1b` has exactly `8` edges. -/
theorem fig1b_card_edgeFinset : fig1b.edgeFinset.card = 8 := by
  have hsum : ∑ v : Fin 6, fig1b.degree v = 16 := by decide
  have h2 := fig1b.sum_degrees_eq_twice_card_edges
  omega

/-- The minimum degree of `fig1a` is `2`. -/
theorem fig1a_minDegree : fig1a.minDegree = 2 := by
  have hdeg2 : fig1a.degree 2 = 2 := by decide
  have hge : ∀ v : Fin 6, 2 ≤ fig1a.degree v := fun v ↦ by fin_cases v <;> decide
  exact le_antisymm (hdeg2 ▸ fig1a.minDegree_le_degree 2)
    (fig1a.le_minDegree_of_forall_le_degree 2 hge)

/-- The minimum degree of `fig1b` is `2`. -/
theorem fig1b_minDegree : fig1b.minDegree = 2 := by
  have hdeg2 : fig1b.degree 2 = 2 := by decide
  have hge : ∀ v : Fin 6, 2 ≤ fig1b.degree v := fun v ↦ by fin_cases v <;> decide
  exact le_antisymm (hdeg2 ▸ fig1b.minDegree_le_degree 2)
    (fig1b.le_minDegree_of_forall_le_degree 2 hge)

end Graphs

/-! ### 2. Identical Edge Connectivity -/

section EdgeConnectivity

/-- Every nonempty proper vertex subset of `fig1a` has edge boundary of size at least `2`. -/
private lemma fig1a_two_le_card_edgeBoundaryFinset :
    ∀ S : Finset (Fin 6), S.Nonempty → Sᶜ.Nonempty →
      2 ≤ (fig1a.edgeBoundaryFinset S).card := by
  decide

/-- The edge connectivity of `fig1a` is `2`. -/
theorem fig1a_edgeConnectivity : fig1a.edgeConnectivity = 2 := by
  change fig1a.edgeConnectivity = ((2 : ℕ) : ℕ∞)
  rw [SimpleGraph.edgeConnectivity_eq_iff]
  refine ⟨fig1a_two_le_card_edgeBoundaryFinset, ⟨{2}, ?_, ?_, ?_⟩⟩
  · exact Finset.singleton_nonempty 2
  · exact ⟨0, by decide⟩
  · decide

/-- The edge connectivity of `fig1b` is `2`. -/
theorem fig1b_edgeConnectivity : fig1b.edgeConnectivity = 2 := by
  have hge : (2 : ℕ∞) ≤ fig1b.edgeConnectivity := by
    rw [← fig1a_edgeConnectivity]
    exact SimpleGraph.edgeConnectivity_mono fig1a_lt_fig1b.le
  have hle : fig1b.edgeConnectivity ≤ 2 := by
    have hdeg2 : fig1b.degree 2 = 2 := by decide
    simpa [hdeg2] using fig1b.edgeConnectivity_le_degree 2
  exact le_antisymm hle hge

end EdgeConnectivity

/-! ### 3. Identical Algebraic Connectivity and Fiedler's Inequality -/

section AlgebraicConnectivity

private noncomputable def fiedlerEigenvector : Fin 6 → ℝ :=
  ![-2 + Real.sqrt 5, (1 - Real.sqrt 5) / 2, -1, (1 - Real.sqrt 5) / 2, 1, 1]

private lemma fiedlerEigenvector_ne_zero : fiedlerEigenvector ≠ 0 := by
  intro h
  have h4 := congr_fun h 4
  simp [fiedlerEigenvector] at h4

private lemma fiedlerEigenvector_sum : ∑ x : Fin 6, fiedlerEigenvector x = 0 := by
  simp [fiedlerEigenvector, Fin.sum_univ_six]
  ring

private lemma fig1a_lapMatrix_mulVec_fiedlerEigenvector :
    fig1a.lapMatrix ℝ *ᵥ fiedlerEigenvector = (3 - Real.sqrt 5) • fiedlerEigenvector := by
  ext i
  rw [SimpleGraph.lapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  have hd0 : fig1a.degree 0 = 4 := by decide
  have hd1 : fig1a.degree 1 = 2 := by decide
  have hd2 : fig1a.degree 2 = 2 := by decide
  have hd3 : fig1a.degree 3 = 2 := by decide
  have hd4 : fig1a.degree 4 = 2 := by decide
  have hd5 : fig1a.degree 5 = 2 := by decide
  have hn0 : fig1a.neighborFinset 0 = {1, 3, 4, 5} := by decide
  have hn1 : fig1a.neighborFinset 1 = {0, 2} := by decide
  have hn2 : fig1a.neighborFinset 2 = {1, 3} := by decide
  have hn3 : fig1a.neighborFinset 3 = {0, 2} := by decide
  have hn4 : fig1a.neighborFinset 4 = {0, 5} := by decide
  have hn5 : fig1a.neighborFinset 5 = {0, 4} := by decide
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  fin_cases i <;>
    simp [fiedlerEigenvector, hd0, hd1, hd2, hd3, hd4, hd5,
      hn0, hn1, hn2, hn3, hn4, hn5] <;>
    ring_nf <;>
    linarith [hsq]

private lemma fig1b_lapMatrix_mulVec_fiedlerEigenvector :
    fig1b.lapMatrix ℝ *ᵥ fiedlerEigenvector = (3 - Real.sqrt 5) • fiedlerEigenvector := by
  ext i
  rw [SimpleGraph.lapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  have hd0 : fig1b.degree 0 = 4 := by decide
  have hd1 : fig1b.degree 1 = 3 := by decide
  have hd2 : fig1b.degree 2 = 2 := by decide
  have hd3 : fig1b.degree 3 = 3 := by decide
  have hd4 : fig1b.degree 4 = 2 := by decide
  have hd5 : fig1b.degree 5 = 2 := by decide
  have hn0 : fig1b.neighborFinset 0 = {1, 3, 4, 5} := by decide
  have hn1 : fig1b.neighborFinset 1 = {0, 2, 3} := by decide
  have hn2 : fig1b.neighborFinset 2 = {1, 3} := by decide
  have hn3 : fig1b.neighborFinset 3 = {0, 1, 2} := by decide
  have hn4 : fig1b.neighborFinset 4 = {0, 5} := by decide
  have hn5 : fig1b.neighborFinset 5 = {0, 4} := by decide
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  fin_cases i <;>
    simp [fiedlerEigenvector, hd0, hd1, hd2, hd3, hd4, hd5,
      hn0, hn1, hn2, hn3, hn4, hn5] <;>
    ring_nf <;>
    linarith [hsq]

private lemma fig1a_rayleigh_sos (u : Fin 6 → ℝ) :
    (1 / 2 : ℝ) * ∑ x : Fin 6, ∑ y : Fin 6, (if fig1a.Adj x y then (u x - u y) ^ 2 else 0) -
        (3 - Real.sqrt 5) * ∑ x : Fin 6, u x ^ 2 +
        ((3 - Real.sqrt 5) / 6) * (∑ x : Fin 6, u x) ^ 2 =
      ((Real.sqrt 5 - 1) / 2) * (u 3 - u 1) ^ 2 +
        (Real.sqrt 5 / 2) * (u 4 - u 5) ^ 2 +
        (Real.sqrt 5 / 30) * (-2 * u 0 - 2 * u 1 + 4 * u 2 - 2 * u 3 + u 4 + u 5) ^ 2 +
        (Real.sqrt 5 * (3 - Real.sqrt 5) / 10) *
          ((-2 - Real.sqrt 5) * u 0 + (1 + Real.sqrt 5) / 2 * (u 1 + u 3) -
            u 2 + u 4 + u 5) ^ 2 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hcb : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
    calc Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 := by ring
      _ = 5 * Real.sqrt 5 := by rw [hsq]
  have hqd : Real.sqrt 5 ^ 4 = 25 := by
    calc Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 := by ring
      _ = 25 := by rw [hsq]; norm_num
  simp only [Fin.sum_univ_six, Fin.isValue]
  have h01 : fig1a.Adj 0 1 := by decide
  have h02 : ¬ fig1a.Adj 0 2 := by decide
  have h03 : fig1a.Adj 0 3 := by decide
  have h04 : fig1a.Adj 0 4 := by decide
  have h05 : fig1a.Adj 0 5 := by decide
  have h10 : fig1a.Adj 1 0 := by decide
  have h12 : fig1a.Adj 1 2 := by decide
  have h13 : ¬ fig1a.Adj 1 3 := by decide
  have h14 : ¬ fig1a.Adj 1 4 := by decide
  have h15 : ¬ fig1a.Adj 1 5 := by decide
  have h20 : ¬ fig1a.Adj 2 0 := by decide
  have h21 : fig1a.Adj 2 1 := by decide
  have h23 : fig1a.Adj 2 3 := by decide
  have h24 : ¬ fig1a.Adj 2 4 := by decide
  have h25 : ¬ fig1a.Adj 2 5 := by decide
  have h30 : fig1a.Adj 3 0 := by decide
  have h31 : ¬ fig1a.Adj 3 1 := by decide
  have h32 : fig1a.Adj 3 2 := by decide
  have h34 : ¬ fig1a.Adj 3 4 := by decide
  have h35 : ¬ fig1a.Adj 3 5 := by decide
  have h40 : fig1a.Adj 4 0 := by decide
  have h41 : ¬ fig1a.Adj 4 1 := by decide
  have h42 : ¬ fig1a.Adj 4 2 := by decide
  have h43 : ¬ fig1a.Adj 4 3 := by decide
  have h45 : fig1a.Adj 4 5 := by decide
  have h50 : fig1a.Adj 5 0 := by decide
  have h51 : ¬ fig1a.Adj 5 1 := by decide
  have h52 : ¬ fig1a.Adj 5 2 := by decide
  have h53 : ¬ fig1a.Adj 5 3 := by decide
  have h54 : fig1a.Adj 5 4 := by decide
  simp only [SimpleGraph.irrefl, ↓reduceIte, h01, h02, h03, h04, h05, h10, h12, h13, h14, h15,
    h20, h21, h23, h24, h25, h30, h31, h32, h34, h35, h40, h41, h42, h43, h45,
    h50, h51, h52, h53, h54]
  ring_nf
  simp only [hsq, hcb, hqd]
  ring

private lemma sqrt_five_bounds : (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- The algebraic connectivity of `fig1a` is `3 - √5`. -/
theorem fig1a_algebraicConnectivity : fig1a.algebraicConnectivity = 3 - Real.sqrt 5 := by
  refine le_antisymm ?_ ?_
  · exact SimpleGraph.algebraicConnectivity_le_of_eigenvector fig1a
      fiedlerEigenvector_ne_zero fiedlerEigenvector_sum fig1a_lapMatrix_mulVec_fiedlerEigenvector
  · obtain ⟨u, hu1, hu0, heq⟩ := (SimpleGraph.isLeast_algebraicConnectivity fig1a).1
    rw [heq]
    have hsos := fig1a_rayleigh_sos u
    rw [hu1, hu0, mul_one, zero_pow two_ne_zero, mul_zero, add_zero] at hsos
    have ⟨hlo, hhi⟩ := sqrt_five_bounds
    have hcoeff1 : 0 ≤ (Real.sqrt 5 - 1) / 2 := by linarith
    have hcoeff2 : 0 ≤ Real.sqrt 5 / 2 := by linarith
    have hcoeff3 : 0 ≤ Real.sqrt 5 / 30 := by linarith
    have hcoeff4 : 0 ≤ Real.sqrt 5 * (3 - Real.sqrt 5) / 10 := by positivity
    have hrhs : 0 ≤
        ((Real.sqrt 5 - 1) / 2) * (u 3 - u 1) ^ 2 +
          (Real.sqrt 5 / 2) * (u 4 - u 5) ^ 2 +
          (Real.sqrt 5 / 30) * (-2 * u 0 - 2 * u 1 + 4 * u 2 - 2 * u 3 + u 4 + u 5) ^ 2 +
          (Real.sqrt 5 * (3 - Real.sqrt 5) / 10) *
            ((-2 - Real.sqrt 5) * u 0 + (1 + Real.sqrt 5) / 2 * (u 1 + u 3) -
              u 2 + u 4 + u 5) ^ 2 := by
      positivity
    linarith

/-- The algebraic connectivity of `fig1b` is `3 - √5`. -/
theorem fig1b_algebraicConnectivity : fig1b.algebraicConnectivity = 3 - Real.sqrt 5 := by
  refine le_antisymm ?_ ?_
  · exact SimpleGraph.algebraicConnectivity_le_of_eigenvector fig1b
      fiedlerEigenvector_ne_zero fiedlerEigenvector_sum fig1b_lapMatrix_mulVec_fiedlerEigenvector
  · rw [← fig1a_algebraicConnectivity]
    obtain ⟨u, hu1, hu0, heq⟩ := (SimpleGraph.isLeast_algebraicConnectivity fig1b).1
    have ha := (SimpleGraph.isLeast_algebraicConnectivity fig1a).2 ⟨u, hu1, hu0, rfl⟩
    rw [heq]
    refine ha.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hadj : fig1a.Adj x y
    · simp only [hadj, fig1a_lt_fig1b.le hadj, ↓reduceIte, le_rfl]
    · simp only [hadj, ↓reduceIte]
      split_ifs <;> positivity

/-- Both six-vertex comparison graphs share the exact same algebraic connectivity. -/
theorem fig1_algebraicConnectivity_eq :
    fig1a.algebraicConnectivity = fig1b.algebraicConnectivity := by
  rw [fig1a_algebraicConnectivity, fig1b_algebraicConnectivity]

/-- Tight numerical bounds `0.7639 < a(G_a) < 0.7640` for the shared algebraic connectivity
`3 - √5 ≈ 0.763932`. -/
theorem fig1_algebraicConnectivity_bounds :
    0.7639 < fig1a.algebraicConnectivity ∧ fig1a.algebraicConnectivity < 0.7640 := by
  rw [fig1a_algebraicConnectivity]
  have hlo : (2.2360 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 5 < (2.2361 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  exact ⟨by linarith, by linarith⟩

/-- Neither graph has algebraic connectivity `0.7369` (confirming the digit-transposition
erratum in the paper). -/
theorem fig1_algebraicConnectivity_ne_paper_typo :
    fig1a.algebraicConnectivity ≠ (0.7369 : ℝ) ∧
      fig1b.algebraicConnectivity ≠ (0.7369 : ℝ) := by
  have hlt : (0.7369 : ℝ) < fig1a.algebraicConnectivity :=
    lt_trans (by norm_num) fig1_algebraicConnectivity_bounds.1
  refine ⟨ne_of_gt hlt, ?_⟩
  rw [← fig1_algebraicConnectivity_eq]
  exact ne_of_gt hlt

/-- Verification of Fiedler's inequality `a(G) ≤ κ(G) ≤ κ_E(G) ≤ δ(G)` on `fig1a`. -/
theorem fig1a_fiedler :
    fig1a.algebraicConnectivity ≤ (fig1a.vertexConnectivity.toNat : ℝ) ∧
      (fig1a.vertexConnectivity.toNat : ℝ) ≤ (fig1a.edgeConnectivity.toNat : ℝ) ∧
      (fig1a.edgeConnectivity.toNat : ℝ) ≤ (fig1a.minDegree : ℝ) :=
  PaperLib.SimpleGraph.fiedler_inequality fig1a fig1a_ne_top

/-- Verification of Fiedler's inequality `a(G) ≤ κ(G) ≤ κ_E(G) ≤ δ(G)` on `fig1b`. -/
theorem fig1b_fiedler :
    fig1b.algebraicConnectivity ≤ (fig1b.vertexConnectivity.toNat : ℝ) ∧
      (fig1b.vertexConnectivity.toNat : ℝ) ≤ (fig1b.edgeConnectivity.toNat : ℝ) ∧
      (fig1b.edgeConnectivity.toNat : ℝ) ≤ (fig1b.minDegree : ℝ) :=
  PaperLib.SimpleGraph.fiedler_inequality fig1b fig1b_ne_top

end AlgebraicConnectivity

/-! ### 4. Natural Connectivity Bounds and Separation -/

section NaturalConnectivity

private lemma closedWalkCount_cast_int {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (closedWalkCount G k : ℤ) = ((G.adjMatrix ℤ) ^ k).trace := by
  rw [closedWalkCount_eq_trace_adjMatrix_nat]
  have hmap : ((G.adjMatrix ℕ) ^ k).map (Nat.castRingHom ℤ) = (G.adjMatrix ℤ) ^ k := by
    rw [← RingHom.mapMatrix_apply, map_pow]
    congr 1
    ext i j
    simp [SimpleGraph.adjMatrix_apply]
  rw [← hmap]
  simp [Matrix.trace]

private lemma row_sum_adjMatrix_pow_le (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hdeg : ∀ i : Fin 6, G.degree i ≤ 4) :
    ∀ (k : ℕ) (i : Fin 6), ∑ j : Fin 6, ((G.adjMatrix ℕ) ^ k) i j ≤ 4 ^ k
  | 0, i => by
    simp [pow_zero, Matrix.one_apply]
  | k + 1, i => by
    rw [pow_succ']
    calc
      ∑ j : Fin 6, (G.adjMatrix ℕ * (G.adjMatrix ℕ) ^ k) i j
          = ∑ j : Fin 6, ∑ l : Fin 6, G.adjMatrix ℕ i l * ((G.adjMatrix ℕ) ^ k) l j := by
            refine Finset.sum_congr rfl fun j _ ↦ Matrix.mul_apply
      _ = ∑ l : Fin 6, G.adjMatrix ℕ i l * ∑ j : Fin 6, ((G.adjMatrix ℕ) ^ k) l j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ l : Fin 6, G.adjMatrix ℕ i l * 4 ^ k :=
            Finset.sum_le_sum fun l _ ↦
              Nat.mul_le_mul_left _ (row_sum_adjMatrix_pow_le G hdeg k l)
      _ = (∑ l : Fin 6, G.adjMatrix ℕ i l) * 4 ^ k := (Finset.sum_mul _ _ _).symm
      _ = G.degree i * 4 ^ k := by
            congr 1
            simp [SimpleGraph.adjMatrix_apply, ← G.card_neighborFinset_eq_degree,
              SimpleGraph.neighborFinset_def]
      _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_right _ (hdeg i)
      _ = 4 ^ (k + 1) := (pow_succ' 4 k).symm

private lemma closedWalkCount_le_six_mul_four_pow (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hdeg : ∀ i : Fin 6, G.degree i ≤ 4) (k : ℕ) :
    closedWalkCount G k ≤ 6 * 4 ^ k := by
  rw [closedWalkCount_eq_trace_adjMatrix_nat, Matrix.trace]
  calc
    ∑ i : Fin 6, ((G.adjMatrix ℕ) ^ k) i i
        ≤ ∑ i : Fin 6, ∑ j : Fin 6, ((G.adjMatrix ℕ) ^ k) i j :=
          Finset.sum_le_sum fun i _ ↦
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ ∑ _i : Fin 6, 4 ^ k :=
          Finset.sum_le_sum fun i _ ↦ row_sum_adjMatrix_pow_le G hdeg k i
    _ = 6 * 4 ^ k := by simp

private lemma factorial_add_eighteen_ge (k : ℕ) :
    Nat.factorial 18 * 19 ^ k ≤ Nat.factorial (k + 18) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_right_comm, Nat.factorial_succ, pow_succ']
    calc
      Nat.factorial 18 * (19 * 19 ^ k) = 19 * (Nat.factorial 18 * 19 ^ k) := by ring
      _ ≤ (k + 18 + 1) * Nat.factorial (k + 18) := Nat.mul_le_mul (by omega) ih

private lemma redundancyIndex_bounds_of_deg_le_four (G : SimpleGraph (Fin 6))
    [DecidableRel G.Adj] (hdeg : ∀ i : Fin 6, G.degree i ≤ 4) :
    (∑ k ∈ Finset.range 18, (closedWalkCount G k : ℝ) / (k.factorial : ℝ)) ≤
        redundancyIndex G ∧
      redundancyIndex G ≤
        (∑ k ∈ Finset.range 18, (closedWalkCount G k : ℝ) / (k.factorial : ℝ)) +
          6 * ((4 : ℝ) ^ 18 / (Nat.factorial 18 : ℝ)) * (19 / 15) := by
  have hsum := hasSum_closedWalkCount_div_factorial G
  have hsumm := hsum.summable
  constructor
  · rw [← hsum.tsum_eq]
    exact hsumm.sum_le_tsum (Finset.range 18) fun k _ ↦ by positivity
  · rw [← hsum.tsum_eq, ← hsumm.sum_add_tsum_nat_add 18]
    gcongr
    have hsumm_shift :
        Summable (fun k : ℕ ↦ (closedWalkCount G (k + 18) : ℝ) / ((k + 18).factorial : ℝ)) :=
      hsumm.comp_injective (add_left_injective 18)
    have hsumm_geom :
        Summable (fun k : ℕ ↦
          (6 * ((4 : ℝ) ^ 18 / (Nat.factorial 18 : ℝ))) * (4 / 19 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hterm : ∀ k : ℕ,
        (closedWalkCount G (k + 18) : ℝ) / ((k + 18).factorial : ℝ) ≤
          (6 * ((4 : ℝ) ^ 18 / (Nat.factorial 18 : ℝ))) * (4 / 19 : ℝ) ^ k := by
      intro k
      have hnum : (closedWalkCount G (k + 18) : ℝ) ≤ 6 * (4 : ℝ) ^ (k + 18) := by
        exact_mod_cast closedWalkCount_le_six_mul_four_pow G hdeg (k + 18)
      have hden : (Nat.factorial 18 : ℝ) * (19 : ℝ) ^ k ≤ ((k + 18).factorial : ℝ) := by
        exact_mod_cast factorial_add_eighteen_ge k
      have hden_pos : (0 : ℝ) < (Nat.factorial 18 : ℝ) * (19 : ℝ) ^ k := by positivity
      calc
        (closedWalkCount G (k + 18) : ℝ) / ((k + 18).factorial : ℝ)
            ≤ (6 * (4 : ℝ) ^ (k + 18)) / ((Nat.factorial 18 : ℝ) * (19 : ℝ) ^ k) :=
              div_le_div₀ (by positivity) hnum hden_pos hden
        _ = (6 * ((4 : ℝ) ^ 18 / (Nat.factorial 18 : ℝ))) * (4 / 19 : ℝ) ^ k := by
              rw [add_comm k 18, pow_add, div_pow]
              ring
    have htsum := hsumm_shift.tsum_le_tsum hterm hsumm_geom
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
      show (1 - (4 / 19 : ℝ))⁻¹ = (19 / 15 : ℝ) by norm_num] at htsum
    linarith

private def A1 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 1, 0, 1, 1, 1; 1, 0, 1, 0, 0, 0;
     0, 1, 0, 1, 0, 0; 1, 0, 1, 0, 0, 0;
     1, 0, 0, 0, 0, 1; 1, 0, 0, 0, 1, 0]

private def A2 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![4, 0, 2, 0, 1, 1; 0, 2, 0, 2, 1, 1;
     2, 0, 2, 0, 0, 0; 0, 2, 0, 2, 1, 1;
     1, 1, 0, 1, 2, 1; 1, 1, 0, 1, 1, 2]

private def A3 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![2, 6, 0, 6, 5, 5; 6, 0, 4, 0, 1, 1;
     0, 4, 0, 4, 2, 2; 6, 0, 4, 0, 1, 1;
     5, 1, 2, 1, 2, 3; 5, 1, 2, 1, 3, 2]

private def A4 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![22, 2, 12, 2, 7, 7; 2, 10, 0, 10, 7, 7;
     12, 0, 8, 0, 2, 2; 2, 10, 0, 10, 7, 7;
     7, 7, 2, 7, 8, 7; 7, 7, 2, 7, 7, 8]

private def A5 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![18, 34, 4, 34, 29, 29; 34, 2, 20, 2, 9, 9;
     4, 20, 0, 20, 14, 14; 34, 2, 20, 2, 9, 9;
     29, 9, 14, 9, 14, 15; 29, 9, 14, 9, 15, 14]

private def A6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![126, 22, 68, 22, 47, 47; 22, 54, 4, 54, 43, 43;
     68, 4, 40, 4, 18, 18; 22, 54, 4, 54, 43, 43;
     47, 43, 18, 43, 44, 43; 47, 43, 18, 43, 43, 44]

private lemma fig1a_adjMatrix_eq_A1 : fig1a.adjMatrix ℤ = A1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma fig1a_adjMatrix_sq : (fig1a.adjMatrix ℤ) ^ 2 = A2 := by
  rw [fig1a_adjMatrix_eq_A1, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma fig1a_adjMatrix_cube : (fig1a.adjMatrix ℤ) ^ 3 = A3 := by
  rw [pow_succ _ 2, fig1a_adjMatrix_sq, fig1a_adjMatrix_eq_A1]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma fig1a_adjMatrix_pow_four : (fig1a.adjMatrix ℤ) ^ 4 = A4 := by
  rw [pow_succ _ 3, fig1a_adjMatrix_cube, fig1a_adjMatrix_eq_A1]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma fig1a_adjMatrix_pow_five : (fig1a.adjMatrix ℤ) ^ 5 = A5 := by
  rw [pow_succ _ 4, fig1a_adjMatrix_pow_four, fig1a_adjMatrix_eq_A1]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma fig1a_adjMatrix_pow_six : (fig1a.adjMatrix ℤ) ^ 6 = A6 := by
  rw [pow_succ _ 5, fig1a_adjMatrix_pow_five, fig1a_adjMatrix_eq_A1]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma fig1a_adjMatrix_pow_six_recurrence :
    (fig1a.adjMatrix ℤ) ^ 6 =
      7 • (fig1a.adjMatrix ℤ) ^ 4 + 2 • (fig1a.adjMatrix ℤ) ^ 3 -
        8 • (fig1a.adjMatrix ℤ) ^ 2 - 4 • fig1a.adjMatrix ℤ := by
  rw [fig1a_adjMatrix_pow_six, fig1a_adjMatrix_pow_four, fig1a_adjMatrix_cube,
    fig1a_adjMatrix_sq, fig1a_adjMatrix_eq_A1]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private def trA : ℕ → ℤ
  | 0 => 6
  | 1 => 0
  | 2 => 14
  | 3 => 6
  | 4 => 66
  | 5 => 50
  | k + 6 => 7 * trA (k + 4) + 2 * trA (k + 3) - 8 * trA (k + 2) - 4 * trA (k + 1)

private lemma trace_pow_fig1a (k : ℕ) : ((fig1a.adjMatrix ℤ) ^ k).trace = trA k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | _ | _ | _ | k
    · change ((1 : Matrix (Fin 6) (Fin 6) ℤ)).trace = 6; decide
    · change (fig1a.adjMatrix ℤ ^ 1).trace = 0; decide
    · rw [fig1a_adjMatrix_sq]; decide
    · rw [fig1a_adjMatrix_cube]; decide
    · rw [fig1a_adjMatrix_pow_four]; decide
    · rw [fig1a_adjMatrix_pow_five]; decide
    · have hpow : (fig1a.adjMatrix ℤ) ^ (k + 6) =
          (fig1a.adjMatrix ℤ) ^ k * (fig1a.adjMatrix ℤ) ^ 6 := pow_add _ k 6
      rw [hpow, fig1a_adjMatrix_pow_six_recurrence, mul_sub, mul_sub, mul_add,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        ← pow_add, ← pow_add, ← pow_add, ← pow_succ,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      rw [ih (k + 4) (by omega), ih (k + 3) (by omega), ih (k + 2) (by omega),
        ih (k + 1) (by omega)]
      rfl

private def B1 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 1, 0, 1, 1, 1; 1, 0, 1, 1, 0, 0;
     0, 1, 0, 1, 0, 0; 1, 1, 1, 0, 0, 0;
     1, 0, 0, 0, 0, 1; 1, 0, 0, 0, 1, 0]

private def B2 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![4, 1, 2, 1, 1, 1; 1, 3, 1, 2, 1, 1;
     2, 1, 2, 1, 0, 0; 1, 2, 1, 3, 1, 1;
     1, 1, 0, 1, 2, 1; 1, 1, 0, 1, 1, 2]

private def B3 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![4, 7, 2, 7, 5, 5; 7, 4, 5, 5, 2, 2;
     2, 5, 2, 5, 2, 2; 7, 5, 5, 4, 2, 2;
     5, 2, 2, 2, 2, 3; 5, 2, 2, 2, 3, 2]

private def B4 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![24, 13, 14, 13, 9, 9; 13, 17, 9, 16, 9, 9;
     14, 9, 10, 9, 4, 4; 13, 16, 9, 17, 9, 9;
     9, 9, 4, 9, 8, 7; 9, 9, 4, 9, 7, 8]

private def B5 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![44, 51, 26, 51, 33, 33; 51, 38, 33, 39, 22, 22;
     26, 33, 18, 33, 18, 18; 51, 39, 33, 38, 22, 22;
     33, 22, 18, 22, 16, 17; 33, 22, 18, 22, 17, 16]

private lemma fig1b_adjMatrix_eq_B1 : fig1b.adjMatrix ℤ = B1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma fig1b_adjMatrix_sq : (fig1b.adjMatrix ℤ) ^ 2 = B2 := by
  rw [fig1b_adjMatrix_eq_B1, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma fig1b_adjMatrix_cube : (fig1b.adjMatrix ℤ) ^ 3 = B3 := by
  rw [pow_succ _ 2, fig1b_adjMatrix_sq, fig1b_adjMatrix_eq_B1]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma fig1b_adjMatrix_pow_four : (fig1b.adjMatrix ℤ) ^ 4 = B4 := by
  rw [pow_succ _ 3, fig1b_adjMatrix_cube, fig1b_adjMatrix_eq_B1]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma fig1b_adjMatrix_pow_five : (fig1b.adjMatrix ℤ) ^ 5 = B5 := by
  rw [pow_succ _ 4, fig1b_adjMatrix_pow_four, fig1b_adjMatrix_eq_B1]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma fig1b_adjMatrix_pow_five_recurrence :
    (fig1b.adjMatrix ℤ) ^ 5 =
      (fig1b.adjMatrix ℤ) ^ 4 + 7 • (fig1b.adjMatrix ℤ) ^ 3 -
        (fig1b.adjMatrix ℤ) ^ 2 - 10 • fig1b.adjMatrix ℤ - 4 • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
  rw [fig1b_adjMatrix_pow_five, fig1b_adjMatrix_pow_four, fig1b_adjMatrix_cube,
    fig1b_adjMatrix_sq, fig1b_adjMatrix_eq_B1]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private def trB : ℕ → ℤ
  | 0 => 6
  | 1 => 0
  | 2 => 16
  | 3 => 18
  | 4 => 84
  | k + 5 => trB (k + 4) + 7 * trB (k + 3) - trB (k + 2) - 10 * trB (k + 1) - 4 * trB k

private lemma trace_pow_fig1b (k : ℕ) : ((fig1b.adjMatrix ℤ) ^ k).trace = trB k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | _ | _ | k
    · change ((1 : Matrix (Fin 6) (Fin 6) ℤ)).trace = 6; decide
    · change (fig1b.adjMatrix ℤ ^ 1).trace = 0; decide
    · rw [fig1b_adjMatrix_sq]; decide
    · rw [fig1b_adjMatrix_cube]; decide
    · rw [fig1b_adjMatrix_pow_four]; decide
    · have hpow : (fig1b.adjMatrix ℤ) ^ (k + 5) =
          (fig1b.adjMatrix ℤ) ^ k * (fig1b.adjMatrix ℤ) ^ 5 := pow_add _ k 5
      rw [hpow, fig1b_adjMatrix_pow_five_recurrence, mul_sub, mul_sub, mul_sub, mul_add,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, mul_one,
        ← pow_add, ← pow_add, ← pow_add, ← pow_succ,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      rw [ih (k + 4) (by omega), ih (k + 3) (by omega), ih (k + 2) (by omega),
        ih (k + 1) (by omega), ih k (by omega)]
      rfl

private lemma closedWalkCount_fig1a_cast_real (k : ℕ) :
    (closedWalkCount fig1a k : ℝ) = (trA k : ℝ) := by
  have h := closedWalkCount_cast_int fig1a k
  rw [trace_pow_fig1a] at h
  exact_mod_cast h

private lemma closedWalkCount_fig1b_cast_real (k : ℕ) :
    (closedWalkCount fig1b k : ℝ) = (trB k : ℝ) := by
  have h := closedWalkCount_cast_int fig1b k
  rw [trace_pow_fig1b] at h
  exact_mod_cast h

private lemma partial_sum_fig1a :
    (∑ k ∈ Finset.range 18, (closedWalkCount fig1a k : ℝ) / (k.factorial : ℝ)) =
      ∑ k ∈ Finset.range 18, (trA k : ℝ) / (k.factorial : ℝ) :=
  Finset.sum_congr rfl fun k _ ↦ by rw [closedWalkCount_fig1a_cast_real]

private lemma partial_sum_fig1b :
    (∑ k ∈ Finset.range 18, (closedWalkCount fig1b k : ℝ) / (k.factorial : ℝ)) =
      ∑ k ∈ Finset.range 18, (trB k : ℝ) / (k.factorial : ℝ) :=
  Finset.sum_congr rfl fun k _ ↦ by rw [closedWalkCount_fig1b_cast_real]

private lemma exp_one_add_lt_upper {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    Real.exp (1 + r) <
      2.7182818286 *
        ((∑ m ∈ Finset.range 6, r ^ m / (m.factorial : ℝ)) +
          r ^ 6 * (6 + 1 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) := by
  rw [Real.exp_add]
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hr : Real.exp r ≤
      (∑ m ∈ Finset.range 6, r ^ m / (m.factorial : ℝ)) +
        r ^ 6 * ((6 : ℕ) + 1) / ((Nat.factorial 6 : ℝ) * (6 : ℕ)) :=
    Real.exp_bound' h0 h1 (by decide)
  have hpos : 0 < Real.exp r := Real.exp_pos r
  nlinarith

private lemma lower_lt_exp_one_add {r : ℝ} (h0 : 0 ≤ r) :
    2.7182818283 * (∑ m ∈ Finset.range 6, r ^ m / (m.factorial : ℝ)) < Real.exp (1 + r) := by
  rw [Real.exp_add]
  have he : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have hr : (∑ m ∈ Finset.range 6, r ^ m / (m.factorial : ℝ)) ≤ Real.exp r :=
    Real.sum_le_exp_of_nonneg h0 6
  have hpos : 0 < ∑ m ∈ Finset.range 6, r ^ m / (m.factorial : ℝ) := by
    rw [Finset.sum_range_succ']
    have hnn : 0 ≤ ∑ x ∈ Finset.range 5, r ^ (x + 1) / ((x + 1).factorial : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    norm_num
    linarith
  nlinarith

/-- Numerical bounds `1.0878 < λ̄(G_a) < 1.0879` on the natural connectivity of `fig1a`. -/
theorem fig1a_naturalConnectivity_bounds :
    1.0878 < naturalConnectivity fig1a ∧ naturalConnectivity fig1a < 1.0879 := by
  have hdeg : ∀ i : Fin 6, fig1a.degree i ≤ 4 := fun i ↦ by fin_cases i <;> decide
  have ⟨hlo_S, hhi_S⟩ := redundancyIndex_bounds_of_deg_le_four fig1a hdeg
  have hcard : (Fintype.card (Fin 6) : ℝ) = 6 := by norm_num
  have hS_pos : 0 < redundancyIndex fig1a / 6 :=
    div_pos (redundancyIndex_pos fig1a) (by norm_num)
  have ht0 : trA 0 = 6 := rfl
  have ht1 : trA 1 = 0 := rfl
  have ht2 : trA 2 = 14 := rfl
  have ht3 : trA 3 = 6 := rfl
  have ht4 : trA 4 = 66 := rfl
  have ht5 : trA 5 = 50 := rfl
  have ht6 : trA 6 = 362 := by rw [trA, ht4, ht3, ht2, ht1]; norm_num
  have ht7 : trA 7 = 378 := by rw [trA, ht5, ht4, ht3, ht2]; norm_num
  have ht8 : trA 8 = 2082 := by rw [trA, ht6, ht5, ht4, ht3]; norm_num
  have ht9 : trA 9 = 2706 := by rw [trA, ht7, ht6, ht5, ht4]; norm_num
  have ht10 : trA 10 = 12234 := by rw [trA, ht8, ht7, ht6, ht5]; norm_num
  have ht11 : trA 11 = 18634 := by rw [trA, ht9, ht8, ht7, ht6]; norm_num
  have ht12 : trA 12 = 72882 := by rw [trA, ht10, ht9, ht8, ht7]; norm_num
  have ht13 : trA 13 = 124930 := by rw [trA, ht11, ht10, ht9, ht8]; norm_num
  have ht14 : trA 14 = 438746 := by rw [trA, ht12, ht11, ht10, ht9]; norm_num
  have ht15 : trA 15 = 822266 := by rw [trA, ht13, ht12, ht11, ht10]; norm_num
  have ht16 : trA 16 = 2663490 := by rw [trA, ht14, ht13, ht12, ht11]; norm_num
  have ht17 : trA 17 = 5342386 := by rw [trA, ht15, ht14, ht13, ht12]; norm_num
  rw [partial_sum_fig1a] at hlo_S hhi_S
  have hexp_lo :
      Real.exp (1 + 0.0878) <
        (∑ k ∈ Finset.range 18, (trA k : ℝ) / (k.factorial : ℝ)) / 6 := by
    refine lt_trans (exp_one_add_lt_upper (by norm_num) (by norm_num)) ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13,
      ht14, ht15, ht16, ht17]
    norm_num [Nat.factorial]
  have hexp_hi :
      ((∑ k ∈ Finset.range 18, (trA k : ℝ) / (k.factorial : ℝ)) +
          6 * ((4 : ℝ) ^ 18 / (Nat.factorial 18 : ℝ)) * (19 / 15)) / 6 <
        Real.exp (1 + 0.0879) := by
    refine lt_trans ?_ (lower_lt_exp_one_add (by norm_num))
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13,
      ht14, ht15, ht16, ht17]
    norm_num [Nat.factorial]
  rw [naturalConnectivity_def, hcard, Real.lt_log_iff_exp_lt hS_pos, Real.log_lt_iff_lt_exp hS_pos]
  constructor
  · rw [show (1.0878 : ℝ) = 1 + 0.0878 by norm_num]
    exact lt_of_lt_of_le hexp_lo (by linarith)
  · rw [show (1.0879 : ℝ) = 1 + 0.0879 by norm_num]
    exact lt_of_le_of_lt (by linarith) hexp_hi

/-- Numerical bounds `1.3508 < λ̄(G_b) < 1.3509` on the natural connectivity of `fig1b`. -/
theorem fig1b_naturalConnectivity_bounds :
    1.3508 < naturalConnectivity fig1b ∧ naturalConnectivity fig1b < 1.3509 := by
  have hdeg : ∀ i : Fin 6, fig1b.degree i ≤ 4 := fun i ↦ by fin_cases i <;> decide
  have ⟨hlo_S, hhi_S⟩ := redundancyIndex_bounds_of_deg_le_four fig1b hdeg
  have hcard : (Fintype.card (Fin 6) : ℝ) = 6 := by norm_num
  have hS_pos : 0 < redundancyIndex fig1b / 6 :=
    div_pos (redundancyIndex_pos fig1b) (by norm_num)
  have ht0 : trB 0 = 6 := rfl
  have ht1 : trB 1 = 0 := rfl
  have ht2 : trB 2 = 16 := rfl
  have ht3 : trB 3 = 18 := rfl
  have ht4 : trB 4 = 84 := rfl
  have ht5 : trB 5 = 170 := by rw [trB, ht4, ht3, ht2, ht1, ht0]; norm_num
  have ht6 : trB 6 = 580 := by rw [trB, ht5, ht4, ht3, ht2, ht1]; norm_num
  have ht7 : trB 7 = 1442 := by rw [trB, ht6, ht5, ht4, ht3, ht2]; norm_num
  have ht8 : trB 8 = 4420 := by rw [trB, ht7, ht6, ht5, ht4, ht3]; norm_num
  have ht9 : trB 9 = 11898 := by rw [trB, ht8, ht7, ht6, ht5, ht4]; norm_num
  have ht10 : trB 10 = 34916 := by rw [trB, ht9, ht8, ht7, ht6, ht5]; norm_num
  have ht11 : trB 11 = 97042 := by rw [trB, ht10, ht9, ht8, ht7, ht6]; norm_num
  have ht12 : trB 12 = 279588 := by rw [trB, ht11, ht10, ht9, ht8, ht7]; norm_num
  have ht13 : trB 13 = 787306 := by rw [trB, ht12, ht11, ht10, ht9, ht8]; norm_num
  have ht14 : trB 14 = 2250628 := by rw [trB, ht13, ht12, ht11, ht10, ht9]; norm_num
  have ht15 : trB 15 = 6372098 := by rw [trB, ht14, ht13, ht12, ht11, ht10]; norm_num
  have ht16 : trB 16 = 18155140 := by rw [trB, ht15, ht14, ht13, ht12, ht11]; norm_num
  have ht17 : trB 17 = 51517786 := by rw [trB, ht16, ht15, ht14, ht13, ht12]; norm_num
  rw [partial_sum_fig1b] at hlo_S hhi_S
  have hexp_lo :
      Real.exp (1 + 0.3508) <
        (∑ k ∈ Finset.range 18, (trB k : ℝ) / (k.factorial : ℝ)) / 6 := by
    refine lt_trans (exp_one_add_lt_upper (by norm_num) (by norm_num)) ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13,
      ht14, ht15, ht16, ht17]
    norm_num [Nat.factorial]
  have hexp_hi :
      ((∑ k ∈ Finset.range 18, (trB k : ℝ) / (k.factorial : ℝ)) +
          6 * ((4 : ℝ) ^ 18 / (Nat.factorial 18 : ℝ)) * (19 / 15)) / 6 <
        Real.exp (1 + 0.3509) := by
    refine lt_trans ?_ (lower_lt_exp_one_add (by norm_num))
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13,
      ht14, ht15, ht16, ht17]
    norm_num [Nat.factorial]
  rw [naturalConnectivity_def, hcard, Real.lt_log_iff_exp_lt hS_pos, Real.log_lt_iff_lt_exp hS_pos]
  constructor
  · rw [show (1.3508 : ℝ) = 1 + 0.3508 by norm_num]
    exact lt_of_lt_of_le hexp_lo (by linarith)
  · rw [show (1.3509 : ℝ) = 1 + 0.3509 by norm_num]
    exact lt_of_le_of_lt (by linarith) hexp_hi

/-- Natural connectivity strictly separates `fig1a` and `fig1b`: `λ̄(G_a) < λ̄(G_b)`. -/
theorem fig1_naturalConnectivity_lt :
    naturalConnectivity fig1a < naturalConnectivity fig1b :=
  lt_trans fig1a_naturalConnectivity_bounds.2
    (lt_trans (by norm_num) fig1b_naturalConnectivity_bounds.1)

end NaturalConnectivity

end Papers.arxiv_0802_2564
