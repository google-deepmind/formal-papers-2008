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

public import Papers.arxiv_0802_2564.MonotonicityAndBounds
public import Papers.arxiv_0802_2564.FigureOne

import Mathlib.Tactic.FinCases

/-!
# Comparison with Other Robustness Measures, Erratum Witnesses, and Edge Elimination

This module completes the formalization of Wu, Tan, Deng, Li, Liu, and Lv,
*"Spectral Measure of Robustness in Complex Networks"* (`arXiv:0802.2564v1`, lines 71–73, 109,
128–154), under standard Lean axioms:

1. **Figure 1 monotonicity bridge**: `fig1b_eq_addEdge` and
   `fig1_naturalConnectivity_lt_via_addEdge`, deriving `λ̄(fig1a) < λ̄(fig1b)` directly from the
   general edge-addition monotonicity theorem `naturalConnectivity_lt_addEdge`.
2. **Walk-decomposition notation-swap erratum (`prl_wu.tex:109`)**:
   `erratum_walk_decomposition_swap_k0` and `erratum_walk_decomposition_swap_k2` exhibit concrete
   counterexamples refuting the primed-swap claim `n̂'_k = n_k`, contrasting with the intended
   identity `walk_decomposition_without_edge_eq` (`n̂''_k = n_k`).
3. **Disconnected-network collapse vs. natural connectivity**:
   `disconnected_algebraicConnectivity_eq_zero`, `disconnected_edgeConnectivity_eq_zero`,
   `disconnected_separation`, and the concrete disconnected `Fin 4` witness pair
   `disconnEdgeGraph < disconnTriangleGraph` (`disconn_fin4_separation`).
4. **Fiedler's inequality and minimum-degree collapse (`prl_wu.tex:144`)**:
   `fiedler_inequality_noncomplete` and `minDegree_zero_forces_connectivities_zero`, showing that
   reducing `d_min` to `0` forces `G ≠ ⊤` and `a(G) = κ(G) = κ_E(G) = 0`.
5. **Edge-elimination strategies and sequential monotonicity (`prl_wu.tex:130–154`)**:
   `richRichEdgeScore`, `richPoorEdgeScore`, `naturalConnectivity_edgeElimination_strictAnti`, and
   a concrete `fig1b` elimination-ordering witness.
-/

public section

namespace Papers.arxiv_0802_2564

/-! ### 1. Bridging Figure 1 to Edge-Addition Monotonicity -/

section FigureOneBridge

/-- `fig1b` is obtained from `fig1a` by adding the single edge `s(1, 3)` via `addEdge`. -/
theorem fig1b_eq_addEdge : fig1b = addEdge fig1a 1 3 := by
  rw [addEdge_def, fig1b_eq_sup]

/-- Strict separation `λ̄(fig1a) < λ̄(fig1b)` derived directly from the general monotonicity
theorem `naturalConnectivity_lt_addEdge`. -/
theorem fig1_naturalConnectivity_lt_via_addEdge :
    naturalConnectivity fig1a < naturalConnectivity fig1b := by
  rw [fig1b_eq_addEdge]
  exact naturalConnectivity_lt_addEdge (by decide : (1 : Fin 6) ≠ 3) fig1a_not_adj_one_three

end FigureOneBridge

/-! ### 2. Walk-Decomposition Notation-Swap Erratum (`prl_wu.tex:109`) -/

section WalkDecompositionErratum

/-- No closed walk of length `0` traverses an edge `s(u, v)`. -/
@[simp]
theorem closedWalkCountWithEdge_zero {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    closedWalkCountWithEdge G u v 0 = 0 := by
  rw [closedWalkCountWithEdge_def]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  have : IsEmpty {p : (addEdge G u v).Walk w w | p.length = 0 ∧ s(u, v) ∈ p.edges} := by
    refine ⟨fun ⟨p, hlen, hmem⟩ ↦ ?_⟩
    cases p with
    | nil => simp at hmem
    | cons _ _ => simp at hlen
  exact Nat.card_of_isEmpty

/-- Intended walk-decomposition identity `n_k(G + e) = n̂'_k + n_k(G)` when `s(u, v)` is not
already an edge of `G` (combining `closedWalkCount_addEdge_eq_add` and
`closedWalkCountWithoutEdge_eq_closedWalkCount`). -/
theorem walk_decomposition_without_edge_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} (hnot : ¬ G.Adj u v) (k : ℕ) :
    closedWalkCount (addEdge G u v) k =
      closedWalkCountWithEdge G u v k + closedWalkCount G k := by
  rw [closedWalkCount_addEdge_eq_add, closedWalkCountWithoutEdge_eq_closedWalkCount hnot]

/-- Length-`0` counterexample to the swapped notation claim `n̂'_k = n_k` in `prl_wu.tex:109`: on
the two-vertex edgeless graph `⊥ : SimpleGraph (Fin 2)` with added edge `s(0, 1)`, `n̂'_0 = 0`
whereas `n_0 = 2`. -/
theorem erratum_walk_decomposition_swap_k0 :
    closedWalkCountWithEdge (⊥ : SimpleGraph (Fin 2)) 0 1 0 = 0 ∧
      closedWalkCount (⊥ : SimpleGraph (Fin 2)) 0 = 2 ∧
      closedWalkCountWithEdge (⊥ : SimpleGraph (Fin 2)) 0 1 0 ≠
        closedWalkCount (⊥ : SimpleGraph (Fin 2)) 0 := by
  have h1 : closedWalkCountWithEdge (⊥ : SimpleGraph (Fin 2)) 0 1 0 = 0 :=
    closedWalkCountWithEdge_zero (⊥ : SimpleGraph (Fin 2)) 0 1
  have h2 : closedWalkCount (⊥ : SimpleGraph (Fin 2)) 0 = 2 := by simp
  refine ⟨h1, h2, ?_⟩
  omega

/-- Length-`2` counterexample to the swapped notation claim `n̂'_k = n_k` in `prl_wu.tex:109`: on
`SimpleGraph.pathGraph 3` with added non-edge `s(0, 2)`, `n̂'_2 = 2` whereas `n_2 = 4`. -/
theorem erratum_walk_decomposition_swap_k2 :
    closedWalkCountWithEdge (SimpleGraph.pathGraph 3) 0 2 2 = 2 ∧
      closedWalkCount (SimpleGraph.pathGraph 3) 2 = 4 ∧
      closedWalkCountWithEdge (SimpleGraph.pathGraph 3) 0 2 2 ≠
        closedWalkCount (SimpleGraph.pathGraph 3) 2 := by
  classical
  have h1 : closedWalkCountWithEdge (SimpleGraph.pathGraph 3) 0 2 2 = 2 :=
    closedWalkCountWithEdge_two_eq (by decide : (0 : Fin 3) ≠ 2)
  have h2 : closedWalkCount (SimpleGraph.pathGraph 3) 2 = 4 := by
    rw [closedWalkCount_two_eq_sum_degrees (SimpleGraph.pathGraph 3), Fin.sum_univ_three]
    have hdeg : ∀ (u : Fin 3) (s : Finset (Fin 3)),
        (∀ w, w ∈ s ↔ (SimpleGraph.pathGraph 3).Adj u w) →
        (SimpleGraph.pathGraph 3).degree u = s.card := by
      intro u s hs
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext w
      exact (SimpleGraph.mem_neighborFinset _ _ _).trans (hs w).symm
    have h0 : (SimpleGraph.pathGraph 3).degree 0 = 1 :=
      hdeg 0 {1} fun w ↦ by
        simp only [Finset.mem_singleton, SimpleGraph.pathGraph_adj]; fin_cases w <;> decide
    have h1' : (SimpleGraph.pathGraph 3).degree 1 = 2 :=
      hdeg 1 {0, 2} fun w ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, SimpleGraph.pathGraph_adj]
        fin_cases w <;> decide
    have h2' : (SimpleGraph.pathGraph 3).degree 2 = 1 :=
      hdeg 2 {1} fun w ↦ by
        simp only [Finset.mem_singleton, SimpleGraph.pathGraph_adj]; fin_cases w <;> decide
    rw [h0, h1', h2']
  exact ⟨h1, h2, by omega⟩

end WalkDecompositionErratum

/-! ### 3. Disconnected-Network Collapse vs. Natural Connectivity Discrimination -/

section DisconnectedCollapse

/-- Every disconnected finite simple graph on a nontrivial vertex type has algebraic connectivity
equal to `0`. -/
theorem disconnected_algebraicConnectivity_eq_zero {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : ¬ G.Connected) :
    G.algebraicConnectivity = 0 := by
  have hnot : ¬ 0 < G.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected G).not.mpr hG
  exact le_antisymm (not_lt.mp hnot) (SimpleGraph.algebraicConnectivity_nonneg G)

/-- Every disconnected simple graph on a nontrivial vertex type has edge connectivity equal to
`0`. -/
theorem disconnected_edgeConnectivity_eq_zero {V : Type*} [Nontrivial V]
    {G : SimpleGraph V} (hG : ¬ G.Connected) :
    G.edgeConnectivity = 0 := by
  have hpre : ¬ G.Preconnected := fun hp ↦ hG ⟨hp⟩
  have hnot1 : ¬ G.IsEdgeConnected 1 := SimpleGraph.isEdgeConnected_one.not.mpr hpre
  have hnotle : ¬ ((1 : ℕ) : ℕ∞) ≤ G.edgeConnectivity :=
    (SimpleGraph.isEdgeConnected_iff_le_edgeConnectivity (G := G) (k := (1 : ℕ))).not.mp hnot1
  exact Order.lt_one_iff.mp (not_le.mp hnotle)

/-- Every disconnected simple graph on a nontrivial vertex type has vertex connectivity equal to
`0`. -/
theorem disconnected_vertexConnectivity_eq_zero {V : Type*} [Nontrivial V]
    {G : SimpleGraph V} (hG : ¬ G.Connected) :
    G.vertexConnectivity = 0 :=
  le_bot_iff.mp
    (G.vertexConnectivity_le_edgeConnectivity.trans_eq (disconnected_edgeConnectivity_eq_zero hG))

/-- Between any two disconnected graphs `G < H` on a nontrivial finite vertex set, both `a` and
`κ_E` collapse to `0`, whereas natural connectivity strictly separates them (`λ̄(G) < λ̄(H)`). -/
theorem disconnected_separation {V : Type*} [Fintype V] [Nontrivial V] {G H : SimpleGraph V}
    (hG : ¬ G.Connected) (hH : ¬ H.Connected) (hGH : G < H) :
    G.algebraicConnectivity = 0 ∧
      H.algebraicConnectivity = 0 ∧
      G.edgeConnectivity = 0 ∧
      H.edgeConnectivity = 0 ∧
      naturalConnectivity G < naturalConnectivity H :=
  ⟨disconnected_algebraicConnectivity_eq_zero hG,
    disconnected_algebraicConnectivity_eq_zero hH,
    disconnected_edgeConnectivity_eq_zero hG,
    disconnected_edgeConnectivity_eq_zero hH,
    naturalConnectivity_strictMono hGH⟩

private def disconnEdgeRel (u v : Fin 4) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0)

private def disconnTriangleRel (u v : Fin 4) : Bool :=
  disconnEdgeRel u v || (u == 1 && v == 2) || (u == 2 && v == 1) ||
    (u == 0 && v == 2) || (u == 2 && v == 0)

/-- Concrete disconnected graph on `Fin 4` consisting of a single edge `{0, 1}` and two isolated
vertices `2, 3`. -/
def disconnEdgeGraph : SimpleGraph (Fin 4) where
  Adj u v := disconnEdgeRel u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Explicit edge characterization for `disconnEdgeGraph`. -/
@[simp]
theorem disconnEdgeGraph_adj (u v : Fin 4) :
    disconnEdgeGraph.Adj u v ↔ s(u, v) = s(0, 1) := by
  change disconnEdgeRel u v = true ↔ s(u, v) = s(0, 1)
  fin_cases u <;> fin_cases v <;> decide

/-- Decidable adjacency for `disconnEdgeGraph`. -/
instance instDecidableRelDisconnEdgeGraphAdj : DecidableRel disconnEdgeGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (disconnEdgeGraph_adj u v)

/-- Concrete disconnected graph on `Fin 4` consisting of a triangle `{0, 1, 2}` and an isolated
vertex `3`. -/
def disconnTriangleGraph : SimpleGraph (Fin 4) where
  Adj u v := disconnTriangleRel u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Explicit edge characterization for `disconnTriangleGraph`. -/
@[simp]
theorem disconnTriangleGraph_adj (u v : Fin 4) :
    disconnTriangleGraph.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 2) := by
  change disconnTriangleRel u v = true ↔
    s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 2)
  fin_cases u <;> fin_cases v <;> decide

/-- Decidable adjacency for `disconnTriangleGraph`. -/
instance instDecidableRelDisconnTriangleGraphAdj : DecidableRel disconnTriangleGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (disconnTriangleGraph_adj u v)

/-- `disconnEdgeGraph` is a strict subgraph of `disconnTriangleGraph`. -/
theorem disconnEdgeGraph_lt_disconnTriangleGraph : disconnEdgeGraph < disconnTriangleGraph := by
  refine lt_iff_le_and_ne.mpr
    ⟨fun u v h ↦ (disconnTriangleGraph_adj u v).mpr (Or.inl ((disconnEdgeGraph_adj u v).mp h)),
      fun h ↦ (by decide : ¬ disconnEdgeGraph.Adj 1 2) ?_⟩
  rw [h]
  decide

/-- `disconnEdgeGraph` is not edgeless. -/
theorem disconnEdgeGraph_ne_bot : disconnEdgeGraph ≠ ⊥ := fun h ↦
  (by decide : ¬ (⊥ : SimpleGraph (Fin 4)).Adj 0 1) (h ▸ (by decide : disconnEdgeGraph.Adj 0 1))

private lemma not_connected_of_isIsolated {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    {v : V} (hv : G.IsIsolated v) :
    ¬ G.Connected := by
  intro hconn
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact hw rfl
  | cons hadj _ => exact hv _ hadj

/-- `disconnEdgeGraph` is disconnected (vertex `3` is isolated). -/
theorem disconnEdgeGraph_not_connected : ¬ disconnEdgeGraph.Connected :=
  not_connected_of_isIsolated (v := (3 : Fin 4)) fun w hw ↦ by
    fin_cases w <;> exact (by decide : ¬ disconnEdgeGraph.Adj 3 _) hw

/-- `disconnTriangleGraph` is disconnected (vertex `3` is isolated). -/
theorem disconnTriangleGraph_not_connected : ¬ disconnTriangleGraph.Connected :=
  not_connected_of_isIsolated (v := (3 : Fin 4)) fun w hw ↦ by
    fin_cases w <;> exact (by decide : ¬ disconnTriangleGraph.Adj 3 _) hw

/-- Both `disconnEdgeGraph` and `disconnTriangleGraph` have minimum degree `0`. -/
theorem disconn_fin4_minDegree :
    disconnEdgeGraph.minDegree = 0 ∧ disconnTriangleGraph.minDegree = 0 :=
  ⟨Nat.eq_zero_of_le_zero
      ((by decide : disconnEdgeGraph.degree 3 = 0) ▸ disconnEdgeGraph.minDegree_le_degree 3),
    Nat.eq_zero_of_le_zero
      ((by decide : disconnTriangleGraph.degree 3 = 0) ▸
        disconnTriangleGraph.minDegree_le_degree 3)⟩

/-- Concrete `Fin 4` witness separating natural connectivity from algebraic connectivity, edge
connectivity, and minimum degree on disconnected graphs: `disconnEdgeGraph < disconnTriangleGraph`
both have `a = κ_E = d_min = 0`, yet `0 < λ̄(disconnEdgeGraph) < λ̄(disconnTriangleGraph)`. -/
theorem disconn_fin4_separation :
    disconnEdgeGraph < disconnTriangleGraph ∧
      ¬ disconnEdgeGraph.Connected ∧
      ¬ disconnTriangleGraph.Connected ∧
      disconnEdgeGraph.algebraicConnectivity = 0 ∧
      disconnTriangleGraph.algebraicConnectivity = 0 ∧
      disconnEdgeGraph.edgeConnectivity = 0 ∧
      disconnTriangleGraph.edgeConnectivity = 0 ∧
      disconnEdgeGraph.minDegree = 0 ∧
      disconnTriangleGraph.minDegree = 0 ∧
      0 < naturalConnectivity disconnEdgeGraph ∧
      naturalConnectivity disconnEdgeGraph < naturalConnectivity disconnTriangleGraph := by
  have hsep :=
    disconnected_separation disconnEdgeGraph_not_connected disconnTriangleGraph_not_connected
      disconnEdgeGraph_lt_disconnTriangleGraph
  exact ⟨disconnEdgeGraph_lt_disconnTriangleGraph, disconnEdgeGraph_not_connected,
    disconnTriangleGraph_not_connected, hsep.1, hsep.2.1, hsep.2.2.1, hsep.2.2.2.1,
    disconn_fin4_minDegree.1, disconn_fin4_minDegree.2,
    naturalConnectivity_pos_of_ne_bot disconnEdgeGraph_ne_bot,
    hsep.2.2.2.2⟩

end DisconnectedCollapse

/-! ### 4. Fiedler's Inequality and Minimum-Degree Collapse (`prl_wu.tex:144`) -/

section FiedlerAndMinDegreeCollapse

/-- **Fiedler's inequality** (`prl_wu.tex:144`) on any finite non-complete simple graph:
`a(G) ≤ κ(G) ≤ κ_E(G) ≤ d_min(G)`. -/
theorem fiedler_inequality_noncomplete {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G ≠ ⊤) :
    G.algebraicConnectivity ≤ (G.vertexConnectivity.toNat : ℝ) ∧
      (G.vertexConnectivity.toNat : ℝ) ≤ (G.edgeConnectivity.toNat : ℝ) ∧
      (G.edgeConnectivity.toNat : ℝ) ≤ (G.minDegree : ℝ) :=
  PaperLib.SimpleGraph.fiedler_inequality G hG

/-- As soon as edge elimination lowers the minimum degree `d_min(G)` to `0` on a finite nontrivial
graph, `G` is non-complete and its algebraic, vertex, and edge connectivities all collapse to `0`
(`prl_wu.tex:144`). -/
theorem minDegree_zero_forces_connectivities_zero {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hmin : G.minDegree = 0) :
    G ≠ ⊤ ∧
      G.algebraicConnectivity = 0 ∧
      G.vertexConnectivity = 0 ∧
      G.edgeConnectivity = 0 := by
  obtain ⟨v, hv⟩ := (SimpleGraph.minDegree_eq_zero_iff (G := G)).mp hmin
  have hnc : ¬ G.Connected := not_connected_of_isIsolated hv
  have hne : G ≠ ⊤ := fun htop ↦
    let ⟨w, hw⟩ := exists_ne v
    hv w (htop ▸ hw.symm)
  exact ⟨hne, disconnected_algebraicConnectivity_eq_zero hnc,
    disconnected_vertexConnectivity_eq_zero hnc, disconnected_edgeConnectivity_eq_zero hnc⟩

end FiedlerAndMinDegreeCollapse

/-! ### 5. Edge-Elimination Scores and Sequential Monotonicity (`prl_wu.tex:130–154`) -/

section EdgeElimination

/-- Edge score `d_u · d_v` used by the rich-rich (descending) and poor-poor (ascending) edge
elimination strategies (`prl_wu.tex:130–132`). -/
def richRichEdgeScore {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u v ↦ G.degree u * G.degree v, fun _ _ ↦ Nat.mul_comm _ _⟩ e

/-- Definitional expansion of `richRichEdgeScore`. -/
theorem richRichEdgeScore_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) :
    richRichEdgeScore G e =
      Sym2.lift ⟨fun u v ↦ G.degree u * G.degree v, fun _ _ ↦ Nat.mul_comm _ _⟩ e := by
  rfl

/-- Evaluation of `richRichEdgeScore` on an explicit pair `s(u, v)`. -/
@[simp]
theorem richRichEdgeScore_mk {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    richRichEdgeScore G s(u, v) = G.degree u * G.degree v := by
  rfl

/-- Edge score `|d_u - d_v|` used by the rich-poor (descending) edge elimination strategy
(`prl_wu.tex:132`). -/
def richPoorEdgeScore {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) : ℕ :=
  Sym2.lift
    ⟨fun u v ↦ Int.natAbs ((G.degree u : ℤ) - (G.degree v : ℤ)),
      fun _ _ ↦ by dsimp only; rw [← Int.natAbs_neg, neg_sub]⟩
    e

/-- Definitional expansion of `richPoorEdgeScore`. -/
theorem richPoorEdgeScore_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) :
    richPoorEdgeScore G e =
      Sym2.lift
        ⟨fun u v ↦ Int.natAbs ((G.degree u : ℤ) - (G.degree v : ℤ)),
          fun _ _ ↦ by dsimp only; rw [← Int.natAbs_neg, neg_sub]⟩
        e := by
  rfl

/-- Evaluation of `richPoorEdgeScore` on an explicit pair `s(u, v)`. -/
@[simp]
theorem richPoorEdgeScore_mk {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    richPoorEdgeScore G s(u, v) = Int.natAbs ((G.degree u : ℤ) - (G.degree v : ℤ)) := by
  rfl

/-- Deleting any existing edge `e ∈ G.edgeSet` strictly decreases natural connectivity. -/
theorem naturalConnectivity_deleteEdges_mem_edgeSet_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    naturalConnectivity (G.deleteEdges {e}) < naturalConnectivity G := by
  induction e using Sym2.ind with
  | _ u v =>
    exact naturalConnectivity_deleteEdges_lt ((SimpleGraph.mem_edgeSet G).mp he)

/-- Sequential edge-elimination monotonicity (`prl_wu.tex:130–154`): for any finite `m`-step edge
deletion trajectory `G_seq (k + 1) = (G_seq k).deleteEdges {e k}` with `e k ∈ (G_seq k).edgeSet`
for `k < m`, natural connectivity decreases strictly at every step and across all pairs
`i < j ≤ m`. (The horizon `m` is bounded by the finite edge count of `G_seq 0`.) -/
theorem naturalConnectivity_edgeElimination_strictAnti {V : Type*} [Fintype V]
    (G_seq : ℕ → SimpleGraph V) (e : ℕ → Sym2 V) (m : ℕ)
    (he : ∀ k < m, e k ∈ (G_seq k).edgeSet)
    (hstep : ∀ k < m, G_seq (k + 1) = (G_seq k).deleteEdges {e k}) :
    (∀ k < m, naturalConnectivity (G_seq (k + 1)) < naturalConnectivity (G_seq k)) ∧
      ∀ ⦃i j : ℕ⦄, i < j → j ≤ m →
        naturalConnectivity (G_seq j) < naturalConnectivity (G_seq i) := by
  have hstep_lt :
      ∀ k < m, naturalConnectivity (G_seq (k + 1)) < naturalConnectivity (G_seq k) := by
    intro k hk
    rw [hstep k hk]
    exact naturalConnectivity_deleteEdges_mem_edgeSet_lt (he k hk)
  refine ⟨hstep_lt, ?_⟩
  intro i j hij hjm
  induction j with
  | zero => omega
  | succ j ih =>
    have hj_lt : j < m := by omega
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
    · exact (hstep_lt j hj_lt).trans (ih hlt (Nat.le_of_lt hj_lt))
    · exact hstep_lt i hj_lt

/-- Concrete non-vacuity and strategy-ranking witness on `fig1b`: rich-rich, poor-poor, and
rich-poor edge scores distinguish edges of `fig1b`, and a two-step elimination produces strictly
decreasing natural connectivity. -/
theorem fig1b_edgeElimination_witness :
    richRichEdgeScore fig1b s(0, 1) = 12 ∧
      richRichEdgeScore fig1b s(1, 3) = 9 ∧
      richRichEdgeScore fig1b s(4, 5) = 4 ∧
      richPoorEdgeScore fig1b s(0, 4) = 2 ∧
      richPoorEdgeScore fig1b s(0, 1) = 1 ∧
      richPoorEdgeScore fig1b s(1, 3) = 0 ∧
      let G0 := fig1b
      let G1 := G0.deleteEdges {s(1, 3)}
      let G2 := G1.deleteEdges {s(4, 5)}
      naturalConnectivity G2 < naturalConnectivity G1 ∧
        naturalConnectivity G1 < naturalConnectivity G0 ∧
        naturalConnectivity G2 < naturalConnectivity G0 := by
  have hd0 : fig1b.degree 0 = 4 := by decide
  have hd1 : fig1b.degree 1 = 3 := by decide
  have hd3 : fig1b.degree 3 = 3 := by decide
  have hd4 : fig1b.degree 4 = 2 := by decide
  have hd5 : fig1b.degree 5 = 2 := by decide
  refine ⟨by simp [hd0, hd1], by simp [hd1, hd3], by simp [hd4, hd5],
    by simp [hd0, hd4], by simp [hd0, hd1], by simp [hd1, hd3], ?_⟩
  dsimp only
  let e : ℕ → Sym2 (Fin 6) := fun k ↦ if k = 0 then s(1, 3) else s(4, 5)
  let G_seq : ℕ → SimpleGraph (Fin 6) :=
    fun k ↦ if k = 0 then fig1b else if k = 1 then fig1b.deleteEdges {s(1, 3)}
      else (fig1b.deleteEdges {s(1, 3)}).deleteEdges {s(4, 5)}
  have he : ∀ k < 2, e k ∈ (G_seq k).edgeSet := fun k hk ↦ by
    interval_cases k
    · exact (by decide : fig1b.Adj 1 3)
    · change s(4, 5) ∈ (fig1b.deleteEdges {s(1, 3)}).edgeSet
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj]
      exact ⟨(by decide : fig1b.Adj 4 5), by decide⟩
  have hstep : ∀ k < 2, G_seq (k + 1) = (G_seq k).deleteEdges {e k} := fun k hk ↦ by
    interval_cases k <;> rfl
  have hmono := naturalConnectivity_edgeElimination_strictAnti G_seq e 2 he hstep
  exact ⟨hmono.1 1 (by decide), hmono.1 0 (by decide),
    hmono.2 (by decide : 0 < 2) (by decide : 2 ≤ 2)⟩

end EdgeElimination

end Papers.arxiv_0802_2564
