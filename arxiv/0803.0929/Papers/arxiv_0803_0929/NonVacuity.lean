module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel A. Spielman, Nikhil Srivastava,
   "Graph Sparsification by Effective Resistances", arXiv:0803.0929 (v4),
   https://arxiv.org/abs/0803.0929. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0803_0929.MinDegree
public import Papers.arxiv_0803_0929.Resistances

/-!
# Non-Vacuity Witnesses

The joint hypotheses of the headline theorems are satisfiable. For every connected network:

- `resistanceDist` satisfies the sampling hypothesis of `theorem1` (`theorem1_hyps_of_connected`);
- `Z = R`, `α = 1` and `p = resistanceDist` satisfy those of `corollary6`
  (`corollary6_hyps_of_connected`);
- `theorem12Dist` with exact resistances (`η = 0`) satisfies those of `theorem12`, and hence of
  `lemma11` with `β = 1/2` (`theorem12_hyps_of_connected`);
- `Q = I`, `Z̃ = Z`, `δ = 0` satisfy those of `theorem2_correctness`
  (`theorem2_hyps_of_connected`).

Connected networks with `n ≥ 2` exist (`exists_connected_network`, on two vertices).
-/

public section

noncomputable section

open Matrix ElectricalNetwork ElectricalNetwork.ResistorNetwork Finset

namespace Papers.arxiv_0803_0929

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ResistorNetwork V}

/-- A connected network on two vertices. -/
theorem exists_connected_network :
    ∃ N : ResistorNetwork (Fin 2), N.Connected ∧ 2 ≤ Fintype.card (Fin 2) := by
  obtain ⟨N, hN, -⟩ := exists_connected_two_vertex_witness
  exact ⟨N, hN, by simp⟩

/-- The sampling hypothesis of Theorem 1 is satisfiable for every connected network. -/
theorem theorem1_hyps_of_connected (hconn : N.Connected) (hn : 2 ≤ Fintype.card V) :
    ∃ p : EdgeDist N,
      ∀ e, p.prob e = e.weight * e.resistance / ((Fintype.card V : ℝ) - 1) :=
  ⟨resistanceDist N hconn hn, resistanceDist_prob hconn hn⟩

/-- The hypotheses of Corollary 6 are jointly satisfiable for every connected network. -/
theorem corollary6_hyps_of_connected (hconn : N.Connected) (hn : 2 ≤ Fintype.card V) :
    ∃ (α : ℝ) (Z : Edge N → ℝ) (p : EdgeDist N), 1 ≤ α ∧
      (∀ e, e.resistance / α ≤ Z e) ∧
      ∑ e : Edge N, e.weight * Z e ≤ α * ∑ e : Edge N, e.weight * e.resistance ∧
      ∀ e, p.prob e = e.weight * Z e / ∑ f, f.weight * Z f := by
  refine ⟨1, fun e ↦ e.resistance, resistanceDist N hconn hn, le_rfl, fun e ↦ by rw [div_one],
    by rw [one_mul], fun e ↦ ?_⟩
  rw [resistanceDist_prob, sum_weight_mul_resistance hconn]

/-- The hypotheses of Theorem 12 (and so of Lemma 11 with `β = 1/2` and of Corollary 6 with
`α = 2`) are jointly satisfiable for every connected network with `n ≥ 2`. -/
theorem theorem12_hyps_of_connected (hconn : N.Connected) (hn : 2 ≤ Fintype.card V) :
    ∃ (r : Edge N → ℝ) (p : EdgeDist N),
      (∀ e, (1 - 0) * e.resistance ≤ r e ∧ r e ≤ (1 + 0) * e.resistance) ∧
      (∀ e, p.prob e = (e.weight * r e / ∑ f, f.weight * r f +
        degWeight e / ∑ f : Edge N, degWeight f) / 2) ∧
      (∀ e, (1 / 2) / ((Fintype.card V : ℝ) * minDeg e) ≤ p.prob e) := by
  obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card hn
  have hne := exists_edge_of_ne hconn huv
  set p := theorem12Dist (fun e : Edge N ↦ e.resistance) (fun e ↦ e.resistance_pos) hne
  have hp : ∀ e, p.prob e = (e.weight * e.resistance /
      ∑ f : Edge N, f.weight * f.resistance +
      degWeight e / ∑ f : Edge N, degWeight f) / 2 := theorem12Dist_prob _ _ hne
  have hr : ∀ e : Edge N, (1 - 0) * e.resistance ≤ e.resistance ∧
      e.resistance ≤ (1 + 0) * e.resistance := fun e ↦ by simp
  exact ⟨fun e ↦ e.resistance, p, hr, hp,
    (theorem12_requirements hconn _ (by norm_num) hr p hp).right⟩

/-- The hypotheses of Theorem 2 (correctness) and Lemma 9 are jointly satisfiable for every
connected network and every `0 < ε` (in particular `0 < ε < 1`): take `Q = I`, `Z̃ = Z`, `δ = 0`. -/
theorem theorem2_hyps_of_connected {ε : ℝ} (hε0 : 0 < ε) :
    ∃ (Q : Matrix (Edge N) (Edge N) ℝ) (Zt : Matrix (Edge N) V ℝ) (δ wmin wmax : ℝ),
      (∀ e : Edge N, wmin ≤ e.weight) ∧ (∀ e : Edge N, e.weight ≤ wmax) ∧
      (∀ u v, (1 - ε) * distSq (resistanceEmbedding N u) (resistanceEmbedding N v) ≤
          distSq (Q *ᵥ resistanceEmbedding N u) (Q *ᵥ resistanceEmbedding N v) ∧
        distSq (Q *ᵥ resistanceEmbedding N u) (Q *ᵥ resistanceEmbedding N v) ≤
          (1 + ε) * distSq (resistanceEmbedding N u) (resistanceEmbedding N v)) ∧
      (∀ i, Real.sqrt ((jlMatrix N Q i - Zt i) ⬝ᵥ N.laplacianMatrix *ᵥ
          (jlMatrix N Q i - Zt i)) ≤
        δ * Real.sqrt (jlMatrix N Q i ⬝ᵥ N.laplacianMatrix *ᵥ jlMatrix N Q i)) ∧
      0 ≤ δ ∧
      δ ≤ ε / 3 * Real.sqrt (2 * (1 - ε) * wmin /
        ((1 + ε) * (Fintype.card V : ℝ) ^ 3 * wmax)) := by
  refine ⟨1, jlMatrix N 1, 0, 0, ∑ e : Edge N, e.weight, fun e ↦ e.weight_pos.le,
    fun e ↦ Finset.single_le_sum (fun f _ ↦ f.weight_pos.le) (Finset.mem_univ e),
    fun u v ↦ ?_, fun i ↦ ?_, le_rfl, by positivity⟩
  · have h0 := distSq_nonneg (resistanceEmbedding N u) (resistanceEmbedding N v)
    simp only [one_mulVec]
    constructor <;> nlinarith
  · simp

end Papers.arxiv_0803_0929
