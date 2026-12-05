module

public import PaperLib.Combinatorics.TotalDomination.Basic
public import PaperLib.Combinatorics.TotalDomination.CircularComplete

import PaperLib.Combinatorics.TotalDomination.CyclePath

/-!
# Section 4: Total Domination Numbers of Circular Complete Graphs

Formalizes Section 4 of Maryam Atapour and Nasrin Soltankhah, *On total dominating sets in graphs*
(`arXiv:0810.4667v1`, `main.tex`), determining the exact total
domination number $\gamma_t(K_{n, d})$ of circular complete graphs $K_{n, d}$ for $d \ge 3$:

- **Theorem 4.5**: $\gamma_t(K_{n, d}) = 2$ for $n \ge 4d - 2$ and $d \ge 3$.
- **Theorem 4.6**: $\gamma_t(K_{n, d}) = 3$ for $3d \le n \le 4d - 3$ and $d \ge 3$.

## Main declarations

- `Papers.arxiv_0810_4667.totalDominationNumber_circularCompleteGraph_of_ge`: Theorem 4.5.
- `Papers.arxiv_0810_4667.totalDominationNumber_circularCompleteGraph_of_between`: Theorem 4.6.
- `Papers.arxiv_0810_4667.totalDominationNumber_circularCompleteGraph_ten_three`,
  `Papers.arxiv_0810_4667.totalDominationNumber_circularCompleteGraph_nine_three`,
  `Papers.arxiv_0810_4667.totalDominationNumber_circularCompleteGraph_thirteen_four`: concrete
  intended-domain witnesses.
- `Papers.arxiv_0810_4667.not_circularCompleteGraph_six_two_iso_cycleGraph`,
  `Papers.arxiv_0810_4667.circularCompleteGraph_thirteen_four_proof_range_witness`: witnesses for
  the $K_{n,2}$ remark (`main.tex:323-325`) and intermediate-regime proof range
  (`main.tex:372-373`; see `Papers/arxiv_0810_4667/README.md`).

## Source correspondence

- `main.tex`, Section 4, `arXiv:0810.4667v1`:
  - Lines 319–322: `SimpleGraph.circularCompleteGraph` (from
    `PaperLib.Combinatorics.TotalDomination.CircularComplete`).
  - Line 324 ($K_{n,1} = K_n$, $K_{n,2} = C_n^c$): `circularCompleteGraph_one_eq_top`,
    `circularCompleteGraph_two_eq_compl_cycleGraph`,
    `not_circularCompleteGraph_six_two_iso_cycleGraph`.
  - Theorem 4.5 (lines 327–329): `totalDominationNumber_circularCompleteGraph_of_ge`.
  - Theorem 4.6 (lines 353–355): `totalDominationNumber_circularCompleteGraph_of_between`
    (with `circularCompleteGraph_thirteen_four_proof_range_witness` for lines 372–373).
-/

public section

namespace Papers.arxiv_0810_4667

open SimpleGraph PaperLib.SimpleGraph

section CircularCompleteTheorems

/-- For $d \ge 3$ and $n \ge 4d - 2$, the circular complete graph $K_{n, d}$ satisfies
$\gamma_t(K_{n, d}) = 2$. -/
theorem totalDominationNumber_circularCompleteGraph_of_ge {n d : ℕ} (hd : 3 ≤ d)
    (hn : 4 * d - 2 ≤ n) : totalDominationNumber (circularCompleteGraph n d) = 2 := by
  have hd1 : 1 ≤ d := by omega
  have h2d : 2 * d ≤ n := by omega
  have hiso := hasNoIsolatedVertices_circularCompleteGraph hd1 h2d
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm ?_ (two_le_totalDominationNumber_of_nonempty hiso)
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨2 * d - 1, by omega⟩
  let S : Finset (Fin n) := {u, v}
  have hS : IsTotalDominatingSet (circularCompleteGraph n d) (S : Set (Fin n)) := by
    intro w
    by_cases hw0 : w.val = 0
    · refine ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)), ?_⟩
      rw [circularCompleteGraph_adj_of_pos hd1]
      dsimp only [v]
      omega
    · by_cases hwlo : w.val ≤ d - 1
      · refine ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)), ?_⟩
        rw [circularCompleteGraph_adj_of_pos hd1]
        dsimp only [v]
        omega
      · by_cases hwmid : w.val ≤ n - d
        · refine ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_self u _), ?_⟩
          rw [circularCompleteGraph_adj_of_pos hd1]
          dsimp only [u]
          omega
        · refine ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_singleton_self v)), ?_⟩
          rw [circularCompleteGraph_adj_of_pos hd1]
          dsimp only [v]
          omega
  exact (totalDominationNumber_le_of_isTotalDominatingSet hS).trans Finset.card_le_two

/-- For $d \ge 3$ and $3d \le n \le 4d - 3$, the circular complete graph $K_{n, d}$ satisfies
$\gamma_t(K_{n, d}) = 3$. -/
theorem totalDominationNumber_circularCompleteGraph_of_between {n d : ℕ} (hd : 3 ≤ d)
    (hlo : 3 * d ≤ n) (hhi : n ≤ 4 * d - 3) :
    totalDominationNumber (circularCompleteGraph n d) = 3 := by
  have hd1 : 1 ≤ d := by omega
  have h2d : 2 * d ≤ n := by omega
  have hiso := hasNoIsolatedVertices_circularCompleteGraph hd1 h2d
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm ?_ ?_
  · let u₀ : Fin n := ⟨0, by omega⟩
    let u₁ : Fin n := ⟨d, by omega⟩
    let u₂ : Fin n := ⟨2 * d - 1, by omega⟩
    let S : Finset (Fin n) := {u₀, u₁, u₂}
    have hS : IsTotalDominatingSet (circularCompleteGraph n d) (S : Set (Fin n)) := by
      intro w
      by_cases hw0 : w.val = 0
      · refine ⟨u₁, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self u₁ _)), ?_⟩
        rw [circularCompleteGraph_adj_of_pos hd1]
        dsimp only [u₁]
        omega
      · by_cases hwlo : w.val ≤ d - 1
        · refine ⟨u₂, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))), ?_⟩
          rw [circularCompleteGraph_adj_of_pos hd1]
          dsimp only [u₂]
          omega
        · by_cases hwmid : w.val ≤ n - d
          · refine ⟨u₀, Finset.mem_coe.mpr (Finset.mem_insert_self u₀ _), ?_⟩
            rw [circularCompleteGraph_adj_of_pos hd1]
            dsimp only [u₀]
            omega
          · refine ⟨u₁, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_insert_self u₁ _)), ?_⟩
            rw [circularCompleteGraph_adj_of_pos hd1]
            dsimp only [u₁]
            omega
    have hcard : S.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
    exact (totalDominationNumber_le_of_isTotalDominatingSet hS).trans hcard
  · by_contra! hlt
    obtain ⟨S, hS, hcard⟩ := exists_isTotalDominatingSet_card_eq_totalDominationNumber hiso
    have hge2 : 2 ≤ totalDominationNumber (circularCompleteGraph n d) :=
      two_le_totalDominationNumber_of_nonempty hiso
    have hS2 : S.card = 2 := by omega
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS2
    let z0 : Fin n := ⟨0, by omega⟩
    obtain ⟨e, he⟩ := circularCompleteGraph_isVertexTransitive n d x z0
    have hT : IsTotalDominatingSet (circularCompleteGraph n d) (({z0, e y} : Set (Fin n))) := by
      intro w
      obtain ⟨u, hu, hadj⟩ := hS (e.symm w)
      have hu' : u = x ∨ u = y := by simpa using hu
      have hadj' : (circularCompleteGraph n d).Adj w (e u) := by
        simpa using e.map_rel_iff.mpr hadj
      rcases hu' with hux | huy
      · rw [hux, he] at hadj'
        exact ⟨z0, Or.inl rfl, hadj'⟩
      · rw [huy] at hadj'
        exact ⟨e y, Or.inr rfl, hadj'⟩
    have hadj0 : (circularCompleteGraph n d).Adj z0 (e y) := by
      obtain ⟨u, hu, hadj⟩ := hT z0
      rcases hu with rfl | rfl
      · exact absurd hadj (circularCompleteGraph n d).irrefl
      · exact hadj
    have hadj_lo : (circularCompleteGraph n d).Adj ⟨d - 1, by omega⟩ (e y) := by
      obtain ⟨u, hu, hadj⟩ := hT ⟨d - 1, by omega⟩
      rcases hu with rfl | rfl
      · exfalso
        rw [circularCompleteGraph_adj_of_pos hd1] at hadj
        dsimp only [z0] at hadj
        omega
      · exact hadj
    have hadj_hi : (circularCompleteGraph n d).Adj ⟨n - d + 1, by omega⟩ (e y) := by
      obtain ⟨u, hu, hadj⟩ := hT ⟨n - d + 1, by omega⟩
      rcases hu with rfl | rfl
      · exfalso
        rw [circularCompleteGraph_adj_of_pos hd1] at hadj
        dsimp only [z0] at hadj
        omega
      · exact hadj
    rw [circularCompleteGraph_adj_of_pos hd1] at hadj0 hadj_lo hadj_hi
    dsimp only [z0] at hadj0 hadj_lo hadj_hi
    have hj_lt := (e y).isLt
    omega

/-- Concrete witness for the large-$n$ regime: $\gamma_t(K_{10, 3}) = 2$. -/
theorem totalDominationNumber_circularCompleteGraph_ten_three :
    totalDominationNumber (circularCompleteGraph 10 3) = 2 :=
  totalDominationNumber_circularCompleteGraph_of_ge (by decide) (by decide)

/-- Concrete witness for the intermediate regime: $\gamma_t(K_{9, 3}) = 3$. -/
theorem totalDominationNumber_circularCompleteGraph_nine_three :
    totalDominationNumber (circularCompleteGraph 9 3) = 3 :=
  totalDominationNumber_circularCompleteGraph_of_between (by decide) (by decide) (by decide)

/-- Concrete witness beyond $n = 3d$ in the intermediate regime: $\gamma_t(K_{13, 4}) = 3$. -/
theorem totalDominationNumber_circularCompleteGraph_thirteen_four :
    totalDominationNumber (circularCompleteGraph 13 4) = 3 :=
  totalDominationNumber_circularCompleteGraph_of_between (by decide) (by decide) (by decide)

/-- Counterexample showing $K_{n, 2}$ is not in general isomorphic to the cycle graph $C_n$:
for $n = 6 \ge 2 \cdot 2$, $K_{6, 2}$ is $3$-regular while $C_6$ is $2$-regular. -/
theorem not_circularCompleteGraph_six_two_iso_cycleGraph :
    2 * 2 ≤ 6 ∧ ¬ Nonempty (circularCompleteGraph 6 2 ≃g cycleGraph 6) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨e⟩
  have hdeg : (circularCompleteGraph 6 2).degree 0 = (cycleGraph 6).degree (e 0) :=
    (e.degree_eq 0).symm
  have h0 : (circularCompleteGraph 6 2).degree 0 = 3 := by
    rw [← card_neighborSet_eq_degree]
    have heq : Fintype.card ((circularCompleteGraph 6 2).neighborSet 0) =
        (Finset.univ.filter fun w ↦ (circularCompleteGraph 6 2).Adj 0 w).card := by
      refine (Fintype.card_congr (Equiv.subtypeEquivRight fun w ↦ ?_)).trans
        (Fintype.card_coe (Finset.univ.filter fun w ↦ (circularCompleteGraph 6 2).Adj 0 w))
      simp [mem_neighborSet]
    rw [heq]
    decide
  have h1 : (cycleGraph 6).degree (e 0) = 2 :=
    cycleGraph_degree_three_le (n := 3) (v := e 0)
  omega

/-- Witness showing that in $K_{13, 4}$ ($3d \le n \le 4d - 3$), vertex $6$ is adjacent to both
$0$ and $n - d + 1 = 10$ even though $6 > d + 1 = 5$. -/
theorem circularCompleteGraph_thirteen_four_proof_range_witness :
    (circularCompleteGraph 13 4).Adj 0 6 ∧ (circularCompleteGraph 13 4).Adj 6 10 ∧
      ¬ (6 ≤ 4 + 1) := by
  rw [circularCompleteGraph_adj, circularCompleteGraph_adj]
  decide

end CircularCompleteTheorems

end Papers.arxiv_0810_4667
