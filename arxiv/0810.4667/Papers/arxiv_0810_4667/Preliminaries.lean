module

public import PaperLib.Combinatorics.TotalDomination.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.TotalDomination.CockayneBounds
import PaperLib.Combinatorics.TotalDomination.CyclePath

/-!
# Section 1: Introduction and Preliminaries

Formalizes the introductory definitions, elementary inequalities, Cockayne–Dawes–Hedetniemi
upper bounds, connected rigidity consequences, and exact cycle/path total domination formulas
from Section 1 of Maryam Atapour and Nasrin Soltankhah, *On total dominating sets in graphs*
(`arXiv:0810.4667v1`, `main.tex`).

## Main declarations

- `Papers.arxiv_0810_4667.domination_le_totalDomination`: $\gamma(G) \le \gamma_t(G)$ for
  isolate-free $G$.
- `Papers.arxiv_0810_4667.totalDomination_le_two_mul_domination`:
  $\gamma_t(G) \le 2\gamma(G)$ for isolate-free $G$.
- `Papers.arxiv_0810_4667.theoremA_totalDomination_upper`: Cockayne–Dawes–Hedetniemi
  isolate-free bound $\gamma_t(G) \le n - \Delta(G) + 1$ (Theorem A).
- `Papers.arxiv_0810_4667.theoremB_totalDomination_connected_upper`: Cockayne–Dawes–Hedetniemi
  connected bound $\gamma_t(G) \le n - \Delta(G)$ for $\Delta(G) < n - 1$ (Theorem B).
- `Papers.arxiv_0810_4667.connected_card_sub_one_le_maxDegree_of_totalDominationNumber_eq`:
  repaired rigidity consequence $\Delta(G) \ge n - 1$ for connected graphs with
  $\gamma_t(G) = n - \Delta(G) + 1$.
- `Papers.arxiv_0810_4667.connected_eq_top_of_isRegularOfDegree_totalDomination_eq`: repaired
  consequence that connected $k$-regular graphs achieving $\gamma_t(G) = n - k + 1$ are complete.
- `Papers.arxiv_0810_4667.disconnected_maxDegree_lt_card_sub_one_of_totalDominationNumber_eq`,
  `Papers.arxiv_0810_4667.disconnected_isRegularOfDegree_not_eq_top_of_totalDominationNumber_eq`:
  compiling counterexamples ($K_{1,2} \oplus K_2$ and $2K_2$) showing connectedness is required for
  both Section 1 rigidity claims.
- `Papers.arxiv_0810_4667.totalDomination_cycleGraph_eq_pathGraph`: exact closed form for
  $\gamma_t(C_n)$ and $\gamma_t(P_n)$ for all $n \ge 3$.

## Source correspondence

- `main.tex`, Section 1 (lines 149–182), `arXiv:0810.4667v1`:
  - Lines 149–151: `domination_le_totalDomination`, `totalDomination_le_two_mul_domination`.
  - Theorem A (lines 154–157): `theoremA_totalDomination_upper`.
  - Theorem B (lines 159–162): `theoremB_totalDomination_connected_upper`.
  - Lines 164–170 (rigidity consequences, with `G.Connected` made explicit; see
    `Papers/arxiv_0810_4667/README.md`):
    `connected_card_sub_one_le_maxDegree_of_totalDominationNumber_eq`,
    `connected_eq_top_of_isRegularOfDegree_totalDomination_eq` (with counterexamples
    `disconnected_maxDegree_lt_card_sub_one_of_totalDominationNumber_eq` and
    `disconnected_isRegularOfDegree_not_eq_top_of_totalDominationNumber_eq`).
  - Lines 179–182 (cycles and paths for $n \ge 3$): `totalDomination_cycleGraph_eq_pathGraph`.
-/

public section

namespace Papers.arxiv_0810_4667

open SimpleGraph PaperLib.SimpleGraph

variable {V : Type*}

/-- Every finite graph without isolated vertices satisfies $\gamma(G) \le \gamma_t(G)$. -/
theorem domination_le_totalDomination [Fintype V] {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) : dominationNumber G ≤ totalDominationNumber G :=
  dominationNumber_le_totalDominationNumber hG

/-- Every finite graph without isolated vertices satisfies $\gamma_t(G) \le 2\gamma(G)$. -/
theorem totalDomination_le_two_mul_domination [Fintype V] {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) : totalDominationNumber G ≤ 2 * dominationNumber G :=
  totalDominationNumber_le_two_mul_dominationNumber hG

/-- **Cockayne–Dawes–Hedetniemi isolate-free bound**: if a finite graph $G$ has no isolated
vertices, then $\gamma_t(G) \le |V(G)| - \Delta(G) + 1$. -/
theorem theoremA_totalDomination_upper [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.HasNoIsolatedVertices) : totalDominationNumber G ≤ Fintype.card V - G.maxDegree + 1 :=
  hG.totalDominationNumber_le_card_sub_maxDegree_add_one

/-- **Cockayne–Dawes–Hedetniemi connected bound**: if $G$ is a finite connected graph and
$\Delta(G) < |V(G)| - 1$, then $\gamma_t(G) \le |V(G)| - \Delta(G)$. -/
theorem theoremB_totalDomination_connected_upper [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hlt : G.maxDegree < Fintype.card V - 1) :
    totalDominationNumber G ≤ Fintype.card V - G.maxDegree :=
  hconn.totalDominationNumber_le_card_sub_maxDegree hlt

/-- Every finite connected graph with $\gamma_t(G) = |V(G)| - \Delta(G) + 1$ satisfies
$\Delta(G) \ge |V(G)| - 1$. -/
theorem connected_card_sub_one_le_maxDegree_of_totalDominationNumber_eq [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (heq : totalDominationNumber G = Fintype.card V - G.maxDegree + 1) :
    Fintype.card V - 1 ≤ G.maxDegree :=
  hconn.card_sub_one_le_maxDegree_of_totalDominationNumber_eq heq

/-- If $G$ is finite, connected, $k$-regular, and $\gamma_t(G) = |V(G)| - k + 1$, then
$G = \top$. -/
theorem connected_eq_top_of_isRegularOfDegree_totalDomination_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree k) (heq : totalDominationNumber G = Fintype.card V - k + 1) :
    G = ⊤ :=
  hreg.eq_top_of_totalDominationNumber_eq hconn heq

/-- Counterexample showing connectedness cannot be omitted from the maximum-degree rigidity
consequence: $K_{1,2} \oplus K_2$ has no isolated vertices and satisfies
$\gamma_t(G) = |V(G)| - \Delta(G) + 1$, yet $\Delta(G) = 2 < 4 = |V(G)| - 1$. -/
theorem disconnected_maxDegree_lt_card_sub_one_of_totalDominationNumber_eq :
    let G := starGraph (0 : Fin 3) ⊕g (⊤ : SimpleGraph (Fin 2))
    G.HasNoIsolatedVertices ∧
      totalDominationNumber G = Fintype.card (Fin 3 ⊕ Fin 2) - G.maxDegree + 1 ∧
      G.maxDegree < Fintype.card (Fin 3 ⊕ Fin 2) - 1 :=
  not_card_sub_one_le_maxDegree_of_disconnected

/-- Counterexample showing connectedness cannot be omitted from the $k$-regular rigidity
consequence: $2K_2$ is $1$-regular with no isolated vertices and satisfies
$\gamma_t(2K_2) = 4 = |V(2K_2)| - 1 + 1$, yet $2K_2 \ne K_4$. -/
theorem disconnected_isRegularOfDegree_not_eq_top_of_totalDominationNumber_eq :
    let G := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))
    G.HasNoIsolatedVertices ∧ G.IsRegularOfDegree 1 ∧
      totalDominationNumber G = Fintype.card (Fin 2 ⊕ Fin 2) - 1 + 1 ∧ G ≠ ⊤ := by
  intro G
  have hiso : G.HasNoIsolatedVertices := by
    rintro (a | b)
    · exact ⟨.inl (if a = 0 then 1 else 0), by fin_cases a <;> decide⟩
    · exact ⟨.inr (if b = 0 then 1 else 0), by fin_cases b <;> decide⟩
  have hreg : G.IsRegularOfDegree 1 := by
    intro v
    rw [← card_neighborSet_eq_degree]
    have heq : Fintype.card (G.neighborSet v) =
        (Finset.univ.filter fun w ↦ G.Adj v w).card := by
      refine (Fintype.card_congr (Equiv.subtypeEquivRight fun w ↦ ?_)).trans
        (Fintype.card_coe (Finset.univ.filter fun w ↦ G.Adj v w))
      simp [mem_neighborSet]
    rw [heq]
    rcases v with a | b
    · fin_cases a <;> decide
    · fin_cases b <;> decide
  have htd : totalDominationNumber G = Fintype.card (Fin 2 ⊕ Fin 2) - 1 + 1 := by
    rw [totalDominationNumber_sum HasNoIsolatedVertices.top HasNoIsolatedVertices.top,
      totalDominationNumber_top]
    simp
  have hne : G ≠ ⊤ := by
    intro htop
    have hadj : (⊤ : SimpleGraph (Fin 2 ⊕ Fin 2)).Adj (.inl 0) (.inr 0) := by simp
    rw [← htop] at hadj
    simp [G] at hadj
  exact ⟨hiso, hreg, htd, hne⟩

/-- Cycle and path evaluation: for every $n \ge 3$, $\gamma_t(C_n) = \gamma_t(P_n)$ equals
$n/2$ if $4 \mid n$ and $\lfloor n/2 \rfloor + 1$ otherwise. -/
theorem totalDomination_cycleGraph_eq_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    totalDominationNumber (cycleGraph n) = totalDominationNumber (pathGraph n) ∧
      totalDominationNumber (cycleGraph n) = if n % 4 = 0 then n / 2 else n / 2 + 1 :=
  ⟨(totalDominationNumber_cycleGraph hn).trans (totalDominationNumber_pathGraph (by omega)).symm,
    totalDominationNumber_cycleGraph hn⟩

end Papers.arxiv_0810_4667
