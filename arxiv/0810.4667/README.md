# On Total Dominating Sets in Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maryam Atapour and Nasrin Soltankhah, *On total dominating sets in graphs* (`arXiv:0810.4667v1`), built on `Mathlib`, `TauCeti`, and `PaperLib.Combinatorics.TotalDomination`. All paper declarations live in `namespace Papers.arxiv_0810_4667`.

## Formalization Notes

The following minor statement and proof-step discrepancies were noted when formalizing the compiled source `main.tex` (`arXiv:0810.4667v1`, Maryam Atapour and Nasrin Soltankhah, *On total dominating sets in graphs*). Note that `main.tex` uses an unreset `theorem` counter across sections, so the compiled theorem numbers in Sections 3 and 4 are Theorem 3.4, Theorem 4.5, and Theorem 4.6.

### 1. Connectedness Hypothesis in Section 1 Rigidity Consequences (`main.tex:164-170`)

- **Compiled source (`arXiv:0810.4667v1`, `main.tex:164-170`):** Following Theorems A and B, the text states: *"As a result of the above theorems, if $G$ is a graph with $\gamma_t(G)=n-\Delta(G)+1$, then $\Delta(G)\geq n -1$. Hence, if $G$ is a $k$-- regular graph and $\gamma_t(G)=n-k+1$, then $G$ is $K_n$."*
- **Discrepancy:** Connectedness is assumed in Theorem B (`main.tex:159-162`) but is not repeated in lines 164–170, nor is it a standing assumption of the paper (Theorem A applies to all isolate-free graphs, and Theorem 3.4 explicitly treats disconnected bipartite graphs $K_{1,t} \cup rK_2$). Without connectedness, both statements fail for isolate-free disconnected graphs:
  1. $G = K_{1,2} \oplus K_2$ (`n = 5`, no isolated vertices) satisfies $\gamma_t(G) = 4 = 5 - 2 + 1 = n - \Delta(G) + 1$, yet $\Delta(G) = 2 < 4 = n - 1$.
  2. $G = 2K_2$ (`n = 4`, no isolated vertices) is $1$-regular and satisfies $\gamma_t(G) = 4 = 4 - 1 + 1 = n - k + 1$, yet $G \ne K_4$.
- **Compiling Lean counterexamples:** `Papers.arxiv_0810_4667.disconnected_maxDegree_lt_card_sub_one_of_totalDominationNumber_eq` and `Papers.arxiv_0810_4667.disconnected_isRegularOfDegree_not_eq_top_of_totalDominationNumber_eq` in `Papers/arxiv_0810_4667/Preliminaries.lean` (reusing `SimpleGraph.not_card_sub_one_le_maxDegree_of_disconnected`).
- **Amended statements:** `Papers.arxiv_0810_4667.connected_card_sub_one_le_maxDegree_of_totalDominationNumber_eq` and `Papers.arxiv_0810_4667.connected_eq_top_of_isRegularOfDegree_totalDomination_eq` in `Papers/arxiv_0810_4667/Preliminaries.lean` make the missing `G.Connected` hypothesis explicit.

### 2. Identification of $K_{n, 2}$ in Section 4 (`main.tex:323-325`)

- **Compiled source (`arXiv:0810.4667v1`, `main.tex:323-325`):** *"It is easy to see that $K_{n,1}$ is the complete graph $K_n$ and $K_{n,2}$ is a circle on $n$ vertices, therefore we assume that $d\geq3$."*
- **Discrepancy:** By definition ($d \le |i - j| \le n - d$ for $n \ge 2d$), two distinct vertices in $K_{n,2}$ are non-adjacent precisely when $|i - j| \in \{1, n - 1\}$, so $K_{n,2}$ is the **complement** $\overline{C_n}$ of the $n$-cycle (regular of degree $n - 3$), rather than the cycle $C_n$ itself (the two coincide only at $n = 5$). Neither Theorem 4.5 nor Theorem 4.6 is affected, as both assume $d \ge 3$.
- **Compiling Lean counterexample:** `Papers.arxiv_0810_4667.not_circularCompleteGraph_six_two_iso_cycleGraph` in `Papers/arxiv_0810_4667/CircularComplete.lean` ($n = 6 \ge 2 \cdot 2$, proving `¬ Nonempty (circularCompleteGraph 6 2 ≃g cycleGraph 6)` since $K_{6,2}$ is $3$-regular while $C_6$ is $2$-regular).
- **Exact identity:** `SimpleGraph.circularCompleteGraph_two_eq_compl_cycleGraph` (`PaperLib/Combinatorics/TotalDomination/CircularComplete.lean`) proves `circularCompleteGraph n 2 = (cycleGraph n)ᶜ` for all $n \in \mathbb{N}$.

### 3. Intermediate-Regime Index Bound in the Proof of Theorem 4.6 (`main.tex:372-373`)

- **Compiled source (`arXiv:0810.4667v1`, `main.tex:372-373`):** In the proof of Theorem 4.6 ($3d \le n \le 4d - 3$, $d \ge 3$), from $v_0 v_{n-d+1} \notin E(K_{n,d})$ and $\{v_0, v_j\}$ being a total dominating set, the proof deduces $d \le n - d + 1 - j \le n - d$ and writes *"and so $1 \le j \le d + 1$. Thus $j = d$ or $j = d + 1$."*
- **Discrepancy:** The inequality $d \le n - d + 1 - j$ is equivalent to $j \le n - 2d + 1$ (which can reach $2d - 2$ when $n = 4d - 3$, exceeding $d + 1$ whenever $d \ge 4$ and $n \ge 3d + 1$). The theorem statement $\gamma_t(K_{n, d}) = 3$ itself holds unconditionally: since $n \le 4d - 3$, any $j \in [d, n - 2d + 1]$ still satisfies $j \le 2d - 2$, so $v_j$ fails to dominate $v_{d - 1}$ (as $|j - (d - 1)| \le d - 1 < d$).
- **Compiling Lean witness:** `Papers.arxiv_0810_4667.circularCompleteGraph_thirteen_four_proof_range_witness` in `Papers/arxiv_0810_4667/CircularComplete.lean` exhibits $d = 4$, $n = 13$, $j = 6$, where $v_6$ is adjacent to both $v_0$ and $v_{10} = v_{n-d+1}$ even though $\neg(6 \le d + 1)$.
- **Formalized theorem proof:** `Papers.arxiv_0810_4667.totalDominationNumber_circularCompleteGraph_of_between` in `Papers/arxiv_0810_4667/CircularComplete.lean` proves $\gamma_t(K_{n, d}) = 3$ directly over the full interval $d \le j \le n - 2d + 1$.

## Source & Attribution

- **Title:** On total dominating sets in graphs
- **Authors:** Maryam Atapour, Nasrin Soltankhah
- **Source:** `https://arxiv.org/abs/0810.4667` (`arXiv:0810.4667v1`, arXiv `math.CO`, 2008-10-26)
- **Source License:** Creative Commons Public Domain Dedication and Certification (`https://creativecommons.org/licenses/publicdomain/`)
- **Copyright / Dedication:** Dedicated to the public domain under the Creative Commons Public Domain Dedication and Certification.
- **Disclaimer of Warranties:** The source work and this formalization are provided as-is without warranties of any kind (see `https://creativecommons.org/licenses/publicdomain/`).
- **Modifications / Adaptation Notice:** The Lean 4 modules under `Papers/arxiv_0810_4667/`, `Papers/arxiv_0810_4667.lean`, and `README.md` are an AI-generated formalization adapted from the source preprint, translating its definitions, theorem statements, and proofs into Lean 4. No endorsement by or affiliation with the original authors is implied.

## Mathematical Scope

This formalization covers all definitions, preliminary theorems, main theorems, corollaries, and sharpness witnesses from the compiled preprint `arXiv:0810.4667v1` (`main.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s:

- **Standing formalization conventions:** Total dominating sets and $\gamma_t(G)$ are naturally studied on finite graphs without isolated vertices. For connected graphs and trees in Theorem 2.1 and Corollary 3.1, the standing exclusion of the one-vertex graph $K_1$ (whose vertex is isolated and has $\Delta(K_1) = 0$) is stated explicitly via `[Nontrivial V]`. For the two Section 1 rigidity consequences (following Theorems A and B), connectedness (`G.Connected`) is stated explicitly alongside isolate-freeness (see `## Formalization Notes`). Theorem 2.3 is proved directly in full generality from $g(G) \ge 5$ and $\delta(G) \ge 2$ without needing `G.Connected` (since $g(G) \ge 5$ and $\delta(G) \ge 2$ already ensure $G$ is nonempty and isolate-free).
- **Section 1 (Introduction & Preliminaries):** $\gamma(G) \le \gamma_t(G) \le 2\gamma(G)$, Cockayne–Dawes–Hedetniemi Theorem A ($\gamma_t(G) \le n - \Delta(G) + 1$) and Theorem B ($\gamma_t(G) \le n - \Delta(G)$ for connected graphs with $\Delta(G) < n - 1$), the repaired connected rigidity consequences ($\Delta(G) \ge n - 1$ and $G = K_n$ for connected $k$-regular graphs) together with disconnected counterexamples ($K_{1,2} \oplus K_2$ and $2K_2$), and exact values $\gamma_t(C_n) = \gamma_t(P_n)$ for $n \ge 3$.
- **Section 2 (Other Bounds):**
  - Theorem 2.1: $\gamma_t(G) \ge \lceil n / \Delta(G) \rceil$ for connected graphs on $n \ge 2$ vertices, with sharpness for $K_n$, $C_{4m}$, and $P_{4m}$.
  - Theorem 2.2: $\gamma_t(G) \le \delta(G) + 1$ for graphs with $\mathrm{diam}(G) = 2$, with sharpness for $C_5$.
  - Theorem 2.3: $\gamma_t(G) \le n - \lceil g(G) / 2 \rceil + 1$ for graphs with $g(G) \ge 5$ and $\delta(G) \ge 2$.
- **Section 3 (Bipartite Graphs and Trees Achieving $\gamma_t(G) = n - \Delta(G) + 1$):**
  - Theorem 3.4: A finite isolate-free bipartite graph satisfies $\gamma_t(G) = n - \Delta(G) + 1$ if and only if $G \cong K_{1,t} \cup r K_2$ for some $t, r \in \mathbb{N}$ ($t \ge 1$).
  - Corollary 3.1: A finite tree on $n \ge 2$ vertices satisfies $\gamma_t(T) = n - \Delta(T) + 1$ if and only if $T$ is a star.
- **Section 4 (Circular Complete Graphs):**
  - Definition of $K_{n, d}$ on $\{0, \dots, n - 1\}$ with adjacency $d \le |i - j| \le n - d$, along with $K_{n, 1} = K_n$ and $K_{n, 2} = \overline{C_n}$.
  - Theorem 4.5: $\gamma_t(K_{n, d}) = 2$ for $d \ge 3$ and $n \ge 4d - 2$.
  - Theorem 4.6: $\gamma_t(K_{n, d}) = 3$ for $d \ge 3$ and $3d \le n \le 4d - 3$.

## Module Mapping

| Source section | Lean module | Key declarations (in `Papers.arxiv_0810_4667`) |
|:--- |:--- |:--- |
| Section 1 | `Papers/arxiv_0810_4667/Preliminaries.lean` | `theoremA_totalDomination_upper`, `theoremB_totalDomination_connected_upper`, `connected_card_sub_one_le_maxDegree_of_totalDominationNumber_eq`, `connected_eq_top_of_isRegularOfDegree_totalDomination_eq`, `totalDomination_cycleGraph_eq_pathGraph` |
| Section 2 | `Papers/arxiv_0810_4667/OtherBounds.lean` | `ceil_card_div_maxDegree_le_totalDominationNumber`, `totalDominationNumber_le_minDegree_add_one_of_diam_eq_two`, `totalDominationNumber_le_card_sub_ceil_girth_add_one` |
| Section 3 | `Papers/arxiv_0810_4667/BipartiteTrees.lean` | `starUnionMatchings`, `isBipartite_totalDominationNumber_eq_iff`, `isTree_totalDominationNumber_eq_iff` |
| Section 4 | `Papers/arxiv_0810_4667/CircularComplete.lean` | `totalDominationNumber_circularCompleteGraph_of_ge`, `totalDominationNumber_circularCompleteGraph_of_between`, `not_circularCompleteGraph_six_two_iso_cycleGraph` |
| Umbrella | `Papers/arxiv_0810_4667.lean` | Re-exports all four paper modules |
