module

public import PaperLib.Combinatorics.TotalDomination.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.TotalDomination.CockayneBounds
import PaperLib.Combinatorics.TotalDomination.CyclePath
import Mathlib.Tactic.FinCases

/-!
# Section 2: Lower and Upper Bounds for the Total Domination Number

Formalizes Section 2 of Maryam Atapour and Nasrin Soltankhah, *On total dominating sets in graphs*
(`arXiv:0810.4667v1`, `main.tex`), establishing three bounds for
$\gamma_t(G)$ together with all sharpness witnesses from the paper:

- **Theorem 2.1**: $\gamma_t(G) \ge \lceil n / \Delta(G) \rceil$ for every connected graph $G$ on
  $n \ge 2$ vertices, sharp for $K_n$, $C_{4m}$, and $P_{4m}$.
- **Theorem 2.2**: $\gamma_t(G) \le \delta(G) + 1$ for every graph $G$ with $\mathrm{diam}(G) = 2$,
  sharp for $C_5$.
- **Theorem 2.3**: $\gamma_t(G) \le n - \lceil g(G) / 2 \rceil + 1$ for graphs with girth
  $g(G) \ge 5$ and $\delta(G) \ge 2$ (proved in full generality without requiring connectedness).

## Main declarations

- `Papers.arxiv_0810_4667.ceil_card_div_maxDegree_le_totalDominationNumber`: Theorem 2.1.
- `Papers.arxiv_0810_4667.top_attains_ceil_card_div_maxDegree`,
  `Papers.arxiv_0810_4667.cycleGraph_four_mul_attains_ceil_card_div_maxDegree`,
  `Papers.arxiv_0810_4667.pathGraph_four_mul_attains_ceil_card_div_maxDegree`: sharpness of
  Theorem 2.1.
- `Papers.arxiv_0810_4667.totalDominationNumber_le_minDegree_add_one_of_diam_eq_two`:
  Theorem 2.2.
- `Papers.arxiv_0810_4667.cycleGraph_five_attains_minDegree_add_one`: sharpness of Theorem 2.2
  on $C_5$.
- `Papers.arxiv_0810_4667.totalDominationNumber_le_card_sub_ceil_girth_add_one`: Theorem 2.3.

## Source correspondence

- `main.tex`, Section 2, `arXiv:0810.4667v1`:
  - Theorem 2.1 (lines 191–194): `ceil_card_div_maxDegree_le_totalDominationNumber`.
  - Sharpness remark (lines 204–206): `top_attains_ceil_card_div_maxDegree`,
    `cycleGraph_four_mul_attains_ceil_card_div_maxDegree`,
    `pathGraph_four_mul_attains_ceil_card_div_maxDegree`.
  - Theorem 2.2 (lines 209–212): `totalDominationNumber_le_minDegree_add_one_of_diam_eq_two`.
  - Sharpness remark (lines 221–223): `cycleGraph_five_attains_minDegree_add_one`.
  - Theorem 2.3 (lines 227–231): `totalDominationNumber_le_card_sub_ceil_girth_add_one`.
-/

public section

namespace Papers.arxiv_0810_4667

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Degree Lower Bound (Theorem 2.1) -/

section Theorem21

variable {V : Type*}

/-- Every finite connected graph $G$ on at least two vertices satisfies
$\gamma_t(G) \ge \lceil |V(G)| / \Delta(G) \rceil$. -/
theorem ceil_card_div_maxDegree_le_totalDominationNumber [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    Nat.ceil ((Fintype.card V : ℝ) / G.maxDegree) ≤ totalDominationNumber G := by
  classical
  have hiso : G.HasNoIsolatedVertices := HasNoIsolatedVertices.connected hconn
  have hmax_pos : 0 < G.maxDegree := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    obtain ⟨w, hvw⟩ := hiso v
    have hpos : 0 < G.degree v := by
      rw [← card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨w, (mem_neighborFinset G v w).mpr hvw⟩
    exact hpos.trans_le (G.degree_le_maxDegree v)
  obtain ⟨S, hS, hcard⟩ := exists_isTotalDominatingSet_card_eq_totalDominationNumber hiso
  have huniv : (Finset.univ : Finset V) ⊆ S.biUnion (fun u ↦ G.neighborFinset u) := by
    intro v _
    obtain ⟨u, hu, hadj⟩ := hS v
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_coe.mp hu, (mem_neighborFinset G u v).mpr hadj.symm⟩
  have hmul : Fintype.card V ≤ S.card * G.maxDegree := by
    calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
      _ ≤ (S.biUnion (fun u ↦ G.neighborFinset u)).card := Finset.card_le_card huniv
      _ ≤ ∑ u ∈ S, (G.neighborFinset u).card := Finset.card_biUnion_le
      _ = ∑ u ∈ S, G.degree u := by simp [card_neighborFinset_eq_degree]
      _ ≤ ∑ _u ∈ S, G.maxDegree := Finset.sum_le_sum fun u _ ↦ G.degree_le_maxDegree u
      _ = S.card * G.maxDegree := by simp
  have hreal : (Fintype.card V : ℝ) / (G.maxDegree : ℝ) ≤ (S.card : ℝ) := by
    rw [div_le_iff₀ (by exact_mod_cast hmax_pos)]
    exact_mod_cast hmul
  exact (Nat.ceil_le.mpr hreal).trans_eq hcard

/-- Sharpness of the degree lower bound for complete graphs $K_n$ ($n \ge 2$). -/
theorem top_attains_ceil_card_div_maxDegree [Fintype V] [DecidableEq V] [Nontrivial V] :
    totalDominationNumber (⊤ : SimpleGraph V) =
      Nat.ceil ((Fintype.card V : ℝ) / (⊤ : SimpleGraph V).maxDegree) := by
  have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hmax : (⊤ : SimpleGraph V).maxDegree = Fintype.card V - 1 := maxDegree_top
  rw [totalDominationNumber_top, hmax]
  symm
  rw [Nat.ceil_eq_iff (by omega)]
  have hn : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard2
  have hden : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hden]
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
  refine ⟨?_, ?_⟩
  · norm_num
    rw [lt_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos]
    norm_num
    linarith

private lemma cycleGraph_four_mul_degree {m : ℕ} (hm : 1 ≤ m) (v : Fin (4 * m)) :
    (cycleGraph (4 * m)).degree v = 2 := by
  obtain ⟨k, hk⟩ : ∃ k, 4 * m = k + 3 := ⟨4 * m - 3, by omega⟩
  have aux : ∀ {n} (hn : n = k + 3) (w : Fin n), (cycleGraph n).degree w = 2 := by
    rintro _ rfl w
    exact cycleGraph_degree_three_le
  exact aux hk v

/-- Sharpness of the degree lower bound for cycle graphs $C_{4m}$ ($m \ge 1$). -/
theorem cycleGraph_four_mul_attains_ceil_card_div_maxDegree {m : ℕ} (hm : 1 ≤ m) :
    totalDominationNumber (cycleGraph (4 * m)) =
      Nat.ceil ((Fintype.card (Fin (4 * m)) : ℝ) / (cycleGraph (4 * m)).maxDegree) := by
  have hreg : (cycleGraph (4 * m)).IsRegularOfDegree 2 := cycleGraph_four_mul_degree hm
  have hmax : (cycleGraph (4 * m)).maxDegree = 2 := by
    have : Nonempty (Fin (4 * m)) := ⟨⟨0, by omega⟩⟩
    exact hreg.maxDegree_eq
  rw [totalDominationNumber_cycleGraph_four_mul hm, hmax, Fintype.card_fin]
  have hdiv : ((4 * m : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := by
    push_cast; ring
  rw [hdiv, Nat.ceil_natCast]

/-- Sharpness of the degree lower bound for path graphs $P_{4m}$ ($m \ge 1$). -/
theorem pathGraph_four_mul_attains_ceil_card_div_maxDegree {m : ℕ} (hm : 1 ≤ m) :
    totalDominationNumber (pathGraph (4 * m)) =
      Nat.ceil ((Fintype.card (Fin (4 * m)) : ℝ) / (pathGraph (4 * m)).maxDegree) := by
  have hle2 : (pathGraph (4 * m)).maxDegree ≤ 2 := by
    refine maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
    have hle_cyc := degree_le_of_le (pathGraph_le_cycleGraph (n := 4 * m)) (v := v)
    exact hle_cyc.trans_eq (cycleGraph_four_mul_degree hm v)
  have hv1 : (pathGraph (4 * m)).degree ⟨1, by omega⟩ = 2 := by
    rw [← card_neighborFinset_eq_degree]
    have hset : (pathGraph (4 * m)).neighborFinset ⟨1, by omega⟩ =
        {⟨0, by omega⟩, ⟨2, by omega⟩} := by
      ext x
      simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff]
      omega
    rw [hset, Finset.card_pair (by simp [Fin.ext_iff])]
  have hge2 : 2 ≤ (pathGraph (4 * m)).maxDegree :=
    hv1 ▸ (pathGraph (4 * m)).degree_le_maxDegree ⟨1, by omega⟩
  have hmax : (pathGraph (4 * m)).maxDegree = 2 := le_antisymm hle2 hge2
  rw [totalDominationNumber_pathGraph_four_mul hm, hmax, Fintype.card_fin]
  have hdiv : ((4 * m : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := by
    push_cast; ring
  rw [hdiv, Nat.ceil_natCast]

end Theorem21

/-! ### 2. Diameter-2 Upper Bound (Theorem 2.2) -/

section Theorem22

variable {V : Type*}

/-- If $G$ is a finite simple graph with $\mathrm{diam}(G) = 2$, then
$\gamma_t(G) \le \delta(G) + 1$. -/
theorem totalDominationNumber_le_minDegree_add_one_of_diam_eq_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdiam : G.diam = 2) :
    totalDominationNumber G ≤ G.minDegree + 1 := by
  classical
  have hne0 : G.diam ≠ 0 := by omega
  have hediam_top : G.ediam ≠ ⊤ := ediam_ne_top_of_diam_ne_zero hne0
  have : Nontrivial V := nontrivial_of_diam_ne_zero hne0
  have hconn : G.Connected := connected_of_ediam_ne_top hediam_top
  have hiso : G.HasNoIsolatedVertices := HasNoIsolatedVertices.connected hconn
  have hediam2 : G.ediam = 2 := by
    have := natCast_diam_eq_ediam_iff.mpr hediam_top
    rw [hdiam] at this
    exact this.symm
  obtain ⟨x, hx⟩ := G.exists_minimal_degree_vertex
  let S : Finset V := insert x (G.neighborFinset x)
  have hS : IsTotalDominatingSet G (S : Set V) := by
    intro v
    by_cases hvx : v = x
    · subst hvx
      obtain ⟨y, hy⟩ := hiso v
      exact ⟨y, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        ((mem_neighborFinset G v y).mpr hy)), hy⟩
    · by_cases hadj : G.Adj v x
      · exact ⟨x, Finset.mem_coe.mpr (Finset.mem_insert_self x _), hadj⟩
      · have hle : G.edist x v ≤ 2 := hediam2 ▸ edist_le_ediam
        have hne_zero : G.edist x v ≠ 0 := (edist_pos_of_ne (Ne.symm hvx)).ne'
        have hne_one : G.edist x v ≠ 1 := by
          rw [ne_eq, edist_eq_one_iff_adj]
          exact fun h ↦ hadj h.symm
        have heq2 : G.edist x v = 2 := by
          rcases ENat.le_natCast_iff.mp (hle : G.edist x v ≤ ((2 : ℕ) : ℕ∞)) with ⟨k, hk, hkle⟩
          have hk2 : k = 2 := by
            by_contra hne2
            have h01 : k = 0 ∨ k = 1 := by
              have : k < 2 := lt_of_le_of_ne hkle hne2
              omega
            rcases h01 with rfl | rfl
            · exact hne_zero (by simpa using hk)
            · exact hne_one (by simpa using hk)
          simpa [hk2] using hk
        obtain ⟨w, hw⟩ := (edist_eq_two_iff.mp heq2).2.2
        rw [mem_commonNeighbors] at hw
        exact ⟨w, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          ((mem_neighborFinset G x w).mpr hw.1)), hw.2⟩
  have hcard : S.card = G.minDegree + 1 := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
      card_neighborFinset_eq_degree, ← hx]
  exact (totalDominationNumber_le_of_isTotalDominatingSet hS).trans_eq hcard

/-- Sharpness of the diameter-2 upper bound on $C_5$: $\mathrm{diam}(C_5) = 2$,
$\delta(C_5) = 2$, and $\gamma_t(C_5) = \delta(C_5) + 1 = 3$. -/
theorem cycleGraph_five_attains_minDegree_add_one :
    (cycleGraph 5).diam = 2 ∧ (cycleGraph 5).minDegree = 2 ∧
      totalDominationNumber (cycleGraph 5) = (cycleGraph 5).minDegree + 1 := by
  have hreg : (cycleGraph 5).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  have hmin : (cycleGraph 5).minDegree = 2 := hreg.minDegree_eq
  have hediam_le : (cycleGraph 5).ediam ≤ 2 := by
    refine ediam_le_of_edist_le fun u v ↦ ?_
    have hadj : ∀ a b : Fin 5, (cycleGraph 5).edist a b ≤ 2 := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp
      · by_cases ha : (cycleGraph 5).Adj a b
        · exact (edist_eq_one_iff_adj.mpr ha).le.trans (by norm_num)
        · have hcomm : ((cycleGraph 5).commonNeighbors a b).Nonempty := by
            fin_cases a <;> fin_cases b <;>
              first | exact absurd rfl hab | exact absurd (by decide) ha |
                exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ |
                exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩
          exact (edist_eq_two_iff.mpr ⟨hab, ha, hcomm⟩).le
    exact hadj u v
  have hdiam_ne0 : (cycleGraph 5).diam ≠ 0 := by
    rw [← connected_iff_diam_ne_zero]
    exact connected_cycleGraph_add_one
  have hdiam_ne1 : (cycleGraph 5).diam ≠ 1 := by
    rw [ne_eq, diam_eq_one]
    intro htop
    have hadj : (⊤ : SimpleGraph (Fin 5)).Adj 0 2 := by simp
    rw [← htop] at hadj
    exact absurd hadj (by decide)
  have hdiam_le : (cycleGraph 5).diam ≤ 2 := by
    have hed := natCast_diam_eq_ediam_iff.mpr
      ((connected_iff_ediam_ne_top).mp (connected_cycleGraph_add_one (n := 4)))
    have hcoe : ((cycleGraph 5).diam : ℕ∞) ≤ 2 := hed ▸ hediam_le
    exact_mod_cast hcoe
  have hdiam : (cycleGraph 5).diam = 2 := by omega
  exact ⟨hdiam, hmin, by simp [totalDominationNumber_cycleGraph_five, hmin]⟩

end Theorem22

/-! ### 3. Girth Upper Bound (Theorem 2.3) -/

section Theorem23

variable {V : Type*}

private lemma ceil_nat_div_two_eq (g : ℕ) : Nat.ceil ((g : ℝ) / 2) = g - g / 2 := by
  have heq : g - g / 2 = (g + 1) / 2 := by omega
  rw [heq]
  by_cases hg : g = 0
  · subst hg; simp
  · rw [Nat.ceil_eq_iff (by omega)]
    have hle : (((g + 1) / 2 - 1 : ℕ) : ℝ) < (g : ℝ) / 2 := by
      have : 2 * ((g + 1) / 2 - 1) < g := by omega
      have hreal : (2 : ℝ) * (((g + 1) / 2 - 1 : ℕ) : ℝ) < (g : ℝ) := by exact_mod_cast this
      linarith
    have hge : (g : ℝ) / 2 ≤ (((g + 1) / 2 : ℕ) : ℝ) := by
      have : g ≤ 2 * ((g + 1) / 2) := by omega
      have hreal : (g : ℝ) ≤ (2 : ℝ) * (((g + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    exact ⟨hle, hge⟩

/-- If $G$ is a finite simple graph with girth $g(G) \ge 5$ and $\delta(G) \ge 2$, then
$\gamma_t(G) \le |V(G)| - \lceil g(G) / 2 \rceil + 1$. Connectedness is not required. -/
theorem totalDominationNumber_le_card_sub_ceil_girth_add_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hgirth : 5 ≤ G.girth) (hmin : 2 ≤ G.minDegree) :
    totalDominationNumber G ≤ Fintype.card V - Nat.ceil ((G.girth : ℝ) / 2) + 1 := by
  classical
  have hg0 : G.girth ≠ 0 := by omega
  have hnot_acyc : ¬ G.IsAcyclic := girth_eq_zero.not.mp hg0
  obtain ⟨a, c, hc, hlen⟩ := exists_girth_eq_length.mpr hnot_acyc
  let Cfin : Finset V := c.support.toFinset
  have hc_len3 : 3 ≤ c.length := hc.three_le_length
  have ha_tail : a ∈ c.support.tail := c.end_mem_tail_support hc.not_nil
  have hC_eq_tail : Cfin = c.support.tail.toFinset := by
    ext x
    simp only [Cfin, List.mem_toFinset, c.mem_support_iff]
    exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ ha_tail) id, Or.inr⟩
  have hC_card : Cfin.card = c.length := by
    rw [hC_eq_tail, List.toFinset_card_of_nodup hc.support_nodup, List.length_tail,
      c.length_support, Nat.add_sub_cancel]
  have hC_le : c.length ≤ Fintype.card V := hC_card ▸ Finset.card_le_univ Cfin
  let f : Fin c.length → V := fun i ↦ c.getVert i.val
  have hf_mem : ∀ i : Fin c.length, f i ∈ Cfin := fun i ↦
    List.mem_toFinset.mpr (c.getVert_mem_support i.val)
  have hf_adj : ∀ {i j : Fin c.length}, (cycleGraph c.length).Adj i j → G.Adj (f i) (f j) := by
    have step : ∀ {i j : Fin c.length}, (j - i).val = 1 → G.Adj (f i) (f j) := by
      intro i j hsub
      rcases Nat.lt_or_ge j.val i.val with hij | hij
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hij)] at hsub
        have hi : i.val = c.length - 1 := by omega
        have hj : j.val = 0 := by omega
        simp only [f, hi, hj, Walk.getVert_zero]
        exact c.adj_penultimate hc.not_nil
      · rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr hij)] at hsub
        have hj : j.val = i.val + 1 := by omega
        simpa [f, hj] using c.adj_getVert_succ (by omega : i.val < c.length)
    intro i j hadj
    exact (cycleGraph_adj'.mp hadj).elim (fun h ↦ (step h).symm) step
  obtain ⟨S_C, hS_C, hS_C_card⟩ :=
    exists_isTotalDominatingSet_card_eq_totalDominationNumber
      (hasNoIsolatedVertices_cycleGraph (by omega : 2 ≤ c.length))
  let S₁ : Finset V := S_C.image f
  have hS₁_sub : S₁ ⊆ Cfin := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hf_mem i
  have hS₁_card : S₁.card ≤ c.length / 2 + 1 :=
    (Finset.card_image_le).trans
      ((hS_C_card ▸ totalDominationNumber_cycleGraph_le hc_len3) : S_C.card ≤ c.length / 2 + 1)
  have hS₁_dom : ∀ v ∈ Cfin, ∃ u ∈ S₁, G.Adj v u := by
    intro v hv
    obtain ⟨k, hkv, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hv)
    let i : Fin c.length := if hk : k < c.length then ⟨k, hk⟩ else ⟨0, by omega⟩
    have hi_eq : f i = v := by
      by_cases hk : k < c.length
      · simp [i, f, hk, hkv]
      · have hkc : k = c.length := by omega
        subst hkc
        simp only [i, hk, ↓reduceDIte, f, Walk.getVert_zero]
        simpa [Walk.getVert_length] using hkv
    obtain ⟨j, hj, hadj⟩ := hS_C i
    exact ⟨f j, Finset.mem_image_of_mem f (Finset.mem_coe.mp hj), hi_eq ▸ hf_adj hadj⟩
  have h_nbr_le_one : ∀ v : V, v ∉ Cfin → (G.neighborFinset v ∩ Cfin).card ≤ 1 := by
    intro v hvC
    by_contra! hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
    rw [Finset.mem_inter, mem_neighborFinset] at hx hy
    have hx_supp : x ∈ c.support := List.mem_toFinset.mp hx.2
    have hy_supp : y ∈ c.support := List.mem_toFinset.mp hy.2
    let c₁ := c.rotate x hx_supp
    have hc₁ : c₁.IsCycle := hc.rotate hx_supp
    have hv_c₁ : v ∉ c₁.support := fun h ↦ hvC (List.mem_toFinset.mpr
      ((c.mem_support_rotate_iff x hx_supp).mp h))
    have hy_c₁ : y ∈ c₁.support := (c.mem_support_rotate_iff x hx_supp).mpr hy_supp
    let p := c₁.takeUntil y hy_c₁
    let q := c₁.dropUntil y hy_c₁
    have hp_path : p.IsPath := hc₁.isPath_takeUntil hy_c₁
    have hp_not_nil : ¬ p.Nil := Walk.not_nil_of_ne hxy
    have hspec : p.append q = c₁ := c₁.take_spec hy_c₁
    have hq_path : q.IsPath := (hspec ▸ hc₁).isPath_of_append_right hp_not_nil
    have hq_not_nil : ¬ q.Nil := Walk.not_nil_of_ne hxy.symm
    have hp_pos : 1 ≤ p.length := Walk.not_nil_iff_lt_length.mp hp_not_nil
    have hq_pos : 1 ≤ q.length := Walk.not_nil_iff_lt_length.mp hq_not_nil
    have hv_p : v ∉ p.support := fun h ↦ hv_c₁ (c₁.support_takeUntil_subset_support hy_c₁ h)
    have hv_q : v ∉ q.support := fun h ↦ hv_c₁ (c₁.support_dropUntil_subset_support hy_c₁ h)
    let w₁ : G.Walk v v := Walk.cons hx.1 (p.concat hy.1.symm)
    have hw₁_cyc : w₁.IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨?_, by simp [w₁]; omega⟩
      simpa [w₁] using hp_path.concat hv_p hy.1.symm
    let w₂ : G.Walk v v := Walk.cons hy.1 (q.concat hx.1.symm)
    have hw₂_cyc : w₂.IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨?_, by simp [w₂]; omega⟩
      simpa [w₂] using hq_path.concat hv_q hx.1.symm
    have hg1 : G.girth ≤ p.length + 2 := by simpa [w₁] using hw₁_cyc.girth_le_length
    have hg2 : G.girth ≤ q.length + 2 := by simpa [w₂] using hw₂_cyc.girth_le_length
    have hsum_len : p.length + q.length = c.length := by
      rw [← Walk.length_append, hspec, c.length_rotate]
    omega
  let S : Finset V := S₁ ∪ Cfinᶜ
  have hS_dom : IsTotalDominatingSet G (S : Set V) := by
    intro v
    by_cases hv : v ∈ Cfin
    · obtain ⟨u, hu, hadj⟩ := hS₁_dom v hv
      exact ⟨u, Finset.mem_coe.mpr (Finset.mem_union_left _ hu), hadj⟩
    · have hle1 := h_nbr_le_one v hv
      have hdeg2 : 2 ≤ (G.neighborFinset v).card := by
        rw [card_neighborFinset_eq_degree]
        exact hmin.trans (G.minDegree_le_degree v)
      have hsdiff_ne : (G.neighborFinset v \ Cfin).Nonempty := by
        rw [← Finset.card_pos]
        have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset v) Cfin
        omega
      obtain ⟨w, hw⟩ := hsdiff_ne
      rw [Finset.mem_sdiff, mem_neighborFinset] at hw
      exact ⟨w, Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_compl.mpr hw.2)), hw.1⟩
  have hS_card : S.card ≤ Fintype.card V - Nat.ceil ((G.girth : ℝ) / 2) + 1 := by
    have h1 : S.card ≤ S₁.card + Cfinᶜ.card := Finset.card_union_le _ _
    have h2 : Cfinᶜ.card = Fintype.card V - c.length := by
      rw [Finset.card_compl, hC_card]
    rw [ceil_nat_div_two_eq, hlen]
    omega
  exact (totalDominationNumber_le_of_isTotalDominatingSet hS_dom).trans hS_card

end Theorem23

end Papers.arxiv_0810_4667
