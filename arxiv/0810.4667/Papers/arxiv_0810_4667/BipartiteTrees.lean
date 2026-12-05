module

public import PaperLib.Combinatorics.TotalDomination.Basic
public import PaperLib.Combinatorics.SimpleGraph.KonigRay

import PaperLib.Combinatorics.TotalDomination.CockayneBounds
import Mathlib.Tactic.FinCases

/-!
# Section 3: Bipartite Graphs and Trees Achieving $\gamma_t(G) = n - \Delta(G) + 1$

Formalizes Section 3 of Maryam Atapour and Nasrin Soltankhah, *On total dominating sets in graphs*
(`arXiv:0810.4667v1`, `main.tex`), characterizing the bipartite graphs
and trees achieving the Cockayne–Dawes–Hedetniemi upper bound $\gamma_t(G) = n - \Delta(G) + 1$:

- **Theorem 3.4**: a finite bipartite graph $G$ with no isolated vertices satisfies
  $\gamma_t(G) = n - \Delta(G) + 1$ if and only if $G \cong K_{1, t} \cup r K_2$ for some
  $r \ge 0$ (and $t \ge 1$).
- **Corollary 3.1**: a finite tree $T$ on at least two vertices satisfies
  $\gamma_t(T) = n - \Delta(T) + 1$ if and only if $T$ is a star.

## Main declarations

- `Papers.arxiv_0810_4667.starUnionMatchings`: canonical disjoint union
  $K_{1, t} \oplus \bigsqcup_{i < r} K_2$.
- `Papers.arxiv_0810_4667.isBipartite_totalDominationNumber_eq_iff`: Theorem 3.4.
- `Papers.arxiv_0810_4667.isTree_totalDominationNumber_eq_iff`: Corollary 3.1.
- `Papers.arxiv_0810_4667.starUnionMatchings_three_two_witness`,
  `Papers.arxiv_0810_4667.starGraph_fin_four_tree_witness`: concrete intended-domain witnesses.

## Source correspondence

- `main.tex`, Section 3, `arXiv:0810.4667v1`:
  - Theorem 3.4 (lines 255–259): `isBipartite_totalDominationNumber_eq_iff`.
  - Corollary 3.1 (lines 310–313): `isTree_totalDominationNumber_eq_iff`.
-/

public section

namespace Papers.arxiv_0810_4667

open SimpleGraph PaperLib.SimpleGraph

section BipartiteAndTree

variable {V : Type*}

/-- The graph $K_{1, t} \cup r K_2$: disjoint union of the star $K_{1, t}$ on `Fin (t + 1)` and
`r` disjoint copies of $K_2$. -/
@[expose] def starUnionMatchings (t r : ℕ) :
    SimpleGraph (Fin (t + 1) ⊕ Σ _ : Fin r, Fin 2) :=
  starGraph (0 : Fin (t + 1)) ⊕g sigmaGraph fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin 2))

/-- Definitional expansion of `starUnionMatchings`. -/
lemma starUnionMatchings_def (t r : ℕ) :
    starUnionMatchings t r =
      starGraph (0 : Fin (t + 1)) ⊕g sigmaGraph fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin 2)) :=
  rfl

/-- Decidable adjacency instance for `starUnionMatchings t r`. -/
instance instDecidableRelStarUnionMatchingsAdj (t r : ℕ) :
    DecidableRel (starUnionMatchings t r).Adj := fun u v ↦
  match u, v with
  | .inl a, .inl a' => decidable_of_iff (a ≠ a' ∧ (a = 0 ∨ a' = 0))
      (by simp [starUnionMatchings, starGraph_adj])
  | .inl _, .inr _ => isFalse (by simp [starUnionMatchings])
  | .inr _, .inl _ => isFalse (by simp [starUnionMatchings])
  | .inr ⟨i, b⟩, .inr ⟨i', b'⟩ =>
      if hi : i = i' then
        decidable_of_iff (b ≠ b') (by subst hi; simp [starUnionMatchings, sigmaGraph_adj_mk_mk])
      else isFalse (by simp [starUnionMatchings, sigmaGraph_adj_of_fst_ne, hi])

private lemma hasNoIsolatedVertices_starUnionMatchings {t r : ℕ} (ht : 1 ≤ t) :
    (starUnionMatchings t r).HasNoIsolatedVertices := by
  rintro (a | ⟨i, b⟩)
  · by_cases ha : a = 0
    · subst ha
      refine ⟨.inl ⟨1, by omega⟩, ?_⟩
      simp [starUnionMatchings, starGraph_adj, Fin.ext_iff]
    · refine ⟨.inl 0, ?_⟩
      simp [starUnionMatchings, starGraph_adj, ha]
  · refine ⟨.inr ⟨i, if b = 0 then 1 else 0⟩, ?_⟩
    fin_cases b <;> simp [starUnionMatchings]

private lemma one_le_maxDegree_of_hiso {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hiso : H.HasNoIsolatedVertices) :
    1 ≤ H.maxDegree := by
  obtain ⟨v⟩ := ‹Nonempty W›
  obtain ⟨w, hvw⟩ := hiso v
  have hpos : 0 < H.degree v := by
    rw [← card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨w, (mem_neighborFinset H v w).mpr hvw⟩
  exact (Nat.succ_le_of_lt hpos).trans (H.degree_le_maxDegree v)

private lemma iso_hasNoIsolatedVertices_iff {U W : Type*}
    {G : SimpleGraph U} {H : SimpleGraph W} (e : G ≃g H) :
    G.HasNoIsolatedVertices ↔ H.HasNoIsolatedVertices := by
  constructor
  · intro h w
    obtain ⟨u, hu⟩ := h (e.symm w)
    exact ⟨e u, by simpa using e.map_rel_iff.mpr hu⟩
  · intro h u
    obtain ⟨w, hw⟩ := h (e u)
    exact ⟨e.symm w, by simpa using e.symm.map_rel_iff.mpr hw⟩

private lemma iso_isTotalDominatingSet_image {U W : Type*}
    {G : SimpleGraph U} {H : SimpleGraph W} (e : G ≃g H) {S : Set U}
    (hS : IsTotalDominatingSet G S) :
    IsTotalDominatingSet H (e '' S) := by
  intro w
  obtain ⟨u, hu, hadj⟩ := hS (e.symm w)
  exact ⟨e u, Set.mem_image_of_mem e hu, by simpa using e.map_rel_iff.mpr hadj⟩

private lemma iso_totalDominationNumber_eq {U W : Type*} [Fintype U] [Fintype W]
    {G : SimpleGraph U} {H : SimpleGraph W} (e : G ≃g H)
    (hG : G.HasNoIsolatedVertices) :
    totalDominationNumber G = totalDominationNumber H := by
  classical
  have hH : H.HasNoIsolatedVertices := (iso_hasNoIsolatedVertices_iff e).mp hG
  refine le_antisymm ?_ ?_
  · obtain ⟨T, hT, hTcard⟩ := exists_isTotalDominatingSet_card_eq_totalDominationNumber hH
    have himg : IsTotalDominatingSet G ((T.image ⇑e.symm : Finset U) : Set U) := by
      simpa [Finset.coe_image] using iso_isTotalDominatingSet_image e.symm hT
    exact (totalDominationNumber_le_of_isTotalDominatingSet himg).trans
      ((Finset.card_image_le).trans_eq hTcard)
  · obtain ⟨S, hS, hScard⟩ := exists_isTotalDominatingSet_card_eq_totalDominationNumber hG
    have himg : IsTotalDominatingSet H ((S.image ⇑e : Finset W) : Set W) := by
      simpa [Finset.coe_image] using iso_isTotalDominatingSet_image e hS
    exact (totalDominationNumber_le_of_isTotalDominatingSet himg).trans
      ((Finset.card_image_le).trans_eq hScard)

private lemma iso_maxDegree_eq {U W : Type*} [Fintype U] [Fintype W]
    {G : SimpleGraph U} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.maxDegree = H.maxDegree := by
  refine le_antisymm ?_ ?_
  · refine maxDegree_le_of_forall_degree_le _ _ fun u ↦ ?_
    rw [← e.degree_eq u]
    exact H.degree_le_maxDegree (e u)
  · refine maxDegree_le_of_forall_degree_le _ _ fun w ↦ ?_
    rw [← e.symm.degree_eq w]
    exact G.degree_le_maxDegree (e.symm w)

private lemma totalDominationNumber_starUnionMatchings {t r : ℕ} (ht : 1 ≤ t) :
    totalDominationNumber (starUnionMatchings t r) = 2 + 2 * r := by
  have : Nontrivial (Fin (t + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [starUnionMatchings, totalDominationNumber_sum (HasNoIsolatedVertices.starGraph 0)
    (HasNoIsolatedVertices.sigmaGraph fun _ ↦ HasNoIsolatedVertices.top),
    totalDominationNumber_starGraph,
    totalDominationNumber_sigmaGraph (fun _ : Fin r ↦ HasNoIsolatedVertices.top),
    totalDominationNumber_top]
  simp [mul_comm]

private lemma degree_eq_card_filter_adj {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (v : W) [Fintype (G.neighborSet v)] :
    G.degree v = (Finset.univ.filter fun w ↦ G.Adj v w).card := by
  rw [← card_neighborSet_eq_degree]
  refine (Fintype.card_congr (Equiv.subtypeEquivRight fun w ↦ ?_)).trans
    (Fintype.card_coe (Finset.univ.filter fun w ↦ G.Adj v w))
  simp [mem_neighborSet]

private lemma degree_starUnionMatchings_inl_zero (t r : ℕ) :
    (Finset.univ.filter fun w ↦ (starUnionMatchings t r).Adj (.inl 0) w).card = t := by
  have hset : (Finset.univ.filter fun w ↦ (starUnionMatchings t r).Adj (.inl 0) w) =
      (Finset.univ.erase (0 : Fin (t + 1))).image Sum.inl := by
    ext x
    rcases x with a | ⟨i, b⟩
    · rw [Finset.mem_filter]
      simp [starUnionMatchings, starGraph_adj, eq_comm]
    · rw [Finset.mem_filter]
      simp [starUnionMatchings]
  rw [hset, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

private lemma maxDegree_starUnionMatchings {t r : ℕ} (ht : 1 ≤ t) :
    (starUnionMatchings t r).maxDegree = t := by
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_) ?_
  · rw [degree_eq_card_filter_adj]
    rcases v with a | ⟨i, b⟩
    · by_cases ha : a = 0
      · subst ha; exact (degree_starUnionMatchings_inl_zero t r).le
      · have hsub : (Finset.univ.filter fun w ↦ (starUnionMatchings t r).Adj (.inl a) w) ⊆
            {.inl 0} := fun x hx ↦ by
          rw [Finset.mem_filter] at hx
          rcases x with c | ⟨j, d⟩
          · simp only [Finset.mem_univ, true_and,
              starUnionMatchings, sum_adj_inl, starGraph_adj] at hx
            simp [hx.2.resolve_left ha]
          · simp [starUnionMatchings] at hx
        exact (Finset.card_le_card hsub).trans (by simpa using ht)
    · have hsub : (Finset.univ.filter fun w ↦ (starUnionMatchings t r).Adj (.inr ⟨i, b⟩) w) ⊆
          {.inr ⟨i, if b = 0 then 1 else 0⟩} := fun x hx ↦ by
        rw [Finset.mem_filter] at hx
        rcases x with c | ⟨j, d⟩
        · simp [starUnionMatchings] at hx
        · simp only [Finset.mem_univ, true_and,
            starUnionMatchings, sum_adj_inr, sigmaGraph_adj_mk] at hx
          obtain ⟨rfl, hadj⟩ := hx
          fin_cases b <;> fin_cases d <;> simp at hadj ⊢
      exact (Finset.card_le_card hsub).trans (by simpa using ht)
  · have hle := (starUnionMatchings t r).degree_le_maxDegree (.inl 0)
    rwa [degree_eq_card_filter_adj, degree_starUnionMatchings_inl_zero] at hle

private lemma iso_top_fin_two_of_connected_maxDegree_one {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected)
    (hiso : H.HasNoIsolatedVertices) (hmax : H.maxDegree = 1) :
    Nonempty (H ≃g (⊤ : SimpleGraph (Fin 2))) := by
  classical
  have : Nonempty W := hconn.nonempty
  let a : W := Classical.arbitrary W
  obtain ⟨b, hab⟩ := hiso a
  have ha_pos : 0 < H.degree a := by
    rw [← card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨b, (mem_neighborFinset H a b).mpr hab⟩
  have hb_pos : 0 < H.degree b := by
    rw [← card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨a, (mem_neighborFinset H b a).mpr hab.symm⟩
  have ha_deg : H.degree a = 1 :=
    le_antisymm (hmax ▸ H.degree_le_maxDegree a) (Nat.succ_le_of_lt ha_pos)
  have hb_deg : H.degree b = 1 :=
    le_antisymm (hmax ▸ H.degree_le_maxDegree b) (Nat.succ_le_of_lt hb_pos)
  have ha_nbr : ∀ w, H.Adj a w → w = b := fun w haw ↦
    (degree_eq_one_iff_existsUnique_adj.mp ha_deg).unique haw hab
  have hb_nbr : ∀ w, H.Adj b w → w = a := fun w hbw ↦
    (degree_eq_one_iff_existsUnique_adj.mp hb_deg).unique hbw hab.symm
  have hall : ∀ w : W, w = a ∨ w = b := fun w ↦ by
    by_contra hnot
    push Not at hnot
    obtain ⟨p⟩ := hconn a w
    obtain ⟨d, -, hdin, hdout⟩ := p.exists_boundary_dart ({a, b} : Set W)
      (by simp) (by simp [hnot.1, hnot.2])
    rcases (by simpa using hdin : d.fst = a ∨ d.fst = b) with hda | hdb
    · have hadj : H.Adj a d.snd := hda ▸ d.adj
      exact hdout (by simp [ha_nbr d.snd hadj])
    · have hadj : H.Adj b d.snd := hdb ▸ d.adj
      exact hdout (by simp [hb_nbr d.snd hadj])
  let e : W ≃ Fin 2 :=
    { toFun := fun w ↦ if w = a then 0 else 1
      invFun := fun i ↦ if i = 0 then a else b
      left_inv := fun w ↦ by
        rcases hall w with rfl | rfl
        · simp
        · simp [hab.ne']
      right_inv := fun i ↦ by fin_cases i <;> simp [hab.ne'] }
  refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
  rcases hall u with rfl | rfl <;> rcases hall v with rfl | rfl <;>
    simp [e, hab, hab.symm, hab.ne']

private lemma component_degree_eq {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (c : G.ConnectedComponent) [Fintype c] [DecidableRel c.toSimpleGraph.Adj] (u : c) :
    c.toSimpleGraph.degree u = G.degree u.1 := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun ⟨w, hw⟩ ↦ ⟨w.1, hw⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨⟨w, c.mem_supp_of_adj_mem_supp u.2 hw⟩, hw⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma starGraph_iso_fin {W : Type*} [Fintype W] (x : W) {t : ℕ}
    (ht : Fintype.card W = t + 1) :
    Nonempty (starGraph x ≃g starGraph (0 : Fin (t + 1))) := by
  classical
  have hcard_er : (Finset.univ.erase x : Finset W).card = t := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ht]
    omega
  obtain ⟨e_sub⟩ := Nonempty.intro (Finset.equivFinOfCardEq hcard_er)
  let e : W ≃ Fin (t + 1) :=
    { toFun := fun w ↦ if hw : w = x then 0
        else (e_sub ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩⟩).succ
      invFun := fun i ↦ Fin.cases x (fun j ↦ (e_sub.symm j).1) i
      left_inv := fun w ↦ by
        by_cases hw : w = x
        · subst hw; simp
        · simp [hw]
      right_inv := fun i ↦ by
        cases i using Fin.cases with
        | zero => simp
        | succ j =>
          have hmem : (e_sub.symm j).1 ≠ x := (Finset.mem_erase.mp (e_sub.symm j).2).1
          simp [hmem] }
  refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
  have he0 : ∀ w : W, e w = 0 ↔ w = x := fun w ↦ by
    by_cases hw : w = x
    · simp [e, hw]
    · simp [e, hw, Fin.succ_ne_zero]
  simp only [starGraph_adj, ne_eq, e.apply_eq_iff_eq, he0]

/-- A finite bipartite graph $G$ with no isolated vertices satisfies
$\gamma_t(G) = |V(G)| - \Delta(G) + 1$ if and only if $G \cong K_{1, t} \cup r K_2$ for some
$t, r \in \mathbb{N}$. -/
theorem isBipartite_totalDominationNumber_eq_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hbip : G.IsBipartite) (hiso : G.HasNoIsolatedVertices) :
    totalDominationNumber G = Fintype.card V - G.maxDegree + 1 ↔
      ∃ t r : ℕ, Nonempty (G ≃g starUnionMatchings t r) := by
  classical
  constructor
  · intro heq
    cases isEmpty_or_nonempty V
    · simp at heq
    have hmax_pos : 1 ≤ G.maxDegree := one_le_maxDegree_of_hiso hiso
    obtain ⟨x_max, hx_max⟩ := G.exists_maximal_degree_vertex
    let c₀ : G.ConnectedComponent := G.connectedComponentMk x_max
    have hc_hiso : ∀ c : G.ConnectedComponent, c.toSimpleGraph.HasNoIsolatedVertices := by
      intro c ⟨v, hv⟩
      obtain ⟨w, hvw⟩ := hiso v
      exact ⟨⟨w, c.mem_supp_of_adj_mem_supp hv hvw⟩, hvw⟩
    have hc_bip : ∀ c : G.ConnectedComponent, c.toSimpleGraph.IsBipartite :=
      colorable_iff_forall_connectedComponent.mp hbip
    have hc_nonempty : ∀ c : G.ConnectedComponent, Nonempty c :=
      fun c ↦ ⟨⟨c.nonempty_supp.some, c.nonempty_supp.some_mem⟩⟩
    have hc_max_pos : ∀ c : G.ConnectedComponent, 1 ≤ c.toSimpleGraph.maxDegree := fun c ↦ by
      have := hc_nonempty c
      exact one_le_maxDegree_of_hiso (hc_hiso c)
    have hc_max_le : ∀ c : G.ConnectedComponent,
        c.toSimpleGraph.maxDegree ≤ G.maxDegree := fun c ↦ by
      have := hc_nonempty c
      obtain ⟨u, hu⟩ := c.toSimpleGraph.exists_maximal_degree_vertex
      rw [hu, component_degree_eq]
      exact G.degree_le_maxDegree u.1
    have hc0_max : c₀.toSimpleGraph.maxDegree = G.maxDegree := by
      refine le_antisymm (hc_max_le c₀) ?_
      have hx0 : (⟨x_max, rfl⟩ : c₀).1 = x_max := rfl
      have hdeg := component_degree_eq c₀ ⟨x_max, rfl⟩
      rw [hx0, ← hx_max] at hdeg
      exact hdeg ▸ c₀.toSimpleGraph.degree_le_maxDegree ⟨x_max, rfl⟩
    have hcard_sum : Fintype.card V = ∑ c : G.ConnectedComponent, Fintype.card c :=
      Fintype.card_congr G.connectedComponentSigmaIso.toEquiv |>.trans (Fintype.card_sigma)
    have htd_sum : totalDominationNumber G =
        ∑ c : G.ConnectedComponent, totalDominationNumber c.toSimpleGraph := by
      rw [iso_totalDominationNumber_eq G.connectedComponentSigmaIso hiso,
        totalDominationNumber_sigmaGraph hc_hiso]
    have hbound0 : totalDominationNumber c₀.toSimpleGraph ≤ Fintype.card c₀ - G.maxDegree + 1 := by
      rw [← hc0_max]
      exact (hc_hiso c₀).totalDominationNumber_le_card_sub_maxDegree_add_one
    have hbound_other : ∀ c : G.ConnectedComponent,
        totalDominationNumber c.toSimpleGraph ≤ Fintype.card c := fun c ↦ by
      have hA := (hc_hiso c).totalDominationNumber_le_card_sub_maxDegree_add_one
      have h1 := hc_max_pos c
      have hlt : c.toSimpleGraph.maxDegree < Fintype.card c := by
        have := hc_nonempty c
        exact c.toSimpleGraph.maxDegree_lt_card_verts
      omega
    have hc0_lt_card : G.maxDegree < Fintype.card c₀ := by
      have := hc_nonempty c₀
      rw [← hc0_max]
      exact c₀.toSimpleGraph.maxDegree_lt_card_verts
    have hc0_le_V : G.maxDegree ≤ Fintype.card c₀ := hc0_lt_card.le
    rw [htd_sum, hcard_sum] at heq
    have hsum_td : totalDominationNumber c₀.toSimpleGraph +
        ∑ c ∈ Finset.univ.erase c₀, totalDominationNumber c.toSimpleGraph =
        (Fintype.card c₀ - G.maxDegree + 1) +
        ∑ c ∈ Finset.univ.erase c₀, Fintype.card c := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)] at heq
      rw [heq, ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
      omega
    have hsum_le : ∑ c ∈ Finset.univ.erase c₀, totalDominationNumber c.toSimpleGraph ≤
        ∑ c ∈ Finset.univ.erase c₀, Fintype.card c :=
      Finset.sum_le_sum fun c _ ↦ hbound_other c
    have hc0_eq : totalDominationNumber c₀.toSimpleGraph = Fintype.card c₀ - G.maxDegree + 1 := by
      omega
    have hother_eq_sum : ∑ c ∈ Finset.univ.erase c₀, totalDominationNumber c.toSimpleGraph =
        ∑ c ∈ Finset.univ.erase c₀, Fintype.card c := by
      omega
    have hother_eq : ∀ c : G.ConnectedComponent, c ≠ c₀ →
        totalDominationNumber c.toSimpleGraph = Fintype.card c := fun c hc ↦
      (Finset.sum_eq_sum_iff_of_le (fun d _ ↦ hbound_other d)).mp hother_eq_sum c
        (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩)
    have hc0_max_eq : c₀.toSimpleGraph.maxDegree = Fintype.card c₀ - 1 := by
      have hge := c₀.connected_toSimpleGraph.card_sub_one_le_maxDegree_of_totalDominationNumber_eq
        (hc0_max.symm ▸ hc0_eq)
      omega
    have hc0_star : Nonempty (c₀.toSimpleGraph ≃g starGraph (0 : Fin (G.maxDegree + 1))) := by
      have := hc_nonempty c₀
      obtain ⟨x₀, hx₀⟩ := c₀.toSimpleGraph.exists_maximal_degree_vertex
      have hx₀_deg : c₀.toSimpleGraph.degree x₀ = Fintype.card c₀ - 1 := hx₀.symm.trans hc0_max_eq
      have hx₀_univ : c₀.toSimpleGraph.IsUniversal x₀ :=
        (c₀.toSimpleGraph.degree_eq_card_sub_one x₀).mp hx₀_deg
      have hc0_cf : c₀.toSimpleGraph.CliqueFree 3 :=
        cliqueFree_of_chromaticNumber_lt ((hc_bip c₀).chromaticNumber_le.trans_lt (by norm_cast))
      have hc0_eq_star : c₀.toSimpleGraph = starGraph x₀ :=
        eq_starGraph_of_isUniversal_of_cliqueFree_three hx₀_univ hc0_cf
      rw [hc0_eq_star]
      exact starGraph_iso_fin x₀ (by omega)
    have hother_iso : ∀ c : {c : G.ConnectedComponent // c ≠ c₀},
        Nonempty (c.1.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2))) := by
      rintro ⟨c, hc⟩
      have hA := (hc_hiso c).totalDominationNumber_le_card_sub_maxDegree_add_one
      have htd := hother_eq c hc
      have h1 := hc_max_pos c
      have hlt : c.toSimpleGraph.maxDegree < Fintype.card c := by
        have := hc_nonempty c
        exact c.toSimpleGraph.maxDegree_lt_card_verts
      have hmax1 : c.toSimpleGraph.maxDegree = 1 := by omega
      exact iso_top_fin_two_of_connected_maxDegree_one c.connected_toSimpleGraph (hc_hiso c) hmax1
    let Rest := {c : G.ConnectedComponent // c ≠ c₀}
    let r := Fintype.card Rest
    obtain ⟨f₀⟩ := hc0_star
    obtain ⟨eRest⟩ := Nonempty.intro (Fintype.equivFin Rest)
    let eComp : G.ConnectedComponent ≃ Option Rest :=
      { toFun := fun c ↦ if hc : c = c₀ then none else some ⟨c, hc⟩
        invFun := fun o ↦ o.elim c₀ Subtype.val
        left_inv := fun c ↦ by by_cases hc : c = c₀ <;> simp [hc]
        right_inv := fun o ↦ by
          rcases o with _ | ⟨c, hc⟩
          · simp
          · simp [hc] }
    have hiso1 : G ≃g sigmaGraph fun c : G.ConnectedComponent ↦ c.toSimpleGraph :=
      G.connectedComponentSigmaIso
    have hiso2 : (sigmaGraph fun c : G.ConnectedComponent ↦ c.toSimpleGraph) ≃g
        sigmaGraph (fun o : Option Rest ↦ (eComp.symm o).toSimpleGraph) :=
      (sigmaGraphCongrIso eComp.symm fun _ ↦ Iso.refl).symm
    have hiso3 : sigmaGraph (fun o : Option Rest ↦ (eComp.symm o).toSimpleGraph) ≃g
        c₀.toSimpleGraph ⊕g sigmaGraph (fun c : Rest ↦ c.1.toSimpleGraph) :=
      sigmaGraphOptionIso _
    have hiso4 : (c₀.toSimpleGraph ⊕g sigmaGraph fun c : Rest ↦ c.1.toSimpleGraph) ≃g
        starUnionMatchings G.maxDegree r :=
      Iso.sumCongr f₀ (sigmaGraphCongrIso eRest.symm fun i ↦
        (Classical.choice (hother_iso (eRest.symm i))).symm).symm
    exact ⟨G.maxDegree, r, ⟨hiso1.trans (hiso2.trans (hiso3.trans hiso4))⟩⟩
  · rintro ⟨t, r, ⟨e⟩⟩
    have hiso_sm : (starUnionMatchings t r).HasNoIsolatedVertices :=
      (iso_hasNoIsolatedVertices_iff e).mp hiso
    have ht : 1 ≤ t := by
      by_contra! ht0
      have ht_eq0 : t = 0 := by omega
      subst ht_eq0
      obtain ⟨w, hw⟩ := hiso_sm (.inl 0)
      rcases w with a | ⟨i, b⟩
      · simp only [starUnionMatchings, sum_adj_inl, starGraph_adj] at hw
        exact hw.1 (Fin.eq_zero a).symm
      · simp [starUnionMatchings] at hw
    rw [iso_totalDominationNumber_eq e hiso, iso_maxDegree_eq e, Fintype.card_congr e.toEquiv,
      totalDominationNumber_starUnionMatchings ht, maxDegree_starUnionMatchings ht]
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
    omega

/-- A finite tree $T$ on at least two vertices satisfies
$\gamma_t(T) = |V(T)| - \Delta(T) + 1$ if and only if $T$ is a star. -/
theorem isTree_totalDominationNumber_eq_iff [Fintype V] [Nontrivial V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    totalDominationNumber T = Fintype.card V - T.maxDegree + 1 ↔ T.IsStar := by
  constructor
  · intro heq
    have hge := hT.connected.card_sub_one_le_maxDegree_of_totalDominationNumber_eq heq
    have hlt := T.maxDegree_lt_card_verts
    have hmax : T.maxDegree = Fintype.card V - 1 := by omega
    obtain ⟨c, hc⟩ := T.exists_maximal_degree_vertex
    have hdeg : T.degree c = Fintype.card V - 1 := hc.symm.trans hmax
    have huniv : T.IsUniversal c := (T.degree_eq_card_sub_one c).mp hdeg
    exact ⟨hT, c, fun v hv ↦ huniv hv.symm⟩
  · rintro ⟨_, c, hc⟩
    classical
    have huniv : T.IsUniversal c := fun v hv ↦ hc v hv.symm
    have heq_star : T = starGraph c :=
      eq_starGraph_of_isUniversal_of_cliqueFree_three huniv hT.isAcyclic.cliqueFree_three
    have hiso_star : T ≃g starGraph c := ⟨Equiv.refl _, fun {u v} ↦ by simp [heq_star]⟩
    have hdeg : (starGraph c).degree c = Fintype.card V - 1 := degree_starGraph_center
    have hmax : (starGraph c).maxDegree = Fintype.card V - 1 :=
      le_antisymm (Nat.le_sub_one_of_lt (starGraph c).maxDegree_lt_card_verts)
        (hdeg ▸ (starGraph c).degree_le_maxDegree c)
    have hT_hiso : T.HasNoIsolatedVertices := fun v ↦ by
      obtain ⟨w, hvw⟩ := exists_ne v
      obtain ⟨p⟩ := hT.connected v w
      cases p with
      | nil => exact absurd rfl hvw
      | cons hadj _ => exact ⟨_, hadj⟩
    rw [iso_totalDominationNumber_eq hiso_star hT_hiso, iso_maxDegree_eq hiso_star,
      totalDominationNumber_starGraph, hmax]
    have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
    omega

/-- Concrete intended-domain witness for the bipartite characterization: $K_{1,3} \cup 2 K_2$ is
bipartite, has no isolated vertices, and satisfies $\gamma_t = 8 - 3 + 1 = 6$. -/
theorem starUnionMatchings_three_two_witness :
    let G := starUnionMatchings 3 2
    G.IsBipartite ∧ G.HasNoIsolatedVertices ∧
      totalDominationNumber G = Fintype.card (Fin 4 ⊕ Σ _ : Fin 2, Fin 2) - G.maxDegree + 1 := by
  intro G
  have hbip : G.IsBipartite := by
    refine ⟨Coloring.mk (fun v ↦ match v with
      | .inl a => if a = 0 then 0 else 1
      | .inr ⟨_, b⟩ => b) ?_⟩
    rintro (a | ⟨i, b⟩) (a' | ⟨i', b'⟩) hadj
    · simp only [G, starUnionMatchings, sum_adj_inl, starGraph_adj] at hadj
      rcases hadj with ⟨hne, rfl | rfl⟩
      · simp [hne.symm]
      · simp [hne]
    · simp [G, starUnionMatchings] at hadj
    · simp [G, starUnionMatchings] at hadj
    · simp only [G, starUnionMatchings, sum_adj_inr, sigmaGraph_adj_mk] at hadj
      obtain ⟨rfl, htop⟩ := hadj
      exact htop
  have hiso : G.HasNoIsolatedVertices := hasNoIsolatedVertices_starUnionMatchings (by decide)
  have heq : totalDominationNumber G =
      Fintype.card (Fin 4 ⊕ Σ _ : Fin 2, Fin 2) - G.maxDegree + 1 := by
    rw [totalDominationNumber_starUnionMatchings (by decide),
      maxDegree_starUnionMatchings (by decide)]
    decide
  exact ⟨hbip, hiso, heq⟩

/-- Concrete witness for the tree characterization: $K_{1,3}$ is a nontrivial tree attaining
$\gamma_t(K_{1,3}) = 4 - \Delta(K_{1,3}) + 1 = 2$. -/
theorem starGraph_fin_four_tree_witness :
    let T : SimpleGraph (Fin 4) := starGraph 0
    T.IsTree ∧ T.IsStar ∧
      totalDominationNumber T = Fintype.card (Fin 4) - T.maxDegree + 1 := by
  intro T
  have htree : T.IsTree := isTree_starGraph 0
  have heq : totalDominationNumber T = Fintype.card (Fin 4) - T.maxDegree + 1 :=
    starGraph_fin_four_attains_theorem_A.2
  have hstar := (isTree_totalDominationNumber_eq_iff htree).mp heq
  exact ⟨htree, hstar, heq⟩

end BipartiteAndTree

end Papers.arxiv_0810_4667
