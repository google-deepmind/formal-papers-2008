module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Ren, Ni Cao, "Finding Short Cycles in
   an Embedded Graph in Polynomial Time", arXiv:0807.1620, https://arxiv.org/abs/0807.1620.
   Original paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0807_1620.DetourPaths

import Mathlib.Data.Finset.SymmDiff

/-!
# Walk Prefix Comparison, BFS Tree Branching, and Fundamental-Cycle XOR

This module develops walk prefix/subwalk splitting and BFS spanning-tree branching lemmas for
Ren and Cao (`arXiv:0807.1620`, Section 2):

1. **Prefix comparison (`walk_prefix_subwalk_split`)**: comparing a detour subwalk `Q` against
   a common tree prefix `P₀` meeting `cycleVerts γ` only at `x`.
2. **Tree branching & chord XOR (`tree_branched_vertex_split`, `isBfsTree_uniquePath_mapLe_length`,
   `edges_fundamentalSimpleCycle_symmDiff`)**: splitting two root-to-vertex tree paths at their
   branched vertex $\alpha$ and expressing fundamental-cycle edges via symmetric differences.

## Source correspondence

`main.tex` (`arXiv:0807.1620`, Section 2):
* Branched vertex $\alpha$ between $P_1, P_2$ in a BFS tree $T_x$ (following Lemma 2).
* Symmetric difference characterization of fundamental cycles.
-/

public section

namespace Papers.arxiv_0807_1620

open SimpleGraph
open scoped symmDiff

/-! ### 1. Walk Prefix/Subwalk Comparison -/

section PrefixComparison

variable {V : Type*}

private lemma walk_append_eq_of_length_eq {G : SimpleGraph V} :
    ∀ {x α y : V} (p₁ p₂ : G.Walk x α) (q₁ q₂ : G.Walk α y),
      p₁.append q₁ = p₂.append q₂ → p₁.length = p₂.length → p₁ = p₂ ∧ q₁ = q₂
  | _, _, _, .nil, .nil, _, _, h, _ => ⟨rfl, h⟩
  | _, _, _, .nil, .cons _ _, _, _, _, hlen => by simp at hlen
  | _, _, _, .cons _ _, .nil, _, _, _, hlen => by simp at hlen
  | _, _, _, .cons hadj₁ r₁, .cons hadj₂ r₂, q₁, q₂, h, hlen => by
    rw [Walk.cons_append, Walk.cons_append, Walk.cons.injEq] at h
    rcases h with ⟨rfl, hrest⟩
    simp only [heq_eq_eq] at hrest
    simp only [Walk.length_cons, Nat.add_right_cancel_iff] at hlen
    obtain ⟨rfl, rfl⟩ := walk_append_eq_of_length_eq r₁ r₂ q₁ q₂ hrest hlen
    exact ⟨rfl, rfl⟩

private lemma getVert_append_of_le {G : SimpleGraph V} {x a y : V} (p : G.Walk x a)
    (q : G.Walk a y) {i : ℕ} (hi : i ≤ p.length) :
    (p.append q).getVert i = p.getVert i := by
  rw [Walk.getVert_append]
  split_ifs with hlt
  · rfl
  · have heq : i = p.length := by omega
    subst heq
    simp [Walk.getVert_length, Walk.getVert_zero]

/-- Prefix comparison for a path `P = P₀.append P_tail` (where `P₀` meets `cycleVerts γ` only at
`x`) and a subwalk decomposition `P = P_pre.append (Q.append P_suf)` between vertices
`a ≠ b ∈ cycleVerts γ`: either `Q` lies entirely inside `P_tail` (`P_tail = R.append (Q.append
P_suf)`), or `P_pre = .nil` (`a = x`) and `P₀` is a non-nil strict prefix of `Q`
(`Q = P₀.append Q_tail`, `P_tail = Q_tail.append P_suf`). -/
theorem walk_prefix_subwalk_split {G : SimpleGraph V} {γ : SimpleCycle G}
    {x α a b y : V} {P : G.Walk x y} (hP : P.IsPath)
    {P₀ : G.Walk x α} {P_tail : G.Walk α y} (hP₀ : P = P₀.append P_tail)
    {P_pre : G.Walk x a} {Q : G.Walk a b} {P_suf : G.Walk b y}
    (hPQ : P = P_pre.append (Q.append P_suf))
    (haC : a ∈ cycleVerts γ) (hbC : b ∈ cycleVerts γ) (hab : a ≠ b)
    (hP₀_verts : ∀ z ∈ P₀.support, z ∈ cycleVerts γ → z = x) :
    (∃ R : G.Walk α a, P_pre = P₀.append R ∧ P_tail = R.append (Q.append P_suf)) ∨
    (∃ (hax : a = x) (Q_tail : G.Walk α b),
      P_pre = hax ▸ .nil ∧ 1 ≤ P₀.length ∧ 1 ≤ Q_tail.length ∧
      (hax ▸ Q) = P₀.append Q_tail ∧ P_tail = Q_tail.append P_suf) := by
  classical
  by_cases hle : P₀.length ≤ P_pre.length
  · refine Or.inl ?_
    have hα_mem : α ∈ P_pre.support := by
      have hα_get : P_pre.getVert P₀.length = α := by
        have h1 : P_pre.getVert P₀.length = P.getVert P₀.length := by
          rw [hPQ]; exact (getVert_append_of_le P_pre (Q.append P_suf) hle).symm
        have h2 : P.getVert P₀.length = α := by
          rw [hP₀, getVert_append_of_le P₀ P_tail le_rfl, Walk.getVert_length]
        exact h1.trans h2
      rw [← hα_get]
      exact P_pre.getVert_mem_support _
    let P₀' := P_pre.takeUntil α hα_mem
    let R := P_pre.dropUntil α hα_mem
    have htake : P₀'.length = P₀.length := by
      have hle' : P₀'.length ≤ P_pre.length := P_pre.length_takeUntil_le_length hα_mem
      have hget : P.getVert P₀'.length = α := by
        rw [hPQ, getVert_append_of_le P_pre (Q.append P_suf) hle']
        exact P_pre.getVert_length_takeUntil hα_mem
      have hget0 : P.getVert P₀.length = α := by
        rw [hP₀, getVert_append_of_le P₀ P_tail le_rfl, Walk.getVert_length]
      have hlen1 : P₀'.length ≤ P.length := by
        have := congrArg Walk.length hPQ
        rw [Walk.length_append] at this
        omega
      have hlen2 : P₀.length ≤ P.length := by
        have := congrArg Walk.length hP₀
        rw [Walk.length_append] at this
        omega
      exact hP.getVert_injOn (by simp only [Set.mem_ofPred_eq]; exact hlen1)
        (by simp only [Set.mem_ofPred_eq]; exact hlen2) (hget.trans hget0.symm)
    have hpeq : P₀'.append (R.append (Q.append P_suf)) = P₀.append P_tail := by
      rw [Walk.append_assoc, Walk.take_spec P_pre hα_mem, ← hPQ, hP₀]
    obtain ⟨hP₀_eq, htail_eq⟩ :=
      walk_append_eq_of_length_eq P₀' P₀ (R.append (Q.append P_suf)) P_tail hpeq htake
    refine ⟨R, ?_, htail_eq.symm⟩
    rw [← hP₀_eq, Walk.take_spec P_pre hα_mem]
  · refine Or.inr ?_
    have hlt_pre : P_pre.length ≤ P₀.length := by omega
    have ha_in_P₀ : a ∈ P₀.support := by
      have hget : P₀.getVert P_pre.length = a := by
        have h1 : P₀.getVert P_pre.length = P.getVert P_pre.length := by
          rw [hP₀]; exact (getVert_append_of_le P₀ P_tail hlt_pre).symm
        have h2 : P.getVert P_pre.length = a := by
          rw [hPQ, getVert_append_of_le P_pre (Q.append P_suf) le_rfl, Walk.getVert_length]
        exact h1.trans h2
      rw [← hget]; exact P₀.getVert_mem_support _
    have hax : a = x := hP₀_verts a ha_in_P₀ haC
    subst hax
    have hpre_nil : P_pre = .nil := by
      have hsub_pre : P_pre.IsSubwalk P :=
        ⟨.nil, Q.append P_suf, by rw [Walk.nil_append]; exact hPQ⟩
      have hnil := Walk.isPath_iff_nil.mp (Walk.isPath_of_isSubwalk hsub_pre hP)
      cases hnil
      rfl
    subst hpre_nil
    simp only [Walk.nil_append] at hPQ
    simp only [Walk.length_nil] at hle
    have hP₀_pos : 1 ≤ P₀.length := by omega
    have hb_not_P₀ : b ∉ P₀.support := fun hm ↦ hab (hP₀_verts b hm hbC).symm
    have hlt_Q : P₀.length < Q.length := by
      by_contra hnot
      push Not at hnot
      have hle_Q : Q.length ≤ P₀.length := by omega
      have hget : P₀.getVert Q.length = b := by
        have h1 : P₀.getVert Q.length = P.getVert Q.length := by
          rw [hP₀]; exact (getVert_append_of_le P₀ P_tail hle_Q).symm
        have h2 : P.getVert Q.length = b := by
          rw [hPQ, getVert_append_of_le Q P_suf le_rfl, Walk.getVert_length]
        exact h1.trans h2
      exact hb_not_P₀ (hget ▸ P₀.getVert_mem_support _)
    have hα_in_Q : α ∈ Q.support := by
      have hget : Q.getVert P₀.length = α := by
        have h1 : Q.getVert P₀.length = P.getVert P₀.length := by
          rw [hPQ]; exact (getVert_append_of_le Q P_suf hlt_Q.le).symm
        have h2 : P.getVert P₀.length = α := by
          rw [hP₀, getVert_append_of_le P₀ P_tail le_rfl, Walk.getVert_length]
        exact h1.trans h2
      rw [← hget]; exact Q.getVert_mem_support _
    let Q_pre := Q.takeUntil α hα_in_Q
    let Q_tail := Q.dropUntil α hα_in_Q
    have hQ_path : Q.IsPath :=
      Walk.isPath_of_isSubwalk ⟨.nil, P_suf, by rw [Walk.nil_append, hPQ]⟩ hP
    have hQ_len_pre : Q_pre.length = P₀.length := by
      have h1 : Q.getVert Q_pre.length = α := Q.getVert_length_takeUntil hα_in_Q
      have h2 : Q.getVert P₀.length = α := by
        have h2a : Q.getVert P₀.length = P.getVert P₀.length := by
          rw [hPQ]; exact (getVert_append_of_le Q P_suf hlt_Q.le).symm
        have h2b : P.getVert P₀.length = α := by
          rw [hP₀, getVert_append_of_le P₀ P_tail le_rfl, Walk.getVert_length]
        exact h2a.trans h2b
      exact hQ_path.getVert_injOn
        (by simp only [Set.mem_ofPred_eq]; exact Q.length_takeUntil_le_length hα_in_Q)
        (by simp only [Set.mem_ofPred_eq]; exact hlt_Q.le) (h1.trans h2.symm)
    have hpeq : Q_pre.append (Q_tail.append P_suf) = P₀.append P_tail := by
      rw [Walk.append_assoc, Walk.take_spec Q hα_in_Q, ← hPQ, hP₀]
    obtain ⟨hQ_eq, htail_eq⟩ :=
      walk_append_eq_of_length_eq Q_pre P₀ (Q_tail.append P_suf) P_tail hpeq hQ_len_pre
    have hQ_spec : Q = P₀.append Q_tail := by
      rw [← hQ_eq, Walk.take_spec Q hα_in_Q]
    have hQ_tail_pos : 1 ≤ Q_tail.length := by
      have hl := congrArg Walk.length hQ_spec
      rw [Walk.length_append] at hl
      omega
    exact ⟨rfl, Q_tail, rfl, hP₀_pos, hQ_tail_pos, hQ_spec, htail_eq.symm⟩

end PrefixComparison

/-! ### 2. Tree Branched-Vertex Splitting and Fundamental-Cycle XOR -/

section TreeBranching

variable {V : Type*}

private lemma finset_symmDiff_union_pair [DecidableEq V] (P₀ P₁ P₂ : Finset (Sym2 V))
    (hd1 : Disjoint P₀ P₁) (hd2 : Disjoint P₀ P₂) (hd12 : Disjoint P₁ P₂) :
    P₁ ∪ P₂ = (P₀ ∪ P₁) ∆ (P₀ ∪ P₂) := by
  ext e
  simp only [Finset.mem_symmDiff, Finset.mem_union]
  have d1 : e ∈ P₀ → e ∉ P₁ := fun h ↦ Finset.disjoint_left.mp hd1 h
  have d2 : e ∈ P₀ → e ∉ P₂ := fun h ↦ Finset.disjoint_left.mp hd2 h
  have d3 : e ∈ P₁ → e ∉ P₂ := fun h ↦ Finset.disjoint_left.mp hd12 h
  tauto

/-- **Branched Vertex Splitting in a Tree**: for any tree `T` and vertices `x, u, v : V`,
let `P₁ = hT.uniquePath x u` and `P₂ = hT.uniquePath x v`. There exists a branched vertex `α : V`
such that `P₁` and `P₂` share the common prefix `P₀ = hT.uniquePath x α` followed by internally
vertex-disjoint and edge-disjoint tails `P₁_tail : T.Walk α u`, `P₂_tail : T.Walk α v`, and the
unique path `hT.uniquePath u v` equals `P₁_tail.reverse.append P₂_tail` with edge set
`P₁.edges.toFinset ∆ P₂.edges.toFinset`. -/
theorem tree_branched_vertex_split [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    (x u v : V) :
    ∃ (α : V) (P₀ : T.Walk x α) (P₁_tail : T.Walk α u) (P₂_tail : T.Walk α v),
      hT.uniquePath x u = P₀.append P₁_tail ∧
      hT.uniquePath x v = P₀.append P₂_tail ∧
      hT.uniquePath u v = P₁_tail.reverse.append P₂_tail ∧
      P₀.IsPath ∧ P₁_tail.IsPath ∧ P₂_tail.IsPath ∧
      (∀ z ∈ P₁_tail.support, z ∈ P₂_tail.support → z = α) ∧
      Disjoint P₀.edges.toFinset P₁_tail.edges.toFinset ∧
      Disjoint P₀.edges.toFinset P₂_tail.edges.toFinset ∧
      Disjoint P₁_tail.edges.toFinset P₂_tail.edges.toFinset ∧
      (hT.uniquePath u v).edges.toFinset =
        (hT.uniquePath x u).edges.toFinset ∆ (hT.uniquePath x v).edges.toFinset := by
  let P₁ := hT.uniquePath x u
  let P₂ := hT.uniquePath x v
  obtain ⟨α, hα₁r, hα₂, hmin⟩ :=
    exists_first_mem_support P₁.reverse (· ∈ P₂.support) (Walk.start_mem_support P₂)
  let P₁_tail : T.Walk α u := (P₁.reverse.takeUntil α hα₁r).reverse
  let P₀₁ : T.Walk x α := (P₁.reverse.dropUntil α hα₁r).reverse
  have hP₁_eq : P₁ = P₀₁.append P₁_tail := by
    have h := congrArg Walk.reverse (Walk.take_spec P₁.reverse hα₁r)
    rw [Walk.reverse_append, Walk.reverse_reverse] at h
    exact h.symm
  let P₀₂ : T.Walk x α := P₂.takeUntil α hα₂
  let P₂_tail : T.Walk α v := P₂.dropUntil α hα₂
  have hP₂_eq : P₂ = P₀₂.append P₂_tail := (Walk.take_spec P₂ hα₂).symm
  have hP₁_path : P₁.IsPath := hT.uniquePath_isPath x u
  have hP₂_path : P₂.IsPath := hT.uniquePath_isPath x v
  have hP₀₁_path : P₀₁.IsPath :=
    Walk.isPath_of_isSubwalk ⟨.nil, P₁_tail, by rw [Walk.nil_append, ← hP₁_eq]⟩ hP₁_path
  have hP₀₂_path : P₀₂.IsPath := hP₂_path.takeUntil hα₂
  have hP₀_eq : P₀₁ = P₀₂ :=
    (hT.uniquePath_eq_of_isPath hP₀₁_path).trans (hT.uniquePath_eq_of_isPath hP₀₂_path).symm
  rw [← hP₀_eq] at hP₂_eq
  have hP₁t_path : P₁_tail.IsPath :=
    Walk.isPath_of_isSubwalk ⟨P₀₁, .nil, by rw [Walk.append_nil, ← hP₁_eq]⟩ hP₁_path
  have hP₂t_path : P₂_tail.IsPath := hP₂_path.dropUntil hα₂
  have hdv : ∀ z ∈ P₁_tail.support, z ∈ P₂_tail.support → z = α := by
    intro z hz1 hz2
    rw [Walk.support_reverse, List.mem_reverse] at hz1
    have hzP₂ : z ∈ P₂.support := P₂.support_dropUntil_subset_support hα₂ hz2
    by_contra hne
    exact hmin z hz1 hne hzP₂
  have huv_path : (P₁_tail.reverse.append P₂_tail).IsPath := by
    rw [Walk.isPath_def, Walk.support_append_eq_support_dropLast_append, List.nodup_append]
    refine ⟨?_, hP₂t_path.support_nodup, ?_⟩
    · have hnd := ((Walk.isPath_reverse_iff _).mpr hP₁t_path).support_nodup
      exact hnd.sublist (List.dropLast_sublist _)
    · intro z₁ hz₁ z₂ hz₂ hEq
      subst hEq
      have hz1' : z₁ ∈ P₁_tail.support := by
        have h : z₁ ∈ P₁_tail.reverse.support := List.dropLast_subset _ hz₁
        rwa [Walk.support_reverse, List.mem_reverse] at h
      obtain rfl := hdv z₁ hz1' hz₂
      have hnd := ((Walk.isPath_reverse_iff _).mpr hP₁t_path).support_nodup
      have hα_not_dl : z₁ ∉ P₁_tail.reverse.support.dropLast := by
        have h1 : P₁_tail.reverse.support.dropLast ++ [z₁] = P₁_tail.reverse.support := by
          have hlast : P₁_tail.reverse.support.getLast (Walk.support_ne_nil _) = z₁ :=
            Walk.getLast_support P₁_tail.reverse
          have hdl := List.dropLast_append_getLast (Walk.support_ne_nil P₁_tail.reverse)
          rwa [hlast] at hdl
        have h2 := h1 ▸ hnd
        rw [List.nodup_append] at h2
        exact fun hm ↦ h2.2.2 z₁ hm z₁ (by simp) rfl
      exact hα_not_dl hz₁
  have huv_eq : hT.uniquePath u v = P₁_tail.reverse.append P₂_tail :=
    (hT.uniquePath_eq_of_isPath huv_path).symm
  have hd01 : Disjoint P₀₁.edges.toFinset P₁_tail.edges.toFinset := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have hnd := hP₁_path.isTrail.edges_nodup
    rw [hP₁_eq, Walk.edges_append, List.nodup_append] at hnd
    exact hnd.2.2 e (List.mem_toFinset.mp h1) e (List.mem_toFinset.mp h2) rfl
  have hd02 : Disjoint P₀₁.edges.toFinset P₂_tail.edges.toFinset := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have hnd := hP₂_path.isTrail.edges_nodup
    rw [hP₂_eq, Walk.edges_append, List.nodup_append] at hnd
    exact hnd.2.2 e (List.mem_toFinset.mp h1) e (List.mem_toFinset.mp h2) rfl
  have hd12 : Disjoint P₁_tail.edges.toFinset P₂_tail.edges.toFinset := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with
    | _ a b =>
      have ha1 := P₁_tail.fst_mem_support_of_mem_edges (List.mem_toFinset.mp h1)
      have hb1 := P₁_tail.snd_mem_support_of_mem_edges (List.mem_toFinset.mp h1)
      have ha2 := P₂_tail.fst_mem_support_of_mem_edges (List.mem_toFinset.mp h2)
      have hb2 := P₂_tail.snd_mem_support_of_mem_edges (List.mem_toFinset.mp h2)
      have hab : a ≠ b := (P₁_tail.adj_of_mem_edges (List.mem_toFinset.mp h1)).ne
      exact hab ((hdv a ha1 ha2).trans (hdv b hb1 hb2).symm)
  have hsymm : (hT.uniquePath u v).edges.toFinset =
      (hT.uniquePath x u).edges.toFinset ∆ (hT.uniquePath x v).edges.toFinset := by
    rw [huv_eq]
    have hP₁e : (hT.uniquePath x u).edges.toFinset =
        P₀₁.edges.toFinset ∪ P₁_tail.edges.toFinset := by
      ext e; rw [show hT.uniquePath x u = P₁ from rfl, hP₁_eq, Walk.edges_append,
        List.mem_toFinset, List.mem_append, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
    have hP₂e : (hT.uniquePath x v).edges.toFinset =
        P₀₁.edges.toFinset ∪ P₂_tail.edges.toFinset := by
      ext e; rw [show hT.uniquePath x v = P₂ from rfl, hP₂_eq, Walk.edges_append,
        List.mem_toFinset, List.mem_append, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
    have huve : (P₁_tail.reverse.append P₂_tail).edges.toFinset =
        P₁_tail.edges.toFinset ∪ P₂_tail.edges.toFinset := by
      ext e; rw [Walk.edges_append, List.mem_toFinset, List.mem_append, Walk.edges_reverse,
        List.mem_reverse, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
    rw [hP₁e, hP₂e, huve]
    exact finset_symmDiff_union_pair P₀₁.edges.toFinset P₁_tail.edges.toFinset
      P₂_tail.edges.toFinset hd01 hd02 hd12
  exact ⟨α, P₀₁, P₁_tail, P₂_tail, hP₁_eq, hP₂_eq, huv_eq, hP₀₁_path, hP₁t_path, hP₂t_path,
    hdv, hd01, hd02, hd12, hsymm⟩

/-- Unique shortest path in a BFS tree `T` rooted at `x` embedded into `G`. -/
lemma isBfsTree_uniquePath_mapLe_length {G T : SimpleGraph V} {x : V} (hBfs : IsBfsTree G x T)
    (v : V) :
    ((hBfs.isTree.uniquePath x v).mapLe hBfs.le).length = G.dist x v := by
  rw [Walk.length_mapLe, hBfs.isTree.uniquePath_length_eq_dist, hBfs.dist_eq v]

/-- Edge set of `fundamentalSimpleCycle G hTG hT s(u, v) he` expressed via symmetric difference
from any base vertex `x : V`. -/
theorem edges_fundamentalSimpleCycle_symmDiff [DecidableEq V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) (x : V) {u v : V} (hc : (G.coTree T).Adj u v) :
    (fundamentalSimpleCycle G hTG hT s(u, v) ((G.coTree T).mem_edgeSet.mpr hc)).edges =
      {s(u, v)} ∆
        (((hT.uniquePath x u).mapLe hTG).edges.toFinset ∆
          ((hT.uniquePath x v).mapLe hTG).edges.toFinset) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hsymm⟩ :=
    tree_branched_vertex_split hT x u v
  have hs_not : s(u, v) ∉ (hT.uniquePath u v).edges := fun hm ↦
    ((G.coTree_adj T u v).mp hc).2 ((hT.uniquePath u v).edges_subset_edgeSet hm)
  ext e
  rw [mem_edges_fundamentalSimpleCycle_mk_iff hTG hT hc, Finset.mem_symmDiff,
    Finset.mem_singleton, Walk.edges_mapLe_eq_edges, Walk.edges_mapLe_eq_edges, ← hsymm,
    List.mem_toFinset]
  by_cases he : e = s(u, v)
  · subst he; simp [hs_not]
  · simp [he]

end TreeBranching

end Papers.arxiv_0807_1620
