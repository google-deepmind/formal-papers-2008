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

public import Papers.arxiv_0807_1620.CyclePaths

import Mathlib.Data.Finset.SymmDiff

/-!
# Shortcut Decomposition and Shortest-Path Detour Extraction

This module develops shortcut splitting and isometric arc-detour extraction for Ren and Cao
(`arXiv:0807.1620`, Section 2):

1. **Shortcut splitting (`simpleCycle_of_two_paths`,
   `exists_shortcut_split_of_isNonIsometricCycle`)**: decomposing a non-isometric cycle at a
   minimum-distance shortcut pair into two strictly shorter simple cycles whose symmetric difference
   equals the original cycle.
2. **Detour extraction (`exists_first_mem_support`, `exists_detour_cycle_of_walk_not_subset`,
   `exists_detour_in_arc_of_isometric`)**: decomposing a shortest path differing from an isometric
   cycle arc into a subwalk detour `Q` and arc segment `A_seg` forming a strictly shorter cycle.

## Source correspondence

`main.tex` (`arXiv:0807.1620`, Section 2):
* Minimum-distance shortcut splitting for condition `(2)` and Remark on `3`-path-condition.
* Cycle-segment detour substitution in Lemmas 1 and 3.
-/

public section

namespace Papers.arxiv_0807_1620

open SimpleGraph
open scoped symmDiff

/-! ### 1. Forming Simple Cycles from Two Paths and Shortcut Decomposition -/

section ShortcutSplitting

variable {V : Type*}

/-- Two simple paths `P₁, P₂ : G.Walk x y` between distinct vertices `x ≠ y` that meet internally
only at `{x, y}` and have distinct edge sets combine into a `SimpleCycle G` of length
`P₁.length + P₂.length` and edge set `P₁.edges.toFinset ∪ P₂.edges.toFinset`. -/
theorem simpleCycle_of_two_paths [DecidableEq V] {G : SimpleGraph V} {x y : V} (hne : x ≠ y)
    {P₁ P₂ : G.Walk x y} (hp₁ : P₁.IsPath) (hp₂ : P₂.IsPath)
    (hdisj : ∀ z ∈ P₁.support, z ∈ P₂.support → z = x ∨ z = y)
    (hdiff : P₁.edges.toFinset ≠ P₂.edges.toFinset) :
    ∃ δ : SimpleCycle G,
      δ.edges = P₁.edges.toFinset ∪ P₂.edges.toFinset ∧
      δ.length = P₁.length + P₂.length ∧
      Disjoint P₁.edges.toFinset P₂.edges.toFinset := by
  have h1 : 1 ≤ P₁.length := Nat.pos_of_ne_zero fun h ↦ hne (Walk.eq_of_length_eq_zero h)
  have h2 : 1 ≤ P₂.length := Nat.pos_of_ne_zero fun h ↦ hne (Walk.eq_of_length_eq_zero h)
  have hlen_or : 1 < P₁.length ∨ 1 < P₂.length := by
    by_contra hnot
    push Not at hnot
    have hl1 : P₁.length = 1 := by omega
    have hl2 : P₂.length = 1 := by omega
    have hedges : P₁.edges.toFinset = P₂.edges.toFinset := by
      cases P₁ with
      | nil => simp at hl1
      | @cons _ w₁ _ _ q₁ =>
        cases q₁ with
        | cons _ _ => simp at hl1
        | nil =>
          cases P₂ with
          | nil => simp at hl2
          | @cons _ w₂ _ _ q₂ =>
            cases q₂ with
            | cons _ _ => simp at hl2
            | nil => simp
    exact hdiff hedges
  have htail_disj : P₁.support.tail.Disjoint P₂.reverse.support.tail := by
    intro z hz1 hz2
    have hnd₁ := hp₁.support_nodup
    have hnd₂ := ((Walk.isPath_reverse_iff _).mpr hp₂).support_nodup
    have hx_not_tail₁ : x ∉ P₁.support.tail := by
      have hhead := Walk.cons_tail_support P₁
      rw [← hhead, List.nodup_cons] at hnd₁
      exact hnd₁.1
    have hy_not_tail₂ : y ∉ P₂.reverse.support.tail := by
      have hhead := Walk.cons_tail_support P₂.reverse
      rw [← hhead, List.nodup_cons] at hnd₂
      exact hnd₂.1
    have hmem₁ : z ∈ P₁.support := List.mem_of_mem_tail hz1
    have hmem₂ : z ∈ P₂.support := by
      have hz2' : z ∈ P₂.reverse.support := List.mem_of_mem_tail hz2
      rwa [Walk.support_reverse, List.mem_reverse] at hz2'
    rcases hdisj z hmem₁ hmem₂ with rfl | rfl
    · exact hx_not_tail₁ hz1
    · exact hy_not_tail₂ hz2
  have hcyc : (P₁.append P₂.reverse).IsCycle :=
    hp₁.isCycle_append ((Walk.isPath_reverse_iff _).mpr hp₂) htail_disj
      (by simpa [Walk.length_reverse] using hlen_or)
  refine ⟨SimpleCycle.ofWalk (P₁.append P₂.reverse) hcyc, ?_, ?_, ?_⟩
  · ext e
    rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_append, List.mem_append,
      Walk.edges_reverse, List.mem_reverse, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
  · rw [SimpleCycle.length_ofWalk, Walk.length_append, Walk.length_reverse]
  · rw [Finset.disjoint_left]
    intro e he1 he2
    have htr := hcyc.isTrail.edges_nodup
    rw [Walk.edges_append, List.nodup_append] at htr
    rw [List.mem_toFinset] at he1 he2
    rw [← List.mem_reverse, ← Walk.edges_reverse] at he2
    exact htr.2.2 e he1 e he2 rfl

private lemma mem_edgeSet_cycleGraph {G : SimpleGraph V} {γ : SimpleCycle G} {e : Sym2 V} :
    e ∈ (cycleGraph γ).edgeSet ↔ e ∈ γ.edges := by
  induction e using Sym2.ind with
  | _ a b => rw [SimpleGraph.mem_edgeSet, cycleGraph_adj]

private lemma finset_symmDiff_union_left [DecidableEq V] (Q B₁ B₂ : Finset (Sym2 V))
    (hd : Disjoint B₁ B₂) (hd₁ : Disjoint Q B₁) (hd₂ : Disjoint Q B₂) :
    (Q ∪ B₁) ∆ (Q ∪ B₂) = B₁ ∪ B₂ := by
  ext e
  simp only [Finset.mem_symmDiff, Finset.mem_union]
  have d0 : e ∈ B₁ → e ∉ B₂ := fun h ↦ Finset.disjoint_left.mp hd h
  have d1 : e ∈ Q → e ∉ B₁ := fun h ↦ Finset.disjoint_left.mp hd₁ h
  have d2 : e ∈ Q → e ∉ B₂ := fun h ↦ Finset.disjoint_left.mp hd₂ h
  tauto

private lemma cycleDist_triangle {G : SimpleGraph V} (γ : SimpleCycle G) {x z y : V}
    (hx : x ∈ cycleVerts γ) (hz : z ∈ cycleVerts γ) :
    cycleDist γ x y ≤ cycleDist γ x z + cycleDist γ z y := by
  classical
  by_cases hxz : x = z
  · subst hxz; simp
  obtain ⟨B₁, _, _, _, _, _, hu, _, _, _⟩ := exists_arc_split γ hx hz hxz
  let wC : (cycleGraph γ).Walk x z :=
    B₁.transfer (cycleGraph γ) fun e he ↦ by
      rw [mem_edgeSet_cycleGraph]
      exact hu ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr he)
  rw [cycleDist_def, cycleDist_def, cycleDist_def]
  exact wC.reachable.dist_triangle_left y

/-- **Shortcut Splitting (Section 2, condition `(2)` and Remark)**: if a simple cycle `γ` in `G`
is non-isometric (`IsNonIsometricCycle G γ`), there exist `x, y ∈ cycleVerts γ` with `x ≠ y`,
`G.dist x y < cycleDist γ x y`, and arc split `A₁, A₂` such that **any** shortest `(x, y)`-path
`P : G.Walk x y` is internally vertex-disjoint and edge-disjoint from `γ` and decomposes `γ` into
two strictly shorter simple cycles `γ₁, γ₂` with `γ.edges = γ₁.edges ∆ γ₂.edges`. -/
theorem exists_shortcut_split_of_isNonIsometricCycle [DecidableEq V] {G : SimpleGraph V}
    {γ : SimpleCycle G} (hnon : IsNonIsometricCycle G γ) :
    ∃ (x y : V) (_ : x ∈ cycleVerts γ) (_ : y ∈ cycleVerts γ) (_ : x ≠ y)
      (A₁ A₂ : G.Walk x y),
      A₁.IsPath ∧ A₂.IsPath ∧
      (∀ z ∈ A₁.support, z ∈ A₂.support → z = x ∨ z = y) ∧
      Disjoint A₁.edges.toFinset A₂.edges.toFinset ∧
      A₁.edges.toFinset ∪ A₂.edges.toFinset = γ.edges ∧
      A₁.length + A₂.length = γ.length ∧
      G.dist x y < cycleDist γ x y ∧
      ∀ P : G.Walk x y, P.length = G.dist x y →
        P.IsPath ∧
        (∀ z ∈ P.support, z ∈ cycleVerts γ → z = x ∨ z = y) ∧
        Disjoint P.edges.toFinset γ.edges ∧
        ∃ γ₁ γ₂ : SimpleCycle G,
          γ₁.edges = P.edges.toFinset ∪ A₁.edges.toFinset ∧
          γ₂.edges = P.edges.toFinset ∪ A₂.edges.toFinset ∧
          γ₁.length = P.length + A₁.length ∧
          γ₂.length = P.length + A₂.length ∧
          γ₁.length < γ.length ∧
          γ₂.length < γ.length ∧
          γ.edges = γ₁.edges ∆ γ₂.edges := by
  let S : Finset (V × V) := (cycleVerts_finite γ).toFinset.product (cycleVerts_finite γ).toFinset
  let T := S.filter fun p ↦ G.dist p.1 p.2 < cycleDist γ p.1 p.2
  have hT_ne : T.Nonempty := by
    obtain ⟨x, hx, y, hy, hlt⟩ := (isNonIsometricCycle_iff G γ).mp hnon
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(cycleVerts_finite γ).mem_toFinset.mpr hx,
       (cycleVerts_finite γ).mem_toFinset.mpr hy⟩, hlt⟩⟩
  obtain ⟨⟨x, y⟩, hxy_mem, hxy_min⟩ := T.exists_min_image (fun p ↦ G.dist p.1 p.2) hT_ne
  dsimp only at hxy_min
  have hxy_f := Finset.mem_filter.mp hxy_mem
  dsimp only at hxy_f
  have hxy_p := Finset.mem_product.mp hxy_f.1
  have hx : x ∈ cycleVerts γ := (cycleVerts_finite γ).mem_toFinset.mp hxy_p.1
  have hy : y ∈ cycleVerts γ := (cycleVerts_finite γ).mem_toFinset.mp hxy_p.2
  have hlt : G.dist x y < cycleDist γ x y := hxy_f.2
  have hne : x ≠ y := by rintro rfl; simp at hlt
  obtain ⟨A₁, A₂, hp₁, hp₂, hdv, hde, hu, hlen, _, _⟩ := exists_arc_split γ hx hy hne
  refine ⟨x, y, hx, hy, hne, A₁, A₂, hp₁, hp₂, hdv, hde, hu, hlen, hlt, fun P hP_len ↦ ?_⟩
  have hP_path : P.IsPath := P.isPath_of_length_eq_dist hP_len
  have hP_verts : ∀ z ∈ P.support, z ∈ cycleVerts γ → z = x ∨ z = y := by
    intro z hzP hzC
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hzx, hzy⟩
    let P₁ := P.takeUntil z hzP
    let P₂ := P.dropUntil z hzP
    have hP₁_len : P₁.length = G.dist x z :=
      SimpleGraph.length_eq_dist_of_subwalk hP_len (P.isSubwalk_takeUntil hzP)
    have hP₂_len : P₂.length = G.dist z y :=
      SimpleGraph.length_eq_dist_of_subwalk hP_len (P.isSubwalk_dropUntil hzP)
    have hsum : P₁.length + P₂.length = P.length := by
      rw [← Walk.length_append, Walk.take_spec P hzP]
    have h1_pos : 1 ≤ P₁.length :=
      Nat.pos_of_ne_zero fun h ↦ hzx (Walk.eq_of_length_eq_zero h).symm
    have h2_pos : 1 ≤ P₂.length :=
      Nat.pos_of_ne_zero fun h ↦ hzy (Walk.eq_of_length_eq_zero h)
    have hlt_xz : G.dist x z < G.dist x y := by omega
    have hlt_zy : G.dist z y < G.dist x y := by omega
    have hge_xz : cycleDist γ x z ≤ G.dist x z := by
      by_contra hlt_c
      push Not at hlt_c
      have hm : (x, z) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(cycleVerts_finite γ).mem_toFinset.mpr hx,
         (cycleVerts_finite γ).mem_toFinset.mpr hzC⟩, hlt_c⟩
      have hmin_xz := hxy_min (x, z) hm
      dsimp only at hmin_xz
      omega
    have hge_zy : cycleDist γ z y ≤ G.dist z y := by
      by_contra hlt_c
      push Not at hlt_c
      have hm : (z, y) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(cycleVerts_finite γ).mem_toFinset.mpr hzC,
         (cycleVerts_finite γ).mem_toFinset.mpr hy⟩, hlt_c⟩
      have hmin_zy := hxy_min (z, y) hm
      dsimp only at hmin_zy
      omega
    have htri : cycleDist γ x y ≤ cycleDist γ x z + cycleDist γ z y :=
      cycleDist_triangle γ hx hzC
    omega
  have hP_disj_γ : Disjoint P.edges.toFinset γ.edges := by
    rw [Finset.disjoint_left]
    intro e heP heγ
    induction e using Sym2.ind with
    | _ a b =>
      have haP : a ∈ P.support := P.fst_mem_support_of_mem_edges (List.mem_toFinset.mp heP)
      have hbP : b ∈ P.support := P.snd_mem_support_of_mem_edges (List.mem_toFinset.mp heP)
      have haC : a ∈ cycleVerts γ := mem_cycleVerts_of_mem_edges heγ (Sym2.mem_mk_left _ _)
      have hbC : b ∈ cycleVerts γ := mem_cycleVerts_of_mem_edges heγ (Sym2.mem_mk_right _ _)
      have hab_ne : a ≠ b := (P.adj_of_mem_edges (List.mem_toFinset.mp heP)).ne
      rcases hP_verts a haP haC with rfl | rfl <;> rcases hP_verts b hbP hbC with rfl | rfl
      · exact hab_ne rfl
      · have hcd : cycleDist γ a b = 1 := by
          rw [cycleDist_def]
          exact SimpleGraph.dist_eq_one_iff_adj.mpr ((cycleGraph_adj γ a b).mpr heγ)
        have hgd : 1 ≤ G.dist a b := by
          rw [← hP_len]
          exact Nat.pos_of_ne_zero fun h ↦ hab_ne (Walk.eq_of_length_eq_zero h)
        omega
      · have hcd : cycleDist γ b a = 1 := by
          rw [cycleDist_def]
          exact SimpleGraph.dist_eq_one_iff_adj.mpr
            ((cycleGraph_adj γ b a).mpr (by simpa [Sym2.eq_swap] using heγ))
        have hgd : 1 ≤ G.dist b a := by
          rw [← hP_len]
          exact Nat.pos_of_ne_zero fun h ↦ hab_ne.symm (Walk.eq_of_length_eq_zero h)
        omega
      · exact hab_ne rfl
  have hP_disj_v1 : ∀ z ∈ P.support, z ∈ A₁.support → z = x ∨ z = y := by
    intro z hzP hzA
    rcases (Walk.mem_support_iff_exists_mem_edges_of_not_nil (Walk.not_nil_of_ne hne)).mp hzA
      with ⟨e, he, hze⟩
    exact hP_verts z hzP
      (mem_cycleVerts_of_mem_edges (hu ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr he)) hze)
  have hP_disj_v2 : ∀ z ∈ P.support, z ∈ A₂.support → z = x ∨ z = y := by
    intro z hzP hzA
    rcases (Walk.mem_support_iff_exists_mem_edges_of_not_nil (Walk.not_nil_of_ne hne)).mp hzA
      with ⟨e, he, hze⟩
    exact hP_verts z hzP
      (mem_cycleVerts_of_mem_edges (hu ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr he)) hze)
  have hP_disj_A₁ : Disjoint P.edges.toFinset A₁.edges.toFinset :=
    hP_disj_γ.mono_right (hu ▸ Finset.subset_union_left)
  have hP_disj_A₂ : Disjoint P.edges.toFinset A₂.edges.toFinset :=
    hP_disj_γ.mono_right (hu ▸ Finset.subset_union_right)
  have hP_ne_A₁ : P.edges.toFinset ≠ A₁.edges.toFinset := fun heq ↦ by
    have hne_e : A₁.edges.toFinset.Nonempty := by
      cases A₁ with
      | nil => exact (hne rfl).elim
      | @cons _ v _ _ _ => exact ⟨s(x, v), List.mem_toFinset.mpr (by simp)⟩
    rcases hne_e with ⟨e, he⟩
    exact (Finset.disjoint_left.mp hP_disj_A₁) (heq ▸ he) he
  have hP_ne_A₂ : P.edges.toFinset ≠ A₂.edges.toFinset := fun heq ↦ by
    have hne_e : A₂.edges.toFinset.Nonempty := by
      cases A₂ with
      | nil => exact (hne rfl).elim
      | @cons _ v _ _ _ => exact ⟨s(x, v), List.mem_toFinset.mpr (by simp)⟩
    rcases hne_e with ⟨e, he⟩
    exact (Finset.disjoint_left.mp hP_disj_A₂) (heq ▸ he) he
  obtain ⟨γ₁, hγ₁_e, hγ₁_len, _⟩ :=
    simpleCycle_of_two_paths hne hP_path hp₁ hP_disj_v1 hP_ne_A₁
  obtain ⟨γ₂, hγ₂_e, hγ₂_len, _⟩ :=
    simpleCycle_of_two_paths hne hP_path hp₂ hP_disj_v2 hP_ne_A₂
  have hcd : cycleDist γ x y = min A₁.length A₂.length :=
    cycleDist_eq_min_arc_length hne hp₁ hp₂ hdv hu
  have hlt₁ : γ₁.length < γ.length := by omega
  have hlt₂ : γ₂.length < γ.length := by omega
  have hsymm : γ.edges = γ₁.edges ∆ γ₂.edges := by
    rw [hγ₁_e, hγ₂_e, ← hu]
    exact (finset_symmDiff_union_left _ _ _ hde hP_disj_A₁ hP_disj_A₂).symm
  exact ⟨hP_path, hP_verts, hP_disj_γ, γ₁, γ₂, hγ₁_e, hγ₂_e, hγ₁_len, hγ₂_len, hlt₁, hlt₂, hsymm⟩

end ShortcutSplitting

/-! ### 2. Shortest-Path Detour Extraction -/

section DetourDecomposition

variable {V : Type*}

/-- Along any walk `p : G.Walk x y` whose endpoint satisfies `P_pred y`, there is a first vertex
`b ∈ p.support` satisfying `P_pred b`. -/
theorem exists_first_mem_support [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (P_pred : V → Prop) (hy : P_pred y) :
    ∃ (b : V) (hb : b ∈ p.support), P_pred b ∧
      ∀ z ∈ (p.takeUntil b hb).support, z ≠ b → ¬ P_pred z := by
  classical
  induction p with
  | nil =>
    refine ⟨_, Walk.start_mem_support _, hy, fun z hz hne ↦ ?_⟩
    simp only [Walk.takeUntil_first, Walk.support_nil, List.mem_singleton] at hz
    exact (hne hz).elim
  | @cons u w y h q ih =>
    by_cases hu : P_pred u
    · refine ⟨u, Walk.start_mem_support _, hu, fun z hz hzb ↦ ?_⟩
      simp only [Walk.takeUntil_first, Walk.support_nil, List.mem_singleton] at hz
      exact (hzb hz).elim
    · obtain ⟨b, hb, hbp, hmin⟩ := ih hy
      have hb' : b ∈ (Walk.cons h q).support := List.mem_cons_of_mem u hb
      have hbu : b ≠ u := fun hbu ↦ hu (hbu ▸ hbp)
      refine ⟨b, hb', hbp, fun z hz hzb ↦ ?_⟩
      rw [Walk.takeUntil_cons hb hbu.symm, Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact hu
      · exact hmin z hz' hzb

/-- If a shortest path `P : G.Walk x y` between two vertices of a simple cycle `γ` uses at least
one edge outside `γ.edges`, some subwalk `Q : G.Walk a b` of `P` meets `cycleVerts γ` only at
`{a, b}` and forms two detour cycles `δ₁, δ₂` with the two arcs `B₁, B₂` of `γ` between `a` and
`b`, satisfying `δ₁.edges ∆ δ₂.edges = γ.edges` and `δᵢ.length = Q.length + Bᵢ.length`. -/
theorem exists_detour_cycle_of_walk_not_subset [DecidableEq V] {G : SimpleGraph V}
    {γ : SimpleCycle G} {x y : V} (hx : x ∈ cycleVerts γ) (hy : y ∈ cycleVerts γ)
    {P : G.Walk x y} (hP_len : P.length = G.dist x y)
    (hex : ∃ e ∈ P.edges, e ∉ γ.edges) :
    ∃ (a b : V) (_ : a ∈ cycleVerts γ) (_ : b ∈ cycleVerts γ) (_ : a ≠ b)
      (Q B₁ B₂ : G.Walk a b) (δ₁ δ₂ : SimpleCycle G),
      Q.IsSubwalk P ∧ Q.IsPath ∧ Q.length = G.dist a b ∧ Q.length ≤ P.length ∧
      B₁.IsPath ∧ B₂.IsPath ∧ B₁.edges.toFinset ∪ B₂.edges.toFinset = γ.edges ∧
      Disjoint B₁.edges.toFinset B₂.edges.toFinset ∧ Disjoint Q.edges.toFinset γ.edges ∧
      (∀ z ∈ Q.support, z ∈ cycleVerts γ → z = a ∨ z = b) ∧
      B₁.length + B₂.length = γ.length ∧
      δ₁.edges = Q.edges.toFinset ∪ B₁.edges.toFinset ∧
      δ₂.edges = Q.edges.toFinset ∪ B₂.edges.toFinset ∧
      δ₁.length = Q.length + B₁.length ∧
      δ₂.length = Q.length + B₂.length ∧
      δ₁.edges ∆ δ₂.edges = γ.edges := by
  classical
  induction P with
  | @nil u =>
    rcases hex with ⟨e, he, _⟩
    simp at he
  | @cons u w y h q ih =>
    by_cases hed : s(u, w) ∈ γ.edges
    · have hwC : w ∈ cycleVerts γ :=
        mem_cycleVerts_of_mem_edges hed (Sym2.mem_mk_right u w)
      have hq_sub : q.IsSubwalk (Walk.cons h q) := Walk.isSubwalk_cons q h
      have hq_len : q.length = G.dist w y := SimpleGraph.length_eq_dist_of_subwalk hP_len hq_sub
      have hex_q : ∃ e ∈ q.edges, e ∉ γ.edges := by
        rcases hex with ⟨e, he, hnot⟩
        rw [Walk.edges_cons, List.mem_cons] at he
        exact ⟨e, he.resolve_left (fun heq ↦ hnot (heq ▸ hed)), hnot⟩
      obtain ⟨a, b, ha, hb, hne, Q, B₁, B₂, δ₁, δ₂, hQ_sub, hQ_path, hQ_dist, hQ_le,
        hB₁, hB₂, hu, hdB, hdQ, hQ_verts, hBlen, hδ₁e, hδ₂e, hδ₁l, hδ₂l, hsymm⟩ :=
        ih hwC hy hq_len hex_q
      exact ⟨a, b, ha, hb, hne, Q, B₁, B₂, δ₁, δ₂, hQ_sub.trans hq_sub, hQ_path, hQ_dist,
        hQ_le.trans (by simp), hB₁, hB₂, hu, hdB, hdQ, hQ_verts, hBlen, hδ₁e, hδ₂e, hδ₁l, hδ₂l,
        hsymm⟩
    · obtain ⟨b, hb_sup, hbC, hb_min⟩ :=
        exists_first_mem_support q (· ∈ cycleVerts γ) hy
      let Q : G.Walk u b := Walk.cons h (q.takeUntil b hb_sup)
      have hQ_sub : Q.IsSubwalk (Walk.cons h q) := by
        refine ⟨.nil, q.dropUntil b hb_sup, ?_⟩
        simp only [Walk.nil_append, Walk.cons_append, Q, Walk.take_spec q hb_sup]
      have hP_path : (Walk.cons h q).IsPath := (Walk.cons h q).isPath_of_length_eq_dist hP_len
      have hQ_path : Q.IsPath := Walk.isPath_of_isSubwalk hQ_sub hP_path
      have hQ_dist : Q.length = G.dist u b := SimpleGraph.length_eq_dist_of_subwalk hP_len hQ_sub
      have hQ_le : Q.length ≤ (Walk.cons h q).length := Walk.length_le_of_isSubwalk hQ_sub
      have hne : u ≠ b := by
        rintro rfl
        have := (Walk.isPath_iff_nil (p := Q)).mp hQ_path
        simp [Q] at this
      have hQ_verts : ∀ z ∈ Q.support, z ∈ cycleVerts γ → z = u ∨ z = b := by
        intro z hzQ hzC
        rw [Walk.support_cons, List.mem_cons] at hzQ
        rcases hzQ with rfl | hz_qt
        · exact Or.inl rfl
        · by_cases hzb : z = b
          · exact Or.inr hzb
          · exact (hb_min z hz_qt hzb hzC).elim
      have hQ_disj_γ : Disjoint Q.edges.toFinset γ.edges := by
        rw [Finset.disjoint_left]
        intro e heQ heγ
        rw [List.mem_toFinset, Walk.edges_cons, List.mem_cons] at heQ
        rcases heQ with rfl | he_take
        · exact hed heγ
        · let qt := q.takeUntil b hb_sup
          have he_out : s(e.out.1, e.out.2) ∈ qt.edges := by
            simpa [Sym2.mk_fst_out_snd_out] using (he_take : e ∈ qt.edges)
          have ha_mem : e.out.1 ∈ qt.support := qt.fst_mem_support_of_mem_edges he_out
          have hb_mem : e.out.2 ∈ qt.support := qt.snd_mem_support_of_mem_edges he_out
          have haC : e.out.1 ∈ cycleVerts γ :=
            mem_cycleVerts_of_mem_edges heγ (Sym2.out_fst_mem e)
          have hb_memC : e.out.2 ∈ cycleVerts γ :=
            mem_cycleVerts_of_mem_edges heγ (Sym2.out_snd_mem e)
          have hne_end : e.out.1 ≠ e.out.2 := by
            intro heq
            have hdiag : s(e.out.1, e.out.2).IsDiag := Sym2.mk_isDiag_iff.mpr heq
            rw [Sym2.mk_fst_out_snd_out] at hdiag
            exact γ.not_isDiag_of_mem_edges heγ hdiag
          by_cases ha_b : e.out.1 = b
          · exact hb_min e.out.2 hb_mem (ha_b ▸ hne_end.symm) hb_memC
          · exact hb_min e.out.1 ha_mem ha_b haC
      obtain ⟨B₁, B₂, hB₁, hB₂, _, hdB, hu, hBlen, _, _⟩ := exists_arc_split γ hx hbC hne
      have hQ_dv1 : ∀ z ∈ Q.support, z ∈ B₁.support → z = u ∨ z = b := by
        intro z hzQ hzB
        rcases (Walk.mem_support_iff_exists_mem_edges_of_not_nil
          (Walk.not_nil_of_ne hne)).mp hzB with ⟨e, he, hze⟩
        exact hQ_verts z hzQ
          (mem_cycleVerts_of_mem_edges
            (hu ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr he)) hze)
      have hQ_dv2 : ∀ z ∈ Q.support, z ∈ B₂.support → z = u ∨ z = b := by
        intro z hzQ hzB
        rcases (Walk.mem_support_iff_exists_mem_edges_of_not_nil
          (Walk.not_nil_of_ne hne)).mp hzB with ⟨e, he, hze⟩
        exact hQ_verts z hzQ
          (mem_cycleVerts_of_mem_edges
            (hu ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr he)) hze)
      have hQ_ne_B₁ : Q.edges.toFinset ≠ B₁.edges.toFinset := fun heq ↦ by
        have hm : s(u, w) ∈ B₁.edges.toFinset := heq ▸ List.mem_toFinset.mpr (by simp [Q])
        exact (Finset.disjoint_left.mp hQ_disj_γ) (List.mem_toFinset.mpr (by simp [Q]))
          (hu ▸ Finset.mem_union_left _ hm)
      have hQ_ne_B₂ : Q.edges.toFinset ≠ B₂.edges.toFinset := fun heq ↦ by
        have hm : s(u, w) ∈ B₂.edges.toFinset := heq ▸ List.mem_toFinset.mpr (by simp [Q])
        exact (Finset.disjoint_left.mp hQ_disj_γ) (List.mem_toFinset.mpr (by simp [Q]))
          (hu ▸ Finset.mem_union_right _ hm)
      obtain ⟨δ₁, hδ₁e, hδ₁l, _⟩ := simpleCycle_of_two_paths hne hQ_path hB₁ hQ_dv1 hQ_ne_B₁
      obtain ⟨δ₂, hδ₂e, hδ₂l, _⟩ := simpleCycle_of_two_paths hne hQ_path hB₂ hQ_dv2 hQ_ne_B₂
      have hdQ_B₁ : Disjoint Q.edges.toFinset B₁.edges.toFinset :=
        hQ_disj_γ.mono_right (hu ▸ Finset.subset_union_left)
      have hdQ_B₂ : Disjoint Q.edges.toFinset B₂.edges.toFinset :=
        hQ_disj_γ.mono_right (hu ▸ Finset.subset_union_right)
      have hsymm : δ₁.edges ∆ δ₂.edges = γ.edges := by
        rw [hδ₁e, hδ₂e, ← hu]
        exact finset_symmDiff_union_left _ _ _ hdB hdQ_B₁ hdQ_B₂
      exact ⟨u, b, hx, hbC, hne, Q, B₁, B₂, δ₁, δ₂, hQ_sub, hQ_path, hQ_dist, hQ_le,
        hB₁, hB₂, hu, hdB, hQ_disj_γ, hQ_verts, hBlen, hδ₁e, hδ₂e, hδ₁l, hδ₂l, hsymm⟩

/-- Extracting a strictly shorter detour cycle `δ` from a shortest path `P : G.Walk x y`
differing from a short arc `A : G.Walk x y` of an isometric cycle `γ`: produces a subwalk
`Q : G.Walk a b` of `P` and a subwalk `A_seg : G.Walk a b` of `A` forming a cycle
`δ = Q ∪ A_seg` of length `2 * A_seg.length < γ.length`, together with the prefix/suffix
decomposition `P = P_pre ++ Q ++ P_suf` disjoint from internal vertices of `A_seg`. -/
theorem exists_detour_in_arc_of_isometric [DecidableEq V] {G : SimpleGraph V}
    {γ : SimpleCycle G} (hiso : IsIsometricCycle G γ) {x y : V}
    (hx : x ∈ cycleVerts γ) (hy : y ∈ cycleVerts γ) (P A : G.Walk x y)
    (hP_len : P.length = G.dist x y) (hA_path : A.IsPath)
    (hA_sub : ∀ e ∈ A.edges, e ∈ γ.edges) (hA_len : A.length = P.length)
    (hA_short : 2 * A.length < γ.length)
    (hP_arc : ∀ z ∈ P.support, z ∈ cycleVerts γ → z ∈ A.support)
    (hP_ne : P ≠ A) :
    ∃ (a b : V) (_ : a ∈ A.support) (_ : b ∈ A.support)
      (_ : a ∈ cycleVerts γ) (_ : b ∈ cycleVerts γ) (_ : a ≠ b)
      (P_pre : G.Walk x a) (Q : G.Walk a b) (P_suf : G.Walk b y) (A_seg : G.Walk a b)
      (δ : SimpleCycle G),
      P = P_pre.append (Q.append P_suf) ∧
      A_seg.IsPath ∧ A_seg.IsSubwalk A ∧
      (∀ e ∈ A_seg.edges, e ∈ γ.edges) ∧
      Q.IsPath ∧ Q.length = A_seg.length ∧ 1 ≤ A_seg.length ∧
      (∀ z ∈ Q.support, z ∈ cycleVerts γ → z = a ∨ z = b) ∧
      Disjoint Q.edges.toFinset γ.edges ∧
      (∀ z ∈ A_seg.support, z ∈ P_pre.support → z = a) ∧
      (∀ z ∈ A_seg.support, z ∈ P_suf.support → z = b) ∧
      δ.edges = Q.edges.toFinset ∪ A_seg.edges.toFinset ∧
      δ.length = 2 * A_seg.length ∧ δ.length < γ.length := by
  have hxy : x ≠ y := by
    rintro rfl
    cases P with
    | cons _ _ => simp at hP_len
    | nil =>
      cases A with
      | cons _ _ => simp at hA_len
      | nil => exact hP_ne rfl
  have hP_path : P.IsPath := P.isPath_of_length_eq_dist hP_len
  have hex : ∃ e ∈ P.edges, e ∉ γ.edges := by
    by_contra hsub
    push Not at hsub
    obtain ⟨B₁, B₂, hB₁, hB₂, hdv, _, hu, hBlen, _, _⟩ := exists_arc_split γ hx hy hxy
    rcases cycle_path_eq_arc_or_arc hxy hB₁ hB₂ hdv hu hA_path hA_sub with rfl | rfl <;>
      rcases cycle_path_eq_arc_or_arc hxy hB₁ hB₂ hdv hu hP_path hsub with hP1 | hP2
    · exact hP_ne hP1
    · rw [hP2] at hA_len; omega
    · rw [hP1] at hA_len; omega
    · exact hP_ne hP2
  obtain ⟨a, b, haC, hbC, hne, Q, B₁, B₂, _, _, hQ_sub, hQ_path, hQ_dist, _,
    hB₁, hB₂, hu, hdB, hdQ, hQ_verts, hBlen, _, _, _, _, _⟩ :=
    exists_detour_cycle_of_walk_not_subset hx hy hP_len hex
  obtain ⟨P_pre, P_suf, hP_split⟩ := hQ_sub
  have hP_split' : P = P_pre.append (Q.append P_suf) := by
    simpa [Walk.append_assoc] using hP_split
  have haP : a ∈ P.support := by
    rw [hP_split']; exact Walk.support_subset_support_append_right _ _ (Walk.start_mem_support _)
  have hbP : b ∈ P.support := by
    rw [hP_split']
    exact Walk.support_subset_support_append_right _ _
      (Walk.support_subset_support_append_right _ _ (Walk.start_mem_support P_suf))
  have haA : a ∈ A.support := hP_arc a haP haC
  have hbA : b ∈ A.support := hP_arc b hbP hbC
  have hA_dist_eq : A.length = G.dist x y := hA_len.trans hP_len
  have hlen_pre_a : (A.takeUntil a haA).length = P_pre.length := by
    have h1 := SimpleGraph.length_eq_dist_of_subwalk hA_dist_eq (A.isSubwalk_takeUntil haA)
    have h2 := SimpleGraph.length_eq_dist_of_subwalk hP_len
      (⟨.nil, Q.append P_suf, by rw [Walk.nil_append]; exact hP_split'⟩ : P_pre.IsSubwalk P)
    omega
  have hlen_pre_b : (A.takeUntil b hbA).length = P_pre.length + Q.length := by
    have h1 := SimpleGraph.length_eq_dist_of_subwalk hA_dist_eq (A.isSubwalk_takeUntil hbA)
    have h2 := SimpleGraph.length_eq_dist_of_subwalk hP_len (⟨.nil, P_suf, by
      rw [Walk.nil_append]; exact hP_split⟩ : (P_pre.append Q).IsSubwalk P)
    rw [Walk.length_append] at h2
    omega
  have hQ_pos : 1 ≤ Q.length := Nat.pos_of_ne_zero fun h0 ↦ hne (Walk.eq_of_length_eq_zero h0)
  have ha_take_b : a ∈ (A.takeUntil b hbA).support := by
    by_contra hnot
    have ha_drop : a ∈ (A.dropUntil b hbA).support := by
      have hsup := Walk.support_append_eq_support_dropLast_append
        (A.takeUntil b hbA) (A.dropUntil b hbA)
      rw [Walk.take_spec A hbA] at hsup
      have hm : a ∈ (A.takeUntil b hbA).support.dropLast ++ (A.dropUntil b hbA).support :=
        hsup ▸ haA
      exact (List.mem_append.mp hm).resolve_left fun h ↦ hnot (List.dropLast_subset _ h)
    have hsub := A.isSubwalk_dropUntil hbA
    let A' := (A.dropUntil b hbA).dropUntil a ha_drop
    have hA'_sub : A'.IsSubwalk A := (Walk.isSubwalk_dropUntil _ _).trans hsub
    have hb_in_A : (A.takeUntil b hbA).length + (A.dropUntil b hbA).length = A.length := by
      rw [← Walk.length_append, Walk.take_spec A hbA]
    have ha_in_drop : ((A.dropUntil b hbA).takeUntil a ha_drop).length + A'.length =
        (A.dropUntil b hbA).length := by
      rw [← Walk.length_append, Walk.take_spec (A.dropUntil b hbA) ha_drop]
    have ha_split : (A.takeUntil a haA).length + (A.dropUntil a haA).length = A.length := by
      rw [← Walk.length_append, Walk.take_spec A haA]
    have hda := SimpleGraph.length_eq_dist_of_subwalk hA_dist_eq (A.isSubwalk_dropUntil haA)
    have hda' := SimpleGraph.length_eq_dist_of_subwalk hA_dist_eq hA'_sub
    omega
  let A_b := A.takeUntil b hbA
  let A_seg := A_b.dropUntil a ha_take_b
  have hAseg_sub : A_seg.IsSubwalk A :=
    (A_b.isSubwalk_dropUntil ha_take_b).trans (A.isSubwalk_takeUntil hbA)
  have hAseg_path : A_seg.IsPath := Walk.isPath_of_isSubwalk hAseg_sub hA_path
  have hAseg_edges : ∀ e ∈ A_seg.edges, e ∈ γ.edges := fun e he ↦
    hA_sub e (hAseg_sub.edges_subset he)
  have hAseg_len_le : A_seg.length ≤ A.length := Walk.length_le_of_isSubwalk hAseg_sub
  have hAseg_pos : 1 ≤ A_seg.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hne (Walk.eq_of_length_eq_zero h0)
  obtain ⟨C₁, C₂, hC₁, hC₂, hdvC, _, huC, hClen, _, _⟩ := exists_arc_split γ haC hbC hne
  have hcd_ab : cycleDist γ a b = A_seg.length := by
    rw [cycleDist_eq_min_arc_length hne hC₁ hC₂ hdvC huC]
    rcases cycle_path_eq_arc_or_arc hne hC₁ hC₂ hdvC huC hAseg_path hAseg_edges with h1 | h2
    · have hl := congrArg Walk.length h1
      rw [h1]
      exact min_eq_left (by omega)
    · have hl := congrArg Walk.length h2
      rw [h2]
      exact min_eq_right (by omega)
  have hQ_len_eq : Q.length = A_seg.length := by
    rw [hQ_dist, ← (isIsometricCycle_iff G γ).mp hiso a haC b hbC, hcd_ab]
  have hQA_dv : ∀ z ∈ Q.support, z ∈ A_seg.support → z = a ∨ z = b := by
    intro z hzQ hzA
    rcases (Walk.mem_support_iff_exists_mem_edges_of_not_nil
      (Walk.not_nil_of_ne hne)).mp hzA with ⟨e, he, hze⟩
    exact hQ_verts z hzQ (mem_cycleVerts_of_mem_edges (hAseg_edges e he) hze)
  have hQA_ne : Q.edges.toFinset ≠ A_seg.edges.toFinset := fun heq ↦ by
    cases hAw : A_seg with
    | nil => simp [hAw] at hAseg_pos
    | @cons _ w _ _ q' =>
      have hm : s(a, w) ∈ A_seg.edges.toFinset := List.mem_toFinset.mpr (by rw [hAw]; simp)
      exact (Finset.disjoint_left.mp hdQ) (heq ▸ hm) (hAseg_edges s(a, w) (by rw [hAw]; simp))
  obtain ⟨δ, hδe, hδl, _⟩ := simpleCycle_of_two_paths hne hQ_path hAseg_path hQA_dv hQA_ne
  let A_pre : G.Walk x a := A_b.takeUntil a ha_take_b
  have hApre_sub : A_pre.IsSubwalk A :=
    (A_b.isSubwalk_takeUntil ha_take_b).trans (A.isSubwalk_takeUntil hbA)
  have hApre_len : A_pre.length = P_pre.length := by
    have h1 := SimpleGraph.length_eq_dist_of_subwalk hA_dist_eq hApre_sub
    have h2 := SimpleGraph.length_eq_dist_of_subwalk hP_len
      (⟨.nil, Q.append P_suf, by rw [Walk.nil_append]; exact hP_split'⟩ : P_pre.IsSubwalk P)
    omega
  have hA_pre_seg : ∀ z ∈ A_seg.support, z ∈ P_pre.support → z = a := by
    intro z hzA hzP
    have hsub_xa : (A_pre.append (A_seg.takeUntil z hzA)).IsSubwalk A := by
      have hsub1 : (A_pre.append (A_seg.takeUntil z hzA)).IsSubwalk A_b := by
        refine ⟨.nil, A_seg.dropUntil z hzA, ?_⟩
        rw [Walk.nil_append, ← Walk.append_assoc, Walk.take_spec A_seg hzA,
          Walk.take_spec A_b ha_take_b]
      exact hsub1.trans (A.isSubwalk_takeUntil hbA)
    have hdz := SimpleGraph.length_eq_dist_of_subwalk hA_dist_eq hsub_xa
    rw [Walk.length_append, hApre_len] at hdz
    have hsub_zw : (P_pre.takeUntil z hzP).IsSubwalk P :=
      (P_pre.isSubwalk_takeUntil hzP).trans
        ⟨.nil, Q.append P_suf, by rw [Walk.nil_append]; exact hP_split'⟩
    have hdz' := SimpleGraph.length_eq_dist_of_subwalk hP_len hsub_zw
    have hle := P_pre.length_takeUntil_le_length hzP
    have hl0 : (A_seg.takeUntil z hzA).length = 0 := by omega
    exact (Walk.eq_of_length_eq_zero hl0).symm
  have hA_suf_seg : ∀ z ∈ A_seg.support, z ∈ P_suf.support → z = b := by
    intro z hzA hzP
    have hsub_xa : (A_pre.append (A_seg.takeUntil z hzA)).IsSubwalk A := by
      have hsub1 : (A_pre.append (A_seg.takeUntil z hzA)).IsSubwalk A_b := by
        refine ⟨.nil, A_seg.dropUntil z hzA, ?_⟩
        rw [Walk.nil_append, ← Walk.append_assoc, Walk.take_spec A_seg hzA,
          Walk.take_spec A_b ha_take_b]
      exact hsub1.trans (A.isSubwalk_takeUntil hbA)
    have hdz := SimpleGraph.length_eq_dist_of_subwalk hA_dist_eq hsub_xa
    rw [Walk.length_append, hApre_len] at hdz
    have hAseg_split : (A_seg.takeUntil z hzA).length + (A_seg.dropUntil z hzA).length =
        A_seg.length := by
      rw [← Walk.length_append, Walk.take_spec A_seg hzA]
    have hsub_xw : (P_pre.append (Q.append (P_suf.takeUntil z hzP))).IsSubwalk P := by
      refine ⟨.nil, P_suf.dropUntil z hzP, ?_⟩
      rw [Walk.nil_append, ← Walk.append_assoc, ← Walk.append_assoc, Walk.take_spec P_suf hzP,
        ← hP_split']
    have hdz' := SimpleGraph.length_eq_dist_of_subwalk hP_len hsub_xw
    rw [Walk.length_append, Walk.length_append] at hdz'
    have hl0 : (A_seg.dropUntil z hzA).length = 0 := by omega
    exact Walk.eq_of_length_eq_zero hl0
  exact ⟨a, b, haA, hbA, haC, hbC, hne, P_pre, Q, P_suf, A_seg, δ, hP_split',
    hAseg_path, hAseg_sub, hAseg_edges, hQ_path, hQ_len_eq, hAseg_pos, hQ_verts, hdQ,
    hA_pre_seg, hA_suf_seg, hδe, by omega, by omega⟩

end DetourDecomposition

end Papers.arxiv_0807_1620
