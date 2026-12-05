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

public import Papers.arxiv_0807_1620.Defs

import Mathlib.Data.Finset.SymmDiff

/-!
# Cycle Vertex Membership, Arc Splitting, and Opposite-Vertex Decompositions

This module develops the combinatorial walk and cycle-arc decomposition machinery needed for
Ren and Cao (`arXiv:0807.1620`, Section 2):

1. **Simple cycle vertex and arc decomposition**: `cycleVerts` characterization, rotation of
   cycle walks at any cycle vertex, arc splitting (`exists_arc_split`), path uniqueness along
   `cycleGraph γ` (`cycle_path_eq_arc_or_arc`), exact `cycleDist` min-arc formula
   (`cycleDist_eq_min_arc_length`), and the isometric/non-isometric trichotomy
   (`isIsometricCycle_iff_not_isNonIsometricCycle`).
2. **Opposite-vertex decompositions (`exists_even_opposite_vertices`,
   `exists_odd_opposite_vertices`)**: splitting even cycles `|γ| = 2n` at an antipodal vertex
   `y` (`cycleDist = n`) and odd cycles `|γ| = 2n + 1` at an opposite edge `s(y₁, y₂)`
   (`cycleDist = n`).

## Source correspondence

`main.tex` (`arXiv:0807.1620`, Section 2):
* Cycle orientation/interval notation `u C⃗ v`, `u C⃖ v` and metric `d_C(x, y)`.
* Opposite-vertex decompositions in Cases 1 and 2 of Lemma 3.
-/

public section

namespace Papers.arxiv_0807_1620

open SimpleGraph
open scoped symmDiff

/-! ### 1. Simple Cycle Vertex Membership, Arc Splitting, and Exact Cycle Distance -/

section CycleArcs

variable {V : Type*}

lemma mem_cycleVerts_of_mem_edges {G : SimpleGraph V} {γ : SimpleCycle G} {e : Sym2 V} {v : V}
    (he : e ∈ γ.edges) (hve : v ∈ e) : v ∈ cycleVerts γ :=
  (mem_cycleVerts_iff γ v).mpr ⟨e, he, hve⟩

lemma mem_cycleVerts_ofWalk_iff {G : SimpleGraph V} {u : V} (c : G.Walk u u) (hc : c.IsCycle)
    (v : V) : v ∈ cycleVerts (SimpleCycle.ofWalk c hc) ↔ v ∈ c.support := by
  rw [mem_cycleVerts_iff, Walk.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil]
  simp only [SimpleCycle.mem_edges_ofWalk_iff]

theorem cycleVerts_finite {G : SimpleGraph V} (γ : SimpleCycle G) : (cycleVerts γ).Finite := by
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  refine (List.finite_toSet c.support).subset fun v hv ↦ ?_
  rwa [mem_cycleVerts_ofWalk_iff] at hv

lemma exists_cycleWalk_at {G : SimpleGraph V} (γ : SimpleCycle G) {x : V}
    (hx : x ∈ cycleVerts γ) :
    ∃ (c : G.Walk x x) (hc : c.IsCycle), SimpleCycle.ofWalk c hc = γ := by
  classical
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  have hxs : x ∈ c.support := (mem_cycleVerts_ofWalk_iff c hc x).mp hx
  exact ⟨c.rotate x hxs, hc.rotate hxs, SimpleCycle.ofWalk_rotate c hc hxs⟩

@[simp]
lemma cycleDist_self {G : SimpleGraph V} (γ : SimpleCycle G) (x : V) : cycleDist γ x x = 0 := by
  rw [cycleDist_def, SimpleGraph.dist_self]

lemma cycleDist_comm {G : SimpleGraph V} (γ : SimpleCycle G) (x y : V) :
    cycleDist γ x y = cycleDist γ y x := by
  rw [cycleDist_def, cycleDist_def, SimpleGraph.dist_comm]

private lemma mem_edgeSet_cycleGraph {G : SimpleGraph V} {γ : SimpleCycle G} {e : Sym2 V} :
    e ∈ (cycleGraph γ).edgeSet ↔ e ∈ γ.edges := by
  induction e using Sym2.ind with
  | _ a b => rw [SimpleGraph.mem_edgeSet, cycleGraph_adj]

lemma dist_le_cycleDist {G : SimpleGraph V} (γ : SimpleCycle G) {x y : V}
    (hx : x ∈ cycleVerts γ) (hy : y ∈ cycleVerts γ) :
    G.dist x y ≤ cycleDist γ x y := by
  classical
  by_cases hxy : x = y
  · subst hxy; simp
  obtain ⟨c, hc, hγ⟩ := exists_cycleWalk_at γ hx
  have hys : y ∈ c.support := by
    rw [← mem_cycleVerts_ofWalk_iff c hc, hγ]; exact hy
  let pC : (cycleGraph γ).Walk x y :=
    (c.takeUntil y hys).transfer (cycleGraph γ) fun e he ↦ by
      rw [mem_edgeSet_cycleGraph, ← hγ, SimpleCycle.mem_edges_ofWalk_iff]
      exact c.edges_takeUntil_subset_edges hys he
  obtain ⟨q, hq⟩ := pC.reachable.exists_walk_length_eq_dist
  rw [cycleDist_def, ← hq]
  simpa using G.dist_le (q.mapLe (cycleGraph_le γ))

theorem isIsometricCycle_iff_not_isNonIsometricCycle {G : SimpleGraph V} (γ : SimpleCycle G) :
    IsIsometricCycle G γ ↔ ¬ IsNonIsometricCycle G γ := by
  rw [isIsometricCycle_iff, isNonIsometricCycle_iff]
  push Not
  refine ⟨fun h x hx y hy ↦ (h x hx y hy).le, fun h x hx y hy ↦ ?_⟩
  exact le_antisymm (h x hx y hy) (dist_le_cycleDist γ hx hy)

private lemma isPath_dropUntil_of_isCycle [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {c : G.Walk x x} (hc : c.IsCycle) (hy : y ∈ c.support) (hne : x ≠ y) :
    (c.dropUntil y hy).IsPath := by
  have hrev := hc.reverse
  rw [← Walk.take_spec c hy, Walk.reverse_append] at hrev
  exact (Walk.isPath_reverse_iff _).mp
    (Walk.IsCycle.isPath_of_append_left (Walk.not_nil_of_ne hne.symm) hrev)

private lemma takeUntil_dropUntil_support_disjoint [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {c : G.Walk x x} (hc : c.IsCycle) (hy : y ∈ c.support) (_hne : x ≠ y) :
    ∀ z ∈ (c.takeUntil y hy).support, z ∈ (c.dropUntil y hy).support → z = x ∨ z = y := by
  intro z hz1 hz2
  by_cases hzx : z = x
  · exact Or.inl hzx
  · by_cases hzy : z = y
    · exact Or.inr hzy
    · exfalso
      have hcnt1 : 1 ≤ (c.takeUntil y hy).support.count z := List.count_pos_iff.mpr hz1
      have hsub := Walk.support_append (c.takeUntil y hy) (c.dropUntil y hy)
      rw [Walk.take_spec c hy] at hsub
      have hmem : z ∈ c.support := c.support_takeUntil_subset_support hy hz1
      have htot := hc.count_support_of_mem hmem hzx
      have hcnt_tail : 1 ≤ (c.dropUntil y hy).support.tail.count z := by
        refine List.count_pos_iff.mpr ?_
        have hhd : y :: (c.dropUntil y hy).support.tail = (c.dropUntil y hy).support :=
          Walk.cons_tail_support _
        rw [← hhd, List.mem_cons] at hz2
        exact hz2.resolve_left hzy
      have happ := congrArg (List.count z) hsub
      rw [List.count_append] at happ
      omega

/-- Splitting a simple cycle `γ` at two distinct vertices `x, y ∈ cycleVerts γ` yields two
internally vertex-disjoint and edge-disjoint paths `A₁, A₂ : G.Walk x y` whose edges partition
`γ.edges`. -/
theorem exists_arc_split [DecidableEq V] {G : SimpleGraph V} (γ : SimpleCycle G) {x y : V}
    (hx : x ∈ cycleVerts γ) (hy : y ∈ cycleVerts γ) (hne : x ≠ y) :
    ∃ A₁ A₂ : G.Walk x y, A₁.IsPath ∧ A₂.IsPath ∧
      (∀ z ∈ A₁.support, z ∈ A₂.support → z = x ∨ z = y) ∧
      Disjoint A₁.edges.toFinset A₂.edges.toFinset ∧
      A₁.edges.toFinset ∪ A₂.edges.toFinset = γ.edges ∧
      A₁.length + A₂.length = γ.length ∧ 1 ≤ A₁.length ∧ 1 ≤ A₂.length := by
  obtain ⟨c, hc, hγ⟩ := exists_cycleWalk_at γ hx
  have hys : y ∈ c.support := by
    rw [← mem_cycleVerts_ofWalk_iff c hc, hγ]; exact hy
  let A₁ : G.Walk x y := c.takeUntil y hys
  let A₂ : G.Walk x y := (c.dropUntil y hys).reverse
  have hp₁ : A₁.IsPath := hc.isPath_takeUntil hys
  have hp₂ : A₂.IsPath := (Walk.isPath_reverse_iff _).mpr (isPath_dropUntil_of_isCycle hc hys hne)
  have hdisj_v : ∀ z ∈ A₁.support, z ∈ A₂.support → z = x ∨ z = y := by
    intro z hz1 hz2
    rw [Walk.support_reverse, List.mem_reverse] at hz2
    exact takeUntil_dropUntil_support_disjoint hc hys hne z hz1 hz2
  have hdisj_list : A₁.edges.Disjoint (c.dropUntil y hys).edges :=
    hc.isTrail.disjoint_edges_takeUntil_dropUntil hys
  have hdisj_e : Disjoint A₁.edges.toFinset A₂.edges.toFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [List.mem_toFinset, Walk.edges_reverse, List.mem_reverse] at he2
    exact hdisj_list (List.mem_toFinset.mp he1) he2
  have hunion : A₁.edges.toFinset ∪ A₂.edges.toFinset = γ.edges := by
    ext e
    rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset, Walk.edges_reverse,
      List.mem_reverse, ← List.mem_append, ← Walk.edges_append, Walk.take_spec c hys,
      ← hγ, SimpleCycle.mem_edges_ofWalk_iff]
  have hlen : A₁.length + A₂.length = γ.length := by
    have heq := congrArg Walk.length (Walk.take_spec c hys)
    rw [Walk.length_append] at heq
    have hclen : c.length = γ.length := by rw [← hγ, SimpleCycle.length_ofWalk]
    simpa [A₁, A₂, Walk.length_reverse, hclen] using heq
  have h1 : 1 ≤ A₁.length := Nat.pos_of_ne_zero fun h ↦ hne (Walk.eq_of_length_eq_zero h)
  have h2 : 1 ≤ A₂.length := Nat.pos_of_ne_zero fun h ↦ hne (Walk.eq_of_length_eq_zero h)
  exact ⟨A₁, A₂, hp₁, hp₂, hdisj_v, hdisj_e, hunion, hlen, h1, h2⟩

private lemma walk_eq_suffix_of_arc {G : SimpleGraph V} {x y : V}
    (A₁ A₂ : G.Walk x y) (hp₁ : A₁.IsPath)
    (hdisj_v : ∀ z ∈ A₁.support, z ∈ A₂.support → z = x ∨ z = y) :
    ∀ (k : ℕ) {u : V} (p₁ : G.Walk x u) (q : G.Walk u y),
      q.length = k → ¬ p₁.Nil → p₁.append q = A₁ →
      ∀ (p : G.Walk u y), p.IsPath →
        (∀ e ∈ p.edges, e ∈ A₁.edges ∨ e ∈ A₂.edges) →
        (∀ e ∈ p.edges, e ∉ p₁.edges) →
        p = q := by
  intro k
  induction k with
  | zero =>
    intro u p₁ q hq0 _ _ p hp _ _
    cases q with
    | nil =>
      cases p with
      | nil => rfl
      | cons hp_adj p' =>
        exfalso
        exact Walk.not_nil_cons (Walk.isPath_iff_nil.mp hp)
    | cons _ _ => simp at hq0
  | succ k ih =>
    intro u p₁ q hqk hp₁_ne heq p hp hsub hdisj_p
    cases q with
    | nil => simp at hqk
    | @cons _ w _ h q' =>
      have hpq : (p₁.append (Walk.cons h q')).IsPath := heq ▸ hp₁
      have hu_ne_x : u ≠ x := by
        rintro rfl
        exact hp₁_ne (Walk.isPath_iff_nil.mp hpq.of_append_left)
      have hu_ne_y : u ≠ y := by
        rintro rfl
        have hnd := hpq.support_nodup
        rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append] at hnd
        exact hnd.2.2 u (Walk.end_mem_support p₁) u (Walk.end_mem_support q') rfl
      cases p with
      | nil => exact (hu_ne_y rfl).elim
      | @cons _ z _ hp_adj p' =>
        have he_mem : s(u, z) ∈ A₁.edges ∨ s(u, z) ∈ A₂.edges := hsub s(u, z) (by simp)
        have he_in : s(u, z) ∈ (p₁.append (Walk.cons h q')).edges := by
          rw [heq]
          refine he_mem.resolve_right fun heA₂ ↦ ?_
          have huA₁ : u ∈ A₁.support := by
            rw [← heq, Walk.support_append]
            exact List.mem_append_left _ (Walk.end_mem_support p₁)
          have huA₂ : u ∈ A₂.support := A₂.fst_mem_support_of_mem_edges heA₂
          rcases hdisj_v u huA₁ huA₂ with h1 | h2
          · exact hu_ne_x h1
          · exact hu_ne_y h2
        rw [Walk.edges_append, List.mem_append, Walk.edges_cons, List.mem_cons] at he_in
        have he_eq : s(u, z) = s(u, w) := by
          rcases he_in with hp₁_e | he_eq | hq'_e
          · exact absurd hp₁_e (hdisj_p s(u, z) (by simp))
          · exact he_eq
          · exfalso
            have hu_in_q' : u ∈ q'.support := q'.fst_mem_support_of_mem_edges hq'_e
            have hnd := hpq.support_nodup
            rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append] at hnd
            exact hnd.2.2 u (Walk.end_mem_support p₁) u hu_in_q' rfl
        have hzw : z = w :=
          (Sym2.eq_iff.mp he_eq).elim (fun k ↦ k.2) (fun k ↦ (hp_adj.ne k.2.symm).elim)
        subst hzw
        congr 1
        refine ih (p₁.concat h) q' (by simp only [Walk.length_cons] at hqk; omega)
          (by cases p₁ <;> simp [Walk.concat_nil]) (by rw [Walk.concat_append, heq]) p'
          hp.of_cons ?_ ?_
        · exact fun e he ↦ hsub e (List.mem_cons_of_mem _ he)
        · intro e he hep
          rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hep
          rcases hep with hep₁ | rfl
          · exact hdisj_p e (List.mem_cons_of_mem _ he) hep₁
          · have htr := hp.isTrail.edges_nodup
            rw [Walk.edges_cons, List.nodup_cons] at htr
            exact htr.1 he

private lemma path_eq_of_first_edge_in_arc {G : SimpleGraph V} {x y : V}
    (A₁ A₂ : G.Walk x y) (hp₁ : A₁.IsPath) (hne : x ≠ y)
    (hdisj_v : ∀ z ∈ A₁.support, z ∈ A₂.support → z = x ∨ z = y)
    (p : G.Walk x y) (hp : p.IsPath)
    (hsub : ∀ e ∈ p.edges, e ∈ A₁.edges ∨ e ∈ A₂.edges)
    (hfirst : s(x, p.snd) ∈ A₁.edges) :
    p = A₁ := by
  cases A₁ with
  | nil => exact (hne rfl).elim
  | @cons _ w₁ _ h₁ A₁' =>
    cases p with
    | nil => exact (hne rfl).elim
    | @cons _ z _ hp_adj p' =>
      rw [Walk.snd_cons, Walk.edges_cons, List.mem_cons] at hfirst
      have he_eq : s(x, z) = s(x, w₁) := by
        refine hfirst.resolve_right fun hin ↦ ?_
        have hx_sup : x ∈ A₁'.support := A₁'.fst_mem_support_of_mem_edges hin
        have hnd := hp₁.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 hx_sup
      have hzw₁ : z = w₁ :=
        (Sym2.eq_iff.mp he_eq).elim (fun k ↦ k.2) (fun k ↦ (hp_adj.ne k.2.symm).elim)
      subst hzw₁
      congr 1
      have hsub' : ∀ e ∈ p'.edges, e ∈ (Walk.cons h₁ A₁').edges ∨ e ∈ A₂.edges := fun e he ↦
        hsub e (by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ he)
      have hdisj' : ∀ e ∈ p'.edges, e ∉ (Walk.cons h₁ .nil : G.Walk x z).edges := by
        intro e he hep
        rw [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at hep
        subst hep
        have htr := hp.isTrail.edges_nodup
        rw [Walk.edges_cons, List.nodup_cons] at htr
        exact htr.1 he
      exact walk_eq_suffix_of_arc (Walk.cons h₁ A₁') A₂ hp₁ hdisj_v A₁'.length
        (Walk.cons h₁ .nil) A₁' rfl (by simp) (by simp) p' hp.of_cons hsub' hdisj'

/-- Any simple path `p : G.Walk x y` lying inside the edges of `γ` equals one of the two arcs
`A₁` or `A₂` splitting `γ` at `x, y`. -/
theorem cycle_path_eq_arc_or_arc [DecidableEq V] {G : SimpleGraph V} {γ : SimpleCycle G} {x y : V}
    (hne : x ≠ y) {A₁ A₂ : G.Walk x y}
    (hp₁ : A₁.IsPath) (hp₂ : A₂.IsPath)
    (hdisj_v : ∀ z ∈ A₁.support, z ∈ A₂.support → z = x ∨ z = y)
    (hunion : A₁.edges.toFinset ∪ A₂.edges.toFinset = γ.edges)
    {p : G.Walk x y} (hp : p.IsPath) (hsub : ∀ e ∈ p.edges, e ∈ γ.edges) :
    p = A₁ ∨ p = A₂ := by
  have hsub' : ∀ e ∈ p.edges, e ∈ A₁.edges ∨ e ∈ A₂.edges := fun e he ↦ by
    have hm : e ∈ A₁.edges.toFinset ∪ A₂.edges.toFinset := hunion ▸ hsub e he
    simpa [Finset.mem_union, List.mem_toFinset] using hm
  have hfirst_mem : s(x, p.snd) ∈ p.edges := by
    cases p with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp
  rcases hsub' s(x, p.snd) hfirst_mem with hf₁ | hf₂
  · exact Or.inl (path_eq_of_first_edge_in_arc A₁ A₂ hp₁ hne hdisj_v p hp hsub' hf₁)
  · have hdisj_v' : ∀ z ∈ A₂.support, z ∈ A₁.support → z = x ∨ z = y := fun z h2 h1 ↦
      hdisj_v z h1 h2
    have hsub'' : ∀ e ∈ p.edges, e ∈ A₂.edges ∨ e ∈ A₁.edges := fun e he ↦ (hsub' e he).symm
    exact Or.inr (path_eq_of_first_edge_in_arc A₂ A₁ hp₂ hne hdisj_v' p hp hsub'' hf₂)

/-- Exact formula for `cycleDist γ x y`: the minimum of the lengths of the two arcs splitting `γ`
between `x` and `y`. -/
theorem cycleDist_eq_min_arc_length [DecidableEq V] {G : SimpleGraph V} {γ : SimpleCycle G}
    {x y : V} (hne : x ≠ y) {A₁ A₂ : G.Walk x y}
    (hp₁ : A₁.IsPath) (hp₂ : A₂.IsPath)
    (hdisj_v : ∀ z ∈ A₁.support, z ∈ A₂.support → z = x ∨ z = y)
    (hunion : A₁.edges.toFinset ∪ A₂.edges.toFinset = γ.edges) :
    cycleDist γ x y = min A₁.length A₂.length := by
  let transferArc : ∀ (A : G.Walk x y), (∀ e ∈ A.edges, e ∈ γ.edges) → (cycleGraph γ).Walk x y :=
    fun A hA ↦ A.transfer (cycleGraph γ) fun e he ↦ by
      rw [mem_edgeSet_cycleGraph]; exact hA e he
  have hA₁_sub : ∀ e ∈ A₁.edges, e ∈ γ.edges := fun e he ↦
    hunion ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr he)
  have hA₂_sub : ∀ e ∈ A₂.edges, e ∈ γ.edges := fun e he ↦
    hunion ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr he)
  let t₁ := transferArc A₁ hA₁_sub
  let t₂ := transferArc A₂ hA₂_sub
  have hle₁ : cycleDist γ x y ≤ A₁.length := by
    rw [cycleDist_def]
    exact ((cycleGraph γ).dist_le t₁).trans_eq (by simp [t₁, transferArc])
  have hle₂ : cycleDist γ x y ≤ A₂.length := by
    rw [cycleDist_def]
    exact ((cycleGraph γ).dist_le t₂).trans_eq (by simp [t₂, transferArc])
  apply le_antisymm (le_min hle₁ hle₂)
  obtain ⟨q, hq⟩ := t₁.reachable.exists_walk_length_eq_dist
  let qG : G.Walk x y := (q.toPath : (cycleGraph γ).Walk x y).mapLe (cycleGraph_le γ)
  have hqG_path : qG.IsPath := (Walk.isPath_mapLe _).mpr q.toPath.isPath
  have hqG_sub : ∀ e ∈ qG.edges, e ∈ γ.edges := fun e he ↦ by
    rw [Walk.edges_mapLe_eq_edges] at he
    exact mem_edgeSet_cycleGraph.mp ((q.toPath : (cycleGraph γ).Walk x y).edges_subset_edgeSet he)
  have hqG_len : qG.length ≤ cycleDist γ x y := by
    rw [cycleDist_def, ← hq]
    calc qG.length = q.bypass.length := by simp [qG, Walk.toPath]
      _ ≤ q.length := Walk.length_bypass_le_length q
  rcases cycle_path_eq_arc_or_arc hne hp₁ hp₂ hdisj_v hunion hqG_path hqG_sub with
    rfl | rfl
  · exact (min_le_left _ _).trans hqG_len
  · exact (min_le_right _ _).trans hqG_len

lemma cycleDist_le_half {G : SimpleGraph V} (γ : SimpleCycle G) {x y : V}
    (hx : x ∈ cycleVerts γ) (hy : y ∈ cycleVerts γ) :
    cycleDist γ x y ≤ γ.length / 2 := by
  classical
  by_cases hxy : x = y
  · subst hxy; simp
  obtain ⟨A₁, A₂, hp₁, hp₂, hdv, _, hu, hl, _, _⟩ := exists_arc_split γ hx hy hxy
  rw [cycleDist_eq_min_arc_length hxy hp₁ hp₂ hdv hu]
  omega

private lemma isCycle_getVert_injOn {G : SimpleGraph V} {x : V} {c : G.Walk x x}
    (hc : c.IsCycle) : Set.InjOn c.getVert {k : ℕ | k < c.length} := by
  have h3 := hc.three_le_length
  intro i hi j hj heq
  exact hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq] at hi ⊢; omega)
    (by simp only [Set.mem_ofPred_eq] at hj ⊢; omega) heq

private lemma length_takeUntil_getVert [DecidableEq V] {G : SimpleGraph V} {x : V} {c : G.Walk x x}
    (hc : c.IsCycle) {k : ℕ} (hk0 : 0 < k) (hk : k < c.length) :
    (c.takeUntil (c.getVert k) (c.getVert_mem_support k)).length = k := by
  have hv := c.getVert_mem_support k
  have h3 := hc.three_le_length
  have hne : c.getVert k ≠ x := fun h ↦ by
    have h0 : 0 ∈ {j : ℕ | j < c.length} := by simp only [Set.mem_ofPred_eq]; omega
    have heq := isCycle_getVert_injOn hc hk h0 (by simpa [Walk.getVert_zero] using h)
    exact hk0.ne' heq
  have hlt : (c.takeUntil (c.getVert k) hv).length < c.length :=
    c.length_takeUntil_lt_length hv hne
  have hgv : c.getVert (c.takeUntil (c.getVert k) hv).length = c.getVert k :=
    c.getVert_length_takeUntil hv
  exact isCycle_getVert_injOn hc hlt hk hgv

private lemma exists_cons_of_ne {G : SimpleGraph V} {u v : V} (hne : u ≠ v) (w : G.Walk u v) :
    ∃ (z : V) (h : G.Adj u z) (r : G.Walk z v), w = Walk.cons h r := by
  cases w with
  | nil => exact (hne rfl).elim
  | @cons _ z _ h r => exact ⟨z, h, r, rfl⟩

private lemma cycleDist_eq_length_of_complement_concat [DecidableEq V] {G : SimpleGraph V}
    {γ : SimpleCycle G} {x u w : V} (hne : x ≠ u)
    {A : G.Walk x u} {B : G.Walk x w} (hA : A.IsPath) (hB : B.IsPath) (hadj : G.Adj w u)
    (huB : u ∉ B.support) (hAB_dv : ∀ z ∈ A.support, z ∈ B.support → z = x)
    (hunion : A.edges.toFinset ∪ (B.concat hadj).edges.toFinset = γ.edges)
    (hle : A.length ≤ B.length + 1) :
    cycleDist γ x u = A.length := by
  let C : G.Walk x u := B.concat hadj
  have hC_path : C.IsPath := by
    rw [Walk.isPath_def, Walk.support_concat, ← List.concat_eq_append, List.nodup_concat]
    exact ⟨huB, hB.support_nodup⟩
  have hC_dv : ∀ z ∈ A.support, z ∈ C.support → z = x ∨ z = u := fun z hz1 hz2 ↦ by
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz2
    rcases hz2 with hz2 | rfl
    · exact Or.inl (hAB_dv z hz1 hz2)
    · exact Or.inr rfl
  rw [cycleDist_eq_min_arc_length hne hA hC_path hC_dv hunion]
  have hClen : C.length = B.length + 1 := Walk.length_concat B hadj
  omega

/-- Even-length opposite-vertex decomposition: if `γ.length = 2 * n` (`2 ≤ n`) and
`x ∈ cycleVerts γ`, there exist antipodal vertex `y` at cycle distance `n` and its two cycle
neighbors `y₁ ≠ y₂` at cycle distance `n - 1`, connected to `x` by internally disjoint arcs
`A₁, A₂` of length `n - 1` covering `γ.edges \ {s(y₁, y), s(y₂, y)}`. -/
theorem exists_even_opposite_vertices [DecidableEq V] {G : SimpleGraph V} (γ : SimpleCycle G)
    {n : ℕ} (hn : 2 ≤ n) (hlen : γ.length = 2 * n) {x : V} (hx : x ∈ cycleVerts γ) :
    ∃ (y y₁ y₂ : V) (_ : G.Adj y₁ y) (_ : G.Adj y₂ y) (A₁ : G.Walk x y₁) (A₂ : G.Walk x y₂),
      y₁ ≠ y₂ ∧ y ≠ x ∧ y₁ ≠ x ∧ y₂ ≠ x ∧
      A₁.IsPath ∧ A₂.IsPath ∧ A₁.length = n - 1 ∧ A₂.length = n - 1 ∧
      y ∉ A₁.support ∧ y ∉ A₂.support ∧
      (∀ z ∈ A₁.support, z ∈ A₂.support → z = x) ∧
      s(y₁, y) ∈ γ.edges ∧ s(y₂, y) ∈ γ.edges ∧
      Disjoint A₁.edges.toFinset A₂.edges.toFinset ∧
      s(y₁, y) ∉ A₁.edges ∧ s(y₁, y) ∉ A₂.edges ∧
      s(y₂, y) ∉ A₁.edges ∧ s(y₂, y) ∉ A₂.edges ∧
      γ.edges = insert s(y₁, y) (insert s(y₂, y) (A₁.edges.toFinset ∪ A₂.edges.toFinset)) ∧
      y ∈ cycleVerts γ ∧ y₁ ∈ cycleVerts γ ∧ y₂ ∈ cycleVerts γ ∧
      cycleDist γ x y = n ∧ cycleDist γ x y₁ = n - 1 ∧ cycleDist γ x y₂ = n - 1 := by
  obtain ⟨c, hc, hγ⟩ := exists_cycleWalk_at γ hx
  have hclen : c.length = 2 * n := by rw [← SimpleCycle.length_ofWalk c hc, hγ]; exact hlen
  let y : V := c.getVert n
  have hy_supp : y ∈ c.support := c.getVert_mem_support n
  have hy_mem : y ∈ cycleVerts γ := by rw [← hγ, mem_cycleVerts_ofWalk_iff]; exact hy_supp
  have hyx : y ≠ x := fun h ↦ by
    have hn_mem : n ∈ {k : ℕ | k < c.length} := by simp only [Set.mem_ofPred_eq]; omega
    have h0_mem : 0 ∈ {k : ℕ | k < c.length} := by simp only [Set.mem_ofPred_eq]; omega
    have heq := isCycle_getVert_injOn hc hn_mem h0_mem (by simpa [y, Walk.getVert_zero] using h)
    omega
  let B₁ : G.Walk x y := c.takeUntil y hy_supp
  let B₂ : G.Walk x y := (c.dropUntil y hy_supp).reverse
  have hB₁_len : B₁.length = n :=
    length_takeUntil_getVert hc (by omega) (by omega : n < c.length)
  have hB_sum : B₁.length + B₂.length = 2 * n := by
    have heq := congrArg Walk.length (Walk.take_spec c hy_supp)
    rw [Walk.length_append] at heq
    simpa [B₁, B₂, Walk.length_reverse, hclen] using heq
  have hB₂_len : B₂.length = n := by omega
  have hB₁_path : B₁.IsPath := hc.isPath_takeUntil hy_supp
  have hB₂_path : B₂.IsPath :=
    (Walk.isPath_reverse_iff _).mpr (isPath_dropUntil_of_isCycle hc hy_supp hyx.symm)
  have hB_dv : ∀ z ∈ B₁.support, z ∈ B₂.support → z = x ∨ z = y := by
    intro z hz1 hz2
    rw [Walk.support_reverse, List.mem_reverse] at hz2
    exact takeUntil_dropUntil_support_disjoint hc hy_supp hyx.symm z hz1 hz2
  have hB_de : Disjoint B₁.edges.toFinset B₂.edges.toFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [List.mem_toFinset, Walk.edges_reverse, List.mem_reverse] at he2
    exact hc.isTrail.disjoint_edges_takeUntil_dropUntil hy_supp (List.mem_toFinset.mp he1) he2
  have hB_union : B₁.edges.toFinset ∪ B₂.edges.toFinset = γ.edges := by
    ext e
    rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset, Walk.edges_reverse,
      List.mem_reverse, ← List.mem_append, ← Walk.edges_append, Walk.take_spec c hy_supp,
      ← hγ, SimpleCycle.mem_edges_ofWalk_iff]
  obtain ⟨y₁, h₁r, r₁, hB₁r⟩ := exists_cons_of_ne hyx B₁.reverse
  obtain ⟨y₂, h₂r, r₂, hB₂r⟩ := exists_cons_of_ne hyx B₂.reverse
  let A₁ : G.Walk x y₁ := r₁.reverse
  let A₂ : G.Walk x y₂ := r₂.reverse
  have h₁ : G.Adj y₁ y := h₁r.symm
  have h₂ : G.Adj y₂ y := h₂r.symm
  have hB₁_eq : B₁ = A₁.concat h₁ := by
    have := congrArg Walk.reverse hB₁r
    simpa [A₁, h₁, Walk.concat_eq_append, Walk.reverse_reverse, Walk.reverse_cons] using this
  have hB₂_eq : B₂ = A₂.concat h₂ := by
    have := congrArg Walk.reverse hB₂r
    simpa [A₂, h₂, Walk.concat_eq_append, Walk.reverse_reverse, Walk.reverse_cons] using this
  have hA₁_len : A₁.length = n - 1 := by
    have := congrArg Walk.length hB₁_eq; rw [Walk.length_concat] at this; omega
  have hA₂_len : A₂.length = n - 1 := by
    have := congrArg Walk.length hB₂_eq; rw [Walk.length_concat] at this; omega
  have hB₁r_path : (Walk.cons h₁r r₁).IsPath :=
    hB₁r ▸ (Walk.isPath_reverse_iff B₁).mpr hB₁_path
  have hB₂r_path : (Walk.cons h₂r r₂).IsPath :=
    hB₂r ▸ (Walk.isPath_reverse_iff B₂).mpr hB₂_path
  have hA₁_path : A₁.IsPath := (Walk.isPath_reverse_iff r₁).mpr hB₁r_path.of_cons
  have hA₂_path : A₂.IsPath := (Walk.isPath_reverse_iff r₂).mpr hB₂r_path.of_cons
  have hy_not_A₁ : y ∉ A₁.support := by
    rw [Walk.support_reverse, List.mem_reverse]
    have hnd := hB₁r_path.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1
  have hy_not_A₂ : y ∉ A₂.support := by
    rw [Walk.support_reverse, List.mem_reverse]
    have hnd := hB₂r_path.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1
  have hnil0 : ∀ {w : G.Walk x x}, w.Nil → w.length = 0 := fun {w} hw ↦ by cases hw; rfl
  have hy₁x : y₁ ≠ x := fun h ↦ by
    subst h; have := hnil0 (Walk.isPath_iff_nil.mp hA₁_path); omega
  have hy₂x : y₂ ≠ x := fun h ↦ by
    subst h; have := hnil0 (Walk.isPath_iff_nil.mp hA₂_path); omega
  have hA₁_sub_B₁ : ∀ z ∈ A₁.support, z ∈ B₁.support := fun z hz ↦ by
    rw [hB₁_eq, Walk.support_concat]; exact List.mem_append_left _ hz
  have hA₂_sub_B₂ : ∀ z ∈ A₂.support, z ∈ B₂.support := fun z hz ↦ by
    rw [hB₂_eq, Walk.support_concat]; exact List.mem_append_left _ hz
  have hA_dv : ∀ z ∈ A₁.support, z ∈ A₂.support → z = x := fun z hz1 hz2 ↦ by
    rcases hB_dv z (hA₁_sub_B₁ z hz1) (hA₂_sub_B₂ z hz2) with rfl | rfl
    · rfl
    · exact (hy_not_A₁ hz1).elim
  have hy₁₂ : y₁ ≠ y₂ := fun h ↦ by
    subst h
    exact hy₁x (hA_dv y₁ (Walk.end_mem_support A₁) (Walk.end_mem_support A₂))
  have hB₁_edges : B₁.edges = A₁.edges ++ [s(y₁, y)] := by
    rw [hB₁_eq, Walk.edges_concat, List.concat_eq_append]
  have hB₂_edges : B₂.edges = A₂.edges ++ [s(y₂, y)] := by
    rw [hB₂_eq, Walk.edges_concat, List.concat_eq_append]
  have hs₁_not_A₁ : s(y₁, y) ∉ A₁.edges := fun hm ↦
    hy_not_A₁ (A₁.snd_mem_support_of_mem_edges hm)
  have hs₂_not_A₂ : s(y₂, y) ∉ A₂.edges := fun hm ↦
    hy_not_A₂ (A₂.snd_mem_support_of_mem_edges hm)
  have hs₁_in_B₁ : s(y₁, y) ∈ B₁.edges := by rw [hB₁_edges]; simp
  have hs₂_in_B₂ : s(y₂, y) ∈ B₂.edges := by rw [hB₂_edges]; simp
  have hs₁_not_B₂ : s(y₁, y) ∉ B₂.edges := fun hm ↦
    (Finset.disjoint_left.mp hB_de) (List.mem_toFinset.mpr hs₁_in_B₁)
      (List.mem_toFinset.mpr hm)
  have hs₂_not_B₁ : s(y₂, y) ∉ B₁.edges := fun hm ↦
    (Finset.disjoint_left.mp hB_de) (List.mem_toFinset.mpr hm)
      (List.mem_toFinset.mpr hs₂_in_B₂)
  have hs₁_not_A₂ : s(y₁, y) ∉ A₂.edges := fun hm ↦
    hs₁_not_B₂ (by rw [hB₂_edges]; exact List.mem_append_left _ hm)
  have hs₂_not_A₁ : s(y₂, y) ∉ A₁.edges := fun hm ↦
    hs₂_not_B₁ (by rw [hB₁_edges]; exact List.mem_append_left _ hm)
  have hA_de : Disjoint A₁.edges.toFinset A₂.edges.toFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hm1 : e ∈ B₁.edges.toFinset := by
      rw [List.mem_toFinset, hB₁_edges]
      exact List.mem_append_left _ (List.mem_toFinset.mp he1)
    have hm2 : e ∈ B₂.edges.toFinset := by
      rw [List.mem_toFinset, hB₂_edges]
      exact List.mem_append_left _ (List.mem_toFinset.mp he2)
    exact Finset.disjoint_left.mp hB_de hm1 hm2
  have hs₁_γ : s(y₁, y) ∈ γ.edges :=
    hB_union ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr hs₁_in_B₁)
  have hs₂_γ : s(y₂, y) ∈ γ.edges :=
    hB_union ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hs₂_in_B₂)
  have hγ_eq :
      γ.edges = insert s(y₁, y) (insert s(y₂, y) (A₁.edges.toFinset ∪ A₂.edges.toFinset)) := by
    rw [← hB_union, hB₁_edges, hB₂_edges]
    ext e
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_append, List.mem_singleton,
      Finset.mem_insert]
    tauto
  have hy₁_mem : y₁ ∈ cycleVerts γ := mem_cycleVerts_of_mem_edges hs₁_γ (Sym2.mem_mk_left _ _)
  have hy₂_mem : y₂ ∈ cycleVerts γ := mem_cycleVerts_of_mem_edges hs₂_γ (Sym2.mem_mk_left _ _)
  have hd_y : cycleDist γ x y = n := by
    rw [cycleDist_eq_min_arc_length hyx.symm hB₁_path hB₂_path hB_dv hB_union,
      hB₁_len, hB₂_len, min_self]
  have hy₁_not_B₂ : y₁ ∉ B₂.support := fun hm ↦ by
    rcases hB_dv y₁ (hA₁_sub_B₁ y₁ (Walk.end_mem_support A₁)) hm with rfl | rfl
    · exact hy₁x rfl
    · exact hy_not_A₁ (Walk.end_mem_support A₁)
  have hy₂_not_B₁ : y₂ ∉ B₁.support := fun hm ↦ by
    rcases hB_dv y₂ hm (hA₂_sub_B₂ y₂ (Walk.end_mem_support A₂)) with rfl | rfl
    · exact hy₂x rfl
    · exact hy_not_A₂ (Walk.end_mem_support A₂)
  have hd_y₁ : cycleDist γ x y₁ = n - 1 := by
    have h1 := cycleDist_eq_length_of_complement_concat hy₁x.symm hA₁_path hB₂_path h₁.symm
      hy₁_not_B₂ (fun z hz1 hz2 ↦ by
        rcases hB_dv z (hA₁_sub_B₁ z hz1) hz2 with rfl | rfl
        · rfl
        · exact (hy_not_A₁ hz1).elim)
      (by
        rw [← hB_union, hB₁_edges]
        ext e
        simp only [Finset.mem_union, List.mem_toFinset, Walk.edges_concat,
          List.concat_eq_append, List.mem_append, List.mem_singleton, Sym2.eq_swap]
        tauto)
      (by omega)
    exact h1.trans hA₁_len
  have hd_y₂ : cycleDist γ x y₂ = n - 1 := by
    have h2 := cycleDist_eq_length_of_complement_concat hy₂x.symm hA₂_path hB₁_path h₂.symm
      hy₂_not_B₁ (fun z hz1 hz2 ↦ by
        rcases hB_dv z hz2 (hA₂_sub_B₂ z hz1) with rfl | rfl
        · rfl
        · exact (hy_not_A₂ hz1).elim)
      (by
        rw [← hB_union, hB₂_edges]
        ext e
        simp only [Finset.mem_union, List.mem_toFinset, Walk.edges_concat,
          List.concat_eq_append, List.mem_append, List.mem_singleton, Sym2.eq_swap]
        tauto)
      (by omega)
    exact h2.trans hA₂_len
  exact ⟨y, y₁, y₂, h₁, h₂, A₁, A₂, hy₁₂, hyx, hy₁x, hy₂x, hA₁_path, hA₂_path,
    hA₁_len, hA₂_len, hy_not_A₁, hy_not_A₂, hA_dv, hs₁_γ, hs₂_γ, hA_de,
    hs₁_not_A₁, hs₁_not_A₂, hs₂_not_A₁, hs₂_not_A₂, hγ_eq, hy_mem, hy₁_mem, hy₂_mem,
    hd_y, hd_y₁, hd_y₂⟩

/-- Odd-length opposite-edge decomposition: if `γ.length = 2 * n + 1` (`1 ≤ n`) and
`x ∈ cycleVerts γ`, there exist opposite edge `s(y₁, y₂) ∈ γ.edges` and internally disjoint
arcs `A₁ : G.Walk x y₁`, `A₂ : G.Walk x y₂` of length `n` covering `γ.edges \ {s(y₁, y₂)}`. -/
theorem exists_odd_opposite_vertices [DecidableEq V] {G : SimpleGraph V} (γ : SimpleCycle G)
    {n : ℕ} (hn : 1 ≤ n) (hlen : γ.length = 2 * n + 1) {x : V} (hx : x ∈ cycleVerts γ) :
    ∃ (y₁ y₂ : V) (_ : G.Adj y₁ y₂) (A₁ : G.Walk x y₁) (A₂ : G.Walk x y₂),
      y₁ ≠ y₂ ∧ y₁ ≠ x ∧ y₂ ≠ x ∧
      A₁.IsPath ∧ A₂.IsPath ∧ A₁.length = n ∧ A₂.length = n ∧
      (∀ z ∈ A₁.support, z ∈ A₂.support → z = x) ∧
      s(y₁, y₂) ∈ γ.edges ∧ Disjoint A₁.edges.toFinset A₂.edges.toFinset ∧
      s(y₁, y₂) ∉ A₁.edges ∧ s(y₁, y₂) ∉ A₂.edges ∧
      γ.edges = insert s(y₁, y₂) (A₁.edges.toFinset ∪ A₂.edges.toFinset) ∧
      y₁ ∈ cycleVerts γ ∧ y₂ ∈ cycleVerts γ ∧
      cycleDist γ x y₁ = n ∧ cycleDist γ x y₂ = n := by
  obtain ⟨c, hc, hγ⟩ := exists_cycleWalk_at γ hx
  have hclen : c.length = 2 * n + 1 := by rw [← SimpleCycle.length_ofWalk c hc, hγ]; exact hlen
  let y₁ : V := c.getVert n
  have hy₁_supp : y₁ ∈ c.support := c.getVert_mem_support n
  have hy₁_mem : y₁ ∈ cycleVerts γ := by rw [← hγ, mem_cycleVerts_ofWalk_iff]; exact hy₁_supp
  have hy₁x : y₁ ≠ x := fun h ↦ by
    have hn_mem : n ∈ {k : ℕ | k < c.length} := by simp only [Set.mem_ofPred_eq]; omega
    have h0_mem : 0 ∈ {k : ℕ | k < c.length} := by simp only [Set.mem_ofPred_eq]; omega
    have heq := isCycle_getVert_injOn hc hn_mem h0_mem (by simpa [y₁, Walk.getVert_zero] using h)
    omega
  let A₁ : G.Walk x y₁ := c.takeUntil y₁ hy₁_supp
  let B₂ : G.Walk x y₁ := (c.dropUntil y₁ hy₁_supp).reverse
  have hA₁_len : A₁.length = n :=
    length_takeUntil_getVert hc (by omega) (by omega : n < c.length)
  have hB_sum : A₁.length + B₂.length = 2 * n + 1 := by
    have heq := congrArg Walk.length (Walk.take_spec c hy₁_supp)
    rw [Walk.length_append] at heq
    simpa [A₁, B₂, Walk.length_reverse, hclen] using heq
  have hB₂_len : B₂.length = n + 1 := by omega
  have hA₁_path : A₁.IsPath := hc.isPath_takeUntil hy₁_supp
  have hB₂_path : B₂.IsPath :=
    (Walk.isPath_reverse_iff _).mpr (isPath_dropUntil_of_isCycle hc hy₁_supp hy₁x.symm)
  have hB_dv : ∀ z ∈ A₁.support, z ∈ B₂.support → z = x ∨ z = y₁ := by
    intro z hz1 hz2
    rw [Walk.support_reverse, List.mem_reverse] at hz2
    exact takeUntil_dropUntil_support_disjoint hc hy₁_supp hy₁x.symm z hz1 hz2
  have hB_de : Disjoint A₁.edges.toFinset B₂.edges.toFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [List.mem_toFinset, Walk.edges_reverse, List.mem_reverse] at he2
    exact hc.isTrail.disjoint_edges_takeUntil_dropUntil hy₁_supp (List.mem_toFinset.mp he1) he2
  have hB_union : A₁.edges.toFinset ∪ B₂.edges.toFinset = γ.edges := by
    ext e
    rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset, Walk.edges_reverse,
      List.mem_reverse, ← List.mem_append, ← Walk.edges_append, Walk.take_spec c hy₁_supp,
      ← hγ, SimpleCycle.mem_edges_ofWalk_iff]
  obtain ⟨y₂, h₁₂, r₂, hB₂r⟩ := exists_cons_of_ne hy₁x B₂.reverse
  let A₂ : G.Walk x y₂ := r₂.reverse
  have hB₂_eq : B₂ = A₂.concat h₁₂.symm := by
    have := congrArg Walk.reverse hB₂r
    simpa [A₂, Walk.concat_eq_append, Walk.reverse_reverse, Walk.reverse_cons] using this
  have hA₂_len : A₂.length = n := by
    have := congrArg Walk.length hB₂_eq; rw [Walk.length_concat] at this; omega
  have hB₂r_path : (Walk.cons h₁₂ r₂).IsPath :=
    hB₂r ▸ (Walk.isPath_reverse_iff B₂).mpr hB₂_path
  have hA₂_path : A₂.IsPath := (Walk.isPath_reverse_iff r₂).mpr hB₂r_path.of_cons
  have hy₁_not_A₂ : y₁ ∉ A₂.support := by
    rw [Walk.support_reverse, List.mem_reverse]
    have hnd := hB₂r_path.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1
  have hnil0 : ∀ {w : G.Walk x x}, w.Nil → w.length = 0 := fun {w} hw ↦ by cases hw; rfl
  have hy₂x : y₂ ≠ x := fun h ↦ by
    subst h; have := hnil0 (Walk.isPath_iff_nil.mp hA₂_path); omega
  have hA₂_sub_B₂ : ∀ z ∈ A₂.support, z ∈ B₂.support := fun z hz ↦ by
    rw [hB₂_eq, Walk.support_concat]; exact List.mem_append_left _ hz
  have hA_dv : ∀ z ∈ A₁.support, z ∈ A₂.support → z = x := fun z hz1 hz2 ↦ by
    rcases hB_dv z hz1 (hA₂_sub_B₂ z hz2) with rfl | rfl
    · rfl
    · exact (hy₁_not_A₂ hz2).elim
  have hB₂_edges : B₂.edges = A₂.edges ++ [s(y₁, y₂)] := by
    rw [hB₂_eq, Walk.edges_concat, List.concat_eq_append, Sym2.eq_swap]
  have hs_not_A₂ : s(y₁, y₂) ∉ A₂.edges := fun hm ↦
    hy₁_not_A₂ (A₂.fst_mem_support_of_mem_edges hm)
  have hs_in_B₂ : s(y₁, y₂) ∈ B₂.edges := by rw [hB₂_edges]; simp
  have hs_not_A₁ : s(y₁, y₂) ∉ A₁.edges := fun hm ↦
    (Finset.disjoint_left.mp hB_de) (List.mem_toFinset.mpr hm)
      (List.mem_toFinset.mpr hs_in_B₂)
  have hA_de : Disjoint A₁.edges.toFinset A₂.edges.toFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact (Finset.disjoint_left.mp hB_de) he1 (List.mem_toFinset.mpr
      (by rw [hB₂_edges]; exact List.mem_append_left _ (List.mem_toFinset.mp he2)))
  have hs_γ : s(y₁, y₂) ∈ γ.edges :=
    hB_union ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hs_in_B₂)
  have hγ_eq : γ.edges = insert s(y₁, y₂) (A₁.edges.toFinset ∪ A₂.edges.toFinset) := by
    rw [← hB_union, hB₂_edges]
    ext e
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_append, List.mem_singleton,
      Finset.mem_insert]
    tauto
  have hy₂_mem : y₂ ∈ cycleVerts γ := mem_cycleVerts_of_mem_edges hs_γ (Sym2.mem_mk_right _ _)
  have hd_y₁ : cycleDist γ x y₁ = n := by
    rw [cycleDist_eq_min_arc_length hy₁x.symm hA₁_path hB₂_path hB_dv hB_union,
      hA₁_len, hB₂_len]
    omega
  have hd_y₂ : cycleDist γ x y₂ = n := by
    have h2 := cycleDist_eq_length_of_complement_concat hy₂x.symm hA₂_path hA₁_path h₁₂
      (fun hm ↦ hy₂x (hA_dv y₂ hm (Walk.end_mem_support A₂)))
      (fun z hz1 hz2 ↦ hA_dv z hz2 hz1)
      (by
        rw [hγ_eq]
        ext e
        simp only [Finset.mem_union, List.mem_toFinset, Walk.edges_concat,
          List.concat_eq_append, List.mem_append, List.mem_singleton, Finset.mem_insert]
        tauto)
      (by omega)
    exact h2.trans hA₂_len
  exact ⟨y₁, y₂, h₁₂, A₁, A₂, h₁₂.ne, hy₁x, hy₂x, hA₁_path, hA₂_path, hA₁_len, hA₂_len,
    hA_dv, hs_γ, hA_de, hs_not_A₁, hs_not_A₂, hγ_eq, hy₁_mem, hy₂_mem, hd_y₁, hd_y₂⟩

end CycleArcs

end Papers.arxiv_0807_1620
