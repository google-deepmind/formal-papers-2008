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

public import Papers.arxiv_0807_1620.TreeBranching

import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.FinCases

/-!
# Symmetric-Difference Helpers, Three-Path Remark, Lemma 2 Repair, and Lemma 1

Core Section 2 structural lemmas of Ren and Cao (`arXiv:0807.1620`): symmetric-difference parity
and detour swaps (`isTwosided_iff_of_symmDiff`, `simpleCycle_symmDiff_of_detour`), the 3-path
remark (`isIsometricCycle_of_threePathCondition`, `isIsometricCycle_of_isShortestCycle`), the
Lemma 2 counterexample (`c6ChordGraph`, `lemma2_literal_counterexample`) and repaired
isometric version (`lemma2_isometric`, `lemma2_branched_prefix`), isometric fundamental-cycle
membership (`isometric_onesided_lt_shortestTwosided_mem_fundamentalCycleSet`,
`isometric_odd_lt_shortestEven_mem_fundamentalCycleSet`), and Lemma 1
(`lemma1_nonIsometric_shortestTwosided`, `lemma1_mem_candidateCycleSet`).

## Source correspondence

`main.tex` (`arXiv:0807.1620`, Section 2): Remark (`217-220`),
Lemma 1 (`224-256`), Lemma 2 (`265-271`) and branched vertex (`275-280`).

## Formalization notes

Lemma 2 (`main.tex:265-271`) omits `IsIsometricCycle` (`(1)`), failing on `c6ChordGraph`.
-/

public section

namespace Papers.arxiv_0807_1620

open SimpleGraph
open scoped symmDiff

/-! ### 1. Symmetric-Difference Signature and Detour-Swap Helpers -/

section SymmDiffAndDetour

variable {V : Type*}

/-- If `γ.edges = γ₁.edges ∆ γ₂.edges`, then `γ` is `Π`-twosided iff `γ₁` and `γ₂` have the
same `Π`-twosidedness parity. -/
theorem isTwosided_iff_of_symmDiff [DecidableEq V] {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) {γ γ₁ γ₂ : SimpleCycle G}
    (h : γ.edges = γ₁.edges ∆ γ₂.edges) :
    scheme.IsTwosided γ ↔ (scheme.IsTwosided γ₁ ↔ scheme.IsTwosided γ₂) := by
  rw [GeneralizedEmbeddingScheme.isTwosided_def, GeneralizedEmbeddingScheme.isTwosided_def,
    GeneralizedEmbeddingScheme.isTwosided_def, h]
  exact scheme.isTwosidedEdgeSet_symmDiff γ₁.edges γ₂.edges

private lemma finset_symmDiff_replace_arc [DecidableEq V] (A B Q : Finset (Sym2 V))
    (hdAB : Disjoint A B) (hdQA : Disjoint Q A) (hdQB : Disjoint Q B) :
    Q ∪ B = (A ∪ B) ∆ (Q ∪ A) := by
  ext e; simp only [Finset.mem_symmDiff, Finset.mem_union]
  have d1 : e ∈ A → e ∉ B := fun h ↦ Finset.disjoint_left.mp hdAB h
  have d2 : e ∈ Q → e ∉ A := fun h ↦ Finset.disjoint_left.mp hdQA h
  have d3 : e ∈ Q → e ∉ B := fun h ↦ Finset.disjoint_left.mp hdQB h
  tauto

private lemma cycleVerts_of_walk_edges {G : SimpleGraph V} {γ : SimpleCycle G} {u v : V}
    {p : G.Walk u v} (hne : u ≠ v) (hsub : ∀ e ∈ p.edges, e ∈ γ.edges) :
    ∀ z ∈ p.support, z ∈ cycleVerts γ := fun z hz ↦ by
  obtain ⟨e, he, hze⟩ :=
    (Walk.mem_support_iff_exists_mem_edges_of_not_nil (Walk.not_nil_of_ne hne)).mp hz
  exact mem_cycleVerts_of_mem_edges (hsub e he) hze

private lemma walk_mem_support_of_mem_edges_mem {G : SimpleGraph V} {u v z : V}
    {p : G.Walk u v} {e : Sym2 V} (he : e ∈ p.edges) (hze : z ∈ e) : z ∈ p.support := by
  induction e using Sym2.ind with
  | _ a b => rcases Sym2.mem_iff.mp hze with rfl | rfl <;>
      [exact p.fst_mem_support_of_mem_edges he; exact p.snd_mem_support_of_mem_edges he]

private lemma walk_edges_toFinset_nonempty_of_ne [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (p : G.Walk u v) : p.edges.toFinset.Nonempty := by
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ w _ _ _ => exact ⟨s(u, w), List.mem_toFinset.mpr (by simp)⟩

private lemma simpleCycle_symmDiff_of_arc_complement [DecidableEq V] {G : SimpleGraph V}
    {γ δ : SimpleCycle G} {a b : V} (hab : a ≠ b)
    {A_seg B Q : G.Walk a b} (hB_path : B.IsPath) (hQ_path : Q.IsPath)
    (hQ_len : Q.length = A_seg.length) (hQ_disj : Disjoint Q.edges.toFinset γ.edges)
    (hQ_verts : ∀ z ∈ Q.support, z ∈ cycleVerts γ → z = a ∨ z = b)
    (hB_sub : ∀ e ∈ B.edges, e ∈ γ.edges) (hdAB : Disjoint A_seg.edges.toFinset B.edges.toFinset)
    (hu : A_seg.edges.toFinset ∪ B.edges.toFinset = γ.edges)
    (hlen : A_seg.length + B.length = γ.length)
    (hδ : δ.edges = Q.edges.toFinset ∪ A_seg.edges.toFinset) :
    ∃ γ' : SimpleCycle G, γ'.edges = γ.edges ∆ δ.edges ∧ γ'.length = γ.length := by
  have hQB_verts : ∀ z ∈ Q.support, z ∈ B.support → z = a ∨ z = b := fun z hzQ hzB ↦
    hQ_verts z hzQ (cycleVerts_of_walk_edges hab hB_sub z hzB)
  have hdQA := hQ_disj.mono_right (hu ▸ Finset.subset_union_left)
  have hdQB := hQ_disj.mono_right (hu ▸ Finset.subset_union_right)
  have hne : Q.edges.toFinset ≠ B.edges.toFinset := fun heq ↦ by
    obtain ⟨e, he⟩ := walk_edges_toFinset_nonempty_of_ne hab B
    exact Finset.disjoint_left.mp hdQB (heq ▸ he) he
  obtain ⟨γ', hγ'e, hγ'len, _⟩ := simpleCycle_of_two_paths hab hQ_path hB_path hQB_verts hne
  refine ⟨γ', ?_, by omega⟩
  rw [hγ'e, ← hu, hδ]; exact finset_symmDiff_replace_arc _ _ _ hdAB hdQA hdQB

/-- Detour-swap cycle helper: replacing an arc segment `A_seg` of `γ` by an internally
vertex-disjoint, edge-disjoint detour `Q` of equal length yields a simple cycle `γ'` with
`γ'.edges = γ.edges ∆ δ.edges` and `γ'.length = γ.length`. -/
theorem simpleCycle_symmDiff_of_detour [DecidableEq V] {G : SimpleGraph V}
    {γ δ : SimpleCycle G} {a b : V} (ha : a ∈ cycleVerts γ) (hb : b ∈ cycleVerts γ)
    (hab : a ≠ b) {A_seg Q : G.Walk a b} (hAseg_path : A_seg.IsPath)
    (hAseg_edges : ∀ e ∈ A_seg.edges, e ∈ γ.edges) (hQ_path : Q.IsPath)
    (hQ_len : Q.length = A_seg.length) (hQ_disj : Disjoint Q.edges.toFinset γ.edges)
    (hQ_verts : ∀ z ∈ Q.support, z ∈ cycleVerts γ → z = a ∨ z = b)
    (hδ : δ.edges = Q.edges.toFinset ∪ A_seg.edges.toFinset) :
    ∃ γ' : SimpleCycle G, γ'.edges = γ.edges ∆ δ.edges ∧ γ'.length = γ.length := by
  obtain ⟨A₁, A₂, hA₁, hA₂, hdv, hde, hu, hlen, _, _⟩ := exists_arc_split γ ha hb hab
  rcases cycle_path_eq_arc_or_arc hab hA₁ hA₂ hdv hu hAseg_path hAseg_edges with rfl | rfl
  · exact simpleCycle_symmDiff_of_arc_complement hab hA₂ hQ_path hQ_len hQ_disj hQ_verts
      (fun e he ↦ hu ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr he)) hde hu hlen hδ
  · exact simpleCycle_symmDiff_of_arc_complement hab hA₁ hQ_path hQ_len hQ_disj hQ_verts
      (fun e he ↦ hu ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr he))
      hde.symm (by rw [Finset.union_comm]; exact hu) (by rw [add_comm]; exact hlen) hδ

end SymmDiffAndDetour

/-! ### 2. Three-Path-Condition Remark (`main.tex:217-220`) -/

section ThreePathRemark

variable {V : Type*}

/-- **Remark (`arXiv:0807.1620`, Section 2)**: a shortest cycle in a cycle family `F` satisfying
Thomassen's 3-path-condition is isometric in `G`. -/
theorem isIsometricCycle_of_threePathCondition [DecidableEq V] {G : SimpleGraph V}
    {F : Set (SimpleCycle G)} (h3p : SatisfiesThreePathCondition G F)
    {γ : SimpleCycle G} (hγF : γ ∈ F) (hmin : ∀ γ' ∈ F, γ.length ≤ γ'.length) :
    IsIsometricCycle G γ := by
  rw [isIsometricCycle_iff_not_isNonIsometricCycle]; intro hnon
  obtain ⟨x, y, _, _, hne, A₁, A₂, hA₁, hA₂, hdv, hde, hu, _, _, hforall⟩ :=
    exists_shortcut_split_of_isNonIsometricCycle hnon
  obtain ⟨P, hP_len⟩ := A₁.reachable.exists_walk_length_eq_dist
  obtain ⟨hP_path, hP_verts, hP_disj, γ₁, γ₂, hγ₁e, hγ₂e, _, _, _, _, _⟩ := hforall P hP_len
  have hA₁_sub : ∀ e ∈ A₁.edges, e ∈ γ.edges := fun e he ↦
    hu ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr he)
  have hA₂_sub : ∀ e ∈ A₂.edges, e ∈ γ.edges := fun e he ↦
    hu ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr he)
  have hne₁₂ : A₁.edges.toFinset ≠ A₂.edges.toFinset := fun heq ↦ by
    obtain ⟨e, he⟩ := walk_edges_toFinset_nonempty_of_ne hne A₁
    exact Finset.disjoint_left.mp hde he (heq ▸ he)
  have hne₁P : A₁.edges.toFinset ≠ P.edges.toFinset := fun heq ↦ by
    obtain ⟨e, he⟩ := walk_edges_toFinset_nonempty_of_ne hne A₁
    exact Finset.disjoint_left.mp hP_disj (heq ▸ he) (hA₁_sub e (List.mem_toFinset.mp he))
  have hne₂P : A₂.edges.toFinset ≠ P.edges.toFinset := fun heq ↦ by
    obtain ⟨e, he⟩ := walk_edges_toFinset_nonempty_of_ne hne A₂
    exact Finset.disjoint_left.mp hP_disj (heq ▸ he) (hA₂_sub e (List.mem_toFinset.mp he))
  rw [satisfiesThreePathCondition_def] at h3p
  rcases h3p hne A₁ A₂ P hA₁ hA₂ hP_path hdv
    (fun z hz1 hzP ↦ hP_verts z hzP (cycleVerts_of_walk_edges hne hA₁_sub z hz1))
    (fun z hz2 hzP ↦ hP_verts z hzP (cycleVerts_of_walk_edges hne hA₂_sub z hz2))
    hne₁₂ hne₁P hne₂P γ γ₁ γ₂ hu.symm (hγ₁e.trans (Finset.union_comm _ _))
    (hγ₂e.trans (Finset.union_comm _ _)) hγF with h1 | h2
  · have := hmin γ₁ h1; omega
  · have := hmin γ₂ h2; omega

/-- Every shortest simple cycle of `G` is isometric. -/
theorem isIsometricCycle_of_isShortestCycle {G : SimpleGraph V} {γ : SimpleCycle G}
    (hshort : IsShortestCycle G γ) : IsIsometricCycle G γ := by
  classical
  rw [isShortestCycle_iff] at hshort
  refine isIsometricCycle_of_threePathCondition (F := Set.univ) ?_
    (Set.mem_univ γ) (fun γ' _ ↦ hshort γ')
  rw [satisfiesThreePathCondition_def]; intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact Or.inl (Set.mem_univ _)

end ThreePathRemark

/-! ### 3. Lemma 2 Literal-Statement Counterexample (`main.tex:265-271`) -/

section Lemma2Counterexample

/-- The 6-cycle `0-1-2-3-4-5-0` plus chord `s(0, 3)` on `Fin 6`, counterexample to the literal
statement of Lemma 2 without the isometric condition `(1)`. -/
def c6ChordGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet
    (({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 0), s(0, 3)} :
      Finset (Sym2 (Fin 6))) : Set (Sym2 (Fin 6)))

lemma c6ChordGraph_def :
    c6ChordGraph = SimpleGraph.fromEdgeSet
      (({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 0), s(0, 3)} :
        Finset (Sym2 (Fin 6))) : Set (Sym2 (Fin 6))) := by rfl

@[simp, grind =]
theorem c6ChordGraph_adj (u v : Fin 6) :
    c6ChordGraph.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 0), s(0, 3)} :
        Finset (Sym2 (Fin 6))) ∧ u ≠ v := by
  simp [c6ChordGraph_def, SimpleGraph.fromEdgeSet_adj]

/-- Scoped decidability instance for `c6ChordGraph.Adj`. -/
scoped instance instDecidableRelC6ChordGraphAdj : DecidableRel c6ChordGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (c6ChordGraph_adj u v).symm

/-- `c6ChordGraph` is connected. -/
theorem c6ChordGraph_connected : c6ChordGraph.Connected := by
  have hr : ∀ v : Fin 6, c6ChordGraph.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact .refl 0
    · exact (by decide : c6ChordGraph.Adj 0 1).reachable
    · exact (Walk.cons (by decide : c6ChordGraph.Adj 0 1) (.cons (by decide) .nil)).reachable
    · exact (by decide : c6ChordGraph.Adj 0 3).reachable
    · exact (Walk.cons (by decide : c6ChordGraph.Adj 0 5) (.cons (by decide) .nil)).reachable
    · exact (by decide : c6ChordGraph.Adj 0 5).reachable
  exact { preconnected := fun u v ↦ (hr u).symm.trans (hr v), nonempty := ⟨0⟩ }

/-- Generalized embedding scheme on `c6ChordGraph` assigning `-1` solely to `s(0, 3)`. -/
noncomputable def c6ChordScheme : GeneralizedEmbeddingScheme c6ChordGraph :=
  let h := exists_isGraphRotation c6ChordGraph
  { rot := h.choose, isGraphRotation := h.choose_spec,
    sig := fun e ↦ if e = s(0, 3) then -1 else 1 }

lemma c6ChordScheme_sig (e : Sym2 (Fin 6)) :
    c6ChordScheme.sig e = if e = s(0, 3) then -1 else 1 := by rfl

private def c6CycleWalk : c6ChordGraph.Walk 0 0 :=
  Walk.cons (by decide : c6ChordGraph.Adj 0 1) (Walk.cons (by decide : c6ChordGraph.Adj 1 2)
    (Walk.cons (by decide : c6ChordGraph.Adj 2 3) (Walk.cons (by decide : c6ChordGraph.Adj 3 4)
      (Walk.cons (by decide : c6ChordGraph.Adj 4 5) (Walk.cons (by decide) .nil)))))

private lemma c6CycleWalk_isCycle : c6CycleWalk.IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def]; exact ⟨by decide, by simp [c6CycleWalk], by decide⟩

/-- The outer 6-cycle `0-1-2-3-4-5-0` in `c6ChordGraph`. -/
def c6Cycle : SimpleCycle c6ChordGraph := SimpleCycle.ofWalk c6CycleWalk c6CycleWalk_isCycle

lemma c6Cycle_edges :
    c6Cycle.edges = ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 0)} :
      Finset (Sym2 (Fin 6))) := by
  ext e; rw [c6Cycle, SimpleCycle.mem_edges_ofWalk_iff]
  induction e using Sym2.ind with | _ a b => fin_cases a <;> fin_cases b <;> decide

lemma c6Cycle_length : c6Cycle.length = 6 := by
  rw [SimpleCycle.length_def, c6Cycle_edges]; decide

/-- `c6Cycle` is a shortest `Π`-twosided cycle of `(c6ChordGraph, c6ChordScheme)`. -/
theorem c6Cycle_isShortestTwosided :
    IsShortestTwosided c6ChordGraph c6ChordScheme c6Cycle := by
  rw [isShortestTwosided_iff]; refine ⟨?_, fun γ' h2 ↦ ?_⟩
  · rw [GeneralizedEmbeddingScheme.isTwosided_iff, edgeFinsetSign_def, c6Cycle_edges]
    simp only [c6ChordScheme_sig]; decide
  · have hno_chord : s(0, 3) ∉ γ'.edges := fun hs ↦ by
      rw [GeneralizedEmbeddingScheme.isTwosided_def,
        GeneralizedEmbeddingScheme.isTwosidedEdgeSet_iff_even_neg] at h2
      have hflt : (γ'.edges.filter fun e ↦ c6ChordScheme.sig e = -1) = {s(0, 3)} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_singleton, c6ChordScheme_sig]
        exact ⟨fun ⟨_, h⟩ ↦ by split_ifs at h with he; exacts [he, by cases h],
          fun h ↦ ⟨h ▸ hs, by simp [h]⟩⟩
      rw [hflt, Finset.card_singleton] at h2; exact absurd h2 (by decide)
    have hsub : γ'.edges ⊆ c6Cycle.edges := fun e he ↦ by
      have hedge := γ'.edges_subset_edgeSet he; rw [c6Cycle_edges]
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet, c6ChordGraph_adj] at hedge
        fin_cases a <;> fin_cases b <;>
          simp_all [show s((3 : Fin 6), 0) = s(0, 3) from Sym2.eq_swap]
    obtain ⟨e₀, he₀⟩ : γ'.edges.Nonempty := by
      rw [← Finset.card_pos, ← SimpleCycle.length_def]; have := γ'.three_le_length; omega
    have hv₀ : e₀.out.1 ∈ cycleVerts γ' :=
      mem_cycleVerts_of_mem_edges he₀ (Sym2.out_fst_mem e₀)
    have hflt_eq : ∀ v : Fin 6, v ∈ cycleVerts γ' →
        (γ'.edges.filter fun e' ↦ v ∈ e') = (c6Cycle.edges.filter fun e' ↦ v ∈ e') := by
      intro v hv; obtain ⟨e, he, hve⟩ := (mem_cycleVerts_iff γ' v).mp hv
      have hcardγ := γ'.card_edges_incident_of_mem ⟨e, he, hve⟩
      have hcard6 : (c6Cycle.edges.filter fun e' ↦ v ∈ e').card = 2 := by
        rw [c6Cycle_edges]; fin_cases v <;> decide
      exact Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hsub) (by omega)
    have hstep : ∀ v : Fin 6, v ∈ cycleVerts γ' → v + 1 ∈ cycleVerts γ' := fun v hv ↦ by
      have hs6 : s(v, v + 1) ∈ c6Cycle.edges := by rw [c6Cycle_edges]; fin_cases v <;> decide
      have hm : s(v, v + 1) ∈ (γ'.edges.filter fun e' ↦ v ∈ e') := by
        rw [hflt_eq v hv, Finset.mem_filter]; exact ⟨hs6, Sym2.mem_mk_left _ _⟩
      exact mem_cycleVerts_of_mem_edges (Finset.mem_filter.mp hm).1 (Sym2.mem_mk_right _ _)
    have hv1 := hstep _ hv₀; have hv2 := hstep _ hv1; have hv3 := hstep _ hv2
    have hv4 := hstep _ hv3; have hv5 := hstep _ hv4
    have hall : ∀ v : Fin 6, v ∈ cycleVerts γ' := fun v ↦ by
      generalize e₀.out.1 = a at hv₀ hv1 hv2 hv3 hv4 hv5
      fin_cases a <;> fin_cases v <;>
        (first | exact hv₀ | exact hv1 | exact hv2 | exact hv3 | exact hv4 | exact hv5)
    have hsup : c6Cycle.edges ⊆ γ'.edges := fun e he ↦ by
      have hm : e ∈ (γ'.edges.filter fun e'' ↦ e.out.1 ∈ e'') := by
        rw [hflt_eq e.out.1 (hall e.out.1), Finset.mem_filter]; exact ⟨he, Sym2.out_fst_mem e⟩
      exact (Finset.mem_filter.mp hm).1
    rw [SimpleCycle.length_def, SimpleCycle.length_def]; exact Finset.card_le_card hsup

/-- **Disproof of literal Lemma 2 (`arXiv:0807.1620`, `main.tex:265-271`)**: on `c6ChordGraph`
with `c6ChordScheme`, `c6Cycle` is shortest `Π`-twosided, `x = 1, u = 3, v = 5` have
`cycleDist c6Cycle x u = cycleDist c6Cycle x v = (c6Cycle.length - 1) / 2 = 2` with opposite
short arcs `A_u` (`1-2-3`) and `A_v` (`1-0-5`), yet shortest path `P` (`1-0-3`) shares `0`
with `A_v`. -/
theorem lemma2_literal_counterexample :
    c6ChordGraph.Connected ∧
    IsShortestTwosided c6ChordGraph c6ChordScheme c6Cycle ∧
    ∃ (x u v : Fin 6) (A_u : c6ChordGraph.Walk x u) (A_v : c6ChordGraph.Walk x v)
      (P : c6ChordGraph.Walk x u),
      x ∈ cycleVerts c6Cycle ∧ u ∈ cycleVerts c6Cycle ∧ v ∈ cycleVerts c6Cycle ∧ u ≠ v ∧
      A_u.IsPath ∧ A_v.IsPath ∧
      (∀ e ∈ A_u.edges, e ∈ c6Cycle.edges) ∧ (∀ e ∈ A_v.edges, e ∈ c6Cycle.edges) ∧
      (∀ z ∈ A_u.support, z ∈ A_v.support → z = x) ∧
      A_u.length = (c6Cycle.length - 1) / 2 ∧
      A_v.length = (c6Cycle.length - 1) / 2 ∧
      cycleDist c6Cycle x u = (c6Cycle.length - 1) / 2 ∧
      cycleDist c6Cycle x v = (c6Cycle.length - 1) / 2 ∧
      P.length = c6ChordGraph.dist x u ∧
      ∃ w : Fin 6, w ∈ P.support ∧ w ∈ A_v.support ∧ w ≠ x ∧ w ≠ v := by
  refine ⟨c6ChordGraph_connected, c6Cycle_isShortestTwosided, ?_⟩
  let A_u : c6ChordGraph.Walk 1 3 :=
    Walk.cons (by decide : c6ChordGraph.Adj 1 2) (.cons (by decide) .nil)
  let A_v : c6ChordGraph.Walk 1 5 :=
    Walk.cons (by decide : c6ChordGraph.Adj 1 0) (.cons (by decide) .nil)
  let P : c6ChordGraph.Walk 1 3 :=
    Walk.cons (by decide : c6ChordGraph.Adj 1 0) (.cons (by decide) .nil)
  let B_u : c6ChordGraph.Walk 1 3 := Walk.cons (by decide : c6ChordGraph.Adj 1 0)
    (.cons (by decide : c6ChordGraph.Adj 0 5)
      (.cons (by decide : c6ChordGraph.Adj 5 4) (.cons (by decide) .nil)))
  let B_v : c6ChordGraph.Walk 1 5 := Walk.cons (by decide : c6ChordGraph.Adj 1 2)
    (.cons (by decide : c6ChordGraph.Adj 2 3)
      (.cons (by decide : c6ChordGraph.Adj 3 4) (.cons (by decide) .nil)))
  have hAu_p : A_u.IsPath := by rw [Walk.isPath_def]; decide
  have hAv_p : A_v.IsPath := by rw [Walk.isPath_def]; decide
  have hdu : cycleDist c6Cycle 1 3 = (c6Cycle.length - 1) / 2 := by
    rw [cycleDist_eq_min_arc_length (by decide : (1 : Fin 6) ≠ 3) hAu_p
      (by rw [Walk.isPath_def]; decide : B_u.IsPath) (by decide)
      (by rw [c6Cycle_edges]; decide), c6Cycle_length]; decide
  have hdv : cycleDist c6Cycle 1 5 = (c6Cycle.length - 1) / 2 := by
    rw [cycleDist_eq_min_arc_length (by decide : (1 : Fin 6) ≠ 5) hAv_p
      (by rw [Walk.isPath_def]; decide : B_v.IsPath) (by decide)
      (by rw [c6Cycle_edges]; decide), c6Cycle_length]; decide
  have hP_dist : P.length = c6ChordGraph.dist 1 3 := by
    apply le_antisymm _ (c6ChordGraph.dist_le P); by_contra hlt; push Not at hlt
    have hdle1 : c6ChordGraph.dist 1 3 ≤ 1 := by change _ < 2 at hlt; omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdle1 with h0 | h1
    · exact (by decide : (1 : Fin 6) ≠ 3) (c6ChordGraph_connected.dist_eq_zero_iff.mp h0)
    · exact (by decide : ¬ c6ChordGraph.Adj 1 3) (SimpleGraph.dist_eq_one_iff_adj.mp h1)
  refine ⟨1, 3, 5, A_u, A_v, P, ?_, ?_, ?_, by decide, hAu_p, hAv_p,
    by rw [c6Cycle_edges]; decide, by rw [c6Cycle_edges]; decide,
    by decide, by rw [c6Cycle_length]; decide, by rw [c6Cycle_length]; decide,
    hdu, hdv, hP_dist, 0, by decide, by decide, by decide, by decide⟩
  · rw [mem_cycleVerts_iff, c6Cycle_edges]; exact ⟨s(0, 1), by decide, by decide⟩
  · rw [mem_cycleVerts_iff, c6Cycle_edges]; exact ⟨s(2, 3), by decide, by decide⟩
  · rw [mem_cycleVerts_iff, c6Cycle_edges]; exact ⟨s(4, 5), by decide, by decide⟩

end Lemma2Counterexample

section RepairedLemma2

variable {V : Type*}

private lemma isPath_append_of_support_disjoint {G : SimpleGraph V} {x y z : V}
    {p : G.Walk x y} {q : G.Walk y z} (hp : p.IsPath) (hq : q.IsPath)
    (hd : ∀ w ∈ p.support, w ∈ q.support → w = y) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append_eq_support_dropLast_append, List.nodup_append]
  refine ⟨hp.support_nodup.sublist (List.dropLast_sublist _), hq.support_nodup, ?_⟩
  intro w₁ hw1 w₂ hw2 hEq; subst hEq
  obtain rfl := hd w₁ (List.dropLast_subset _ hw1) hw2
  have h1 : p.support.dropLast ++ [w₁] = p.support := by
    have hdl := List.dropLast_append_getLast (Walk.support_ne_nil p)
    rwa [Walk.getLast_support p] at hdl
  have hnd := hp.support_nodup; rw [← h1, List.nodup_append] at hnd
  exact hnd.2.2 w₁ hw1 w₁ (by simp) rfl

private lemma cycleDist_le_walk_length {G : SimpleGraph V} (γ : SimpleCycle G) {u v : V}
    (p : G.Walk u v) (hsub : ∀ e ∈ p.edges, e ∈ γ.edges) : cycleDist γ u v ≤ p.length := by
  rw [cycleDist_def]
  let pC : (cycleGraph γ).Walk u v := p.transfer (cycleGraph γ) fun e he ↦ by
    induction e using Sym2.ind with
    | _ a b => rw [SimpleGraph.mem_edgeSet, cycleGraph_adj]; exact hsub s(a, b) he
  exact ((cycleGraph γ).dist_le pC).trans_eq (by simp [pC])

private lemma exists_complementary_arc [DecidableEq V] {G : SimpleGraph V} (γ : SimpleCycle G)
    {u v : V} (hu : u ∈ cycleVerts γ) (hv : v ∈ cycleVerts γ) (hne : u ≠ v)
    (p : G.Walk u v) (hp : p.IsPath) (hsub : ∀ e ∈ p.edges, e ∈ γ.edges) :
    ∃ q : G.Walk v u, q.IsPath ∧ (∀ e ∈ q.edges, e ∈ γ.edges) ∧
      (∀ z ∈ p.support, z ∈ q.support → z = u ∨ z = v) ∧
      Disjoint p.edges.toFinset q.edges.toFinset ∧ p.edges.toFinset ∪ q.edges.toFinset = γ.edges ∧
      p.length + q.length = γ.length ∧ 1 ≤ q.length := by
  obtain ⟨A₁, A₂, hA₁, hA₂, hdv, hde, hu_e, hlen, h1, h2⟩ := exists_arc_split γ hu hv hne
  rcases cycle_path_eq_arc_or_arc hne hA₁ hA₂ hdv hu_e hp hsub with rfl | rfl
  · refine ⟨A₂.reverse, (Walk.isPath_reverse_iff _).mpr hA₂, fun e he ↦ ?_,
      fun z hz1 hz2 ↦ hdv z hz1 (by simpa [Walk.support_reverse] using hz2),
      by simpa [Walk.edges_reverse] using hde, by simpa [Walk.edges_reverse] using hu_e,
      by simpa [Walk.length_reverse] using hlen, by simpa [Walk.length_reverse] using h2⟩
    rw [Walk.edges_reverse, List.mem_reverse] at he
    exact hu_e ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr he)
  · refine ⟨A₁.reverse, (Walk.isPath_reverse_iff _).mpr hA₁, fun e he ↦ ?_,
      fun z hz1 hz2 ↦ hdv z (by simpa [Walk.support_reverse] using hz2) hz1,
      by simpa [Walk.edges_reverse] using hde.symm,
      by simpa [Walk.edges_reverse, Finset.union_comm] using hu_e,
      by simpa [Walk.length_reverse, add_comm] using hlen, by simpa [Walk.length_reverse] using h1⟩
    rw [Walk.edges_reverse, List.mem_reverse] at he
    exact hu_e ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr he)

private lemma exists_opposite_arc_between_endpoints [DecidableEq V] {G : SimpleGraph V}
    (γ : SimpleCycle G) {x u v : V} (hu : u ∈ cycleVerts γ) (hv : v ∈ cycleVerts γ) (huv : u ≠ v)
    {A_u : G.Walk x u} {A_v : G.Walk x v} (hAu_path : A_u.IsPath) (hAv_path : A_v.IsPath)
    (hAu_sub : ∀ e ∈ A_u.edges, e ∈ γ.edges) (hAv_sub : ∀ e ∈ A_v.edges, e ∈ γ.edges)
    (hA_disj : ∀ z ∈ A_u.support, z ∈ A_v.support → z = x) :
    ∃ B_opp : G.Walk v u, B_opp.IsPath ∧
      (∀ z ∈ (A_u.reverse.append A_v).support, z ∈ B_opp.support → z = u ∨ z = v) ∧
      (A_u.reverse.append A_v).edges.toFinset ∪ B_opp.edges.toFinset = γ.edges ∧
      A_u.length + A_v.length + B_opp.length = γ.length ∧ 1 ≤ B_opp.length := by
  let W : G.Walk u v := A_u.reverse.append A_v
  have hW_path : W.IsPath := isPath_append_of_support_disjoint ((Walk.isPath_reverse_iff _).mpr
    hAu_path) hAv_path fun z hz1 hz2 ↦ hA_disj z (by simpa [Walk.support_reverse] using hz1) hz2
  have hW_sub : ∀ e ∈ W.edges, e ∈ γ.edges := fun e he ↦ by
    rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at he
    exact he.elim (hAu_sub e) (hAv_sub e)
  obtain ⟨B_opp, hB_path, _, hWB_dv, _, hWB_u, hWB_len, hB_pos⟩ :=
    exists_complementary_arc γ hu hv huv W hW_path hW_sub
  exact ⟨B_opp, hB_path, hWB_dv, hWB_u, by simpa [W] using hWB_len, hB_pos⟩

/-- **Repaired Lemma 2 (`arXiv:0807.1620`, Section 2, with distance condition `(1)`)**:
for an isometric simple cycle `γ` in `G` and vertices `x, u, v ∈ cycleVerts γ` (`u ≠ v`) with
opposite-side arcs `A_u : G.Walk x u` and `A_v : G.Walk x v` of length `(γ.length - 1) / 2`
meeting only at `x`, any shortest `(x, u)`-path `P : G.Walk x u` shares no inner vertex with
`A_v` (i.e. `P.support ∩ A_v.support ⊆ {x}`). -/
theorem lemma2_isometric {G : SimpleGraph V} {γ : SimpleCycle G}
    (hiso : IsIsometricCycle G γ) {x u v : V}
    (hx : x ∈ cycleVerts γ) (hu : u ∈ cycleVerts γ) (hv : v ∈ cycleVerts γ) (huv : u ≠ v)
    (A_u : G.Walk x u) (A_v : G.Walk x v) (hAu_path : A_u.IsPath) (hAv_path : A_v.IsPath)
    (hAu_sub : ∀ e ∈ A_u.edges, e ∈ γ.edges) (hAv_sub : ∀ e ∈ A_v.edges, e ∈ γ.edges)
    (hA_disj : ∀ z ∈ A_u.support, z ∈ A_v.support → z = x)
    (hAu_len : A_u.length = (γ.length - 1) / 2)
    (hAv_len : A_v.length = (γ.length - 1) / 2)
    {P : G.Walk x u} (hP_len : P.length = G.dist x u) :
    ∀ z ∈ P.support, z ∈ A_v.support → z = x := by
  classical
  have hγ3 := γ.three_le_length
  have hAu_pos : 1 ≤ A_u.length := by omega
  have hAv_pos : 1 ≤ A_v.length := by omega
  have hxu : x ≠ u := fun h ↦ by subst h; cases Walk.isPath_iff_nil.mp hAu_path; simp at hAu_pos
  have hxv : x ≠ v := fun h ↦ by subst h; cases Walk.isPath_iff_nil.mp hAv_path; simp at hAv_pos
  have hu_not_Av : u ∉ A_v.support :=
    fun hm ↦ hxu (hA_disj u (Walk.end_mem_support A_u) hm).symm
  have hv_not_Au : v ∉ A_u.support :=
    fun hm ↦ hxv (hA_disj v hm (Walk.end_mem_support A_v)).symm
  let W : G.Walk u v := A_u.reverse.append A_v
  obtain ⟨B_opp, hB_path, hWB_dv, hWB_u, hWB_len, hB_pos⟩ :=
    exists_opposite_arc_between_endpoints γ hu hv huv hAu_path hAv_path hAu_sub hAv_sub hA_disj
  have hd_xu : cycleDist γ x u ≤ A_u.length := cycleDist_le_walk_length γ A_u hAu_sub
  intro z hzP hzAv; by_contra hzx
  let A_xz := A_v.takeUntil z hzAv; let A_zv := A_v.dropUntil z hzAv
  have hzC : z ∈ cycleVerts γ := cycleVerts_of_walk_edges hxv hAv_sub z hzAv
  have hzu : z ≠ u := fun h ↦ hu_not_Av (h ▸ hzAv)
  have hAxz_path : A_xz.IsPath := hAv_path.takeUntil hzAv
  have hAzv_path : A_zv.IsPath := hAv_path.dropUntil hzAv
  have hAxz_sub : ∀ e ∈ A_xz.edges, e ∈ γ.edges := fun e he ↦
    hAv_sub e (A_v.edges_takeUntil_subset_edges hzAv he)
  have hAxz_pos : 1 ≤ A_xz.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hzx (Walk.eq_of_length_eq_zero h0).symm
  have hAv_sum : A_xz.length + A_zv.length = A_v.length := by
    rw [← Walk.length_append, Walk.take_spec A_v hzAv]
  obtain ⟨K_zx, hK_path, _, hK_dv, _, hK_u, hK_len, _⟩ :=
    exists_complementary_arc γ hx hzC (Ne.symm hzx) A_xz hAxz_path hAxz_sub
  have hd_xz : cycleDist γ x z = A_xz.length := by
    have hK_u' : A_xz.edges.toFinset ∪ K_zx.reverse.edges.toFinset = γ.edges := by
      simpa [Walk.edges_reverse] using hK_u
    have hK_dv' : ∀ w ∈ A_xz.support, w ∈ K_zx.reverse.support → w = x ∨ w = z := fun w h1 h2 ↦
      hK_dv w h1 (by simpa [Walk.support_reverse] using h2)
    rw [cycleDist_eq_min_arc_length (Ne.symm hzx) hAxz_path
      ((Walk.isPath_reverse_iff _).mpr hK_path) hK_dv' hK_u', Walk.length_reverse]; omega
  have hnd_tail : ∀ t ∈ A_xz.support, t ∈ A_zv.support → t = z := fun t ht1 ht2 ↦ by
    by_contra htz
    have hnd := hAv_path.support_nodup
    rw [← Walk.take_spec A_v hzAv, Walk.support_append, List.nodup_append] at hnd
    have ht_tail : t ∈ A_zv.support.tail := by
      rw [← Walk.cons_tail_support A_zv, List.mem_cons] at ht2; exact ht2.resolve_left htz
    exact hnd.2.2 t ht1 t ht_tail rfl
  let Arc₁ : G.Walk z u := A_xz.reverse.append A_u; let Arc₂ : G.Walk z u := A_zv.append B_opp
  have hArc₁_path : Arc₁.IsPath :=
    isPath_append_of_support_disjoint ((Walk.isPath_reverse_iff _).mpr hAxz_path) hAu_path
      fun w hw1 hw2 ↦ hA_disj w hw2
        (A_v.support_takeUntil_subset_support hzAv (by simpa [Walk.support_reverse] using hw1))
  have hArc₂_path : Arc₂.IsPath := isPath_append_of_support_disjoint hAzv_path hB_path
    fun w hw1 hw2 ↦ by
      have hwW : w ∈ W.support := Walk.support_subset_support_append_right _ _
        (A_v.support_dropUntil_subset_support hzAv hw1)
      exact (hWB_dv w hwW hw2).resolve_left fun hu_eq ↦ hu_not_Av
        (hu_eq ▸ A_v.support_dropUntil_subset_support hzAv hw1)
  have hArc_dv : ∀ w ∈ Arc₁.support, w ∈ Arc₂.support → w = z ∨ w = u := fun w hw1 hw2 ↦ by
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw1
    rw [Walk.mem_support_append_iff] at hw2
    rcases hw1 with hw_xz | hw_u <;> rcases hw2 with hw_zv | hw_B
    · exact Or.inl (hnd_tail w hw_xz hw_zv)
    · have hwW : w ∈ W.support := Walk.support_subset_support_append_right _ _
        (A_v.support_takeUntil_subset_support hzAv hw_xz)
      rcases hWB_dv w hwW hw_B with hwu | hwv
      · exact Or.inr hwu
      · subst hwv; exact Or.inl (hnd_tail _ hw_xz (Walk.end_mem_support A_zv))
    · have hwx : w = x := hA_disj w hw_u (A_v.support_dropUntil_subset_support hzAv hw_zv)
      subst hwx; exact absurd (hnd_tail _ (Walk.start_mem_support A_xz) hw_zv).symm hzx
    · have hwW : w ∈ W.support :=
        Walk.support_subset_support_append_left _ _ (by simpa [Walk.support_reverse] using hw_u)
      exact Or.inr ((hWB_dv w hwW hw_B).resolve_right fun hv_eq ↦ hv_not_Au (hv_eq ▸ hw_u))
  have hArc_u : Arc₁.edges.toFinset ∪ Arc₂.edges.toFinset = γ.edges := by
    have hAv_e : ∀ e : Sym2 V, e ∈ A_xz.edges ∨ e ∈ A_zv.edges ↔ e ∈ A_v.edges := fun e ↦ by
      rw [← List.mem_append, ← Walk.edges_append, Walk.take_spec A_v hzAv]
    ext e; rw [← hWB_u, Finset.mem_union, Finset.mem_union, List.mem_toFinset, List.mem_toFinset,
      List.mem_toFinset, List.mem_toFinset]
    simp only [Arc₁, Arc₂, Walk.edges_append, Walk.edges_reverse, List.mem_append,
      List.mem_reverse, ← hAv_e]
    constructor
    · rintro ((h | h) | (h | h)) <;> [exact Or.inl (Or.inr (Or.inl h)); exact Or.inl (Or.inl h);
        exact Or.inl (Or.inr (Or.inr h)); exact Or.inr h]
    · rintro ((h | h | h) | h) <;> [exact Or.inl (Or.inr h); exact Or.inl (Or.inl h);
        exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
  have hd_zu : cycleDist γ z u = min Arc₁.length Arc₂.length :=
    cycleDist_eq_min_arc_length hzu hArc₁_path hArc₂_path hArc_dv hArc_u
  have hP_split : G.dist x z + G.dist z u = G.dist x u := by
    have h1 := SimpleGraph.length_eq_dist_of_subwalk hP_len (P.isSubwalk_takeUntil hzP)
    have h2 := SimpleGraph.length_eq_dist_of_subwalk hP_len (P.isSubwalk_dropUntil hzP)
    have hsum : (P.takeUntil z hzP).length + (P.dropUntil z hzP).length = P.length := by
      rw [← Walk.length_append, Walk.take_spec P hzP]
    omega
  rw [isIsometricCycle_iff] at hiso
  have hiso_xz := hiso x hx z hzC; have hiso_zu := hiso z hzC u hu
  have hiso_xu := hiso x hx u hu
  have hlen1 : Arc₁.length = A_xz.length + A_u.length := by simp [Arc₁]
  have hlen2 : Arc₂.length = A_zv.length + B_opp.length := by simp [Arc₂]
  omega

private lemma cycleWalk_split_facts [DecidableEq V] {G : SimpleGraph V} {γ : SimpleCycle G}
    {x w : V} (hxw : x ≠ w) (c : G.Walk x x) (hc : c.IsCycle)
    (hγ : SimpleCycle.ofWalk c hc = γ) (hw : w ∈ c.support) :
    (c.takeUntil w hw).IsPath ∧ (c.dropUntil w hw).reverse.IsPath ∧
    (∀ z ∈ (c.takeUntil w hw).support,
      z ∈ (c.dropUntil w hw).reverse.support → z = x ∨ z = w) ∧
    (c.takeUntil w hw).edges.toFinset ∪ (c.dropUntil w hw).reverse.edges.toFinset = γ.edges ∧
    (c.takeUntil w hw).length + (c.dropUntil w hw).reverse.length = γ.length := by
  have hrev := hc.reverse; rw [← Walk.take_spec c hw, Walk.reverse_append] at hrev
  have hdrop : (c.dropUntil w hw).reverse.IsPath :=
    Walk.IsCycle.isPath_of_append_left (Walk.not_nil_of_ne hxw.symm) hrev
  have hdv : ∀ z ∈ (c.takeUntil w hw).support,
      z ∈ (c.dropUntil w hw).reverse.support → z = x ∨ z = w := fun z hz1 hz2 ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hz2
    by_cases hzx : z = x; · exact Or.inl hzx
    by_cases hzw : z = w; · exact Or.inr hzw
    exfalso
    have hsub := Walk.support_append (c.takeUntil w hw) (c.dropUntil w hw)
    rw [Walk.take_spec c hw] at hsub
    have htot := hc.count_support_of_mem (c.support_takeUntil_subset_support hw hz1) hzx
    have h1 : 1 ≤ (c.takeUntil w hw).support.count z := List.count_pos_iff.mpr hz1
    have h2 : 1 ≤ (c.dropUntil w hw).support.tail.count z := by
      refine List.count_pos_iff.mpr ?_
      rw [← Walk.cons_tail_support (c.dropUntil w hw), List.mem_cons] at hz2
      exact hz2.resolve_left hzw
    have happ := congrArg (List.count z) hsub; rw [List.count_append, htot] at happ; omega
  have hu : (c.takeUntil w hw).edges.toFinset ∪
      (c.dropUntil w hw).reverse.edges.toFinset = γ.edges := by
    ext e; rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset, Walk.edges_reverse,
      List.mem_reverse, ← List.mem_append, ← Walk.edges_append, Walk.take_spec c hw,
      ← hγ, SimpleCycle.mem_edges_ofWalk_iff]
  have hlen : (c.takeUntil w hw).length + (c.dropUntil w hw).reverse.length = γ.length := by
    have heq := congrArg Walk.length (Walk.take_spec c hw)
    have hclen : c.length = γ.length := by rw [← SimpleCycle.length_ofWalk c hc, hγ]
    rw [Walk.length_append, hclen] at heq; simpa [Walk.length_reverse] using heq
  exact ⟨hc.isPath_takeUntil hw, hdrop, hdv, hu, hlen⟩

private lemma opposite_arcs_of_takeUntil_eq [DecidableEq V] {G : SimpleGraph V}
    {γ : SimpleCycle G} {x u v : V} (hxu : x ≠ u) (hxv : x ≠ v)
    (c : G.Walk x x) (hc : c.IsCycle) (hγ : SimpleCycle.ofWalk c hc = γ)
    (hu_c : u ∈ c.support) (hv_c : v ∈ c.support)
    (hku : (c.takeUntil u hu_c).length = (γ.length - 1) / 2)
    (hkv : (c.takeUntil v hv_c).length = γ.length - (γ.length - 1) / 2) :
    ∃ (A_u : G.Walk x u) (A_v : G.Walk x v),
      A_u.IsPath ∧ A_v.IsPath ∧
      (∀ e ∈ A_u.edges, e ∈ γ.edges) ∧ (∀ e ∈ A_v.edges, e ∈ γ.edges) ∧
      (∀ z ∈ A_u.support, z ∈ A_v.support → z = x) ∧
      A_u.length = (γ.length - 1) / 2 ∧ A_v.length = (γ.length - 1) / 2 := by
  let A_u := c.takeUntil u hu_c; let A_v := (c.dropUntil v hv_c).reverse
  have hclen : c.length = γ.length := by rw [← SimpleCycle.length_ofWalk c hc, hγ]
  have hγ3 := γ.three_le_length
  obtain ⟨hAu_path, _, _, _, _⟩ := cycleWalk_split_facts hxu c hc hγ hu_c
  obtain ⟨_, hAv_path, _, _, _⟩ := cycleWalk_split_facts hxv c hc hγ hv_c
  have hAu_sub : ∀ e ∈ A_u.edges, e ∈ γ.edges := fun e he ↦ by
    rw [← hγ, SimpleCycle.mem_edges_ofWalk_iff]; exact c.edges_takeUntil_subset_edges hu_c he
  have hAv_sub : ∀ e ∈ A_v.edges, e ∈ γ.edges := fun e he ↦ by
    rw [Walk.edges_reverse, List.mem_reverse] at he
    rw [← hγ, SimpleCycle.mem_edges_ofWalk_iff]; exact c.edges_dropUntil_subset_edges hv_c he
  have hc_split_v : (c.takeUntil v hv_c).length + (c.dropUntil v hv_c).length = c.length := by
    rw [← Walk.length_append, Walk.take_spec c hv_c]
  have hdrop_len : (c.dropUntil v hv_c).length = (γ.length - 1) / 2 := by omega
  refine ⟨A_u, A_v, hAu_path, hAv_path, hAu_sub, hAv_sub, ?_, hku, by simpa [A_v] using hdrop_len⟩
  intro z hz1 hz2; rw [Walk.support_reverse, List.mem_reverse] at hz2
  obtain ⟨i, hiz, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz1
  obtain ⟨j, hjz, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz2
  have hi_c : c.getVert i = z := (c.getVert_takeUntil hu_c hi_le).symm.trans hiz
  have hj_c : c.getVert ((c.takeUntil v hv_c).length + j) = z := by
    have hget : ((c.takeUntil v hv_c).append (c.dropUntil v hv_c)).getVert
        ((c.takeUntil v hv_c).length + j) = (c.dropUntil v hv_c).getVert j := by
      rw [Walk.getVert_append]; split_ifs with hlt <;> [omega; simp]
    rw [Walk.take_spec c hv_c] at hget; exact hget.trans hjz
  by_cases htop : (c.takeUntil v hv_c).length + j = c.length
  · rw [htop, Walk.getVert_length] at hj_c; exact hj_c.symm
  · exfalso; have hAu_len_val : A_u.length = (γ.length - 1) / 2 := hku
    have hlt_c : (c.takeUntil v hv_c).length + j < c.length := by omega
    have hne_idx : i ≠ (c.takeUntil v hv_c).length + j := by omega
    exact hne_idx (hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) (hi_c.trans hj_c.symm))

private lemma exists_opposite_arcs_of_cycleDist {G : SimpleGraph V}
    (γ : SimpleCycle G) {x u v : V}
    (hx : x ∈ cycleVerts γ) (hu : u ∈ cycleVerts γ) (hv : v ∈ cycleVerts γ) (huv : u ≠ v)
    (hdu : cycleDist γ x u = (γ.length - 1) / 2)
    (hdv : cycleDist γ x v = (γ.length - 1) / 2) :
    ∃ (A_u : G.Walk x u) (A_v : G.Walk x v),
      A_u.IsPath ∧ A_v.IsPath ∧
      (∀ e ∈ A_u.edges, e ∈ γ.edges) ∧ (∀ e ∈ A_v.edges, e ∈ γ.edges) ∧
      (∀ z ∈ A_u.support, z ∈ A_v.support → z = x) ∧
      A_u.length = (γ.length - 1) / 2 ∧ A_v.length = (γ.length - 1) / 2 := by
  classical
  have hγ3 := γ.three_le_length
  have hxu : x ≠ u := by rintro rfl; simp at hdu; omega
  have hxv : x ≠ v := by rintro rfl; simp at hdv; omega
  obtain ⟨c, hc, hγ⟩ := exists_cycleWalk_at γ hx
  have hu_c : u ∈ c.support := by rwa [← mem_cycleVerts_ofWalk_iff c hc, hγ]
  have hv_c : v ∈ c.support := by rwa [← mem_cycleVerts_ofWalk_iff c hc, hγ]
  have hmin_eq : ∀ {w : V} (hw_c : w ∈ c.support) (hxw : x ≠ w),
      cycleDist γ x w =
        min (c.takeUntil w hw_c).length (γ.length - (c.takeUntil w hw_c).length) := by
    intro w hw_c hxw
    obtain ⟨hB₁, hB₂, hB_dv, hB_u, hlen⟩ := cycleWalk_split_facts hxw c hc hγ hw_c
    rw [cycleDist_eq_min_arc_length hxw hB₁ hB₂ hB_dv hB_u]; omega
  have hku_or : (c.takeUntil u hu_c).length = (γ.length - 1) / 2 ∨
      (c.takeUntil u hu_c).length = γ.length - (γ.length - 1) / 2 := by
    have := hmin_eq hu_c hxu; omega
  have hkv_or : (c.takeUntil v hv_c).length = (γ.length - 1) / 2 ∨
      (c.takeUntil v hv_c).length = γ.length - (γ.length - 1) / 2 := by
    have := hmin_eq hv_c hxv; omega
  have hkuv : (c.takeUntil u hu_c).length ≠ (c.takeUntil v hv_c).length := fun heq ↦
    huv ((c.getVert_length_takeUntil hu_c).symm.trans (heq ▸ c.getVert_length_takeUntil hv_c))
  rcases hku_or with hku1 | hku2 <;> rcases hkv_or with hkv1 | hkv2
  · exact absurd (hku1.trans hkv1.symm) hkuv
  · exact opposite_arcs_of_takeUntil_eq hxu hxv c hc hγ hu_c hv_c hku1 hkv2
  · obtain ⟨A_v, A_u, hAv, hAu, hAv_s, hAu_s, hdv', hAv_l, hAu_l⟩ :=
      opposite_arcs_of_takeUntil_eq hxv hxu c hc hγ hv_c hu_c hkv1 hku2
    exact ⟨A_u, A_v, hAu, hAv, hAu_s, hAv_s, fun z h1 h2 ↦ hdv' z h2 h1, hAu_l, hAv_l⟩
  · exact absurd (hku2.trans hkv2.symm) hkuv

/-- **Branched-vertex prefix corollary (`arXiv:0807.1620`, Section 2, `main.tex:275-280`)**:
for an isometric cycle `γ`, a BFS tree `T` rooted at `x ∈ cycleVerts γ`, and
`u ≠ v ∈ cycleVerts γ` with `cycleDist γ x u = cycleDist γ x v = (γ.length - 1) / 2`,
any common prefix `P₀` of the tree shortest paths to `u` and `v` shares no vertex other than `x`
with `cycleVerts γ`. -/
theorem lemma2_branched_prefix {G T : SimpleGraph V} {γ : SimpleCycle G} {x u v : V}
    (hiso : IsIsometricCycle G γ) (hBfs : IsBfsTree G x T)
    (hx : x ∈ cycleVerts γ) (hu : u ∈ cycleVerts γ) (hv : v ∈ cycleVerts γ) (huv : u ≠ v)
    (hdu : cycleDist γ x u = (γ.length - 1) / 2)
    (hdv : cycleDist γ x v = (γ.length - 1) / 2)
    {α : V} {P₀ : G.Walk x α} {P₁_tail : G.Walk α u} {P₂_tail : G.Walk α v}
    (hP₁ : (hBfs.isTree.uniquePath x u).mapLe hBfs.le = P₀.append P₁_tail)
    (hP₂ : (hBfs.isTree.uniquePath x v).mapLe hBfs.le = P₀.append P₂_tail) :
    ∀ z ∈ P₀.support, z ∈ cycleVerts γ → z = x := by
  classical
  obtain ⟨A_u, A_v, hAu_path, hAv_path, hAu_sub, hAv_sub, hA_disj, hAu_len, hAv_len⟩ :=
    exists_opposite_arcs_of_cycleDist γ hx hu hv huv hdu hdv
  let P₁ := (hBfs.isTree.uniquePath x u).mapLe hBfs.le
  let P₂ := (hBfs.isTree.uniquePath x v).mapLe hBfs.le
  have hP₁_len : P₁.length = G.dist x u := isBfsTree_uniquePath_mapLe_length hBfs u
  have hP₂_len : P₂.length = G.dist x v := isBfsTree_uniquePath_mapLe_length hBfs v
  have h1 := lemma2_isometric hiso hx hu hv huv A_u A_v hAu_path hAv_path hAu_sub hAv_sub
    hA_disj hAu_len hAv_len hP₁_len
  have h2 := lemma2_isometric hiso hx hv hu huv.symm A_v A_u hAv_path hAu_path hAv_sub hAu_sub
    (fun w h1 h2 ↦ hA_disj w h2 h1) hAv_len hAu_len hP₂_len
  have hγ3 := γ.three_le_length
  obtain ⟨B_opp, _, _, hWB_u, hWB_len, hB_pos⟩ :=
    exists_opposite_arc_between_endpoints γ hu hv huv hAu_path hAv_path hAu_sub hAv_sub hA_disj
  intro z hzP₀ hzC
  have hzP₁ : z ∈ P₁.support := by
    change z ∈ ((hBfs.isTree.uniquePath x u).mapLe hBfs.le).support
    rw [hP₁]; exact Walk.support_subset_support_append_left _ _ hzP₀
  have hzP₂ : z ∈ P₂.support := by
    change z ∈ ((hBfs.isTree.uniquePath x v).mapLe hBfs.le).support
    rw [hP₂]; exact Walk.support_subset_support_append_left _ _ hzP₀
  by_cases hzAv : z ∈ A_v.support; · exact h1 z hzP₁ hzAv
  by_cases hzAu : z ∈ A_u.support; · exact h2 z hzP₂ hzAu
  exfalso; obtain ⟨e, heγ, hze⟩ := (mem_cycleVerts_iff γ z).mp hzC
  rw [← hWB_u, Finset.mem_union] at heγ
  have heB : e ∈ B_opp.edges := heγ.elim (fun heW ↦ by
    have hzW := walk_mem_support_of_mem_edges_mem (List.mem_toFinset.mp heW) hze
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hzW
    exact (hzW.elim hzAu hzAv).elim) List.mem_toFinset.mp
  have hzB : z ∈ B_opp.support := walk_mem_support_of_mem_edges_mem heB hze
  have hzu : z ≠ u := fun h ↦ hzAu (h ▸ Walk.end_mem_support A_u)
  have hzv : z ≠ v := fun h ↦ hzAv (h ▸ Walk.end_mem_support A_v)
  have hB_le2 : B_opp.length ≤ 2 := by omega
  cases hBw : B_opp with
  | nil => simp [hBw] at hB_pos
  | @cons _ y _ h₁ r =>
    cases hr : r with
    | nil =>
      subst hBw hr; simp only [Walk.support_cons, Walk.support_nil, List.mem_cons] at hzB
      exact hzB.elim hzv (by simpa using hzu)
    | @cons _ w _ h₂ r' =>
      cases hr' : r' with
      | cons _ _ => have hl := congrArg Walk.length hBw; rw [hr, hr'] at hl; simp at hl; omega
      | nil =>
        subst hBw hr hr'
        have hzy : z = y := by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons] at hzB
          rcases hzB with rfl | rfl | h_in
          · exact (hzv rfl).elim
          · rfl
          · exact (hzu (by simpa using h_in)).elim
        subst hzy
        let C₁ : G.Walk x z := A_u.concat h₂.symm; let C₂ : G.Walk x z := A_v.concat h₁
        have hC₁_path : C₁.IsPath := by
          rw [Walk.isPath_def, Walk.support_concat, ← List.concat_eq_append, List.nodup_concat]
          exact ⟨hzAu, hAu_path.support_nodup⟩
        have hC₂_path : C₂.IsPath := by
          rw [Walk.isPath_def, Walk.support_concat, ← List.concat_eq_append, List.nodup_concat]
          exact ⟨hzAv, hAv_path.support_nodup⟩
        have hC_dv : ∀ t ∈ C₁.support, t ∈ C₂.support → t = x ∨ t = z := fun t ht1 ht2 ↦ by
          rw [Walk.support_concat, List.mem_append, List.mem_singleton] at ht1 ht2
          rcases ht1 with ht1 | rfl
          · rcases ht2 with ht2 | rfl; exacts [Or.inl (hA_disj t ht1 ht2), (hzAu ht1).elim]
          · exact Or.inr rfl
        have hC_u : C₁.edges.toFinset ∪ C₂.edges.toFinset = γ.edges := by
          ext e'; rw [← hWB_u, Finset.mem_union, Finset.mem_union, List.mem_toFinset,
            List.mem_toFinset, List.mem_toFinset, List.mem_toFinset]
          simp only [C₁, C₂, Walk.edges_append, Walk.edges_reverse, Walk.edges_concat,
            Walk.edges_cons, Walk.edges_nil, List.concat_eq_append, List.mem_append,
            List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_swap]
          constructor
          · rintro ((h | rfl) | (h | rfl)) <;>
              [exact Or.inl (Or.inl h); exact Or.inr (Or.inr rfl);
               exact Or.inl (Or.inr h); exact Or.inr (Or.inl rfl)]
          · rintro ((h | h) | (rfl | rfl)) <;>
              [exact Or.inl (Or.inl h); exact Or.inr (Or.inl h);
               exact Or.inr (Or.inr rfl); exact Or.inl (Or.inr rfl)]
        have hxz : x ≠ z := fun h ↦ hzAu (h ▸ Walk.start_mem_support A_u)
        have hd_xz : cycleDist γ x z = A_u.length + 1 := by
          rw [cycleDist_eq_min_arc_length hxz hC₁_path hC₂_path hC_dv hC_u]
          simp [C₁, C₂, Walk.length_concat, hAu_len, hAv_len]
        have hiso_xz := (isIsometricCycle_iff G γ).mp hiso x hx z hzC
        have hiso_xu := (isIsometricCycle_iff G γ).mp hiso x hx u hu
        have hle_P₁ : G.dist x z ≤ P₁.length :=
          (G.dist_le (P₁.takeUntil z hzP₁)).trans (P₁.length_takeUntil_le_length hzP₁)
        omega

end RepairedLemma2

/-! ### 4. Isometric Fundamental-Cycle Membership and Lemma 1 (`main.tex:224-256`) -/

section IsometricFundamentalAndLemma1

variable {V : Type*}

private lemma isometric_half_arc_edges_in_tree {G : SimpleGraph V}
    (sig : Sym2 V → ℤˣ) {T : V → SimpleGraph V} {x : V} (hBfs : IsBfsTree G x (T x))
    {γ : SimpleCycle G} (hiso : IsIsometricCycle G γ) (hneg : edgeFinsetSign sig γ.edges = -1)
    (hmin : ∀ σ : SimpleCycle G, edgeFinsetSign sig σ.edges = 1 → γ.length < σ.length)
    {u v : V} (hx : x ∈ cycleVerts γ) (hu : u ∈ cycleVerts γ) (hv : v ∈ cycleVerts γ)
    (huv : u ≠ v) (A : G.Walk x u) (B : G.Walk x v) (hA_p : A.IsPath) (hB_p : B.IsPath)
    (hA_s : ∀ e ∈ A.edges, e ∈ γ.edges) (hB_s : ∀ e ∈ B.edges, e ∈ γ.edges)
    (hAB_dv : ∀ z ∈ A.support, z ∈ B.support → z = x)
    (hA_len : A.length = (γ.length - 1) / 2) (hB_len : B.length = (γ.length - 1) / 2)
    (hA_cd : cycleDist γ x u = A.length) (hA_short : 2 * A.length < γ.length)
    (hc_sub : ∀ z ∈ ((hBfs.isTree.uniquePath x u).mapLe hBfs.le).support,
      z ∈ cycleVerts γ → z ∈ A.support ∨ z ∈ B.support) :
    ∀ e ∈ A.edges, e ∈ (T x).edgeSet := by
  classical
  let P := (hBfs.isTree.uniquePath x u).mapLe hBfs.le
  have hP_len : P.length = G.dist x u := isBfsTree_uniquePath_mapLe_length hBfs u
  have hlem := lemma2_isometric hiso hx hu hv huv A B hA_p hB_p hA_s hB_s hAB_dv
    hA_len hB_len hP_len
  have hP_arc : ∀ z ∈ P.support, z ∈ cycleVerts γ → z ∈ A.support := fun z hzP hzC ↦
    (hc_sub z hzP hzC).elim id fun hzB ↦ (hlem z hzP hzB).symm ▸ Walk.start_mem_support A
  have hA_eq : A.length = P.length := by
    rw [hP_len, ← (isIsometricCycle_iff G γ).mp hiso x hx u hu, hA_cd]
  have hP_eq : P = A := by
    by_contra hne
    obtain ⟨a, b, _, _, haC, hbC, hab, _, Q, _, A_seg, δ, _, hAseg_path, _, hAseg_edges,
      hQ_path, hQ_len, _, hQ_verts, hdQ, _, _, hδe, _, hδ_lt⟩ := exists_detour_in_arc_of_isometric
        hiso hx hu P A hP_len hA_p hA_s hA_eq hA_short hP_arc hne
    rcases Int.units_eq_one_or (edgeFinsetSign sig δ.edges) with hδ1 | hδn1
    · have := hmin δ hδ1; omega
    · obtain ⟨γ', hγ'e, hγ'len⟩ := simpleCycle_symmDiff_of_detour haC hbC hab hAseg_path
        hAseg_edges hQ_path hQ_len hdQ hQ_verts hδe
      have hγ'1 : edgeFinsetSign sig γ'.edges = 1 := by
        rw [hγ'e, edgeFinsetSign_symmDiff, hneg, hδn1]; decide
      have := hmin γ' hγ'1; omega
  intro e he; rw [← hP_eq, Walk.edges_mapLe_eq_edges] at he
  exact (hBfs.isTree.uniquePath x u).edges_subset_edgeSet he

private lemma mem_fundamentalCycleSet_of_all_edges_but_one {G : SimpleGraph V}
    {T : V → SimpleGraph V} {x : V} (hBfs : IsBfsTree G x (T x)) {γ : SimpleCycle G}
    {e₀ : Sym2 V} (he₀_mem : e₀ ∈ γ.edges)
    (hsub : ∀ e ∈ γ.edges, e ≠ e₀ → e ∈ (T x).edgeSet) :
    γ ∈ fundamentalCycleSet G T := by
  classical
  have he₀_not_T : e₀ ∉ (T x).edgeSet := fun he₀_T ↦ by
    have hall : ∀ e ∈ γ.edges, e ∈ (T x).edgeSet := fun e he ↦
      if h : e = e₀ then h ▸ he₀_T else hsub e he h
    obtain ⟨w, c, hc, hγ⟩ := γ.exists_ofWalk_eq
    let cT : (T x).Walk w w := c.transfer (T x) fun e he ↦
      hall e (by rw [← hγ, SimpleCycle.mem_edges_ofWalk_iff]; exact he)
    exact hBfs.isTree.isAcyclic cT ((Walk.isCycle_transfer _).mpr hc)
  have he₀_co : e₀ ∈ (G.coTree (T x)).edgeSet := by
    rw [SimpleGraph.edgeSet_coTree]; exact ⟨γ.edges_subset_edgeSet he₀_mem, he₀_not_T⟩
  exact (mem_fundamentalCycleSet_iff G T γ).mpr ⟨x, hBfs.le, hBfs.isTree, e₀, he₀_co,
    simpleCycle_eq_fundamentalSimpleCycle_of_subset hBfs.le hBfs.isTree γ he₀_mem he₀_co hsub⟩

private lemma isometric_even_midPath_subset_edges {G : SimpleGraph V}
    (sig : Sym2 V → ℤˣ) {γ : SimpleCycle G} (hiso : IsIsometricCycle G γ)
    (hneg : edgeFinsetSign sig γ.edges = -1)
    (hmin : ∀ σ : SimpleCycle G, edgeFinsetSign sig σ.edges = 1 → γ.length < σ.length)
    {n : ℕ} (hlen : γ.length = 2 * n) {x y : V} (hx : x ∈ cycleVerts γ)
    (hy : y ∈ cycleVerts γ) (hd_y : cycleDist γ x y = n)
    {P : G.Walk x y} (hP_len : P.length = G.dist x y) :
    ∀ e ∈ P.edges, e ∈ γ.edges := by
  classical
  by_contra hnot; push Not at hnot
  obtain ⟨a, b, haC, hbC, hab, Q, B₁, B₂, δ₁, δ₂, _, _, hQ_dist, hQ_le,
    hB₁_p, hB₂_p, hBu, hdB, _, _, hBlen, _, _, hδ₁l, hδ₂l, hδ_symm⟩ :=
    exists_detour_cycle_of_walk_not_subset hx hy hP_len hnot
  obtain ⟨C₁, C₂, hC₁, hC₂, hdvC, _, huC, _, _, _⟩ := exists_arc_split γ haC hbC hab
  have hB₁_s : ∀ e ∈ B₁.edges, e ∈ γ.edges := fun e he ↦
    hBu ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr he)
  have hB₂_s : ∀ e ∈ B₂.edges, e ∈ γ.edges := fun e he ↦
    hBu ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr he)
  have hB_ne : B₁.edges.toFinset ≠ B₂.edges.toFinset := fun heq ↦ by
    obtain ⟨e, he⟩ := walk_edges_toFinset_nonempty_of_ne hab B₁
    exact Finset.disjoint_left.mp hdB he (heq ▸ he)
  have hmin_eq : min C₁.length C₂.length = min B₁.length B₂.length := by
    rcases cycle_path_eq_arc_or_arc hab hC₁ hC₂ hdvC huC hB₁_p hB₁_s with rfl | rfl <;>
      rcases cycle_path_eq_arc_or_arc hab hC₁ hC₂ hdvC huC hB₂_p hB₂_s with h2 | h2
    · exact (hB_ne (congrArg (fun p : G.Walk a b ↦ p.edges.toFinset) h2.symm)).elim
    · rw [h2]
    · rw [h2, min_comm]
    · exact (hB_ne (congrArg (fun p : G.Walk a b ↦ p.edges.toFinset) h2.symm)).elim
  have hQ_eq : Q.length = min B₁.length B₂.length := by
    rw [hQ_dist, ← (isIsometricCycle_iff G γ).mp hiso a haC b hbC,
      cycleDist_eq_min_arc_length hab hC₁ hC₂ hdvC huC, hmin_eq]
  have hd_xy := (isIsometricCycle_iff G γ).mp hiso x hx y hy
  have hle_both : δ₁.length ≤ γ.length ∧ δ₂.length ≤ γ.length := by omega
  have hprod : edgeFinsetSign sig δ₁.edges * edgeFinsetSign sig δ₂.edges = -1 := by
    rw [← edgeFinsetSign_symmDiff, hδ_symm, hneg]
  rcases Int.units_eq_one_or (edgeFinsetSign sig δ₁.edges) with h1 | hn1 <;>
    rcases Int.units_eq_one_or (edgeFinsetSign sig δ₂.edges) with h2 | hn2
  · have := hmin δ₁ h1; omega
  · have := hmin δ₁ h1; omega
  · have := hmin δ₂ h2; omega
  · simp [hn1, hn2] at hprod

private lemma isometric_even_half_branch [DecidableEq V] {G : SimpleGraph V}
    (sig : Sym2 V → ℤˣ) {T : V → SimpleGraph V} {x : V} (hBfs : IsBfsTree G x (T x))
    {γ : SimpleCycle G} (hiso : IsIsometricCycle G γ) (hneg : edgeFinsetSign sig γ.edges = -1)
    (hmin : ∀ σ : SimpleCycle G, edgeFinsetSign sig σ.edges = 1 → γ.length < σ.length)
    {n : ℕ} (hn : 2 ≤ n) (hlen : γ.length = 2 * n) {y yₐ y_b : V}
    {hₐ : G.Adj yₐ y} (Aₐ : G.Walk x yₐ) (A_b : G.Walk x y_b)
    (hne_ab : yₐ ≠ y_b) (hAa_p : Aₐ.IsPath) (hAb_p : A_b.IsPath)
    (hAa_l : Aₐ.length = n - 1) (hAb_l : A_b.length = n - 1)
    (hdv : ∀ z ∈ Aₐ.support, z ∈ A_b.support → z = x) (hsb_γ : s(y_b, y) ∈ γ.edges)
    (hγ' : γ.edges = insert s(yₐ, y) (insert s(y_b, y) (Aₐ.edges.toFinset ∪ A_b.edges.toFinset)))
    (hx : x ∈ cycleVerts γ) (hyC : y ∈ cycleVerts γ) (hyaC : yₐ ∈ cycleVerts γ)
    (hybC : y_b ∈ cycleVerts γ) (hd_y : cycleDist γ x y = n) (hdb : cycleDist γ x y_b = n - 1)
    (hP_eq : ((hBfs.isTree.uniquePath x y).mapLe hBfs.le) = Aₐ.concat hₐ) :
    γ ∈ fundamentalCycleSet G T := by
  have hAa_s : ∀ e ∈ Aₐ.edges, e ∈ γ.edges := fun e he ↦ by
    rw [hγ']; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (List.mem_toFinset.mpr he)))
  have hAb_s : ∀ e ∈ A_b.edges, e ∈ γ.edges := fun e he ↦ by
    rw [hγ']; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (List.mem_toFinset.mpr he)))
  have hP_T : ∀ e ∈ ((hBfs.isTree.uniquePath x y).mapLe hBfs.le).edges, e ∈ (T x).edgeSet := by
    intro e he; rw [Walk.edges_mapLe_eq_edges] at he
    exact (hBfs.isTree.uniquePath x y).edges_subset_edgeSet he
  have hAa_T : ∀ e ∈ Aₐ.edges, e ∈ (T x).edgeSet := fun e he ↦ hP_T e (by
    rw [hP_eq, Walk.edges_concat, List.concat_eq_append]; exact List.mem_append_left _ he)
  have hsa_T : s(yₐ, y) ∈ (T x).edgeSet :=
    hP_T _ (by rw [hP_eq, Walk.edges_concat, List.concat_eq_append]; simp)
  let P_b := ((hBfs.isTree.uniquePath x y_b).mapLe hBfs.le)
  have hPb_len : P_b.length = G.dist x y_b := isBfsTree_uniquePath_mapLe_length hBfs y_b
  have hy_not_Pb : y ∉ P_b.support := fun hy_mem ↦ by
    have h1 : G.dist x y ≤ (P_b.takeUntil y hy_mem).length := G.dist_le _
    have h2 := P_b.length_takeUntil_le_length hy_mem
    have hd_xy := (isIsometricCycle_iff G γ).mp hiso x hx y hyC
    have hd_xb := (isIsometricCycle_iff G γ).mp hiso x hx y_b hybC; omega
  have hAb_T := isometric_half_arc_edges_in_tree sig hBfs hiso hneg hmin hx hybC hyaC
    hne_ab.symm A_b Aₐ hAb_p hAa_p hAb_s hAa_s (fun z h1 h2 ↦ hdv z h2 h1)
    (by omega) (by omega) (by rw [hdb, hAb_l]) (by omega) fun z hzP hzC ↦ by
      obtain ⟨e, heγ, hze⟩ := (mem_cycleVerts_iff γ z).mp hzC
      rw [hγ', Finset.mem_insert, Finset.mem_insert, Finset.mem_union,
        List.mem_toFinset, List.mem_toFinset] at heγ
      rcases heγ with rfl | rfl | heA | heB
      · rcases Sym2.mem_iff.mp hze with rfl | rfl
        · exact Or.inr (Walk.end_mem_support Aₐ)
        · exact (hy_not_Pb hzP).elim
      · rcases Sym2.mem_iff.mp hze with rfl | rfl
        · exact Or.inl (Walk.end_mem_support A_b)
        · exact (hy_not_Pb hzP).elim
      · exact Or.inr (walk_mem_support_of_mem_edges_mem heA hze)
      · exact Or.inl (walk_mem_support_of_mem_edges_mem heB hze)
  refine mem_fundamentalCycleSet_of_all_edges_but_one hBfs hsb_γ fun e he hne_e ↦ ?_
  rw [hγ', Finset.mem_insert, Finset.mem_insert, Finset.mem_union,
    List.mem_toFinset, List.mem_toFinset] at he
  rcases he with rfl | h_eq | heA | heB <;>
    [exact hsa_T; exact (hne_e h_eq).elim; exact hAa_T e heA; exact hAb_T e heB]

private lemma isometric_negSign_lt_posSign_mem_fundamentalCycleSet {G : SimpleGraph V}
    (sig : Sym2 V → ℤˣ) {T : V → SimpleGraph V}
    (hT : ∀ x : V, IsBfsTree G x (T x)) {γ : SimpleCycle G}
    (hiso : IsIsometricCycle G γ) (hneg : edgeFinsetSign sig γ.edges = -1)
    (hmin : ∀ σ : SimpleCycle G, edgeFinsetSign sig σ.edges = 1 → γ.length < σ.length) :
    γ ∈ fundamentalCycleSet G T := by
  classical
  have hγ3 := γ.three_le_length
  obtain ⟨e_any, he_any⟩ : γ.edges.Nonempty := by
    rw [← Finset.card_pos, ← SimpleCycle.length_def]; omega
  let x : V := e_any.out.1
  have hx : x ∈ cycleVerts γ := mem_cycleVerts_of_mem_edges he_any (Sym2.out_fst_mem e_any)
  rcases Nat.even_or_odd γ.length with ⟨n, hn_eq⟩ | ⟨n, hn_eq⟩
  · have hlen : γ.length = 2 * n := by omega
    have hn : 2 ≤ n := by omega
    obtain ⟨y, y₁, y₂, h₁, h₂, A₁, A₂, hy₁₂, hyx, _, _, hA₁_p, hA₂_p, hA₁_l, hA₂_l,
      hy_A₁, hy_A₂, hA_dv, hs₁_γ, hs₂_γ, _, _, _, _, _, hγ_eq, hyC, hy₁C, hy₂C,
      hd_y, hd_y₁, hd_y₂⟩ := exists_even_opposite_vertices γ hn hlen hx
    let P := ((hT x).isTree.uniquePath x y).mapLe (hT x).le
    have hP_len : P.length = G.dist x y := isBfsTree_uniquePath_mapLe_length (hT x) y
    have hP_sub := isometric_even_midPath_subset_edges sig hiso hneg hmin hlen hx hyC hd_y hP_len
    let B₁_xy : G.Walk x y := A₁.concat h₁; let B₂_xy : G.Walk x y := A₂.concat h₂
    have hB₁_xy : B₁_xy.IsPath := by
      rw [Walk.isPath_def, Walk.support_concat, ← List.concat_eq_append, List.nodup_concat]
      exact ⟨hy_A₁, hA₁_p.support_nodup⟩
    have hB₂_xy : B₂_xy.IsPath := by
      rw [Walk.isPath_def, Walk.support_concat, ← List.concat_eq_append, List.nodup_concat]
      exact ⟨hy_A₂, hA₂_p.support_nodup⟩
    have hBxy_dv : ∀ z ∈ B₁_xy.support, z ∈ B₂_xy.support → z = x ∨ z = y := fun z hz1 hz2 ↦ by
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz1 hz2
      rcases hz1 with hz1 | rfl
      · rcases hz2 with hz2 | rfl; exacts [Or.inl (hA_dv z hz1 hz2), (hy_A₁ hz1).elim]
      · exact Or.inr rfl
    have hBxy_u : B₁_xy.edges.toFinset ∪ B₂_xy.edges.toFinset = γ.edges := by
      ext e; rw [hγ_eq, Finset.mem_union, Finset.mem_insert, Finset.mem_insert, Finset.mem_union,
        List.mem_toFinset, List.mem_toFinset, List.mem_toFinset, List.mem_toFinset]
      simp only [B₁_xy, B₂_xy, Walk.edges_concat, List.concat_eq_append, List.mem_append,
        List.mem_singleton]
      constructor
      · rintro ((h | rfl) | (h | rfl)) <;> [exact Or.inr (Or.inr (Or.inl h)); exact Or.inl rfl;
          exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inl rfl)]
      · rintro (rfl | rfl | h | h) <;> [exact Or.inl (Or.inr rfl); exact Or.inr (Or.inr rfl);
          exact Or.inl (Or.inl h); exact Or.inr (Or.inl h)]
    rcases cycle_path_eq_arc_or_arc hyx.symm hB₁_xy hB₂_xy hBxy_dv hBxy_u
      (P.isPath_of_length_eq_dist hP_len) hP_sub with hP1 | hP2
    · exact isometric_even_half_branch sig (hT x) hiso hneg hmin hn hlen A₁ A₂ hy₁₂ hA₁_p
        hA₂_p hA₁_l hA₂_l hA_dv hs₂_γ hγ_eq hx hyC hy₁C hy₂C hd_y hd_y₂ hP1
    · have hγ_eq' : γ.edges = insert s(y₂, y)
          (insert s(y₁, y) (A₂.edges.toFinset ∪ A₁.edges.toFinset)) := by
        rw [hγ_eq, Finset.insert_comm s(y₁, y) s(y₂, y), Finset.union_comm A₁.edges.toFinset]
      exact isometric_even_half_branch sig (hT x) hiso hneg hmin hn hlen A₂ A₁ hy₁₂.symm
        hA₂_p hA₁_p hA₂_l hA₁_l (fun z h1 h2 ↦ hA_dv z h2 h1) hs₁_γ hγ_eq' hx hyC hy₂C hy₁C
        hd_y hd_y₁ hP2
  · have hlen : γ.length = 2 * n + 1 := by omega
    have hn : 1 ≤ n := by omega
    obtain ⟨y₁, y₂, _, A₁, A₂, hy₁₂, _, _, hA₁_p, hA₂_p, hA₁_l, hA₂_l, hA_dv, hs_γ, _,
      _, _, hγ_eq, hy₁C, hy₂C, hd_y₁, hd_y₂⟩ := exists_odd_opposite_vertices γ hn hlen hx
    have hA₁_s : ∀ e ∈ A₁.edges, e ∈ γ.edges := fun e he ↦ by
      rw [hγ_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (List.mem_toFinset.mpr he))
    have hA₂_s : ∀ e ∈ A₂.edges, e ∈ γ.edges := fun e he ↦ by
      rw [hγ_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (List.mem_toFinset.mpr he))
    have hall : ∀ z ∈ cycleVerts γ, z ∈ A₁.support ∨ z ∈ A₂.support := fun z hzC ↦ by
      obtain ⟨e, heγ, hze⟩ := (mem_cycleVerts_iff γ z).mp hzC
      rw [hγ_eq, Finset.mem_insert, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
        at heγ
      rcases heγ with rfl | he1 | he2
      · rcases Sym2.mem_iff.mp hze with rfl | rfl <;>
          [exact Or.inl (Walk.end_mem_support A₁); exact Or.inr (Walk.end_mem_support A₂)]
      · exact Or.inl (walk_mem_support_of_mem_edges_mem he1 hze)
      · exact Or.inr (walk_mem_support_of_mem_edges_mem he2 hze)
    have hA₁_T := isometric_half_arc_edges_in_tree sig (hT x) hiso hneg hmin hx hy₁C hy₂C
      hy₁₂ A₁ A₂ hA₁_p hA₂_p hA₁_s hA₂_s hA_dv (by omega) (by omega) (by rw [hd_y₁, hA₁_l])
      (by omega) fun z _ hzC ↦ hall z hzC
    have hA₂_T := isometric_half_arc_edges_in_tree sig (hT x) hiso hneg hmin hx hy₂C hy₁C
      hy₁₂.symm A₂ A₁ hA₂_p hA₁_p hA₂_s hA₁_s (fun z h1 h2 ↦ hA_dv z h2 h1) (by omega)
      (by omega) (by rw [hd_y₂, hA₂_l]) (by omega) fun z _ hzC ↦ (hall z hzC).symm
    refine mem_fundamentalCycleSet_of_all_edges_but_one (hT x) hs_γ fun e he hne_e ↦ ?_
    rw [hγ_eq, Finset.mem_insert, Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at he
    rcases he with rfl | he1 | he2
    · exact (hne_e rfl).elim
    · exact hA₁_T e he1
    · exact hA₂_T e he2

/-- **Isometric `Π`-onesided fundamental-cycle membership**: any isometric `Π`-onesided simple
cycle `γ` strictly shorter than every `Π`-twosided cycle of `(G, scheme)` lies in
`fundamentalCycleSet G T` (`\mathcal{C}_1(T)`). -/
theorem isometric_onesided_lt_shortestTwosided_mem_fundamentalCycleSet {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) {T : V → SimpleGraph V}
    (hT : ∀ x : V, IsBfsTree G x (T x)) {γ : SimpleCycle G}
    (hiso : IsIsometricCycle G γ) (h1 : scheme.IsOnesided γ)
    (hmin : ∀ σ : SimpleCycle G, scheme.IsTwosided σ → γ.length < σ.length) :
    γ ∈ fundamentalCycleSet G T := by
  rw [GeneralizedEmbeddingScheme.isOnesided_iff] at h1
  refine isometric_negSign_lt_posSign_mem_fundamentalCycleSet scheme.sig hT hiso h1 fun σ hσ ↦ ?_
  rw [← GeneralizedEmbeddingScheme.isTwosided_iff scheme σ] at hσ; exact hmin σ hσ

/-- **Isometric odd fundamental-cycle membership**: any isometric odd simple cycle `γ` strictly
shorter than every even simple cycle of `G` lies in `fundamentalCycleSet G T`. -/
theorem isometric_odd_lt_shortestEven_mem_fundamentalCycleSet {G : SimpleGraph V}
    {T : V → SimpleGraph V} (hT : ∀ x : V, IsBfsTree G x (T x)) {γ : SimpleCycle G}
    (hiso : IsIsometricCycle G γ) (hodd : Odd γ.length)
    (hmin : ∀ σ : SimpleCycle G, Even σ.length → γ.length < σ.length) :
    γ ∈ fundamentalCycleSet G T := by
  classical
  let sig : Sym2 V → ℤˣ := fun _ ↦ -1
  have hpow_odd : ∀ m : ℕ, (-1 : ℤˣ) ^ (2 * m + 1) = -1 := fun m ↦
    Units.ext (by simp [pow_add, pow_mul])
  have hsig_eq : ∀ σ : SimpleCycle G,
      edgeFinsetSign sig σ.edges = (-1 : ℤˣ) ^ σ.length := fun σ ↦ by
    rw [edgeFinsetSign_def, SimpleCycle.length_def]; exact Finset.prod_const (-1 : ℤˣ)
  have hneg : edgeFinsetSign sig γ.edges = -1 := by
    obtain ⟨m, hm⟩ := hodd; rw [hsig_eq, hm]; exact hpow_odd m
  refine isometric_negSign_lt_posSign_mem_fundamentalCycleSet sig hT hiso hneg fun σ hσ ↦ ?_
  rcases Nat.even_or_odd σ.length with hev | ⟨m, hm⟩
  · exact hmin σ hev
  · rw [hsig_eq, hm, hpow_odd m] at hσ; exact absurd hσ (by decide)

private lemma isIsometricCycle_of_onesided_lt_shortestTwosided {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) {C γ : SimpleCycle G}
    (hC_short : IsShortestTwosided G scheme C) (h1 : scheme.IsOnesided γ)
    (hlt : γ.length < C.length) : IsIsometricCycle G γ := by
  classical
  rw [isIsometricCycle_iff_not_isNonIsometricCycle]; intro hnon
  rw [isShortestTwosided_iff] at hC_short
  obtain ⟨x, y, _, _, _, A₁, _, _, _, _, _, _, _, _, hforall⟩ :=
    exists_shortcut_split_of_isNonIsometricCycle hnon
  obtain ⟨P, hP_len⟩ := A₁.reachable.exists_walk_length_eq_dist
  obtain ⟨_, _, _, γ₁, γ₂, _, _, _, _, hlt₁, hlt₂, hsymm⟩ := hforall P hP_len
  have heq_side := isTwosided_iff_of_symmDiff scheme hsymm
  rw [GeneralizedEmbeddingScheme.isOnesided_def] at h1
  by_cases hγ₁ : scheme.IsTwosided γ₁
  · have := hC_short.2 γ₁ hγ₁; omega
  · have hγ₂ : scheme.IsTwosided γ₂ := by
      by_contra hnot
      exact h1 (heq_side.mpr ⟨fun h ↦ (hγ₁ h).elim, fun h ↦ (hnot h).elim⟩)
    have := hC_short.2 γ₂ hγ₂; omega

/-- **Lemma 1 (`arXiv:0807.1620`, Section 2, `main.tex:224-227`)**: any non-isometric shortest
`Π`-twosided cycle `γ` decomposes as the symmetric difference of two isometric `Π`-onesided
fundamental cycles in `T`, so `γ ∈ twoCycleXorSet G T` (`\mathcal{C}_2(T)`). -/
theorem lemma1_nonIsometric_shortestTwosided [DecidableEq V] {G : SimpleGraph V}
    {scheme : GeneralizedEmbeddingScheme G} {T : V → SimpleGraph V}
    (hT : ∀ x : V, IsBfsTree G x (T x)) {γ : SimpleCycle G}
    (hshort : IsShortestTwosided G scheme γ) (hnon : IsNonIsometricCycle G γ) :
    γ ∈ twoCycleXorSet G T := by
  have hshort' := (isShortestTwosided_iff G scheme γ).mp hshort
  obtain ⟨x, y, _, _, _, A₁, _, _, _, _, _, _, _, _, hforall⟩ :=
    exists_shortcut_split_of_isNonIsometricCycle hnon
  obtain ⟨P, hP_len⟩ := A₁.reachable.exists_walk_length_eq_dist
  obtain ⟨_, _, _, γ₁, γ₂, _, _, _, _, hlt₁, hlt₂, hsymm⟩ := hforall P hP_len
  have heq_side := isTwosided_iff_of_symmDiff scheme hsymm
  have hnot₁ : scheme.IsOnesided γ₁ := (GeneralizedEmbeddingScheme.isOnesided_def scheme γ₁).mpr
    fun h ↦ by have := hshort'.2 γ₁ h; omega
  have hnot₂ : scheme.IsOnesided γ₂ := (GeneralizedEmbeddingScheme.isOnesided_def scheme γ₂).mpr
    fun h ↦ (GeneralizedEmbeddingScheme.isOnesided_def scheme γ₁).mp hnot₁
      ((heq_side.mp hshort'.1).mpr h)
  have hiso₁ := isIsometricCycle_of_onesided_lt_shortestTwosided scheme hshort hnot₁ hlt₁
  have hiso₂ := isIsometricCycle_of_onesided_lt_shortestTwosided scheme hshort hnot₂ hlt₂
  have hmem₁ := isometric_onesided_lt_shortestTwosided_mem_fundamentalCycleSet scheme hT hiso₁
    hnot₁ fun σ hσ ↦ hlt₁.trans_le (hshort'.2 σ hσ)
  have hmem₂ := isometric_onesided_lt_shortestTwosided_mem_fundamentalCycleSet scheme hT hiso₂
    hnot₂ fun σ hσ ↦ hlt₂.trans_le (hshort'.2 σ hσ)
  exact (mem_twoCycleXorSet_iff G T γ).mpr ⟨γ₁, hmem₁, γ₂, hmem₂, hsymm⟩

/-- Corollary of Lemma 1: any non-isometric shortest `Π`-twosided cycle lies in
`candidateCycleSet G T` (`\mathcal{C}(T)`). -/
theorem lemma1_mem_candidateCycleSet [DecidableEq V] {G : SimpleGraph V}
    {scheme : GeneralizedEmbeddingScheme G} {T : V → SimpleGraph V}
    (hT : ∀ x : V, IsBfsTree G x (T x)) {γ : SimpleCycle G}
    (hshort : IsShortestTwosided G scheme γ) (hnon : IsNonIsometricCycle G γ) :
    γ ∈ candidateCycleSet G T :=
  mem_candidateCycleSet_of_mem_twoCycleXorSet
    (lemma1_nonIsometric_shortestTwosided hT hshort hnon)

end IsometricFundamentalAndLemma1

end Papers.arxiv_0807_1620
