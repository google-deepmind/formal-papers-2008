module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Naeem, "Cohen-Macaulay monomial
   ideals of codimension 2", arXiv:0804.0475 (v1), https://arxiv.org/abs/0804.0475. Original paper
   copyright (c) 2008 Muhammad Naeem, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import Papers.arxiv_0804_0475.Defs

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Papers.arxiv_0804_0475.GenericTreeIdeal
import Papers.arxiv_0804_0475.HilbertBurchConverse
import Papers.arxiv_0804_0475.LinearResolutionTrees
import Papers.arxiv_0804_0475.RelationTrees
import Papers.arxiv_0804_0475.TaylorSyzygies

/-!
# Chordal Characterization of Taylor Graphs for Linear Codimension-2 Ideals

This module formalizes Theorem 2.6 and its 7-vertex example from
Muhammad Naeem, *Cohen-Macaulay monomial ideals of codimension 2* (`arXiv:0804.0475v1`),
under standard Lean axioms:

1. **Taylor-graph realization predicate**: `IsLinearCMCodimTwoTaylorGraph K G` asserts that `G` is
   isomorphic to `taylorGraph I` for some Cohen–Macaulay monomial ideal `I` of codimension `2`
   with a linear resolution over `K`.
2. **Necessity ((a) ⇒ (b))**: every cycle of length `k ≥ 3` in `taylorGraphOfIndexing u` spans a
   clique (`isClique_range_of_cycle_taylorGraphOfIndexing`), implying chordality
   (`isChordal_taylorGraphOfIndexing`) and pairwise subsingleton intersection of distinct maximal
   cliques (`subsingleton_inter_of_maximal_isClique_taylorGraphOfIndexing`).
3. **Sufficiency ((b) ⇒ (a))**: given a finite connected chordal graph `G` with `2 ≤ card V` whose
   distinct maximal cliques intersect in at most one vertex, rooting a junction tree of `G` with
   singleton separators yields a spanning tree `Γ ≤ G` and a linear-entry substituted tree ideal
   whose Taylor graph is `G` (`isLinearCMCodimTwoTaylorGraph_of_isChordal`).
4. **Main characterization and boundary / example witnesses**: `theorem_2_6`, `theorem_2_6_iff`,
   `theorem_2_6_cliqueOverlapDefect_iff`, the 1-vertex boundary counterexample
   `finOne_chordal_counterexample`, and the 7-vertex example `secTwoSevenVertexGraph`.

## Main declarations

* `Papers.arxiv_0804_0475.IsLinearCMCodimTwoTaylorGraph`
* `Papers.arxiv_0804_0475.isClique_range_of_cycle_taylorGraphOfIndexing`
* `Papers.arxiv_0804_0475.isChordal_taylorGraphOfIndexing`
* `Papers.arxiv_0804_0475.subsingleton_inter_of_maximal_isClique_taylorGraphOfIndexing`
* `Papers.arxiv_0804_0475.isLinearCMCodimTwoTaylorGraph_of_isChordal`
* `Papers.arxiv_0804_0475.theorem_2_6`
* `Papers.arxiv_0804_0475.theorem_2_6_iff`
* `Papers.arxiv_0804_0475.theorem_2_6_cliqueOverlapDefect_iff`
* `Papers.arxiv_0804_0475.finOne_chordal_counterexample`
* `Papers.arxiv_0804_0475.secTwoSevenVertexGraph`

## Source correspondence

* Theorem 2.6 (`main.tex` lines 951–1155):
  `IsLinearCMCodimTwoTaylorGraph`, `isClique_range_of_cycle_taylorGraphOfIndexing`,
  `isChordal_taylorGraphOfIndexing`, `subsingleton_inter_of_maximal_isClique_taylorGraphOfIndexing`,
  `isLinearCMCodimTwoTaylorGraph_of_isChordal`, `theorem_2_6`, `theorem_2_6_iff`,
  `theorem_2_6_cliqueOverlapDefect_iff`, `finOne_chordal_counterexample`.
* Section 2 7-vertex example (`main.tex` lines 1008–1104):
  `secTwoSevenVertexGraph`, `secTwoSevenVertexGraph_connected`, `secTwoSevenVertexGraph_isChordal`,
  `secTwoSevenVertexGraph_maximalCliques`, `secTwoSevenVertexGraph_subsingleton_inter`,
  `isLinearCMCodimTwoTaylorGraph_secTwoSevenVertexGraph`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_0804_0475

universe u v

/-! ### 1. Taylor-graph realization predicate -/

section RealizationPredicate

/-- A graph `G` is a Taylor graph of a Cohen–Macaulay monomial ideal of codimension `2` with
linear resolution over `K` if there exist `n : ℕ` and an ideal `I` of `MvPolynomial (Fin n) K`
satisfying `IsCohenMacaulayMonomialCodimTwo I`, `HasLinearResolution I`, and `G ≃g taylorGraph I`.
-/
def IsLinearCMCodimTwoTaylorGraph (K : Type v) [Field K] {V : Type u} (G : SimpleGraph V) :
    Prop :=
  ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)),
    IsCohenMacaulayMonomialCodimTwo I ∧ HasLinearResolution I ∧
      Nonempty (G ≃g taylorGraph I)

/-- Definitional unfolding of `IsLinearCMCodimTwoTaylorGraph`. -/
theorem isLinearCMCodimTwoTaylorGraph_def (K : Type v) [Field K] {V : Type u}
    (G : SimpleGraph V) :
    IsLinearCMCodimTwoTaylorGraph K G =
      ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)),
        IsCohenMacaulayMonomialCodimTwo I ∧ HasLinearResolution I ∧
          Nonempty (G ≃g taylorGraph I) := by rfl

/-- Characterization of `IsLinearCMCodimTwoTaylorGraph`. -/
theorem isLinearCMCodimTwoTaylorGraph_iff (K : Type v) [Field K] {V : Type u}
    {G : SimpleGraph V} :
    IsLinearCMCodimTwoTaylorGraph K G ↔
      ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)),
        IsCohenMacaulayMonomialCodimTwo I ∧ HasLinearResolution I ∧
          Nonempty (G ≃g taylorGraph I) := by rfl

/-- `IsLinearCMCodimTwoTaylorGraph` is invariant under graph isomorphism. -/
theorem IsLinearCMCodimTwoTaylorGraph.congr {K : Type v} [Field K] {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : IsLinearCMCodimTwoTaylorGraph K G) :
    IsLinearCMCodimTwoTaylorGraph K H := by
  obtain ⟨n, I, hCM, hlin, ⟨f⟩⟩ := (isLinearCMCodimTwoTaylorGraph_iff K).mp hG
  exact (isLinearCMCodimTwoTaylorGraph_iff K).mpr ⟨n, I, hCM, hlin, ⟨e.symm.trans f⟩⟩

end RealizationPredicate

/-! ### 2. Necessity: cycles in the Taylor graph span cliques -/

section DirectionAToB

private lemma fin_ofNat_succ {k : ℕ} [NeZero k] (t : ℕ) :
    Fin.ofNat k (t + 1) = Fin.ofNat k t + 1 := by
  ext
  simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one']
  rw [Nat.add_mod]

private lemma not_isAcyclic_of_cycle_fin {V : Type*} {Γ : SimpleGraph V} {k : ℕ} [NeZero k]
    (hk : 3 ≤ k) {v : Fin k → V} (hv_inj : Function.Injective v)
    (hadj : ∀ i : Fin k, Γ.Adj (v i) (v (i + 1))) : ¬ Γ.IsAcyclic := by
  have hfin_add_one : ∀ (r : ℕ) (hr : r < k),
      (⟨r, hr⟩ : Fin k) + 1 = ⟨(r + 1) % k, Nat.mod_lt _ (by omega)⟩ := fun r hr ↦ by
    ext; simp only [Fin.val_add, Fin.val_one']
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl k), ← Nat.add_mod]
  have hpath_from : ∀ (d : ℕ) (r : ℕ) (_hr1 : 1 ≤ r) (_hr : r + d = k) (_hd : 1 ≤ d),
      ∃ p : Γ.Walk (v ⟨r, by omega⟩) (v 0), p.IsPath ∧
        (∀ x ∈ p.support, x = v 0 ∨ ∃ j : Fin k, r ≤ j.1 ∧ x = v j) ∧
        (∀ e ∈ p.edges, ∃ j : Fin k, r ≤ j.1 ∧ e = s(v j, v (j + 1))) := by
    intro d
    induction d with
    | zero => intro _ _ _ hd; omega
    | succ d ih =>
      intro r hr1 hr _
      by_cases hd0 : d = 0
      · subst hd0
        have hfin : (⟨r, by omega⟩ : Fin k) + 1 = 0 := by
          rw [hfin_add_one r (by omega)]
          ext; exact show (r + 1) % k = 0 by rw [show r + 1 = k by omega, Nat.mod_self]
        have hadj_last : Γ.Adj (v ⟨r, by omega⟩) (v 0) := hfin ▸ hadj ⟨r, by omega⟩
        refine ⟨SimpleGraph.Walk.cons hadj_last .nil,
          SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj_last.ne]),
          fun x hx ↦ ?_, fun e he ↦ ?_⟩
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Or.inr ⟨⟨r, by omega⟩, le_rfl, rfl⟩
          · exact Or.inl rfl
        · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton]
            at he
          exact ⟨⟨r, by omega⟩, le_rfl, by rw [hfin, he]⟩
      · obtain ⟨q, hq_path, hq_supp, hq_edges⟩ := ih (r + 1) (by omega) (by omega) (by omega)
        have hr_lt : r + 1 < k := by omega
        have hfin : (⟨r, by omega⟩ : Fin k) + 1 = ⟨r + 1, hr_lt⟩ := by
          rw [hfin_add_one r (by omega)]; ext; exact Nat.mod_eq_of_lt hr_lt
        have hadj_r : Γ.Adj (v ⟨r, by omega⟩) (v ⟨r + 1, hr_lt⟩) := hfin ▸ hadj ⟨r, by omega⟩
        have hnotmem : v ⟨r, by omega⟩ ∉ q.support := fun hmem ↦ by
          rcases hq_supp _ hmem with h0 | ⟨j, hj_ge, hj_eq⟩
          · have hval := congrArg Fin.val (hv_inj h0); simp at hval; omega
          · have hval := congrArg Fin.val (hv_inj hj_eq); dsimp only at hval; omega
        refine ⟨SimpleGraph.Walk.cons hadj_r q, SimpleGraph.Walk.IsPath.cons hq_path hnotmem,
          fun x hx ↦ ?_, fun e he ↦ ?_⟩
        · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact Or.inr ⟨⟨r, by omega⟩, le_rfl, rfl⟩
          · rcases hq_supp x hx' with h0 | ⟨j, hj_ge, rfl⟩
            · exact Or.inl h0
            · exact Or.inr ⟨j, by omega, rfl⟩
        · rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | he'
          · exact ⟨⟨r, by omega⟩, le_rfl, by rw [hfin]⟩
          · obtain ⟨j, hj_ge, rfl⟩ := hq_edges e he'
            exact ⟨j, by omega, rfl⟩
  obtain ⟨p, hp_path, _, hp_edges⟩ := hpath_from (k - 1) 1 le_rfl (by omega) (by omega)
  have h01 : (0 : Fin k) + 1 = ⟨1, by omega⟩ := by
    ext; simp [Nat.mod_eq_of_lt (show 1 < k by omega)]
  have hadj0 : Γ.Adj (v 0) (v ⟨1, by omega⟩) := h01 ▸ hadj 0
  let c : Γ.Walk (v 0) (v 0) := SimpleGraph.Walk.cons hadj0 p
  have hnot_edge : s(v 0, v ⟨1, by omega⟩) ∉ p.edges := fun hmem ↦ by
    obtain ⟨j, hj_ge, heq⟩ := hp_edges _ hmem
    rcases Sym2.eq_iff.mp heq with ⟨h0, _⟩ | ⟨h0, h1⟩
    · have hval := congrArg Fin.val (hv_inj h0); simp at hval; omega
    · have hval1 := congrArg Fin.val (hv_inj h1)
      have hval0 := congrArg Fin.val (hv_inj h0)
      have hj1 : j = ⟨1, by omega⟩ := Fin.ext hval1.symm
      rw [hj1, hfin_add_one 1 (by omega)] at hval0
      simp only [Fin.val_zero, Nat.mod_eq_of_lt (by omega : 2 < k)] at hval0
      omega
  have hc_cycle : c.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨by rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
                exact ⟨hnot_edge, hp_path.isTrail.edges_nodup⟩⟩,
      by dsimp only [c]; rintro ⟨⟩,
      by simp only [c, SimpleGraph.Walk.support_cons, List.tail_cons]; exact hp_path.support_nodup⟩
  exact fun hacyc ↦ hacyc c hc_cycle

/-- In the Taylor graph of a Cohen–Macaulay monomial ideal of codimension `2` with a linear
resolution, the vertex set of any cycle of length `k ≥ 3` is a clique. -/
theorem isClique_range_of_cycle_taylorGraphOfIndexing {σ K V : Type*} [Field K] [Finite σ]
    [Fintype V] {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    (hlin : HasLinearResolution I) {u : V → MvPolynomial σ K}
    (hu : IsMinimalMonomialGenIndexing I u) {k : ℕ} [NeZero k] (hk : 3 ≤ k) {v : Fin k → V}
    (hv_inj : Function.Injective v)
    (hcyc : ∀ i : Fin k, (taylorGraphOfIndexing u).Adj (v i) (v (i + 1))) :
    (taylorGraphOfIndexing u).IsClique (Set.range v) := by
  classical
  have hu_inj := (isMinimalMonomialGenIndexing_iff.mp hu).1
  have hu_mon := (isMinimalMonomialGenIndexing_iff.mp hu).2.1
  have hpair : ∀ i : Fin k, IsLinearTaylorPair u (v i) (v (i + 1)) := fun i ↦
    (taylorGraphOfIndexing_adj_iff_isLinearTaylorPair hCM hlin hu (v i) (v (i + 1))).mp (hcyc i)
  have hpair_ne : ∀ i : Fin k, v i ≠ v (i + 1) := fun i ↦ (isLinearTaylorPair_iff.mp (hpair i)).1
  -- Step 1: the `k` cycle Taylor relations are `K`-linearly dependent.
  have hdep : ¬ LinearIndependent K (fun i : Fin k ↦ taylorRelation u (v i) (v (i + 1))) := by
    intro hli_K
    let e := linearSyzygyEquivSyzygyQuot hCM hlin hu
    have _ : Module.Finite K (syzygyQuot u) := finite_syzygyQuot hu_mon
    have hdim := finrank_syzygyQuot_add_one hCM hu
    let g : Fin k → linearSyzygySpace u := fun i ↦
      ⟨taylorRelation u (v i) (v (i + 1)), taylorRelation_mem_linearSyzygySpace hu_mon (hpair i)⟩
    have hli_g : LinearIndependent K g :=
      LinearIndependent.of_comp (linearSyzygySpace u).subtype hli_K
    let q : Fin k → syzygyQuot u := fun i ↦ taylorRelationQuot u (v i) (v (i + 1))
    have hq_eq : q = fun i ↦ e (g i) := funext fun i ↦ by
      dsimp only [q, g]
      rw [linearSyzygyEquivSyzygyQuot_apply, taylorRelationQuot_eq_mk hu_mon]
    have hli_q : LinearIndependent K q := hq_eq ▸ hli_g.map' e.toLinearMap e.ker
    let S : Set (syzygyQuot u) :=
      { y : syzygyQuot u | ∃ a b : V, IsLinearTaylorPair u a b ∧ y = taylorRelationQuot u a b }
    have hS_span : Submodule.span K S = ⊤ := by
      rw [eq_top_iff, ← span_taylorRelationQuot_eq_top hu_mon, Submodule.span_le]
      rintro y ⟨a, b, _, rfl⟩
      by_cases hab : IsLinearTaylorPair u a b
      · exact Submodule.subset_span ⟨a, b, hab, rfl⟩
      · rw [taylorRelationQuot_eq_zero_of_not_isLinearTaylorPair hCM hlin hu hab]
        exact Submodule.zero_mem _
    have hrange_sub : Set.range q ⊆ S := by rintro _ ⟨i, rfl⟩; exact ⟨v i, v (i + 1), hpair i, rfl⟩
    let eq_range : Fin k ≃ Set.range q := Equiv.ofInjective q hli_q.injective
    have hrange_li : LinearIndepOn K id (Set.range q) := by
      have hcomp : (fun x : Set.range q ↦ (x : syzygyQuot u)) = q ∘ eq_range.symm :=
        funext fun x ↦ (congrArg Subtype.val (eq_range.apply_symm_apply x)).symm
      change LinearIndependent K (fun x : Set.range q ↦ (x : syzygyQuot u))
      rw [hcomp]; exact hli_q.comp eq_range.symm eq_range.symm.injective
    obtain ⟨B, hBS, hqB, hSB_span, hB_li⟩ :=
      exists_linearIndepOn_id_extension hrange_li hrange_sub
    have hB_top : Submodule.span K B = ⊤ :=
      eq_top_iff.mpr (hS_span ▸ Submodule.span_le.mpr hSB_span)
    let bB : Module.Basis B K (syzygyQuot u) :=
      Module.Basis.mk hB_li (by
        simp only [id_eq, Subtype.range_coe_subtype, Set.ofPred_mem_eq, hB_top]
        exact le_rfl)
    have _ : Finite B := Module.Finite.finite_basis bB
    let _ : Fintype B := Fintype.ofFinite B
    let m := Module.finrank K (syzygyQuot u)
    let eB : Fin m ≃ B := (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis bB).symm).symm
    have hpick : ∀ idx : Fin m, ∃ p : V × V,
        IsLinearTaylorPair u p.1 p.2 ∧ (eB idx : syzygyQuot u) = taylorRelationQuot u p.1 p.2 :=
      fun idx ↦ by obtain ⟨a, b, hab, heq⟩ := hBS (eB idx).2; exact ⟨(a, b), hab, heq⟩
    choose rawEdges hraw_lin hraw_eq using hpick
    let edges : Fin m → V × V := fun idx ↦
      if h : ∃ i : Fin k, q i = (eB idx : syzygyQuot u) then
        (v h.choose, v (h.choose + 1))
      else rawEdges idx
    have hedges_ne : ∀ idx : Fin m, (edges idx).1 ≠ (edges idx).2 := fun idx ↦ by
      dsimp only [edges]; split_ifs with h
      · exact hpair_ne h.choose
      · exact (isLinearTaylorPair_iff.mp (hraw_lin idx)).1
    have hedges_eq : (fun idx : Fin m ↦ taylorRelationQuot u (edges idx).1 (edges idx).2) =
        fun idx : Fin m ↦ (eB idx : syzygyQuot u) := funext fun idx ↦ by
      dsimp only [edges]; split_ifs with h
      · exact h.choose_spec
      · exact (hraw_eq idx).symm
    have hHB : IsHilbertBurchTaylorRows u edges :=
      (isHilbertBurchTaylorRows_iff_linearIndependent_syzygyQuot hCM hu).mpr
        ⟨hedges_ne, hdim, hedges_eq ▸ hB_li.comp eB eB.injective⟩
    have htree : (graphOfEdges edges).IsTree :=
      isTree_of_mem_relationTreesOfIndexing hCM hu
        (mem_relationTreesOfIndexing_iff.mpr ⟨m, edges, hHB, rfl⟩)
    have hcyc_edges : ∀ i : Fin k, (graphOfEdges edges).Adj (v i) (v (i + 1)) := fun i ↦ by
      let idx : Fin m := eB.symm ⟨q i, hqB ⟨i, rfl⟩⟩
      have heB_idx : (eB idx : syzygyQuot u) = q i := by simp [idx]
      have hex : ∃ j : Fin k, q j = (eB idx : syzygyQuot u) := ⟨i, heB_idx.symm⟩
      have hedges_idx : edges idx = (v i, v (i + 1)) := by
        dsimp only [edges]
        rw [dite_eq_left hex]
        exact congrArg (fun j ↦ (v j, v (j + 1))) (hli_q.injective (hex.choose_spec.trans heB_idx))
      exact (graphOfEdges_adj edges _ _).mpr ⟨hpair_ne i, idx, by rw [hedges_idx]⟩
    exact not_isAcyclic_of_cycle_fin hk hv_inj hcyc_edges htree.isAcyclic
  -- Step 2: extract a nontrivial `K`-linear dependence and match consecutive variables.
  have hex_dep : ∃ c : Fin k → K,
      (∑ i : Fin k, c i • taylorRelation u (v i) (v (i + 1)) = 0) ∧ ∃ i₀ : Fin k, c i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hdep (Fintype.linearIndependent_iff.mpr hall)
  obtain ⟨c, hsum, i₀, hi₀⟩ := hex_dep
  choose a b _ ha hb using fun i : Fin k ↦ exists_X_pair_of_isLinearTaylorPair (hpair i)
  have hne_succ : ∀ j : Fin k, j ≠ j + 1 := fun j h ↦ by
    have h1 : (1 : Fin k) = 0 := by simpa using (congrArg (fun x : Fin k ↦ x - j) h).symm
    have hval := congrArg Fin.val h1
    simp only [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < k)] at hval; omega
  have hstep_eq : ∀ j : Fin k,
      c j • (MvPolynomial.X (b j) : MvPolynomial σ K) =
        c (j + 1) • (MvPolynomial.X (a (j + 1)) : MvPolynomial σ K) := fun j ↦ by
    have heval := congrFun hsum (v (j + 1))
    rw [Finset.sum_apply, Pi.zero_apply] at heval
    have hsub : ∑ i : Fin k, (c i • taylorRelation u (v i) (v (i + 1))) (v (j + 1)) =
        ∑ i ∈ ({j, j + 1} : Finset (Fin k)),
          (c i • taylorRelation u (v i) (v (i + 1))) (v (j + 1)) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have h1 : v (j + 1) ≠ v i := fun h ↦ hi.2 (hv_inj h).symm
      have h2 : v (j + 1) ≠ v (i + 1) := fun h ↦ hi.1 (add_right_cancel (hv_inj h).symm)
      rw [Pi.smul_apply, taylorRelation_apply_of_ne u h1 h2, smul_zero]
    rw [hsub, Finset.sum_pair (hne_succ j), Pi.smul_apply, Pi.smul_apply,
      taylorRelation_apply_snd u (hpair_ne j), taylorRelation_apply_fst u (hpair_ne (j + 1)),
      hb j, ha (j + 1), smul_neg] at heval
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using heval)
  have hstep_imp : ∀ j : Fin k, c j ≠ 0 → c (j + 1) = c j ∧ a (j + 1) = b j := fun j hcj ↦ by
    have hmon := hstep_eq j
    simp only [MvPolynomial.X, MvPolynomial.smul_monomial, smul_eq_mul, mul_one] at hmon
    have hcoeff := congrArg (fun p : MvPolynomial σ K ↦ p.coeff (Finsupp.single (b j) 1)) hmon
    rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hcoeff
    by_cases heq : Finsupp.single (a (j + 1)) 1 = Finsupp.single (b j) 1
    · have hab_eq : a (j + 1) = b j := by
        have h1 := congrArg (fun f : σ →₀ ℕ ↦ f (a (j + 1))) heq
        simp only [Finsupp.single_eq_same, Finsupp.single_apply] at h1
        by_contra hne; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne)] at h1; omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h)] at hcoeff
      exact ⟨hcoeff.symm, hab_eq⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq)] at hcoeff
      exact absurd hcoeff hcj
  have hc_const : ∀ t : ℕ, c (i₀ + Fin.ofNat k t) = c i₀ := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      rw [fin_ofNat_succ, ← add_assoc]
      exact ((hstep_imp (i₀ + Fin.ofNat k t) (ih.symm ▸ hi₀)).1).trans ih
  have hc_ne : ∀ j : Fin k, c j ≠ 0 := fun j ↦ by
    have hj : i₀ + Fin.ofNat k (j - i₀).1 = j := by
      have : Fin.ofNat k (j - i₀).1 = j - i₀ := by
        ext; simp
      rw [this, add_sub_cancel]
    rw [← hj, hc_const]; exact hi₀
  have ha_eq_b : ∀ j : Fin k, a (j + 1) = b j := fun j ↦ (hstep_imp j (hc_ne j)).2
  -- Step 3: exponent telescoping shows all pairs in `Set.range v` are linear Taylor pairs.
  let α : Fin k → σ →₀ ℕ := fun i ↦ monicExponent (u (v i))
  have hexp_step : ∀ j : Fin k,
      α j + Finsupp.single (a j) 1 = α (j + 1) + Finsupp.single (a (j + 1)) 1 := fun j ↦ by
    have hlcm_comm : monicLcm (u (v j)) (u (v (j + 1))) =
        monicLcm (u (v (j + 1))) (u (v j)) := by
      obtain ⟨γ₁, hγ₁⟩ := isMonicMonomial_iff.mp (hu_mon (v j))
      obtain ⟨γ₂, hγ₂⟩ := isMonicMonomial_iff.mp (hu_mon (v (j + 1)))
      rw [hγ₁, hγ₂, monicLcm_monomial_one, monicLcm_monomial_one, sup_comm]
    have hprod : MvPolynomial.X (a j) * u (v j) = MvPolynomial.X (b j) * u (v (j + 1)) := by
      rw [← ha j, ← hb j, taylorCoeff_mul_eq_monicLcm hu_mon, taylorCoeff_mul_eq_monicLcm hu_mon,
        hlcm_comm]
    rw [← monomial_monicExponent (hu_mon (v j)), ← monomial_monicExponent (hu_mon (v (j + 1))),
      MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one] at hprod
    have hadd := (MvPolynomial.monomial_left_inj (one_ne_zero : (1 : K) ≠ 0)).mp hprod
    rw [add_comm, add_comm (Finsupp.single (b j) 1), ← ha_eq_b j] at hadd
    exact hadd
  have hexp_const : ∀ t : ℕ,
      α (Fin.ofNat k t) + Finsupp.single (a (Fin.ofNat k t)) 1 = α 0 + Finsupp.single (a 0) 1 := by
    intro t; induction t with
    | zero => simp
    | succ t ih => rw [fin_ofNat_succ, ← hexp_step (Fin.ofNat k t), ih]
  have hexp_all : ∀ i j : Fin k,
      α i + Finsupp.single (a i) 1 = α j + Finsupp.single (a j) 1 := fun i j ↦ by
    have hof : ∀ x : Fin k, Fin.ofNat k x.1 = x := fun x ↦ by
      ext; simp
    exact (hof i ▸ hexp_const i.1).trans (hof j ▸ hexp_const j.1).symm
  have hsub_eq : ∀ i j : Fin k, i ≠ j → α j - α i = Finsupp.single (a i) 1 := fun i j hij ↦ by
    have haij : a i ≠ a j := fun ha_eq ↦ by
      have hα_eq : α i = α j := add_right_cancel (ha_eq ▸ hexp_all i j)
      have hu_eq : u (v i) = u (v j) := by
        rw [← monomial_monicExponent (hu_mon (v i)), ← monomial_monicExponent (hu_mon (v j))]
        exact congrArg (fun γ ↦ MvPolynomial.monomial γ (1 : K)) hα_eq
      exact hij (hv_inj (hu_inj hu_eq))
    ext s
    have hs := congrArg (fun f : σ →₀ ℕ ↦ f s) (hexp_all i j)
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at hs ⊢
    by_cases hsi : a i = s
    · subst hsi
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hs ⊢
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm haij)] at hs; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsi)] at hs ⊢
      by_cases hsj : a j = s
      · subst hsj; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hs; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsj)] at hs; omega
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  have hij : i ≠ j := fun h ↦ hne (congrArg v h)
  rw [taylorGraphOfIndexing_adj_iff_isLinearTaylorPair hCM hlin hu, isLinearTaylorPair_iff]
  refine ⟨hne, ?_, ?_⟩
  · rw [taylorCoeff_def, monicExponent_monomial_one, hsub_eq i j hij, Finsupp.degree_single]
  · rw [taylorCoeff_def, monicExponent_monomial_one, hsub_eq j i hij.symm, Finsupp.degree_single]

/-- The Taylor graph `taylorGraphOfIndexing u` of a Cohen–Macaulay monomial ideal of codimension
`2` with a linear resolution is chordal. -/
theorem isChordal_taylorGraphOfIndexing {σ K V : Type*} [Field K] [Finite σ] [Fintype V]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    (hlin : HasLinearResolution I) {u : V → MvPolynomial σ K}
    (hu : IsMinimalMonomialGenIndexing I u) :
    (taylorGraphOfIndexing u).IsChordal := by
  rw [SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  refine ⟨fun f ↦ ?_⟩
  have hcyc : ∀ i : Fin (n + 2), (taylorGraphOfIndexing u).Adj (f i) (f (i + 1)) := fun i ↦ by
    apply f.map_adj_iff.mpr
    rw [SimpleGraph.cycleGraph_adj]
    exact Or.inr (by simp)
  have hcl := isClique_range_of_cycle_taylorGraphOfIndexing hCM hlin hu (by omega) f.injective hcyc
  have h02_ne : (0 : Fin (n + 2)) ≠ (2 : Fin (n + 2)) := fun h ↦ by
    have hval := congrArg Fin.val h
    simp only [Fin.val_zero] at hval
    change 0 = 2 % (n + 2) at hval
    rw [Nat.mod_eq_of_lt (by omega : 2 < n + 2)] at hval
    omega
  have hadj02 : (SimpleGraph.cycleGraph (n + 2)).Adj (0 : Fin (n + 2)) (2 : Fin (n + 2)) :=
    f.map_adj_iff.mp (hcl ⟨0, rfl⟩ ⟨2, rfl⟩ (f.injective.ne h02_ne))
  rw [SimpleGraph.cycleGraph_adj] at hadj02
  rcases hadj02 with h1 | h2
  · have h3 : (1 : Fin (n + 2)) + 2 = 0 := by
      simpa [add_assoc] using (congrArg (· + (2 : Fin (n + 2))) h1).symm
    have hval := congrArg Fin.val h3
    simp only [Fin.val_zero, Fin.val_add] at hval
    change (1 % (n + 2) + 2 % (n + 2)) % (n + 2) = 0 at hval
    rw [Nat.mod_eq_of_lt (by omega : 1 < n + 2), Nat.mod_eq_of_lt (by omega : 2 < n + 2),
      Nat.mod_eq_of_lt (by omega : 1 + 2 < n + 2)] at hval
    omega
  · have h1 : (2 : Fin (n + 2)) = 1 := by simpa using h2
    have hval := congrArg Fin.val h1
    change 2 % (n + 2) = 1 % (n + 2) at hval
    rw [Nat.mod_eq_of_lt (by omega : 2 < n + 2), Nat.mod_eq_of_lt (by omega : 1 < n + 2)] at hval
    omega

/-- Any two distinct inclusion-maximal cliques of `taylorGraphOfIndexing u` (for a Cohen–Macaulay
monomial ideal of codimension `2` with a linear resolution) intersect in at most one vertex. -/
theorem subsingleton_inter_of_maximal_isClique_taylorGraphOfIndexing {σ K V : Type*} [Field K]
    [Finite σ] [Fintype V] {I : Ideal (MvPolynomial σ K)}
    (hCM : IsCohenMacaulayMonomialCodimTwo I) (hlin : HasLinearResolution I)
    {u : V → MvPolynomial σ K} (hu : IsMinimalMonomialGenIndexing I u)
    {C₁ C₂ : Set V} (h₁ : Maximal (taylorGraphOfIndexing u).IsClique C₁)
    (h₂ : Maximal (taylorGraphOfIndexing u).IsClique C₂) (hne : C₁ ≠ C₂) :
    (C₁ ∩ C₂).Subsingleton := by
  intro i hi j hj
  by_contra hij_raw
  have hij : i ≠ j := hij_raw
  let G := taylorGraphOfIndexing u
  have hadj_diff : ∀ x ∈ C₁, x ∉ C₂ → ∀ y ∈ C₂, y ∉ C₁ → G.Adj x y := fun x hx1 hx2 y hy2 hy1 ↦ by
    have hxi : x ≠ i := fun h ↦ hx2 (h ▸ hi.2)
    have hxj : x ≠ j := fun h ↦ hx2 (h ▸ hj.2)
    have hyi : y ≠ i := fun h ↦ hy1 (h ▸ hi.1)
    have hyj : y ≠ j := fun h ↦ hy1 (h ▸ hj.1)
    have hxy : x ≠ y := fun h ↦ hx2 (h ▸ hy2)
    let v : Fin 4 → V := ![i, x, j, y]
    have hv_inj : Function.Injective v := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp only [v] at hab <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three] at hab
      all_goals first
        | rfl
        | exact absurd hab hij | exact absurd hab hij.symm
        | exact absurd hab hxi | exact absurd hab hxi.symm
        | exact absurd hab hxj | exact absurd hab hxj.symm
        | exact absurd hab hyi | exact absurd hab hyi.symm
        | exact absurd hab hyj | exact absurd hab hyj.symm
        | exact absurd hab hxy | exact absurd hab hxy.symm
    have hcyc : ∀ t : Fin 4, G.Adj (v t) (v (t + 1)) := fun t ↦ by
      fin_cases t
      · exact h₁.prop hi.1 hx1 hxi.symm
      · exact h₁.prop hx1 hj.1 hxj
      · exact h₂.prop hj.2 hy2 hyj.symm
      · exact h₂.prop hy2 hi.2 hyi
    exact (isClique_range_of_cycle_taylorGraphOfIndexing hCM hlin hu (by omega) hv_inj hcyc)
      ⟨1, rfl⟩ ⟨3, rfl⟩ hxy
  have hunion : G.IsClique (C₁ ∪ C₂) := by
    intro x hx y hy hxy
    rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
    · exact h₁.prop hx1 hy1 hxy
    · by_cases hx2' : x ∈ C₂
      · exact h₂.prop hx2' hy2 hxy
      · by_cases hy1' : y ∈ C₁
        · exact h₁.prop hx1 hy1' hxy
        · exact hadj_diff x hx1 hx2' y hy2 hy1'
    · by_cases hy2' : y ∈ C₂
      · exact h₂.prop hx2 hy2' hxy
      · by_cases hx1' : x ∈ C₁
        · exact h₁.prop hx1' hy1 hxy
        · exact (hadj_diff y hy1 hy2' x hx2 hx1').symm
    · exact h₂.prop hx2 hy2 hxy
  have h1_eq : C₁ = C₁ ∪ C₂ := Set.Subset.antisymm Set.subset_union_left
    (h₁.le_of_ge hunion Set.subset_union_left)
  have h2_eq : C₂ = C₁ ∪ C₂ := Set.Subset.antisymm Set.subset_union_right
    (h₂.le_of_ge hunion Set.subset_union_right)
  exact hne (h1_eq.trans h2_eq.symm)

/-- Necessity for the canonical Taylor graph `taylorGraph I`: if `I` is a Cohen–Macaulay monomial
ideal of codimension `2` with a linear resolution, then `taylorGraph I` is chordal, its distinct
maximal cliques intersect in at most one vertex, and `2 ≤ card (MinimalGenerators I)`. -/
theorem isChordal_and_subsingleton_inter_of_taylorGraph {σ K : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    (hlin : HasLinearResolution I) :
    (taylorGraph I).IsChordal ∧
      (∀ C₁ C₂ : Set (MinimalGenerators I),
        Maximal (taylorGraph I).IsClique C₁ → Maximal (taylorGraph I).IsClique C₂ →
          C₁ ≠ C₂ → (C₁ ∩ C₂).Subsingleton) ∧
      2 ≤ Fintype.card (MinimalGenerators I) := by
  have hu := isMinimalMonomialGenIndexing_canonicalMinimalGen I
  refine ⟨?_, ?_, hCM.two_le_card_gens hu⟩
  · rw [taylorGraph_def]; exact isChordal_taylorGraphOfIndexing hCM hlin hu
  · intro C₁ C₂ h₁ h₂ hne
    rw [taylorGraph_def] at h₁ h₂
    exact subsingleton_inter_of_maximal_isClique_taylorGraphOfIndexing hCM hlin hu h₁ h₂ hne

private theorem necessity_of_isLinearCMCodimTwoTaylorGraph {K : Type v} [Field K] {V : Type u}
    [Fintype V] {G : SimpleGraph V} (hG : IsLinearCMCodimTwoTaylorGraph K G) :
    G.IsChordal ∧
      (∀ C₁ C₂ : Set V, Maximal G.IsClique C₁ → Maximal G.IsClique C₂ →
        C₁ ≠ C₂ → (C₁ ∩ C₂).Subsingleton) ∧
      2 ≤ Fintype.card V := by
  obtain ⟨n, I, hCM, hlin, ⟨e⟩⟩ := (isLinearCMCodimTwoTaylorGraph_iff K).mp hG
  obtain ⟨hchord, hoverlap, hcard⟩ := isChordal_and_subsingleton_inter_of_taylorGraph hCM hlin
  refine ⟨e.isChordal_iff.mpr hchord, ?_, ?_⟩
  · intro C₁ C₂ h₁ h₂ hne x hx y hy
    have hsub := hoverlap (e '' C₁) (e '' C₂) (e.maximal_isClique_image_iff.mpr h₁)
      (e.maximal_isClique_image_iff.mpr h₂) (fun h ↦ hne ((Set.image_injective.mpr e.injective) h))
    exact e.injective (hsub ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩ ⟨⟨y, hy.1, rfl⟩, ⟨y, hy.2, rfl⟩⟩)
  · rwa [Fintype.card_congr e.toEquiv]

end DirectionAToB

/-! ### 3. Sufficiency: junction-tree realization of chordal graphs with subsingleton overlaps -/

section DirectionBToA

private lemma finset_sum_finsupp_apply {ι σ : Type*} (s : Finset ι) (f : ι → σ →₀ ℕ) (x : σ) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, Finsupp.add_apply, ih]

private lemma monicExponent_mul_local {σ R : Type*} [CommSemiring R] [Nontrivial R]
    {a b : MvPolynomial σ R} (ha : IsMonicMonomial a) (hb : IsMonicMonomial b) :
    monicExponent (a * b) = monicExponent a + monicExponent b := by
  obtain ⟨α, rfl⟩ := isMonicMonomial_iff.mp ha
  obtain ⟨β, rfl⟩ := isMonicMonomial_iff.mp hb
  rw [MvPolynomial.monomial_mul_monomial, mul_one, monicExponent_monomial_one,
    monicExponent_monomial_one, monicExponent_monomial_one]

private lemma monicExponent_prod_local {ι σ R : Type*} [CommSemiring R] [Nontrivial R]
    (s : Finset ι) {f : ι → MvPolynomial σ R} (hf : ∀ i ∈ s, IsMonicMonomial (f i)) :
    monicExponent (∏ i ∈ s, f i) = ∑ i ∈ s, monicExponent (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty,
      show (1 : MvPolynomial σ R) = MvPolynomial.monomial 0 1 by simp,
      monicExponent_monomial_one]
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has,
      monicExponent_mul_local (hf a (Finset.mem_insert_self a s))
        (IsMonicMonomial.prod s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma isMinimalMonomialGenIndexing_of_antichain_local {V σ R : Type*} [CommSemiring R]
    [Nontrivial R] {u : V → MvPolynomial σ R} (hinj : Function.Injective u)
    (hmon : ∀ i, IsMonicMonomial (u i))
    (hanti : ∀ i j : V, i ≠ j → ¬ monicExponent (u i) ≤ monicExponent (u j)) :
    IsMinimalMonomialGenIndexing (Ideal.span (Set.range u)) u := by
  have hrange : Set.range u =
      (fun β : σ →₀ ℕ ↦ MvPolynomial.monomial β (1 : R)) ''
        Set.range fun i : V ↦ monicExponent (u i) := by
    rw [← Set.range_comp]; ext p; simp only [Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (monomial_monicExponent (hmon i)).trans hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, (monomial_monicExponent (hmon i)).symm.trans hi⟩⟩
  have hI : MvPolynomial.IsMonomialIdeal (Ideal.span (Set.range u)) :=
    hrange ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _
  have hmin : MvPolynomial.minimalMonomialExponents (Ideal.span (Set.range u)) =
      Set.range fun i : V ↦ monicExponent (u i) := by
    refine (hI.eq_minimalMonomialExponents_iff.mpr ⟨?_, congrArg Ideal.span hrange⟩).symm
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hle
    exact hanti i j (fun h ↦ hne (h ▸ rfl)) hle
  exact isMinimalMonomialGenIndexing_iff.mpr ⟨hinj, hmon, hmin ▸ hrange⟩

private lemma equivOfIsMinimalMonomialGenIndexing_local {V σ R : Type*} [CommSemiring R]
    [Nontrivial R] [Finite σ] {I : Ideal (MvPolynomial σ R)} {u : V → MvPolynomial σ R}
    (hu : IsMinimalMonomialGenIndexing I u) :
    ∃ e : V ≃ MinimalGenerators I, ∀ i : V, canonicalMinimalGen I (e i) = u i := by
  classical
  have hcan := isMinimalMonomialGenIndexing_iff.mp
    (isMinimalMonomialGenIndexing_canonicalMinimalGen I)
  have hu' := isMinimalMonomialGenIndexing_iff.mp hu
  have hbij : ∀ i : V, ∃! a : MinimalGenerators I, canonicalMinimalGen I a = u i := fun i ↦ by
    obtain ⟨a, ha⟩ : u i ∈ Set.range (canonicalMinimalGen I) := by
      rw [hcan.2.2, ← hu'.2.2]; exact ⟨i, rfl⟩
    exact ⟨a, ha, fun b hb ↦ hcan.1 (hb.trans ha.symm)⟩
  let f : V → MinimalGenerators I := fun i ↦ (hbij i).choose
  have hf : ∀ i, canonicalMinimalGen I (f i) = u i := fun i ↦ (hbij i).choose_spec.1
  refine ⟨Equiv.ofBijective f
    ⟨fun i₁ i₂ h ↦ hu'.1 ((hf i₁).symm.trans ((congrArg _ h).trans (hf i₂))),
      fun a ↦ by
        obtain ⟨i, hi⟩ : canonicalMinimalGen I a ∈ Set.range u := by
          rw [hu'.2.2, ← hcan.2.2]; exact ⟨a, rfl⟩
        exact ⟨i, hcan.1 ((hf i).trans hi)⟩⟩, hf⟩

private lemma span_rowMatrixSignedMinor_eq_substitutedTreeIdeal_local {V σ K : Type*} [Field K]
    [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} (hΓ : Γ.IsTree) {m : ℕ}
    (verts : Fin (m + 1) ≃ V) (edges : Fin m → V × V) (hE : IsTreeEdgeListing Γ edges)
    (w : V → V → MvPolynomial σ K) :
    Ideal.span (Set.range (rowMatrixSignedMinor
      (Matrix.of fun k l ↦ edgeRelationRow w (edges k) (verts l)))) =
        substitutedTreeIdeal hΓ w := by
  let M : Matrix (Fin m) (Fin (m + 1)) (MvPolynomial σ K) :=
    Matrix.of fun k l ↦ edgeRelationRow w (edges k) (verts l)
  rw [substitutedTreeIdeal_def]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨j, rfl⟩
    obtain ⟨s, hs⟩ := rowMatrixSignedMinor_treeRelationMatrix_eq_pm_prod m hΓ verts edges hE w j
    rw [SetLike.mem_coe, hs]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨verts j, rfl⟩)
  · rintro _ ⟨v, rfl⟩
    let j : Fin (m + 1) := verts.symm v
    obtain ⟨s, hs⟩ := rowMatrixSignedMinor_treeRelationMatrix_eq_pm_prod m hΓ verts edges hE w j
    have hs_sq : ((s : ℤ) : MvPolynomial σ K) * ((s : ℤ) : MvPolynomial σ K) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have hv_eq : substitutedTreeGen hΓ w v =
        ((s : ℤ) : MvPolynomial σ K) * rowMatrixSignedMinor M j := by
      simpa [M, j, ← mul_assoc, hs_sq] using (congrArg (((s : ℤ) : MvPolynomial σ K) * ·) hs).symm
    rw [SetLike.mem_coe, hv_eq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

private lemma mem_bag_treeParent_of_ne_owner {I V : Type*} {G : SimpleGraph V} {T : SimpleGraph I}
    {bag : I → Set V} (hJT : G.IsJunctionTree T bag) (r₀ : I) {v : V} {u i : I}
    (hu : v ∈ bag u) (hi : v ∈ bag i)
    (hmin : T.dist r₀ u ≤ T.dist r₀ i) (hne : i ≠ u) :
    ∃ (_hi0 : i ≠ r₀), v ∈ bag (hJT.isTree.treeParent r₀ i) := by
  have hT := hJT.isTree
  have hi0 : i ≠ r₀ := fun hr ↦ by
    subst hr; rw [SimpleGraph.dist_self, Nat.le_zero] at hmin
    exact hne ((hT.vertexLength_eq_zero_iff (o := i)).mp hmin).symm
  refine ⟨hi0, ?_⟩
  let q := hT.treeParent r₀ i
  have hq_child : hT.IsChild r₀ q i := hT.isChild_treeParent hi0
  have hq_adj : T.Adj q i := hq_child.adj
  have hdist_qi : T.dist r₀ i = T.dist r₀ q + 1 :=
    (hT.isChild_iff_adj_and_dist_eq.mp hq_child).2
  rcases (hT.adj_iff_isChild_or_isChild (o := u)).mp hq_adj with hqi_u | hiq_u
  · exact (hT.preconnected_induce_iff_forall_isPath_subset.mp
      (hJT.isTreeDecomposition.preconnected_fiber v)) hu hi (hT.uniquePath_isPath u i)
      ((hT.isAncestor_def u q i).mp hqi_u.isAncestor)
  · exfalso
    have hdist_uq : T.dist u q = T.dist u i + 1 :=
      (hT.isChild_iff_adj_and_dist_eq.mp hiq_u).2
    let p₁ := hT.uniquePath r₀ q
    let p₂ := hT.uniquePath i u
    have hdisj : ∀ z ∈ p₁.support, z ∉ p₂.support := fun z hz1 hz2 ↦ by
      have hanc_zq : hT.IsAncestor r₀ z q := (hT.isAncestor_def r₀ z q).mpr hz1
      have hd1 := hT.isAncestor_iff_dist_add_dist_eq.mp hanc_zq
      have hd2 := hT.isAncestor_iff_dist_add_dist_eq.mp
        (hT.isAncestor_trans hanc_zq hq_child.isAncestor)
      have hd3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hz2
      have htri : T.dist u q ≤ T.dist u z + T.dist z q := hT.connected.dist_triangle
      rw [SimpleGraph.dist_comm (u := i) (v := z)] at hd3
      rw [SimpleGraph.dist_comm (u := u) (v := i)] at hdist_uq
      rw [SimpleGraph.dist_comm (u := u) (v := z)] at htri
      omega
    let p₃ : T.Walk r₀ u := p₁.append (SimpleGraph.Walk.cons hq_adj p₂)
    have hp₃_path : p₃.IsPath := by
      refine SimpleGraph.Walk.IsPath.mk' ?_
      have hdrop : p₁.support.dropLast ++ [q] = p₁.support := by simp
      have hsupp : p₃.support = p₁.support ++ p₂.support := by
        rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons,
          ← hdrop, List.append_assoc, List.singleton_append]
      rw [hsupp, List.nodup_append]
      exact ⟨(hT.uniquePath_isPath r₀ q).support_nodup,
        (hT.uniquePath_isPath i u).support_nodup, fun z hz1 w hw2 heq ↦ hdisj z hz1 (heq ▸ hw2)⟩
    have hlen : T.dist r₀ u = T.dist r₀ q + (T.dist i u + 1) := by
      rw [← hT.uniquePath_length_eq_dist r₀ u, ← hT.uniquePath_eq_of_isPath hp₃_path]
      simp only [p₃, p₁, p₂, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        hT.uniquePath_length_eq_dist]
    have hpos : 0 < T.dist i u := hT.connected.pos_dist_of_ne hne
    omega

private lemma endpoints_mem_bag_of_constant_edgeClique {V I : Type*} {Γ : SimpleGraph V}
    (hΓ : Γ.IsTree) (bag : I → Set V) (edgeClique : V → V → I)
    (hedge_symm : ∀ {x y : V}, Γ.Adj x y → edgeClique x y = edgeClique y x)
    (hedge_mem : ∀ {x y : V}, Γ.Adj x y → x ∈ bag (edgeClique x y) ∧ y ∈ bag (edgeClique x y)) :
    ∀ {u v : V} (q : Γ.Walk u v), q.IsPath →
      (∀ w ∈ q.support, w ≠ u → w ≠ v →
        edgeClique w (firstStep hΓ w u) = edgeClique w (firstStep hΓ w v)) →
      ∀ (t : I), (¬ q.Nil → edgeClique u q.snd = t) →
      ¬ q.Nil → u ∈ bag t ∧ v ∈ bag t := by
  intro u v q
  induction q with
  | nil => intro _ _ _ _ hnnil; exact absurd SimpleGraph.Walk.Nil.nil hnnil
  | @cons u x v hadj q₂ ih =>
    intro hpath hconst t hfirst _
    have htu : edgeClique u x = t := by
      simpa [SimpleGraph.Walk.snd_cons] using hfirst (by rintro ⟨⟩)
    have hu_mem : u ∈ bag t := htu ▸ (hedge_mem hadj).1
    cases q₂ with
    | nil => exact ⟨hu_mem, htu ▸ (hedge_mem hadj).2⟩
    | @cons _ z _ hadj₂ q₃ =>
      have hpath₂ : (SimpleGraph.Walk.cons hadj₂ q₃).IsPath := hpath.of_cons
      have hxu : x ≠ u := hadj.ne.symm
      have hxv : x ≠ v := fun h ↦ by
        subst h; have hnodup := hpath₂.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
        exact hnodup.1 (SimpleGraph.Walk.end_mem_support _)
      have hx_eq := hconst x (by simp [SimpleGraph.Walk.support_cons]) hxu hxv
      have hfs_v : firstStep hΓ x v = z := by
        rw [firstStep_def, ← hΓ.uniquePath_eq_of_isPath hpath₂, SimpleGraph.Walk.snd_cons]
      rw [firstStep_eq_of_adj hΓ hadj.symm, hfs_v, ← hedge_symm hadj, htu] at hx_eq
      have hconst₂ : ∀ w ∈ (SimpleGraph.Walk.cons hadj₂ q₃).support, w ≠ x → w ≠ v →
          edgeClique w (firstStep hΓ w x) = edgeClique w (firstStep hΓ w v) := fun w hw hwx hwv ↦ by
        have hwu : w ≠ u := fun h ↦ by
          subst h; have hnodup := hpath.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
          exact hnodup.1 hw
        rw [← firstStep_eq_firstStep_of_adj hΓ hadj hwu hwx]
        exact hconst w (List.mem_cons_of_mem _ hw) hwu hwv
      exact ⟨hu_mem, (ih hpath₂ hconst₂ t (fun _ ↦ by simpa using hx_eq.symm) (by rintro ⟨⟩)).2⟩

/-- Every finite connected chordal graph on at least `2` vertices whose distinct maximal cliques
intersect in at most one vertex is isomorphic to the Taylor graph of a Cohen–Macaulay monomial
ideal of codimension `2` with a linear resolution over `K`. -/
theorem isLinearCMCodimTwoTaylorGraph_of_isChordal {V : Type u} [Fintype V] (K : Type v) [Field K]
    {G : SimpleGraph V} (hconn : G.Connected) (hchord : G.IsChordal)
    (hoverlap : ∀ C₁ C₂ : Set V, Maximal G.IsClique C₁ → Maximal G.IsClique C₂ →
      C₁ ≠ C₂ → (C₁ ∩ C₂).Subsingleton)
    (hcard : 2 ≤ Fintype.card V) :
    IsLinearCMCodimTwoTaylorGraph K G := by
  classical
  -- Step 1: Junction tree with singleton separators.
  let I_cliques := {C : Finset V // C ∈ G.maximalCliquesFinset}
  let bag : I_cliques → Set V := fun C ↦ (C.1 : Set V)
  obtain ⟨T, hJT⟩ := hchord.exists_isJunctionTree_on_maximalCliques
  have hT : T.IsTree := hJT.isTree
  have hsing : SimpleGraph.HasSingletonSeparators T bag :=
    hJT.hasSingletonSeparators_of_connected_of_subsingleton_inter hconn fun i j hij ↦
      hoverlap _ _ (hJT.bag_maximal_isClique i) (hJT.bag_maximal_isClique j)
        (hJT.bag_injective.ne hij)
  -- Step 2: Root clique `r₀` and hub vertex `hub i` for every clique `i`.
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let v₀ : V := Classical.arbitrary V
  obtain ⟨C₀, hC₀_mem, hv₀_sub⟩ :=
    G.exists_mem_maximalCliquesFinset_of_isClique (S := {v₀}) (by simp)
  let r₀ : I_cliques := ⟨C₀, hC₀_mem⟩
  have hv₀_bag : v₀ ∈ bag r₀ := Finset.singleton_subset_iff.mp hv₀_sub
  let hub : I_cliques → V := fun i ↦
    if hi : i = r₀ then v₀ else (hsing (hT.adj_treeParent hi)).choose
  have hub_root : hub r₀ = v₀ := by simp [hub]
  have hub_mem_bag : ∀ i : I_cliques, hub i ∈ bag i := fun i ↦ by
    dsimp only [hub]; split_ifs with hi
    · subst hi; exact hv₀_bag
    · exact (hsing (hT.adj_treeParent hi)).choose_spec.1.2
  have hub_mem_parent : ∀ {i : I_cliques}, i ≠ r₀ → hub i ∈ bag (hT.treeParent r₀ i) :=
    fun {i} hi ↦ by
      dsimp only [hub]; split_ifs with h
      · exact absurd h hi
      · exact (hsing (hT.adj_treeParent h)).choose_spec.1.1
  have eq_hub_of_mem_parent : ∀ {i : I_cliques} (_hi : i ≠ r₀) {v : V},
      v ∈ bag i → v ∈ bag (hT.treeParent r₀ i) → v = hub i := fun {i} hi v hvi hvp ↦ by
    dsimp only [hub]; split_ifs with h
    · exact absurd h hi
    · exact (hsing (hT.adj_treeParent h)).choose_spec.2 v ⟨hvp, hvi⟩
  -- Step 3: Owner clique minimizing `T.dist r₀ i` over cliques containing `v`.
  have hmin_ex : ∀ v : V, ∃ i : I_cliques, v ∈ bag i ∧
      ∀ j : I_cliques, v ∈ bag j → T.dist r₀ i ≤ T.dist r₀ j := fun v ↦ by
    obtain ⟨i₀, hi₀⟩ := hJT.isTreeDecomposition.exists_mem_of_vertex v
    obtain ⟨i, hi_mem, hi_min⟩ :=
      (Finset.univ.filter fun j : I_cliques ↦ v ∈ bag j).exists_min_image
        (fun j ↦ T.dist r₀ j) ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    exact ⟨i, (Finset.mem_filter.mp hi_mem).2, fun j hj ↦
      hi_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩
  choose owner mem_bag_owner dist_owner_le using hmin_ex
  have owner_rootV : owner v₀ = r₀ := by
    have hle := dist_owner_le v₀ r₀ hv₀_bag
    rw [SimpleGraph.dist_self, Nat.le_zero] at hle
    exact (hT.vertexLength_eq_zero_iff (o := r₀)).mp hle
  have owner_eq_of_ne_hub : ∀ {v : V} {t : I_cliques},
      v ∈ bag t → v ≠ hub t → owner v = t := fun {v} {t} hvt hne ↦ by
    by_contra h
    obtain ⟨hi0, hvp⟩ := mem_bag_treeParent_of_ne_owner hJT r₀ (mem_bag_owner v) hvt
      (dist_owner_le v t hvt) (Ne.symm h)
    exact hne (eq_hub_of_mem_parent hi0 hvt hvp)
  have ne_hub_owner : ∀ {v : V}, v ≠ v₀ → v ≠ hub (owner v) := fun {v} hv heq ↦ by
    by_cases hr : owner v = r₀
    · rw [hr, hub_root] at heq; exact hv heq
    · have hle : T.dist r₀ (owner v) ≤ T.dist r₀ (hT.treeParent r₀ (owner v)) := by
        have hpar : hub (owner v) ∈ bag (hT.treeParent r₀ (owner v)) := hub_mem_parent hr
        have hv_par : v ∈ bag (hT.treeParent r₀ (owner v)) := by
          generalize hi₀ : owner v = i₀ at heq hpar ⊢
          exact heq.symm ▸ hpar
        exact dist_owner_le v (hT.treeParent r₀ (owner v)) hv_par
      have hstep := hT.vertexLength_treeParent_add_one hr
      rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hstep; omega
  -- Step 4: Spanning tree `Γ ≤ G` via parent pointers `v ↦ hub (owner v)`.
  let parentV : V → V := fun v ↦ hub (owner v)
  let pot : V → ℕ := fun v ↦ 2 * T.dist r₀ (owner v) + if v = v₀ then 0 else 1
  have pot_parent_lt : ∀ {v : V}, v ≠ v₀ → pot (parentV v) < pot v := fun {v} hv ↦ by
    dsimp only [pot, parentV]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv)]
    by_cases hr : owner v = r₀
    · rw [hr, hub_root, owner_rootV, SimpleGraph.dist_self]; simp
    · have hle := dist_owner_le (hub (owner v)) (hT.treeParent r₀ (owner v)) (hub_mem_parent hr)
      have hstep := hT.vertexLength_treeParent_add_one hr
      rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hstep
      split_ifs <;> omega
  let Γ : SimpleGraph V :=
    { Adj := fun x y ↦ (x ≠ v₀ ∧ parentV x = y) ∨ (y ≠ v₀ ∧ parentV y = x)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x hx ↦ by
        rcases hx with ⟨hx0, hpx⟩ | ⟨hx0, hpx⟩ <;> exact ne_hub_owner hx0 hpx.symm⟩ }
  have hΓ_conn : Γ.Connected := by
    have hstrong : ∀ (n : ℕ) (x : V), pot x ≤ n → Γ.Reachable x v₀ := by
      intro n; induction n with
      | zero =>
        intro x hx; by_cases hx0 : x = v₀
        · subst hx0; exact SimpleGraph.Reachable.refl _
        · dsimp only [pot] at hx; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx0)] at hx; omega
      | succ n ih =>
        intro x hx; by_cases hx0 : x = v₀
        · subst hx0; exact SimpleGraph.Reachable.refl _
        · exact (show Γ.Adj x (parentV x) from Or.inl ⟨hx0, rfl⟩).reachable.trans
            (ih (parentV x) (by have := pot_parent_lt hx0; omega))
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨v₀, fun v ↦ (hstrong (pot v) v le_rfl).symm⟩
  have hΓ : Γ.IsTree := by
    let f : {v : V // v ≠ v₀} → Γ.edgeFinset := fun v ↦
      ⟨s(v.1, parentV v.1), SimpleGraph.mem_edgeFinset.mpr (Or.inl ⟨v.2, rfl⟩)⟩
    have hf_bij : Function.Bijective f := by
      constructor
      · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
        rcases Sym2.eq_iff.mp (congrArg Subtype.val hxy) with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Subtype.ext h1
        · dsimp only at h1 h2
          have h1' := pot_parent_lt hx; have h2' := pot_parent_lt hy
          rw [h2] at h1'; rw [← h1] at h2'; omega
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          rcases SimpleGraph.mem_edgeFinset.mp he with ⟨hx, hpx⟩ | ⟨hy, hpy⟩
          · exact ⟨⟨x, hx⟩, Subtype.ext (by simp [f, hpx])⟩
          · exact ⟨⟨y, hy⟩, Subtype.ext (by simp [f, hpy, Sym2.eq_swap])⟩
    have hcard_eq : Fintype.card {v : V // v ≠ v₀} = Fintype.card Γ.edgeFinset :=
      Fintype.card_congr (Equiv.ofBijective f hf_bij)
    rw [Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_subtype_eq v₀] at hcard_eq
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hΓ_conn, ?_⟩
    have hcard_e : Nat.card Γ.edgeSet = Γ.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.toFinset_card, Nat.card_eq_fintype_card]
    rw [hcard_e, Nat.card_eq_fintype_card]
    omega
  -- Step 5: Assign each edge of `Γ` to its containing clique `edgeClique`.
  let edgeClique : V → V → I_cliques := fun x y ↦
    if x ≠ v₀ ∧ parentV x = y then owner x else owner y
  have hnot_rev : ∀ {x : V}, x ≠ v₀ → ¬ (parentV x ≠ v₀ ∧ parentV (parentV x) = x) :=
    fun hx ⟨hp0, hpp⟩ ↦ by
      have h1 := pot_parent_lt hx; have h2 := pot_parent_lt hp0; rw [hpp] at h2; omega
  have hedge_symm : ∀ {x y : V}, Γ.Adj x y → edgeClique x y = edgeClique y x := fun {x y} hadj ↦ by
    dsimp only [edgeClique]
    rcases hadj with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
    · simp [hx, hnot_rev hx]
    · simp [hy, hnot_rev hy]
  have hedge_mem : ∀ {x y : V}, Γ.Adj x y →
      x ∈ bag (edgeClique x y) ∧ y ∈ bag (edgeClique x y) := fun {x y} hadj ↦ by
    dsimp only [edgeClique]
    rcases hadj with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
    · simp only [hx, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      exact ⟨mem_bag_owner x, hub_mem_bag (owner x)⟩
    · simp only [hnot_rev hy, ↓reduceIte]
      exact ⟨hub_mem_bag (owner y), mem_bag_owner y⟩
  have hbag_adj_hub : ∀ {t : I_cliques} {x : V}, x ∈ bag t → x ≠ hub t →
      Γ.Adj x (hub t) ∧ edgeClique x (hub t) = t := fun {t x} hxt hxh ↦ by
    have hown : owner x = t := owner_eq_of_ne_hub hxt hxh
    have hx0 : x ≠ v₀ := fun h ↦ by
      subst h; rw [owner_rootV] at hown; subst hown; exact hxh hub_root.symm
    have hpx : parentV x = hub t := by simp [parentV, hown]
    exact ⟨Or.inl ⟨hx0, hpx⟩, by simp [edgeClique, hx0, hpx, hown]⟩
  -- Step 6: Build the linear-entry substituted tree ideal `I`.
  let n : ℕ := Fintype.card (I_cliques × V)
  let eVar : I_cliques × V ≃ Fin n := Fintype.equivFin (I_cliques × V)
  let w : V → V → MvPolynomial (Fin n) K := fun x y ↦ MvPolynomial.X (eVar (edgeClique x y, x))
  let I : Ideal (MvPolynomial (Fin n) K) := substitutedTreeIdeal hΓ w
  let gen : V → MvPolynomial (Fin n) K := substitutedTreeGen hΓ w
  have hw_mon : ∀ i j : V, Γ.Adj i j → IsMonicMonomial (w i j) := fun _ _ _ ↦ isMonicMonomial_X _
  have hw_ne : ∀ i j : V, Γ.Adj i j → w i j ≠ 1 := fun _ _ _ h1 ↦ by
    have hdeg := congrArg MvPolynomial.totalDegree h1; simp [w] at hdeg
  have hw_gcd : ∀ i j : V, i ≠ j →
      monicGcd (w i (firstStep hΓ i j)) (w j (lastStep hΓ i j)) = 1 := fun i j hij ↦ by
    simp only [w, MvPolynomial.X, monicGcd_monomial_one]
    have hne : eVar (edgeClique i (firstStep hΓ i j), i) ≠
        eVar (edgeClique j (lastStep hΓ i j), j) := fun h ↦
      hij (congrArg Prod.snd (eVar.injective h))
    have hinf : Finsupp.single (eVar (edgeClique i (firstStep hΓ i j), i)) 1 ⊓
        Finsupp.single (eVar (edgeClique j (lastStep hΓ i j), j)) 1 = 0 := by
      ext p; simp only [Finsupp.inf_apply, Finsupp.zero_apply]
      by_cases h1 : eVar (edgeClique i (firstStep hΓ i j), i) = p
      · subst h1; simp [hne.symm]
      · simp [h1]
    rw [hinf]; simp
  have hCM : IsCohenMacaulayMonomialCodimTwo I :=
    isCohenMacaulayMonomialCodimTwo_substitutedTreeIdeal_of_ne_one hΓ hcard hw_mon hw_ne hw_gcd
  have hlin : HasLinearResolution I := by
    let m : ℕ := Fintype.card V - 1
    obtain ⟨verts, edges, hE⟩ := exists_treeEdgeListing Γ hΓ (show Fintype.card V = m + 1 by omega)
    let A : Matrix (Fin m) (Fin (m + 1)) (MvPolynomial (Fin n) K) :=
      Matrix.of fun k l ↦ edgeRelationRow w (edges k) (verts l)
    have hspan : Ideal.span (Set.range (rowMatrixSignedMinor A)) = I :=
      span_rowMatrixSignedMinor_eq_substitutedTreeIdeal_local hΓ verts edges hE w
    have hdeg : ∀ k l, A k l ∈ TauCeti.mvPolynomialGrade (Fin n) K 1 := fun k l ↦ by
      change edgeRelationRow w (edges k) (verts l) ∈ TauCeti.mvPolynomialGrade (Fin n) K 1
      rw [edgeRelationRow_def]; dsimp only
      split_ifs
      · exact Submodule.zero_mem _
      · exact Submodule.neg_mem _ (by
          rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, TauCeti.mvPolynomialGrade_natCast,
            MvPolynomial.mem_homogeneousSubmodule]; exact MvPolynomial.isHomogeneous_X K _)
      · rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, TauCeti.mvPolynomialGrade_natCast,
          MvPolynomial.mem_homogeneousSubmodule]; exact MvPolynomial.isHomogeneous_X K _
      · exact Submodule.zero_mem _
    have hrel_gen := isRelPrime_substitutedTreeGen hΓ hcard hw_mon hw_gcd
    have hrel_minor : ∀ d : MvPolynomial (Fin n) K,
        (∀ k : Fin (m + 1), d ∣ rowMatrixSignedMinor A k) → IsUnit d := fun d hd ↦
      hrel_gen d fun v ↦ by
        let j : Fin (m + 1) := verts.symm v
        obtain ⟨s, hs⟩ := rowMatrixSignedMinor_treeRelationMatrix_eq_pm_prod m hΓ verts edges hE w j
        have hs_sq : ((s : ℤ) : MvPolynomial (Fin n) K) * ((s : ℤ) : MvPolynomial (Fin n) K) = 1 :=
          by rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
        have hv_eq : substitutedTreeGen hΓ w v =
            ((s : ℤ) : MvPolynomial (Fin n) K) * rowMatrixSignedMinor A j := by
          simpa [A, j, ← mul_assoc, hs_sq] using
            (congrArg (((s : ℤ) : MvPolynomial (Fin n) K) * ·) hs).symm
        rw [hv_eq]; exact dvd_mul_of_dvd_right (hd j) _
    rw [← hspan]; exact hasLinearResolution_of_linear_hilbertBurch A hdeg hrel_minor
  -- Step 7: Explicit exponents of `gen j`, minimality, and Taylor-graph identification `= G`.
  have hgen_mon : ∀ j : V, IsMonicMonomial (gen j) :=
    fun j ↦ isMonicMonomial_substitutedTreeGen hΓ hw_mon j
  have hgen_exp : ∀ (j : V) (c : I_cliques) (x : V),
      monicExponent (gen j) (eVar (c, x)) =
        if x ≠ j ∧ c = edgeClique x (firstStep hΓ x j) then 1 else 0 := fun j c x ↦ by
    have hprod : monicExponent (gen j) =
        ∑ i ∈ Finset.univ.erase j,
          Finsupp.single (eVar (edgeClique i (firstStep hΓ i j), i)) 1 := by
      rw [show gen j = ∏ i ∈ Finset.univ.erase j, w i (firstStep hΓ i j) from
          substitutedTreeGen_def hΓ w j,
        monicExponent_prod_local _ fun i hi ↦
          hw_mon i _ (adj_firstStep hΓ (Finset.ne_of_mem_erase hi))]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [w, MvPolynomial.X]
    rw [hprod, finset_sum_finsupp_apply]
    by_cases hxj : x = j
    · subst hxj
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : eVar (edgeClique i (firstStep hΓ i x), i) ≠ eVar (c, x) := fun h ↦
        (Finset.ne_of_mem_erase hi) (congrArg Prod.snd (eVar.injective h))
      simp [hne]
    · rw [Finset.sum_eq_single x]
      · simp only [hxj, ne_eq, not_false_eq_true, true_and, Finsupp.single_apply]
        by_cases hc : c = edgeClique x (firstStep hΓ x j)
        · subst hc; simp
        · have hne : eVar (edgeClique x (firstStep hΓ x j), x) ≠ eVar (c, x) := fun h ↦
            hc (congrArg Prod.fst (eVar.injective h)).symm
          simp [hc, hne]
      · intro i _ hix
        have hne : eVar (edgeClique i (firstStep hΓ i j), i) ≠ eVar (c, x) := fun h ↦
          hix (congrArg Prod.snd (eVar.injective h))
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hxj, Finset.mem_univ x⟩) hnot
  have hgen_anti : ∀ i j : V, i ≠ j → ¬ monicExponent (gen i) ≤ monicExponent (gen j) :=
    fun i j hij hle ↦ by
      have h := hle (eVar (edgeClique j (firstStep hΓ j i), j))
      rw [hgen_exp, hgen_exp] at h; simp [hij.symm] at h
  have hgen_inj : Function.Injective gen := fun i j hij ↦ by
    by_contra hne; exact hgen_anti i j hne (hij ▸ le_rfl)
  have hgen_min : IsMinimalMonomialGenIndexing I gen := by
    rw [show I = Ideal.span (Set.range gen) from substitutedTreeIdeal_def hΓ w]
    exact isMinimalMonomialGenIndexing_of_antichain_local hgen_inj hgen_mon hgen_anti
  have htaylor_eq : taylorGraphOfIndexing gen = G := by
    ext a b
    rw [taylorGraphOfIndexing_adj_iff_isLinearTaylorPair hCM hlin hgen_min, isLinearTaylorPair_iff]
    constructor
    · rintro ⟨hab, hdeg_ab, _⟩
      have hconst : ∀ x : V, x ≠ a → x ≠ b →
          edgeClique x (firstStep hΓ x a) = edgeClique x (firstStep hΓ x b) := fun x hxa hxb ↦ by
        by_contra hne_c
        let α := monicExponent (gen b) - monicExponent (gen a)
        have hα_deg : α.degree = 1 := by simpa [α, taylorCoeff_def] using hdeg_ab
        let s₁ := eVar (edgeClique a (firstStep hΓ a b), a)
        let s₂ := eVar (edgeClique x (firstStep hΓ x b), x)
        have hs_ne : s₁ ≠ s₂ := fun h ↦ hxa.symm (congrArg Prod.snd (eVar.injective h))
        have hα1 : α s₁ = 1 := by simp only [α, Finsupp.tsub_apply, s₁, hgen_exp]; simp [hab]
        have hα2 : α s₂ = 1 := by
          simp only [α, Finsupp.tsub_apply, s₂, hgen_exp]; simp [hxb, hxa, Ne.symm hne_c]
        have hpair_sub : ({s₁, s₂} : Finset (Fin n)) ⊆ α.support := fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finsupp.mem_support_iff.mpr (by omega)
        have hge : 2 ≤ α.degree := by
          rw [Finsupp.degree]
          calc 2 = α s₁ + α s₂ := by omega
            _ = ∑ z ∈ ({s₁, s₂} : Finset (Fin n)), α z := (Finset.sum_pair hs_ne).symm
            _ ≤ ∑ z ∈ α.support, α z := Finset.sum_le_sum_of_subset hpair_sub
        omega
      let p := hΓ.uniquePath a b
      have hab_bag := endpoints_mem_bag_of_constant_edgeClique hΓ bag edgeClique hedge_symm
        hedge_mem p (hΓ.uniquePath_isPath a b) (fun w _ hwa hwb ↦ hconst w hwa hwb)
        (edgeClique a p.snd) (fun _ ↦ rfl) (SimpleGraph.Walk.not_nil_of_ne hab)
      exact hJT.bag_isClique _ hab_bag.1 hab_bag.2 hab
    · intro hab
      have hne : a ≠ b := hab.ne
      obtain ⟨t, ha_bag, hb_bag⟩ := hJT.isTreeDecomposition.exists_bag_of_adj hab
      have hconst : ∀ x : V, x ≠ a → x ≠ b →
          edgeClique x (firstStep hΓ x a) = edgeClique x (firstStep hΓ x b) := fun x hxa hxb ↦ by
        by_cases hxh : x = hub t
        · subst hxh
          have ha_adj := hbag_adj_hub ha_bag (Ne.symm hxa)
          have hb_adj := hbag_adj_hub hb_bag (Ne.symm hxb)
          rw [firstStep_eq_of_adj hΓ ha_adj.1.symm, firstStep_eq_of_adj hΓ hb_adj.1.symm,
            hedge_symm ha_adj.1.symm, hedge_symm hb_adj.1.symm, ha_adj.2, hb_adj.2]
        · by_cases hah : a = hub t
          · subst hah
            rw [firstStep_eq_firstStep_of_adj hΓ (hbag_adj_hub hb_bag hne.symm).1.symm hxa hxb]
          · by_cases hbh : b = hub t
            · subst hbh
              rw [firstStep_eq_firstStep_of_adj hΓ (hbag_adj_hub ha_bag hne).1 hxa hxb]
            · rw [firstStep_eq_firstStep_of_adj hΓ (hbag_adj_hub ha_bag hah).1 hxa hxh,
                firstStep_eq_firstStep_of_adj hΓ (hbag_adj_hub hb_bag hbh).1 hxb hxh]
      have hdeg_one : ∀ u₁ u₂ : V, u₁ ≠ u₂ →
          (∀ x : V, x ≠ u₁ → x ≠ u₂ →
            edgeClique x (firstStep hΓ x u₁) = edgeClique x (firstStep hΓ x u₂)) →
          (monicExponent (taylorCoeff gen u₁ u₂)).degree = 1 := fun u₁ u₂ hu₁₂ hc ↦ by
        rw [taylorCoeff_def, monicExponent_monomial_one]
        have hdiff : monicExponent (gen u₂) - monicExponent (gen u₁) =
            Finsupp.single (eVar (edgeClique u₁ (firstStep hΓ u₁ u₂), u₁)) 1 := by
          ext s; obtain ⟨⟨c, x⟩, rfl⟩ := eVar.surjective s
          simp only [Finsupp.tsub_apply, hgen_exp, Finsupp.single_apply, eVar.injective.eq_iff,
            Prod.mk.injEq]
          by_cases hx1 : x = u₁
          · subst hx1
            simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, hu₁₂, not_false_eq_true,
              true_and, and_true, Nat.sub_zero]
            by_cases hceq : c = edgeClique x (firstStep hΓ x u₂)
            · subst hceq; simp
            · simp [hceq, Ne.symm hceq]
          · by_cases hx2 : x = u₂
            · subst hx2; simp [Ne.symm hx1]
            · simp only [hx2, hx1, ne_eq, not_false_eq_true, true_and, hc x hx1 hx2,
                Nat.sub_self, Ne.symm hx1, and_false, ↓reduceIte]
        rw [hdiff, Finsupp.degree_single]
      exact ⟨hne, hdeg_one a b hne hconst,
        hdeg_one b a hne.symm (fun x hxb hxa ↦ (hconst x hxa hxb).symm)⟩
  -- Step 8: Package `G ≃g taylorGraph I`.
  obtain ⟨eMin, heMin⟩ := equivOfIsMinimalMonomialGenIndexing_local hgen_min
  have h_exp : ∀ i : V, (eMin i).1 = monicExponent (gen i) := fun i ↦ by
    rw [← heMin i, canonicalMinimalGen_apply, monicExponent_monomial_one]
  let iso : G ≃g taylorGraph I :=
    { toEquiv := eMin
      map_rel_iff' := by
        intro x y
        rw [← htaylor_eq, taylorGraph_def,
          taylorGraphOfIndexing_adj_iff_isLinearTaylorPair hCM hlin hgen_min,
          taylorGraphOfIndexing_adj_iff_isLinearTaylorPair hCM hlin
            (isMinimalMonomialGenIndexing_canonicalMinimalGen I)]
        simp [isLinearTaylorPair_iff, taylorCoeff_def, h_exp, eMin.injective.ne_iff] }
  exact (isLinearCMCodimTwoTaylorGraph_iff K).mpr ⟨n, I, hCM, hlin, ⟨iso⟩⟩

end DirectionBToA

/-! ### 4. Theorem 2.6: Main Characterization Statements -/

section MainTheorems

private lemma cliqueOverlapDefect_eq_zero_iff_forall_set {V : Type*} [Fintype V]
    {G : SimpleGraph V} :
    G.cliqueOverlapDefect = 0 ↔
      ∀ C₁ C₂ : Set V, Maximal G.IsClique C₁ → Maximal G.IsClique C₂ →
        C₁ ≠ C₂ → (C₁ ∩ C₂).Subsingleton := by
  classical
  rw [SimpleGraph.cliqueOverlapDefect_eq_zero_iff_subsingleton]
  constructor
  · intro h C₁ C₂ h₁ h₂ hne
    let F₁ : Finset V := (Set.toFinite C₁).toFinset
    let F₂ : Finset V := (Set.toFinite C₂).toFinset
    have hF₁ : (F₁ : Set V) = C₁ := Set.Finite.coe_toFinset _
    have hF₂ : (F₂ : Set V) = C₂ := Set.Finite.coe_toFinset _
    have hFne : F₁ ≠ F₂ := fun heq ↦
      hne (hF₁.symm.trans ((congrArg ((↑) : Finset V → Set V) heq).trans hF₂))
    rw [← hF₁, ← hF₂]
    exact h F₁ (SimpleGraph.mem_maximalCliquesFinset_iff.mpr (hF₁.symm ▸ h₁))
      F₂ (SimpleGraph.mem_maximalCliquesFinset_iff.mpr (hF₂.symm ▸ h₂)) hFne
  · intro h C₁ h₁ C₂ h₂ hne
    exact h (C₁ : Set V) (C₂ : Set V) (SimpleGraph.mem_maximalCliquesFinset_iff.mp h₁)
      (SimpleGraph.mem_maximalCliquesFinset_iff.mp h₂) (fun heq ↦ hne (Finset.coe_injective heq))

/-- A finite connected simple graph on at least `2` vertices (`[Nontrivial V]`) is the Taylor
graph of a Cohen–Macaulay monomial ideal of codimension `2` with a linear resolution over `K` if
and only if `G` is chordal and any two distinct maximal cliques of `G` intersect in at most one
vertex. -/
theorem theorem_2_6 (K : Type v) [Field K] {V : Type u} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    IsLinearCMCodimTwoTaylorGraph K G ↔
      G.IsChordal ∧
        ∀ C₁ C₂ : Set V, Maximal G.IsClique C₁ → Maximal G.IsClique C₂ →
          C₁ ≠ C₂ → (C₁ ∩ C₂).Subsingleton := by
  let _ : Fintype V := Fintype.ofFinite V
  constructor
  · intro hG
    obtain ⟨hchord, hoverlap, _⟩ := necessity_of_isLinearCMCodimTwoTaylorGraph hG
    exact ⟨hchord, hoverlap⟩
  · rintro ⟨hchord, hoverlap⟩
    exact isLinearCMCodimTwoTaylorGraph_of_isChordal K hconn hchord hoverlap Fintype.one_lt_card

/-- Characterization of `IsLinearCMCodimTwoTaylorGraph K G` without `[Nontrivial V]`, making the
`2 ≤ Fintype.card V` condition explicit. -/
theorem theorem_2_6_iff (K : Type v) [Field K] {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    IsLinearCMCodimTwoTaylorGraph K G ↔
      G.IsChordal ∧
        (∀ C₁ C₂ : Set V, Maximal G.IsClique C₁ → Maximal G.IsClique C₂ →
          C₁ ≠ C₂ → (C₁ ∩ C₂).Subsingleton) ∧
        2 ≤ Fintype.card V :=
  ⟨necessity_of_isLinearCMCodimTwoTaylorGraph,
    fun ⟨hchord, hoverlap, hcard⟩ ↦
      isLinearCMCodimTwoTaylorGraph_of_isChordal K hconn hchord hoverlap hcard⟩

/-- Equivalent characterization of `IsLinearCMCodimTwoTaylorGraph K G` in terms of
`SimpleGraph.cliqueOverlapDefect`. -/
theorem theorem_2_6_cliqueOverlapDefect_iff (K : Type v) [Field K] {V : Type u} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} (hconn : G.Connected) :
    IsLinearCMCodimTwoTaylorGraph K G ↔ G.IsChordal ∧ G.cliqueOverlapDefect = 0 := by
  rw [theorem_2_6 K hconn, cliqueOverlapDefect_eq_zero_iff_forall_set]

end MainTheorems

/-! ### 5. Boundary Counterexample (`Fin 1`) and 7-Vertex Example -/

section BoundaryAndExample

/-- No Cohen–Macaulay monomial ideal of codimension `2` has a 1-vertex Taylor graph. -/
theorem isEmpty_iso_taylorGraph_finOne {σ K : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I) :
    IsEmpty ((⊥ : SimpleGraph (Fin 1)) ≃g taylorGraph I) := by
  refine ⟨fun e ↦ ?_⟩
  have h2 := hCM.two_le_card_gens (isMinimalMonomialGenIndexing_canonicalMinimalGen I)
  have h1 : Fintype.card (MinimalGenerators I) = 1 := by
    rw [← Fintype.card_congr e.toEquiv, Fintype.card_fin]
  omega

/-- The 1-vertex graph `(⊥ : SimpleGraph (Fin 1))` is connected, chordal, and satisfies the
maximal-clique overlap condition, yet is not a Taylor graph of any codimension-2 Cohen–Macaulay
monomial ideal with a linear resolution. -/
theorem finOne_chordal_counterexample (K : Type v) [Field K] :
    (⊥ : SimpleGraph (Fin 1)).Connected ∧
      (⊥ : SimpleGraph (Fin 1)).IsChordal ∧
      (∀ C₁ C₂ : Set (Fin 1), Maximal (⊥ : SimpleGraph (Fin 1)).IsClique C₁ →
        Maximal (⊥ : SimpleGraph (Fin 1)).IsClique C₂ → C₁ ≠ C₂ → (C₁ ∩ C₂).Subsingleton) ∧
      ¬ IsLinearCMCodimTwoTaylorGraph K (⊥ : SimpleGraph (Fin 1)) := by
  refine ⟨SimpleGraph.Connected.mk fun a b ↦ by rw [Subsingleton.elim a b],
    SimpleGraph.isChordal_bot, fun _ _ _ _ _ ↦ Set.subsingleton_of_subsingleton, ?_⟩
  rintro ⟨n, I, hCM, _, ⟨e⟩⟩
  exact (isEmpty_iso_taylorGraph_finOne hCM).false e

/-- The 7-vertex chordal graph on `Fin 7` with edges `{0,1}, {0,2}, {1,2}, {2,3}, {2,4}, {3,4},
{4,5}, {4,6}`. -/
def secTwoSevenVertexGraph : SimpleGraph (Fin 7) :=
  graphOfEdges ![((0 : Fin 7), 1), (0, 2), (1, 2), (2, 3), (2, 4), (3, 4), (4, 5), (4, 6)]

/-- Definitional formula for `secTwoSevenVertexGraph`. -/
theorem secTwoSevenVertexGraph_def :
    secTwoSevenVertexGraph =
      graphOfEdges ![((0 : Fin 7), 1), (0, 2), (1, 2), (2, 3), (2, 4), (3, 4), (4, 5), (4, 6)] :=
  by rfl

@[simp]
theorem secTwoSevenVertexGraph_adj (a b : Fin 7) :
    secTwoSevenVertexGraph.Adj a b ↔
      s(a, b) = s((0 : Fin 7), 1) ∨ s(a, b) = s(0, 2) ∨ s(a, b) = s(1, 2) ∨
        s(a, b) = s(2, 3) ∨ s(a, b) = s(2, 4) ∨ s(a, b) = s(3, 4) ∨
        s(a, b) = s(4, 5) ∨ s(a, b) = s(4, 6) := by
  rw [secTwoSevenVertexGraph_def, graphOfEdges_adj]
  constructor
  · rintro ⟨_, k, hk⟩; fin_cases k <;> simp [hk.symm]
  · intro h
    rcases h with h | h | h | h | h | h | h | h
    · exact ⟨fun heq ↦ by subst heq; revert a h; decide, 0, h.symm⟩
    · exact ⟨fun heq ↦ by subst heq; revert a h; decide, 1, h.symm⟩
    · exact ⟨fun heq ↦ by subst heq; revert a h; decide, 2, h.symm⟩
    · exact ⟨fun heq ↦ by subst heq; revert a h; decide, 3, h.symm⟩
    · exact ⟨fun heq ↦ by subst heq; revert a h; decide, 4, h.symm⟩
    · exact ⟨fun heq ↦ by subst heq; revert a h; decide, 5, h.symm⟩
    · exact ⟨fun heq ↦ by subst heq; revert a h; decide, 6, h.symm⟩
    · exact ⟨fun heq ↦ by subst heq; revert a h; decide, 7, h.symm⟩

/-- Decidability of adjacency in `secTwoSevenVertexGraph`. -/
instance instDecidableRelSecTwoSevenVertexGraphAdj : DecidableRel secTwoSevenVertexGraph.Adj :=
  fun a b ↦ decidable_of_iff _ (secTwoSevenVertexGraph_adj a b).symm

/-- `secTwoSevenVertexGraph` is connected. -/
theorem secTwoSevenVertexGraph_connected : secTwoSevenVertexGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨2, fun v ↦ ?_⟩
  have h20 : secTwoSevenVertexGraph.Adj 2 0 := by decide
  have h21 : secTwoSevenVertexGraph.Adj 2 1 := by decide
  have h23 : secTwoSevenVertexGraph.Adj 2 3 := by decide
  have h24 : secTwoSevenVertexGraph.Adj 2 4 := by decide
  have h45 : secTwoSevenVertexGraph.Adj 4 5 := by decide
  have h46 : secTwoSevenVertexGraph.Adj 4 6 := by decide
  fin_cases v
  · exact h20.reachable
  · exact h21.reachable
  · exact SimpleGraph.Reachable.refl 2
  · exact h23.reachable
  · exact h24.reachable
  · exact h24.reachable.trans h45.reachable
  · exact h24.reachable.trans h46.reachable

/-- `secTwoSevenVertexGraph` is chordal (witnessed by the perfect elimination order swapping `4`
and `6`). -/
theorem secTwoSevenVertexGraph_isChordal : secTwoSevenVertexGraph.IsChordal := by
  rw [SimpleGraph.isChordal_iff_exists_isPerfectElimination]
  refine ⟨(finCongr (Fintype.card_fin 7)).trans (Equiv.swap (4 : Fin 7) 6), ?_⟩
  rw [SimpleGraph.isPerfectElimination_iff]
  decide

private lemma isClique_finset_iff_secTwo {C : Finset (Fin 7)} :
    secTwoSevenVertexGraph.IsClique (C : Set (Fin 7)) ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → secTwoSevenVertexGraph.Adj x y := by
  simp [SimpleGraph.isClique_iff, Set.Pairwise]

/-- The maximal cliques of `secTwoSevenVertexGraph` are `{0, 1, 2}`, `{2, 3, 4}`, `{4, 5}`, and
`{4, 6}`. -/
theorem secTwoSevenVertexGraph_maximalCliques :
    secTwoSevenVertexGraph.maximalCliquesFinset =
      {{0, 1, 2}, {2, 3, 4}, {4, 5}, {4, 6}} := by
  have hmem_iff : ∀ C : Finset (Fin 7),
      C ∈ secTwoSevenVertexGraph.maximalCliquesFinset ↔
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → secTwoSevenVertexGraph.Adj x y) ∧
          ∀ x ∉ C, ∃ y ∈ C, ¬ secTwoSevenVertexGraph.Adj x y := fun C ↦ by
    rw [SimpleGraph.mem_maximalCliquesFinset_iff,
      SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj, isClique_finset_iff_secTwo]
    simp
  ext C
  rw [hmem_iff]
  constructor
  · rintro ⟨hcl, hmax⟩
    have hsub_of_mem : ∀ (a : Fin 7) (S : Finset (Fin 7)),
        (∀ x : Fin 7, x ≠ a → secTwoSevenVertexGraph.Adj a x → x ∈ S) →
        a ∈ C → C ⊆ insert a S := fun a S hS ha x hx ↦ by
      by_cases hxa : x = a
      · subst hxa; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hS x hxa (hcl a ha x hx (Ne.symm hxa)))
    have heq_of_sub : ∀ S : Finset (Fin 7),
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → secTwoSevenVertexGraph.Adj x y) →
        C ⊆ S → C = S := fun S hS hCS ↦
      Finset.Subset.antisymm hCS fun x hxS ↦ by
        by_contra hxC
        obtain ⟨y, hyC, hnadj⟩ := hmax x hxC
        exact hnadj (hS x hxS y (hCS hyC) (fun h ↦ hxC (h ▸ hyC)))
    by_cases h0 : (0 : Fin 7) ∈ C
    · have hsub : C ⊆ {0, 1, 2} :=
        hsub_of_mem 0 {1, 2} (by decide) h0
      rw [heq_of_sub {0, 1, 2} (by decide) hsub]; simp
    · by_cases h1 : (1 : Fin 7) ∈ C
      · have hsub : C ⊆ {0, 1, 2} :=
          Finset.Subset.trans (hsub_of_mem 1 {0, 2} (by decide) h1) (by decide)
        rw [heq_of_sub {0, 1, 2} (by decide) hsub]; simp
      · by_cases h3 : (3 : Fin 7) ∈ C
        · have hsub : C ⊆ {2, 3, 4} :=
            Finset.Subset.trans (hsub_of_mem 3 {2, 4} (by decide) h3) (by decide)
          rw [heq_of_sub {2, 3, 4} (by decide) hsub]; simp
        · by_cases h5 : (5 : Fin 7) ∈ C
          · have hsub : C ⊆ {4, 5} :=
              Finset.Subset.trans (hsub_of_mem 5 {4} (by decide) h5) (by decide)
            rw [heq_of_sub {4, 5} (by decide) hsub]; simp
          · by_cases h6 : (6 : Fin 7) ∈ C
            · have hsub : C ⊆ {4, 6} :=
                Finset.Subset.trans (hsub_of_mem 6 {4} (by decide) h6) (by decide)
              rw [heq_of_sub {4, 6} (by decide) hsub]; simp
            · exfalso
              obtain ⟨y, hyC, hnadj⟩ := hmax 3 h3
              have hy24 : y = 2 ∨ y = 4 := by
                fin_cases y
                · exact absurd hyC h0
                · exact absurd hyC h1
                · exact Or.inl rfl
                · exact absurd hyC h3
                · exact Or.inr rfl
                · exact absurd hyC h5
                · exact absurd hyC h6
              rcases hy24 with rfl | rfl <;> exact hnadj (by decide)
  · intro hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl <;> decide

/-- Any two distinct maximal cliques of `secTwoSevenVertexGraph` intersect in at most one vertex.
-/
theorem secTwoSevenVertexGraph_subsingleton_inter :
    ∀ C₁ C₂ : Set (Fin 7),
      Maximal secTwoSevenVertexGraph.IsClique C₁ →
      Maximal secTwoSevenVertexGraph.IsClique C₂ →
      C₁ ≠ C₂ → (C₁ ∩ C₂).Subsingleton := by
  rw [← cliqueOverlapDefect_eq_zero_iff_forall_set, SimpleGraph.cliqueOverlapDefect_eq_zero_iff,
    secTwoSevenVertexGraph_maximalCliques]
  intro C₁ h₁ C₂ h₂ hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl
  all_goals first | exact absurd rfl hne | decide

/-- The 7-vertex graph `secTwoSevenVertexGraph` is realized as the Taylor graph of a
Cohen–Macaulay monomial ideal of codimension `2` with a linear resolution over every field `K`. -/
theorem isLinearCMCodimTwoTaylorGraph_secTwoSevenVertexGraph (K : Type v) [Field K] :
    IsLinearCMCodimTwoTaylorGraph K secTwoSevenVertexGraph :=
  isLinearCMCodimTwoTaylorGraph_of_isChordal K secTwoSevenVertexGraph_connected
    secTwoSevenVertexGraph_isChordal secTwoSevenVertexGraph_subsingleton_inter (by decide)

end BoundaryAndExample

end Papers.arxiv_0804_0475
