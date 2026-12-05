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

public import Papers.arxiv_0807_1620.ErrataLemmas

import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Finset.SymmDiff

/-!
# Lemma 3 and Theorem A: Short Cycles in Generalized Embedded Graphs

This module completes Section 2 and proves Theorem A of Han Ren and Ni Cao (`arXiv:0807.1620`):

1. **Finite-support gauge normalization and detour-XOR helpers**: spanning-tree signature
   normalization on any finite vertex subset (`gaugeNormalization_on_finset`, avoiding `[Finite V]`)
   together with a unified detour-XOR cycle construction (`detour_xor_shortestTwosided`) handling
   both prefix/subwalk split branches across Case 1 (Subcase 1.1) and Case 2 of Lemma 3.
2. **Lemma 3 (`lemma3_isometric_shortestTwosided`)**: any isometric shortest `Π`-twosided cycle
   yields a shortest `Π`-twosided cycle inside `candidateCycleSet G T` (`\mathcal{C}(T)`).
3. **Theorem A (`theoremA_partA`, `theoremA_partB`, `theoremA_partC`, `theoremA`)**:
   (a) existence of a shortest `Π`-twosided cycle in `\mathcal{C}(T)`,
   (b) inclusion of every shortest even cycle in `\mathcal{C}(T)`, and
   (c) inclusion of every shortest odd cycle in `\mathcal{C}_1(T)` when a shortest cycle is odd.

## Source correspondence

`main.tex` (`arXiv:0807.1620`, Sections 1 and 2):
* Theorem A (`138-145`) and Lemma 3 (`284-370`).

## Formalization notes

None in Lemma 3 or Theorem A; Lemma 2 requires `IsIsometricCycle` (`ErrataLemmas.lean`).
-/

public section

namespace Papers.arxiv_0807_1620

open SimpleGraph
open scoped symmDiff

/-! ### 1. Finite-Support Gauge Normalization and Walk/Cycle Helpers -/

section GaugeAndHelpers

variable {V : Type*}

private lemma exists_switch_finset_aux [DecidableEq V] {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) (S : Finset V) :
    ∃ scheme' : GeneralizedEmbeddingScheme G,
      (∀ σ : SimpleCycle G, scheme'.IsTwosided σ ↔ scheme.IsTwosided σ) ∧
      ∀ e : Sym2 V, ¬ e.IsDiag →
        scheme'.sig e = scheme.sig e * ∏ v ∈ S, if v ∈ e then (-1 : ℤˣ) else 1 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨scheme, fun _ ↦ Iff.rfl, fun e _ ↦ by simp⟩
  | @insert a S ha ih =>
    obtain ⟨sc, htw, hsig⟩ := ih
    refine ⟨sc.localSwitch a,
      fun σ ↦ (GeneralizedEmbeddingScheme.isTwosided_localSwitch_iff sc a σ).trans (htw σ),
      fun e hd ↦ ?_⟩
    rw [GeneralizedEmbeddingScheme.localSwitch_sig, hsig e hd, Finset.prod_insert ha]
    split_ifs <;> simp

private lemma gaugeNormalization_on_finset {G T : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) (hT : T.IsTree) (x : V) (S₀ : Finset V) :
    ∃ scheme' : GeneralizedEmbeddingScheme G,
      (∀ σ : SimpleCycle G, scheme'.IsTwosided σ ↔ scheme.IsTwosided σ) ∧
      ∀ {u v : V}, u ∈ S₀ → v ∈ S₀ → T.Adj u v → scheme'.sig s(u, v) = 1 := by
  classical
  let pot : V → ℤˣ := fun v ↦ walkSign scheme.sig (hT.uniquePath x v)
  let S : Finset V := S₀.filter fun v ↦ pot v = -1
  obtain ⟨scheme', heq, hsig⟩ := exists_switch_finset_aux scheme S
  refine ⟨scheme', heq, fun {u v} hu hv hadj ↦ ?_⟩
  have hne := hadj.ne
  have hprod_S : (∏ w ∈ S, if w ∈ s(u, v) then (-1 : ℤˣ) else 1) =
      (if u ∈ S then (-1 : ℤˣ) else 1) * (if v ∈ S then (-1 : ℤˣ) else 1) := by
    have hpair : ∀ w ∈ S, (if w ∈ s(u, v) then (-1 : ℤˣ) else 1) =
        (if w = u then (-1 : ℤˣ) else 1) * (if w = v then (-1 : ℤˣ) else 1) := fun w _ ↦ by
      by_cases hwu : w = u <;> by_cases hwv : w = v <;>
        simp [Sym2.mem_iff, hwu, hwv, hne, hne.symm]
    rw [Finset.prod_congr rfl hpair, Finset.prod_mul_distrib]
    congr 1 <;> simp [Finset.prod_ite_eq']
  have h_step : ∀ {a b : V}, T.Adj a b → hT.IsChild x a b →
      pot a * pot b = scheme.sig s(a, b) := fun {a b} hab hc ↦ by
    have hp : (hT.uniquePath x a).concat hab = hT.uniquePath x b := by
      refine hT.uniquePath_eq_of_isPath (p := (hT.uniquePath x a).concat hab) ?_
      rw [Walk.isPath_def, Walk.support_concat, ← List.concat_eq_append, List.nodup_concat]
      refine ⟨fun hm ↦ ?_, (hT.uniquePath_isPath x a).support_nodup⟩
      have hle := hT.vertexLength_le_of_isAncestor ((hT.isAncestor_def x b a).mpr hm)
      have hchild := hc.vertexLength_eq
      rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hle hchild; omega
    dsimp only [pot]
    rw [← hp, Walk.concat_eq_append, walkSign_append, walkSign_cons, walkSign_nil, mul_one,
      ← mul_assoc, Int.units_mul_self, one_mul]
  have hpot_edge : pot u * pot v = scheme.sig s(u, v) := by
    rcases (hT.adj_iff_isChild_or_isChild (o := x)).mp hadj with hc | hc
    · exact h_step hadj hc
    · rw [mul_comm, Sym2.eq_swap]; exact h_step hadj.symm hc
  have hif : ∀ w ∈ S₀, (if w ∈ S then (-1 : ℤˣ) else 1) = pot w := fun w hw ↦ by
    rcases Int.units_eq_one_or (pot w) with h1 | h1 <;> simp [S, hw, h1]
  rw [hsig s(u, v) (Sym2.mk_isDiag_iff.not.mpr hne), hprod_S, hif u hu, hif v hv, hpot_edge,
    Int.units_mul_self]

private lemma walk_mem_support_of_mem_edges_mem {G : SimpleGraph V} {u v z : V}
    {p : G.Walk u v} {e : Sym2 V} (he : e ∈ p.edges) (hze : z ∈ e) : z ∈ p.support := by
  induction e using Sym2.ind with | _ a b =>
  rcases Sym2.mem_iff.mp hze with rfl | rfl <;>
    [exact p.fst_mem_support_of_mem_edges he; exact p.snd_mem_support_of_mem_edges he]

private lemma edgeFinsetSign_eq_one_of_subset_tree {sig : Sym2 V → ℤˣ} {T : SimpleGraph V}
    {S₀ : Finset V} (hsig : ∀ {u v : V}, u ∈ S₀ → v ∈ S₀ → T.Adj u v → sig s(u, v) = 1)
    {s : Finset (Sym2 V)} (hs : ∀ e ∈ s, e ∈ T.edgeSet ∧ ∀ z ∈ e, z ∈ S₀) :
    edgeFinsetSign sig s = 1 := by
  rw [edgeFinsetSign_def]; refine Finset.prod_eq_one fun e he ↦ ?_
  obtain ⟨heT, heS⟩ := hs e he; rw [← Sym2.mk_fst_out_snd_out e] at heT ⊢
  exact hsig (heS e.out.1 (Sym2.out_fst_mem e)) (heS e.out.2 (Sym2.out_snd_mem e)) heT

private lemma edgeFinsetSign_walk_eq_one [DecidableEq V] {sig : Sym2 V → ℤˣ} {G T : SimpleGraph V}
    {S₀ : Finset V} (hsig : ∀ {u v : V}, u ∈ S₀ → v ∈ S₀ → T.Adj u v → sig s(u, v) = 1)
    {x u : V} (hxG : T ≤ G) (hxT : T.IsTree)
    (hsub : ∀ z ∈ ((hxT.uniquePath x u).mapLe hxG).support, z ∈ S₀) :
    edgeFinsetSign sig ((hxT.uniquePath x u).mapLe hxG).edges.toFinset = 1 :=
  edgeFinsetSign_eq_one_of_subset_tree hsig fun e he ↦ by
    have he' := List.mem_toFinset.mp he; have he'' := he'; rw [Walk.edges_mapLe_eq_edges] at he''
    exact ⟨(hxT.uniquePath x u).edges_subset_edgeSet he'',
      fun z hz ↦ hsub z (walk_mem_support_of_mem_edges_mem he' hz)⟩

private lemma sym2_mk_right_inj {a b c : V} (h : s(a, c) = s(b, c)) : a = b := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ <;> rfl

private lemma walk_edges_toFinset_nonempty_of_ne [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (p : G.Walk u v) : p.edges.toFinset.Nonempty := by
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ w _ _ _ => exact ⟨s(u, w), List.mem_toFinset.mpr (by simp)⟩

private lemma symmDiff_cancel_mid [DecidableEq V] (A B : Sym2 V) (P Q R : Finset (Sym2 V)) :
    ({A} ∆ (P ∆ Q)) ∆ ({B} ∆ (P ∆ R)) = ({A} ∆ {B}) ∆ (Q ∆ R) := by
  have h1 : {A} ∆ (P ∆ Q) = ({A} ∆ Q) ∆ P := by rw [symmDiff_comm P Q, ← symmDiff_assoc]
  have h2 : {B} ∆ (P ∆ R) = P ∆ ({B} ∆ R) := by
    rw [symmDiff_comm {B} (P ∆ R), symmDiff_assoc, symmDiff_comm R {B}]
  rw [h1, h2, symmDiff_assoc ({A} ∆ Q) P (P ∆ ({B} ∆ R)), symmDiff_symmDiff_cancel_left,
    symmDiff_assoc {A} Q, symmDiff_comm Q, symmDiff_assoc {B} R Q, symmDiff_comm R Q,
    ← symmDiff_assoc]

private lemma card_symmDiff_le [DecidableEq V] (A B : Finset (Sym2 V)) :
    (A ∆ B).card ≤ A.card + B.card :=
  (Finset.card_le_card fun _ he ↦ Finset.mem_union.mpr
    ((Finset.mem_symmDiff.mp he).elim Or.inl Or.inr |>.imp And.left And.left)).trans
    (Finset.card_union_le A B)

private lemma isPath_two_step {G : SimpleGraph V} {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj b c)
    (hac : a ≠ c) : (Walk.cons h1 (Walk.cons h2 .nil)).IsPath := by
  simp [Walk.isPath_def, h1.ne, h2.ne, hac]

private lemma walk_length_zero_of_isPath_eq {G : SimpleGraph V} {a b : V} {p : G.Walk a b}
    (hp : p.IsPath) (hab : a = b) : p.length = 0 := by
  subst hab; cases Walk.isPath_iff_nil.mp hp; rfl

private lemma isPath_append_of_support_disjoint {G : SimpleGraph V} {x y z : V}
    {p : G.Walk x y} {q : G.Walk y z} (hp : p.IsPath) (hq : q.IsPath)
    (hd : ∀ w ∈ p.support, w ∈ q.support → w = y) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append_eq_support_dropLast_append, List.nodup_append]
  refine ⟨hp.support_nodup.sublist (List.dropLast_sublist _), hq.support_nodup, ?_⟩
  rintro w hw1 _ hw2 rfl; obtain rfl := hd w (List.dropLast_subset _ hw1) hw2
  have h1 := List.dropLast_append_getLast (Walk.support_ne_nil p)
  rw [Walk.getLast_support p] at h1
  have hnd := hp.support_nodup; rw [← h1, List.nodup_append] at hnd
  exact hnd.2.2 w hw1 w (by simp) rfl

private lemma mem_fundamentalCycleSet_of_all_edges_but_one {G : SimpleGraph V}
    {T : V → SimpleGraph V} {x : V} (hBfs : IsBfsTree G x (T x)) {γ : SimpleCycle G}
    {e₀ : Sym2 V} (he₀_mem : e₀ ∈ γ.edges)
    (hsub : ∀ e ∈ γ.edges, e ≠ e₀ → e ∈ (T x).edgeSet) : γ ∈ fundamentalCycleSet G T := by
  classical
  have he₀_co : e₀ ∈ (G.coTree (T x)).edgeSet := by
    rw [SimpleGraph.edgeSet_coTree]
    refine ⟨γ.edges_subset_edgeSet he₀_mem, fun he₀_T ↦ ?_⟩
    obtain ⟨w, c, hc, hγ⟩ := γ.exists_ofWalk_eq
    exact hBfs.isTree.isAcyclic (c.transfer (T x) fun e he ↦
      if h : e = e₀ then h ▸ he₀_T
      else hsub e (by rw [← hγ, SimpleCycle.mem_edges_ofWalk_iff]; exact he) h)
      ((Walk.isCycle_transfer _).mpr hc)
  exact (mem_fundamentalCycleSet_iff G T γ).mpr ⟨x, hBfs.le, hBfs.isTree, e₀, he₀_co,
    simpleCycle_eq_fundamentalSimpleCycle_of_subset hBfs.le hBfs.isTree γ he₀_mem he₀_co hsub⟩

private lemma isIsometricCycle_of_onesided_lt_shortestTwosided {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) {C γ : SimpleCycle G}
    (hC_short : IsShortestTwosided G scheme C) (h1 : scheme.IsOnesided γ)
    (hlt : γ.length < C.length) : IsIsometricCycle G γ := by
  classical
  rw [isIsometricCycle_iff_not_isNonIsometricCycle]; intro hnon
  rw [isShortestTwosided_iff] at hC_short
  obtain ⟨_, _, _, _, _, A₁, _, _, _, _, _, _, _, _, hforall⟩ :=
    exists_shortcut_split_of_isNonIsometricCycle hnon
  obtain ⟨P, hP_len⟩ := A₁.reachable.exists_walk_length_eq_dist
  obtain ⟨_, _, _, γ₁, γ₂, _, _, _, _, hlt₁, hlt₂, hsymm⟩ := hforall P hP_len
  have heq_side := isTwosided_iff_of_symmDiff scheme hsymm
  rw [GeneralizedEmbeddingScheme.isOnesided_def] at h1
  by_cases hγ₁ : scheme.IsTwosided γ₁
  · have := hC_short.2 γ₁ hγ₁; omega
  · have hγ₂ : scheme.IsTwosided γ₂ := by
      by_contra hnot; exact h1 (heq_side.mpr ⟨fun h ↦ (hγ₁ h).elim, fun h ↦ (hnot h).elim⟩)
    have := hC_short.2 γ₂ hγ₂; omega

private lemma isPath_append_support_disjoint {G : SimpleGraph V} {x α y : V}
    {A : G.Walk x α} {B : G.Walk α y} (hAB : (A.append B).IsPath) :
    ∀ z ∈ A.support, z ∈ B.support → z = α := fun z hzA hzB ↦ by
  have hnd := hAB.support_nodup
  rw [Walk.support_append_eq_support_dropLast_append, List.nodup_append] at hnd
  have hdl := List.dropLast_append_getLast (Walk.support_ne_nil A)
  rw [Walk.getLast_support A] at hdl; rw [← hdl, List.mem_append, List.mem_singleton] at hzA
  exact hzA.elim (fun h ↦ (hnd.2.2 z h z hzB rfl).elim) id

private lemma isPath_append_edges_disjoint [DecidableEq V] {G : SimpleGraph V} {x α y : V}
    {A : G.Walk x α} {B : G.Walk α y} (hAB : (A.append B).IsPath) :
    Disjoint A.edges.toFinset B.edges.toFinset := Finset.disjoint_left.mpr fun e hA hB ↦ by
  have hnd := hAB.isTrail.edges_nodup; rw [Walk.edges_append, List.nodup_append] at hnd
  exact hnd.2.2 e (List.mem_toFinset.mp hA) e (List.mem_toFinset.mp hB) rfl

private lemma notMem_support_right_of_isPath_append_pos {G : SimpleGraph V} {x α y : V}
    {A : G.Walk x α} {B : G.Walk α y} (hAB : (A.append B).IsPath) (hA : 1 ≤ A.length) :
    x ∉ B.support := fun hxB ↦ by
  have hAp : A.IsPath := Walk.isPath_of_isSubwalk ⟨.nil, B, by rw [Walk.nil_append]⟩ hAB
  have := walk_length_zero_of_isPath_eq hAp
    (isPath_append_support_disjoint hAB x (Walk.start_mem_support A) hxB); omega

private lemma notMem_support_left_of_isPath_append_pos {G : SimpleGraph V} {x α y : V}
    {A : G.Walk x α} {B : G.Walk α y} (hAB : (A.append B).IsPath) (hB : 1 ≤ B.length) :
    y ∉ A.support := fun hyA ↦ by
  have hBp : B.IsPath := Walk.isPath_of_isSubwalk ⟨A, .nil, by rw [Walk.append_nil]⟩ hAB
  have := walk_length_zero_of_isPath_eq hBp
    (isPath_append_support_disjoint hAB y hyA (Walk.end_mem_support B)).symm; omega

private lemma isPath_append3_disjoint {G : SimpleGraph V} {x a b y : V}
    {A : G.Walk x a} {B : G.Walk a b} {C : G.Walk b y}
    (hABC : (A.append (B.append C)).IsPath) (hB : 1 ≤ B.length) :
    ∀ z ∈ A.support, z ∈ C.support → False := fun z hzA hzC ↦ by
  obtain rfl := isPath_append_support_disjoint hABC z hzA
    (Walk.support_subset_support_append_right B C hzC)
  exact notMem_support_right_of_isPath_append_pos
    (Walk.isPath_of_isSubwalk ⟨A, .nil, by rw [Walk.append_nil]⟩ hABC) hB hzC

private lemma walk_support_mapLe {G H : SimpleGraph V} (h : G ≤ H) {u v : V}
    (p : G.Walk u v) : (p.mapLe h).support = p.support := by
  rw [Walk.mapLe, Walk.support_map]; simp

private lemma walk_mapLe_append {G H : SimpleGraph V} (h : G ≤ H) {u v w : V} (p : G.Walk u v)
    (q : G.Walk v w) : (p.append q).mapLe h = (p.mapLe h).append (q.mapLe h) := by
  simp [Walk.mapLe, Walk.map_append]

private lemma walk_mapLe_reverse {G H : SimpleGraph V} (h : G ≤ H) {u v : V} (p : G.Walk u v) :
    p.reverse.mapLe h = (p.mapLe h).reverse := by
  induction p with
  | nil => rfl
  | @cons _ _ _ _ _ ih => simp only [Walk.reverse_cons, walk_mapLe_append, ih]; simp [Walk.mapLe]

private lemma walk_mapLe_concat {G H : SimpleGraph V} (h : G ≤ H) {u v w : V} (p : G.Walk u v)
    (hadj : G.Adj v w) : (p.concat hadj).mapLe h = (p.mapLe h).concat (h hadj) := by
  simp [Walk.mapLe, Walk.concat_eq_append, Walk.map_append]

private lemma uniquePath_concat_of_adj_dist {G T : SimpleGraph V} {x u v : V}
    (hBfs : IsBfsTree G x T) (hadj : T.Adj u v) (hd : G.dist x u + 1 = G.dist x v) :
    hBfs.isTree.uniquePath x v = (hBfs.isTree.uniquePath x u).concat hadj := by
  have hc := hBfs.isTree.isChild_iff_adj_and_dist_eq.mpr
    ⟨hadj, by rw [hBfs.dist_eq v, hBfs.dist_eq u]; omega⟩
  have happ := hBfs.isTree.uniquePath_append_of_mem_support
    ((hBfs.isTree.isAncestor_def x u v).mp hc.isAncestor)
  have huv : hBfs.isTree.uniquePath u v = Walk.cons hadj .nil :=
    (hBfs.isTree.uniquePath_eq_of_isPath (Walk.IsPath.of_adj hadj)).symm
  rw [← happ, huv, Walk.concat_eq_append]

private lemma not_both_adj_tree_of_dist {G T : SimpleGraph V} {x y₁ y₂ y : V}
    (hBfs : IsBfsTree G x T) (hne : y₁ ≠ y₂) (hd₁ : G.dist x y₁ + 1 = G.dist x y)
    (hd₂ : G.dist x y₂ + 1 = G.dist x y) : ¬ (T.Adj y₁ y ∧ T.Adj y₂ y) := fun ⟨h1, h2⟩ ↦
  hne ((hBfs.isTree.isChild_iff_adj_and_dist_eq.mpr
    ⟨h1, by rw [hBfs.dist_eq y, hBfs.dist_eq y₁]; omega⟩).unique_parent
    (hBfs.isTree.isChild_iff_adj_and_dist_eq.mpr
      ⟨h2, by rw [hBfs.dist_eq y, hBfs.dist_eq y₂]; omega⟩))

private lemma notMem_uniquePath_of_cycleDist_lt {G T : SimpleGraph V}
    {γ : SimpleCycle G} (hiso : IsIsometricCycle G γ) {x y z : V} (hTx : IsBfsTree G x T)
    (hx : x ∈ cycleVerts γ) (hy : y ∈ cycleVerts γ) (hz : z ∈ cycleVerts γ)
    (hlt : cycleDist γ x y < cycleDist γ x z) :
    z ∉ ((hTx.isTree.uniquePath x y).mapLe hTx.le).support := fun hm ↦ by
  classical
  let P := (hTx.isTree.uniquePath x y).mapLe hTx.le
  have h1 := (isIsometricCycle_iff G γ).mp hiso x hx y hy
  have h2 := (isIsometricCycle_iff G γ).mp hiso x hx z hz
  have h3 := G.dist_le (P.takeUntil z hm)
  have h4 := P.length_takeUntil_le_length hm
  have h5 : P.length = G.dist x y := isBfsTree_uniquePath_mapLe_length hTx y; omega

private lemma arc_support_subset {G : SimpleGraph V} {γ : SimpleCycle G}
    (hiso : IsIsometricCycle G γ) {x y₁ y₂ : V} (hx : x ∈ cycleVerts γ) (hy₁C : y₁ ∈ cycleVerts γ)
    (hy₂C : y₂ ∈ cycleVerts γ) (hy₁₂ : y₁ ≠ y₂) (hy₂x : y₂ ≠ x) {A₁ : G.Walk x y₁}
    {A₂ : G.Walk x y₂} (hA₁_p : A₁.IsPath) (hA₂_p : A₂.IsPath)
    (hA₁_s : ∀ e ∈ A₁.edges, e ∈ γ.edges) (hA₂_s : ∀ e ∈ A₂.edges, e ∈ γ.edges)
    (hA_dv : ∀ z ∈ A₁.support, z ∈ A₂.support → z = x) (hA₁_l : A₁.length = (γ.length - 1) / 2)
    (hA₂_l : A₂.length = (γ.length - 1) / 2) {P₁ : G.Walk x y₁} (hP₁_len : P₁.length = G.dist x y₁)
    (hother : ∀ e ∈ γ.edges, ∀ z ∈ e, e ∉ A₁.edges → e ∉ A₂.edges → z ∈ P₁.support →
      z = y₁ ∨ z = y₂) :
    ∀ z ∈ P₁.support, z ∈ cycleVerts γ → z ∈ A₁.support := fun z hzP hzC ↦ by
  classical
  obtain ⟨e, heγ, hze⟩ := (mem_cycleVerts_iff γ z).mp hzC
  by_cases he1 : e ∈ A₁.edges
  · exact walk_mem_support_of_mem_edges_mem he1 hze
  · by_cases he2 : e ∈ A₂.edges
    · exact (lemma2_isometric hiso hx hy₁C hy₂C hy₁₂ A₁ A₂ hA₁_p hA₂_p hA₁_s hA₂_s hA_dv hA₁_l
        hA₂_l hP₁_len z hzP (walk_mem_support_of_mem_edges_mem he2 hze)).symm ▸
        Walk.start_mem_support A₁
    · rcases hother e heγ z hze he1 he2 hzP with rfl | rfl
      · exact Walk.end_mem_support A₁
      · exact (hy₂x (lemma2_isometric hiso hx hy₁C hy₂C hy₁₂ A₁ A₂ hA₁_p hA₂_p hA₁_s hA₂_s hA_dv
          hA₁_l hA₂_l hP₁_len z hzP (Walk.end_mem_support A₂))).elim

private lemma even_arc_support_subset [DecidableEq V] {G : SimpleGraph V} {γ : SimpleCycle G}
    (hiso : IsIsometricCycle G γ) {x y y₁ y₂ : V} (hx : x ∈ cycleVerts γ)
    (hy₁C : y₁ ∈ cycleVerts γ) (hy₂C : y₂ ∈ cycleVerts γ) (hy₁₂ : y₁ ≠ y₂) (hy₂x : y₂ ≠ x)
    {A₁ : G.Walk x y₁} {A₂ : G.Walk x y₂} (hA₁_p : A₁.IsPath) (hA₂_p : A₂.IsPath)
    (hA₁_s : ∀ e ∈ A₁.edges, e ∈ γ.edges) (hA₂_s : ∀ e ∈ A₂.edges, e ∈ γ.edges)
    (hA_dv : ∀ z ∈ A₁.support, z ∈ A₂.support → z = x) (hA₁_l : A₁.length = (γ.length - 1) / 2)
    (hA₂_l : A₂.length = (γ.length - 1) / 2)
    (hγ_eq : γ.edges = insert s(y₁, y) (insert s(y₂, y) (A₁.edges.toFinset ∪ A₂.edges.toFinset)))
    {P₁ : G.Walk x y₁} (hP₁_len : P₁.length = G.dist x y₁) (hy_not_P₁ : y ∉ P₁.support) :
    ∀ z ∈ P₁.support, z ∈ cycleVerts γ → z ∈ A₁.support :=
  arc_support_subset hiso hx hy₁C hy₂C hy₁₂ hy₂x hA₁_p hA₂_p hA₁_s hA₂_s hA_dv hA₁_l hA₂_l
    hP₁_len fun e heγ z hze he1 he2 hzP ↦ by
      rw [hγ_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_union,
        List.mem_toFinset, List.mem_toFinset] at heγ
      rcases heγ with rfl | rfl | hm | hm
      exacts [Or.inl ((Sym2.mem_iff.mp hze).resolve_right fun h ↦ hy_not_P₁ (h ▸ hzP)),
        Or.inr ((Sym2.mem_iff.mp hze).resolve_right fun h ↦ hy_not_P₁ (h ▸ hzP)),
        (he1 hm).elim, (he2 hm).elim]

private lemma half_path_eq_arc {G : SimpleGraph V} {γ : SimpleCycle G} {x y₁ : V}
    (hx : x ∈ cycleVerts γ) (hy₁ : y₁ ∈ cycleVerts γ) (hxy₁ : x ≠ y₁) {A₁ : G.Walk x y₁}
    (hA₁_p : A₁.IsPath) (hA₁_s : ∀ e ∈ A₁.edges, e ∈ γ.edges) (hA₁_short : 2 * A₁.length < γ.length)
    {P₁ : G.Walk x y₁} (hP₁_p : P₁.IsPath) (hP₁_l : P₁.length = A₁.length)
    (hP₁_s : ∀ e ∈ P₁.edges, e ∈ γ.edges) : P₁ = A₁ := by
  classical
  obtain ⟨C₁, C₂, hC₁, hC₂, hdv, _, hu, hlen, _, _⟩ := exists_arc_split γ hx hy₁ hxy₁
  rcases cycle_path_eq_arc_or_arc hxy₁ hC₁ hC₂ hdv hu hA₁_p hA₁_s with rfl | rfl <;>
    rcases cycle_path_eq_arc_or_arc hxy₁ hC₁ hC₂ hdv hu hP₁_p hP₁_s with hP | hP <;>
    first | exact hP | (have := congrArg Walk.length hP; omega)

end GaugeAndHelpers

/-! ### 2. Unified Detour-XOR Helper for Lemma 3 -/

section DetourXor

variable {V : Type*}

private lemma finset_symmDiff_replace_union [DecidableEq V] (Q A B : Finset (Sym2 V))
    (hdAB : Disjoint A B) (hdQA : Disjoint Q A) (hdQB : Disjoint Q B) :
    (Q ∪ A) ∆ (Q ∪ B) = A ∪ B := by
  ext e; simp only [Finset.mem_symmDiff, Finset.mem_union]
  have d0 : e ∈ A → e ∉ B := fun h ↦ Finset.disjoint_left.mp hdAB h
  have d1 : e ∈ Q → e ∉ A := fun h ↦ Finset.disjoint_left.mp hdQA h
  have d2 : e ∈ Q → e ∉ B := fun h ↦ Finset.disjoint_left.mp hdQB h; tauto

private lemma detour_xor_finish [DecidableEq V] {G : SimpleGraph V}
    (scheme scheme' : GeneralizedEmbeddingScheme G)
    (heq : ∀ σ : SimpleCycle G, scheme'.IsTwosided σ ↔ scheme.IsTwosided σ)
    {T : V → SimpleGraph V} {γ δ C_opp : SimpleCycle G} (hshort : IsShortestTwosided G scheme γ)
    (hδ_mem : δ ∈ fundamentalCycleSet G T) (hC_mem : C_opp ∈ fundamentalCycleSet G T)
    (hδ_one : scheme'.IsOnesided δ) (hC_one : scheme'.IsOnesided C_opp) {w b : V} (hwb : w ≠ b)
    {W₁ W₂ : G.Walk w b} (hW₁ : W₁.IsPath) (hW₂ : W₂.IsPath)
    (hdv : ∀ z ∈ W₁.support, z ∈ W₂.support → z = w ∨ z = b)
    (hne : W₁.edges.toFinset ≠ W₂.edges.toFinset) {Q_sh : Finset (Sym2 V)}
    (hdQ₁ : Disjoint Q_sh W₁.edges.toFinset) (hdQ₂ : Disjoint Q_sh W₂.edges.toFinset)
    (hδ_split : δ.edges = Q_sh ∪ W₁.edges.toFinset)
    (hC_split : C_opp.edges = Q_sh ∪ W₂.edges.toFinset) (hlen : W₁.length + W₂.length ≤ γ.length) :
    ∃ γ' ∈ twoCycleXorSet G T, IsShortestTwosided G scheme γ' := by
  obtain ⟨γ', hγ'e, hγ'len, hdisj⟩ := simpleCycle_of_two_paths hwb hW₁ hW₂ hdv hne
  have hsymm : γ'.edges = δ.edges ∆ C_opp.edges := by
    rw [hγ'e, hδ_split, hC_split]
    exact (finset_symmDiff_replace_union Q_sh _ _ hdisj hdQ₁ hdQ₂).symm
  have hγ'_tw : scheme.IsTwosided γ' := by
    rw [GeneralizedEmbeddingScheme.isOnesided_def] at hC_one hδ_one
    exact (heq γ').mp ((isTwosided_iff_of_symmDiff scheme' hsymm).mpr
      ⟨fun h ↦ (hδ_one h).elim, fun h ↦ (hC_one h).elim⟩)
  have hγ'_ge := ((isShortestTwosided_iff G scheme γ).mp hshort).2 γ' hγ'_tw
  have hγ'_eq : γ'.length = γ.length := by omega
  exact ⟨γ', (mem_twoCycleXorSet_iff G T γ').mpr ⟨δ, hδ_mem, C_opp, hC_mem, hsymm⟩,
    (isShortestTwosided_iff G scheme γ').mpr
      ⟨hγ'_tw, fun σ hσ ↦ hγ'_eq ▸ ((isShortestTwosided_iff G scheme γ).mp hshort).2 σ hσ⟩⟩

private lemma detour_xor_shortestTwosided [DecidableEq V] {G : SimpleGraph V}
    (scheme scheme' : GeneralizedEmbeddingScheme G)
    (heq : ∀ σ : SimpleCycle G, scheme'.IsTwosided σ ↔ scheme.IsTwosided σ)
    {T : V → SimpleGraph V} (hT : ∀ z : V, IsBfsTree G z (T z)) {γ : SimpleCycle G}
    (hshort : IsShortestTwosided G scheme γ) (hiso : IsIsometricCycle G γ)
    {x u v : V} (hx : x ∈ cycleVerts γ) (hu : u ∈ cycleVerts γ) (hv : v ∈ cycleVerts γ)
    (huv : u ≠ v) (A_u : G.Walk x u) (A_v : G.Walk x v) (hAu_p : A_u.IsPath) (hAv_p : A_v.IsPath)
    (hAu_s : ∀ e ∈ A_u.edges, e ∈ γ.edges) (hAv_s : ∀ e ∈ A_v.edges, e ∈ γ.edges)
    (hA_dv : ∀ z ∈ A_u.support, z ∈ A_v.support → z = x)
    (hAu_len : A_u.length = (γ.length - 1) / 2) (hAv_len : A_v.length = (γ.length - 1) / 2)
    (hcd_u : cycleDist γ x u = (γ.length - 1) / 2) (hcd_v : cycleDist γ x v = (γ.length - 1) / 2)
    (hPu_not_sub : ∃ e ∈ (((hT x).isTree.uniquePath x u).mapLe (hT x).le).edges, e ∉ γ.edges)
    (hPu_arc : ∀ z ∈ (((hT x).isTree.uniquePath x u).mapLe (hT x).le).support,
      z ∈ cycleVerts γ → z ∈ A_u.support)
    {α : V} {P₀ : G.Walk x α} {P_ut : G.Walk α u} {P_vt : G.Walk α v}
    (hPu_split : ((hT x).isTree.uniquePath x u).mapLe (hT x).le = P₀.append P_ut)
    (hPv_split : ((hT x).isTree.uniquePath x v).mapLe (hT x).le = P₀.append P_vt)
    (hPut_vt_dv : ∀ z ∈ P_ut.support, z ∈ P_vt.support → z = α)
    (hd_ut_vt : Disjoint P_ut.edges.toFinset P_vt.edges.toFinset)
    (E_vu : G.Walk v u) (hEvu_p : E_vu.IsPath) (hEvu_sub : ∀ e ∈ E_vu.edges, e ∈ γ.edges)
    (hEvu_len : 2 * A_u.length + E_vu.length = γ.length)
    (hEvu_mid : ∀ z ∈ E_vu.support, z ≠ u → z ≠ v → z ∈ cycleVerts γ ∧ z ≠ x ∧
      z ∉ A_u.support ∧ z ∉ (((hT x).isTree.uniquePath x u).mapLe (hT x).le).support ∧
      z ∉ (((hT x).isTree.uniquePath x v).mapLe (hT x).le).support)
    (hEvu_edge : ∃ e₀ ∈ E_vu.edges, e₀ ∉ A_u.edges ∧ e₀ ∉ (T x).edgeSet)
    {C_opp : SimpleCycle G} (hC_mem : C_opp ∈ fundamentalCycleSet G T)
    (hC_one : scheme'.IsOnesided C_opp)
    (hC_edges : C_opp.edges = E_vu.edges.toFinset ∪ P_ut.edges.toFinset ∪ P_vt.edges.toFinset) :
    ∃ γ' ∈ twoCycleXorSet G T, IsShortestTwosided G scheme γ' := by
  let P_u := ((hT x).isTree.uniquePath x u).mapLe (hT x).le
  let P_v := ((hT x).isTree.uniquePath x v).mapLe (hT x).le
  have hPu_len : P_u.length = G.dist x u := isBfsTree_uniquePath_mapLe_length (hT x) u
  have hPv_len : P_v.length = G.dist x v := isBfsTree_uniquePath_mapLe_length (hT x) v
  have hPu_p : P_u.IsPath := ((hT x).isTree.uniquePath_isPath x u).mapLe (hT x).le
  have hPv_p : P_v.IsPath := ((hT x).isTree.uniquePath_isPath x v).mapLe (hT x).le
  have hPu_app : (P₀.append P_ut).IsPath := hPu_split ▸ hPu_p
  have hPv_app : (P₀.append P_vt).IsPath := hPv_split ▸ hPv_p
  have hPvt_sub_Pv : ∀ z ∈ P_vt.support, z ∈ P_v.support := fun z hm ↦ by
    dsimp only [P_v]; rw [hPv_split]; exact Walk.support_subset_support_append_right _ _ hm
  have hP₀_p := Walk.isPath_of_isSubwalk ⟨.nil, P_ut, by rw [Walk.nil_append]⟩ hPu_app
  have hPut_p := Walk.isPath_of_isSubwalk ⟨P₀, .nil, by rw [Walk.append_nil]⟩ hPu_app
  have hPvt_p := Walk.isPath_of_isSubwalk ⟨P₀, .nil, by rw [Walk.append_nil]⟩ hPv_app
  have hiso_u := (isIsometricCycle_iff G γ).mp hiso x hx u hu
  have hiso_v := (isIsometricCycle_iff G γ).mp hiso x hx v hv
  have hAu_eq : A_u.length = P_u.length := by omega
  have hAu_short : 2 * A_u.length < γ.length := by
    have := Nat.pos_of_ne_zero fun h ↦ huv (Walk.eq_of_length_eq_zero (p := E_vu) h).symm; omega
  have hγ3 := γ.three_le_length
  have hv_ne_x : v ≠ x := fun hvx ↦ by subst hvx; have := cycleDist_self γ v; omega
  have hPu_ne_Au : P_u ≠ A_u := fun h ↦ by
    obtain ⟨e, heP, heγ⟩ := hPu_not_sub; exact heγ (hAu_s e (h ▸ heP))
  have hlen_Pu : P₀.length + P_ut.length = P_u.length := by
    have := congrArg Walk.length hPu_split.symm; rwa [Walk.length_append] at this
  have hlen_Pv : P₀.length + P_vt.length = P_v.length := by
    have := congrArg Walk.length hPv_split.symm; rwa [Walk.length_append] at this
  have hPut_pos : 1 ≤ P_ut.length := Nat.pos_of_ne_zero fun hl0 ↦
    huv ((Walk.eq_of_length_eq_zero hl0).symm.trans (Walk.eq_of_length_eq_zero (p := P_vt)
      (by omega)))
  have hPvt_pos : 1 ≤ P_vt.length := by omega
  have hP₀_verts := lemma2_branched_prefix hiso (hT x) hx hu hv huv hcd_u hcd_v hPu_split hPv_split
  have hlem_v := lemma2_isometric hiso hx hv hu huv.symm A_v A_u hAv_p hAu_p hAv_s hAu_s
    (fun w h1 h2 ↦ hA_dv w h2 h1) hAv_len hAu_len hPv_len
  have hu_not_P₀ := notMem_support_left_of_isPath_append_pos hPu_app hPut_pos
  have hv_not_P₀ := notMem_support_left_of_isPath_append_pos hPv_app hPvt_pos
  have hu_not_Pvt : u ∉ P_vt.support := fun h ↦ by
    have := walk_length_zero_of_isPath_eq hPut_p (hPut_vt_dv u (Walk.end_mem_support _) h).symm
    omega
  have hv_not_Put : v ∉ P_ut.support := fun h ↦ by
    have := walk_length_zero_of_isPath_eq hPvt_p (hPut_vt_dv v h (Walk.end_mem_support _)).symm
    omega
  have hEvu_Au : ∀ z ∈ E_vu.support, z ∈ A_u.support → z = u := fun z hzE hzA ↦ by
    by_cases hzu : z = u; · exact hzu
    by_cases hzv : z = v
    · exact (hv_ne_x (hA_dv v (hzv ▸ hzA) (Walk.end_mem_support A_v))).elim
    · exact ((hEvu_mid z hzE hzu hzv).2.2.1 hzA).elim
  have hEvu_Pv : ∀ z ∈ E_vu.support, z ∈ P_vt.support → z = v := fun z hzE hzPvt ↦
    by_cases (p := z = v) id fun hzv ↦ ((hEvu_mid z hzE (fun h ↦ hu_not_Pvt (h ▸ hzPvt))
      hzv).2.2.2.2 (hPv_split ▸ Walk.support_subset_support_append_right _ _ hzPvt)).elim
  have hEvu_Pu : ∀ z ∈ E_vu.support, z ∈ P_ut.support → z = u := fun z hzE hzPut ↦
    by_cases (p := z = u) id fun hzu ↦ ((hEvu_mid z hzE hzu (fun h ↦ hv_not_Put
      (h ▸ hzPut))).2.2.2.1 (hPu_split ▸ Walk.support_subset_support_append_right _ _ hzPut)).elim
  have hEvu_P₀ : ∀ z ∈ E_vu.support, z ∈ P₀.support → False := fun z hzE hz0 ↦
    have hzu : z ≠ u := fun h ↦ hu_not_P₀ (h ▸ hz0)
    have hzv : z ≠ v := fun h ↦ hv_not_P₀ (h ▸ hz0)
    (hEvu_mid z hzE hzu hzv).2.1 (hP₀_verts z hz0 (hEvu_mid z hzE hzu hzv).1)
  obtain ⟨a, b, _, _, haC, hbC, hab, P_pre, Q, P_suf, A_seg, δ, hPQ_split, hAseg_p, hAseg_sub,
    hAseg_edges, _, hQ_len, _, _, hdQ, hA_pre_seg, hA_suf_seg, hδe, _, hδ_lt⟩ :=
    exists_detour_in_arc_of_isometric hiso hx hu P_u A_u hPu_len hAu_p hAu_s hAu_eq hAu_short
      hPu_arc hPu_ne_Au
  have hδ_one : scheme.IsOnesided δ := by
    rw [GeneralizedEmbeddingScheme.isOnesided_def]; intro htw
    have := ((isShortestTwosided_iff G scheme γ).mp hshort).2 δ htw; omega
  have hδ_one' : scheme'.IsOnesided δ := by
    rwa [GeneralizedEmbeddingScheme.isOnesided_def, heq,
      ← GeneralizedEmbeddingScheme.isOnesided_def]
  have hδ_mem := isometric_onesided_lt_shortestTwosided_mem_fundamentalCycleSet scheme hT
    (isIsometricCycle_of_onesided_lt_shortestTwosided scheme hshort hδ_one hδ_lt) hδ_one
    fun σ hσ ↦ hδ_lt.trans_le (((isShortestTwosided_iff G scheme γ).mp hshort).2 σ hσ)
  obtain ⟨e₀, he₀_Evu, he₀_not_Au, he₀_not_T⟩ := hEvu_edge
  have he₀_not_Aseg : e₀ ∉ A_seg.edges := fun hm ↦ he₀_not_Au (hAseg_sub.edges_subset hm)
  have hPvt_Evu_p := isPath_append_of_support_disjoint hPvt_p hEvu_p fun z h1 h2 ↦ hEvu_Pv z h2 h1
  have hW₂t : ∀ {b₀ : V} {K : G.Walk α b₀} {Suf : G.Walk b₀ u}, P_ut = K.append Suf →
      1 ≤ K.length → Suf.IsPath ∧ ((P_vt.append E_vu).append Suf.reverse).IsPath :=
    fun {b₀ K Suf} hK hKp ↦ by
      have hK_app : (K.append Suf).IsPath := hK ▸ hPut_p
      have hSuf_p := Walk.isPath_of_isSubwalk ⟨K, .nil, by rw [Walk.append_nil]⟩ hK_app
      refine ⟨hSuf_p, isPath_append_of_support_disjoint hPvt_Evu_p
        ((Walk.isPath_reverse_iff _).mpr hSuf_p) fun z hz1 hz2 ↦ ?_⟩
      rw [Walk.support_reverse, List.mem_reverse] at hz2
      have hz_ut : z ∈ P_ut.support := hK ▸ Walk.support_subset_support_append_right _ _ hz2
      rw [Walk.mem_support_append_iff] at hz1
      rcases hz1 with hm | hm
      · exact ((notMem_support_right_of_isPath_append_pos hK_app hKp)
          ((hPut_vt_dv z hz_ut hm) ▸ hz2)).elim
      · exact hEvu_Pu z hm hz_ut
  rcases walk_prefix_subwalk_split hPu_p hPu_split hPQ_split haC hbC hab hP₀_verts with
    ⟨R, hpre_eq, htail_eq⟩ | ⟨hax, Q_tail, _, hP₀_pos, hQt_pos, hQ_eq, htail_eq⟩
  · have hQ_pos : 1 ≤ Q.length := by omega
    have hR_p := Walk.isPath_of_isSubwalk
      ⟨.nil, Q.append P_suf, by rw [Walk.nil_append]; exact htail_eq⟩ hPut_p
    obtain ⟨_, hW₂t_p⟩ := hW₂t (K := R.append Q) (Suf := P_suf)
      (htail_eq.trans (Walk.append_assoc R Q P_suf)) (by rw [Walk.length_append]; omega)
    have hR_Psuf_disj := isPath_append3_disjoint (htail_eq ▸ hPut_p) hQ_pos
    let W₂ : G.Walk a b := R.reverse.append ((P_vt.append E_vu).append P_suf.reverse)
    have hW₂_p : W₂.IsPath :=
      isPath_append_of_support_disjoint ((Walk.isPath_reverse_iff _).mpr hR_p) hW₂t_p
        fun z hz1 hz2 ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hz1
        have hzR : z ∈ P_ut.support := htail_eq ▸ Walk.support_subset_support_append_left _ _ hz1
        rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff, Walk.support_reverse,
          List.mem_reverse] at hz2
        rcases hz2 with (hm | hm) | hm
        · exact hPut_vt_dv z hzR hm
        · exact (hR_Psuf_disj u ((hEvu_Pu z hm hzR) ▸ hz1) (Walk.end_mem_support P_suf)).elim
        · exact (hR_Psuf_disj z hz1 hm).elim
    have hdv : ∀ z ∈ A_seg.support, z ∈ W₂.support → z = a ∨ z = b := fun z hzA hzW ↦ by
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
        Walk.mem_support_append_iff, Walk.mem_support_append_iff, Walk.support_reverse,
        List.mem_reverse] at hzW
      rcases hzW with hm | (hm | hm) | hm
      · exact Or.inl (hA_pre_seg z hzA (hpre_eq ▸ Walk.support_subset_support_append_right _ _ hm))
      · have := hlem_v z (hPvt_sub_Pv z hm) (hAseg_sub.support_subset hzA); subst this
        exact Or.inl (hA_pre_seg _ hzA (Walk.start_mem_support P_pre))
      · have := hEvu_Au z hm (hAseg_sub.support_subset hzA); subst this
        exact Or.inr (hA_suf_seg _ hzA (Walk.end_mem_support P_suf))
      · exact Or.inr (hA_suf_seg z hzA hm)
    have hne : A_seg.edges.toFinset ≠ W₂.edges.toFinset := fun heq_e ↦ he₀_not_Aseg <|
      List.mem_toFinset.mp (heq_e ▸ List.mem_toFinset.mpr (by
        simp only [W₂, Walk.edges_append, List.mem_append]; right; left; right; exact he₀_Evu))
    have hPut_e : P_ut.edges.toFinset =
        R.edges.toFinset ∪ Q.edges.toFinset ∪ P_suf.edges.toFinset := by
      rw [htail_eq, Walk.edges_append, Walk.edges_append, List.toFinset_append,
        List.toFinset_append]; ac_rfl
    have hW₂_e : W₂.edges.toFinset =
        R.edges.toFinset ∪ P_vt.edges.toFinset ∪ E_vu.edges.toFinset ∪ P_suf.edges.toFinset := by
      simp only [W₂, Walk.edges_append, Walk.edges_reverse, List.toFinset_append,
        List.toFinset_reverse]; ac_rfl
    have hC_split : C_opp.edges = Q.edges.toFinset ∪ W₂.edges.toFinset := by
      rw [hC_edges, hPut_e, hW₂_e]; ac_rfl
    have hdQ_W₂ : Disjoint Q.edges.toFinset W₂.edges.toFinset := by
      rw [hW₂_e]; refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨(isPath_append_edges_disjoint
          (htail_eq ▸ hPut_p)).symm.mono_left fun e he ↦ by
            simp [Walk.edges_append, List.mem_toFinset.mp he],
          hd_ut_vt.mono_left fun e he ↦ by
            rw [hPut_e]; exact Finset.mem_union_left _ (Finset.mem_union_right _ he)⟩,
        hdQ.mono_right fun e he ↦ hEvu_sub e (List.mem_toFinset.mp he)⟩,
        isPath_append_edges_disjoint
          (Walk.isPath_of_isSubwalk ⟨R, .nil, by rw [Walk.append_nil, htail_eq]⟩ hPut_p)⟩
    have hlen_Put : P_ut.length = R.length + Q.length + P_suf.length := by
      have := congrArg Walk.length htail_eq; simp only [Walk.length_append] at this; omega
    have hlen_W₂ : W₂.length = R.length + P_vt.length + E_vu.length + P_suf.length := by
      simp [W₂, Walk.length_append, Walk.length_reverse, add_assoc]
    exact detour_xor_finish scheme scheme' heq hshort hδ_mem hC_mem hδ_one' hC_one hab hAseg_p
      hW₂_p hdv hne (hdQ.mono_right fun e he ↦ hAseg_edges e (List.mem_toFinset.mp he)) hdQ_W₂
      hδe hC_split (by omega)
  · subst a; dsimp only at hQ_eq
    have hQt_p := Walk.isPath_of_isSubwalk ⟨.nil, P_suf, by rw [Walk.nil_append, htail_eq]⟩ hPut_p
    have hαb : α ≠ b := fun h ↦ by have := walk_length_zero_of_isPath_eq hQt_p h; omega
    have hP₀_Psuf_disj :=
      isPath_append3_disjoint (by rw [← htail_eq, ← hPu_split]; exact hPu_p) hQt_pos
    have hx_not_Pvt := notMem_support_right_of_isPath_append_pos hPv_app hP₀_pos
    let W₁ : G.Walk α b := P₀.reverse.append A_seg
    let W₂ : G.Walk α b := (P_vt.append E_vu).append P_suf.reverse
    have hW₁_p : W₁.IsPath :=
      isPath_append_of_support_disjoint ((Walk.isPath_reverse_iff _).mpr hP₀_p) hAseg_p
        fun z hz1 hz2 ↦ by
          rw [Walk.support_reverse, List.mem_reverse] at hz1
          obtain ⟨e, he, hze⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
            (Walk.not_nil_of_ne fun h ↦ by
              have := walk_length_zero_of_isPath_eq hAseg_p h; omega)).mp hz2
          exact hP₀_verts z hz1 (mem_cycleVerts_of_mem_edges (hAseg_edges e he) hze)
    have hW₂_p : W₂.IsPath := (hW₂t htail_eq hQt_pos).2
    have hdv : ∀ z ∈ W₁.support, z ∈ W₂.support → z = α ∨ z = b := fun z hz1 hz2 ↦ by
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz1
      rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff, Walk.support_reverse,
        List.mem_reverse] at hz2
      rcases hz1 with hz0 | hzA <;> rcases hz2 with (hm | hm) | hm
      · exact Or.inl (isPath_append_support_disjoint hPv_app z hz0 hm)
      · exact (hEvu_P₀ z hm hz0).elim
      · exact (hP₀_Psuf_disj z hz0 hm).elim
      · exact (hx_not_Pvt ((hlem_v z (hPvt_sub_Pv z hm) (hAseg_sub.support_subset hzA)) ▸ hm)).elim
      · have := hEvu_Au z hm (hAseg_sub.support_subset hzA); subst this
        exact Or.inr (hA_suf_seg _ hzA (Walk.end_mem_support P_suf))
      · exact Or.inr (hA_suf_seg z hzA hm)
    have hne : W₁.edges.toFinset ≠ W₂.edges.toFinset := fun heq_e ↦ by
      have hm : e₀ ∈ W₂.edges.toFinset := List.mem_toFinset.mpr (by
        simp only [W₂, Walk.edges_append, List.mem_append]; left; right; exact he₀_Evu)
      have hm1 := heq_e ▸ hm
      rw [List.mem_toFinset, Walk.edges_append, List.mem_append, Walk.edges_reverse,
        List.mem_reverse] at hm1
      rcases hm1 with he0 | heA
      · apply he₀_not_T
        have hePu : e₀ ∈ P_u.edges := by
          dsimp only [P_u]; rw [hPu_split, Walk.edges_append]; exact List.mem_append_left _ he0
        rw [Walk.edges_mapLe_eq_edges] at hePu
        exact ((hT x).isTree.uniquePath x u).edges_subset_edgeSet hePu
      · exact he₀_not_Aseg heA
    have hQ_e : Q.edges.toFinset = P₀.edges.toFinset ∪ Q_tail.edges.toFinset := by
      rw [hQ_eq, Walk.edges_append, List.toFinset_append]
    have hPut_e : P_ut.edges.toFinset = Q_tail.edges.toFinset ∪ P_suf.edges.toFinset := by
      rw [htail_eq, Walk.edges_append, List.toFinset_append]
    have hW₁_e : W₁.edges.toFinset = P₀.edges.toFinset ∪ A_seg.edges.toFinset := by
      simp [W₁, Walk.edges_append, Walk.edges_reverse]
    have hW₂_e : W₂.edges.toFinset =
        P_vt.edges.toFinset ∪ E_vu.edges.toFinset ∪ P_suf.edges.toFinset := by
      simp only [W₂, Walk.edges_append, Walk.edges_reverse, List.toFinset_append,
        List.toFinset_reverse]
    have hδ_split : δ.edges = Q_tail.edges.toFinset ∪ W₁.edges.toFinset := by
      rw [hδe, hQ_e, hW₁_e]; ac_rfl
    have hC_split : C_opp.edges = Q_tail.edges.toFinset ∪ W₂.edges.toFinset := by
      rw [hC_edges, hPut_e, hW₂_e]; ac_rfl
    have hdQt_W₁ : Disjoint Q_tail.edges.toFinset W₁.edges.toFinset := by
      rw [hW₁_e]; exact Finset.disjoint_union_right.mpr
        ⟨(isPath_append_edges_disjoint hPu_app).symm.mono_left
          fun e he ↦ by rw [hPut_e]; exact Finset.mem_union_left _ he,
        (hdQ.mono_right fun e he ↦ hAseg_edges e (List.mem_toFinset.mp he)).mono_left
          fun e he ↦ by rw [hQ_e]; exact Finset.mem_union_right _ he⟩
    have hdQt_W₂ : Disjoint Q_tail.edges.toFinset W₂.edges.toFinset := by
      rw [hW₂_e]; exact Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hd_ut_vt.mono_left fun e he ↦ by
            rw [hPut_e]; exact Finset.mem_union_left _ he,
          (hdQ.mono_right fun e he ↦ hEvu_sub e (List.mem_toFinset.mp he)).mono_left
            fun e he ↦ by rw [hQ_e]; exact Finset.mem_union_right _ he⟩,
          isPath_append_edges_disjoint (htail_eq ▸ hPut_p)⟩
    have hlen_Put : Q_tail.length + P_suf.length = P_ut.length := by
      have := congrArg Walk.length htail_eq.symm; rwa [Walk.length_append] at this
    have hQ_len' : P₀.length + Q_tail.length = Q.length := by
      have := congrArg Walk.length hQ_eq.symm; rwa [Walk.length_append] at this
    have hlen_W₁ : W₁.length = P₀.length + A_seg.length := by
      simp [W₁, Walk.length_append, Walk.length_reverse]
    have hlen_W₂ : W₂.length = P_vt.length + E_vu.length + P_suf.length := by
      simp [W₂, Walk.length_append, Walk.length_reverse, add_assoc]
    exact detour_xor_finish scheme scheme' heq hshort hδ_mem hC_mem hδ_one' hC_one hαb hW₁_p hW₂_p
      hdv hne hdQt_W₁ hdQt_W₂ hδ_split hC_split (by omega)

end DetourXor

/-! ### 3. Lemma 3: Isometric Shortest `Π`-Twosided Cycles (`main.tex:284-370`) -/

section Lemma3Proof

variable {V : Type*}

private lemma lemma3_single_bad_edge [DecidableEq V] {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) {T : V → SimpleGraph V}
    (hT : ∀ z : V, IsBfsTree G z (T z)) {γ : SimpleCycle G}
    (hshort : IsShortestTwosided G scheme γ) (hiso : IsIsometricCycle G γ)
    {x y₁ y₂ : V} (hx : x ∈ cycleVerts γ) (hy₁C : y₁ ∈ cycleVerts γ) (hy₂C : y₂ ∈ cycleVerts γ)
    (hy₁₂ : y₁ ≠ y₂) (hy₁x : y₁ ≠ x) (hy₂x : y₂ ≠ x) {A₁ : G.Walk x y₁} {A₂ : G.Walk x y₂}
    (hA₁_p : A₁.IsPath) (hA₂_p : A₂.IsPath) (hA₁_l : A₁.length = (γ.length - 1) / 2)
    (hA₂_l : A₂.length = (γ.length - 1) / 2) (hA_dv : ∀ z ∈ A₁.support, z ∈ A₂.support → z = x)
    (hd_y₁ : cycleDist γ x y₁ = (γ.length - 1) / 2)
    (hd_y₂ : cycleDist γ x y₂ = (γ.length - 1) / 2) {E₁₂ : G.Walk y₁ y₂} (hE_p : E₁₂.IsPath)
    (hE_sub : ∀ e ∈ E₁₂.edges, e ∈ γ.edges)
    (hE_len : 2 * ((γ.length - 1) / 2) + E₁₂.length = γ.length)
    (hA₁_s : ∀ e ∈ A₁.edges, e ∈ γ.edges) (hA₂_s : ∀ e ∈ A₂.edges, e ∈ γ.edges)
    (hγ_cov : ∀ e ∈ γ.edges, e ∈ A₁.edges ∨ e ∈ A₂.edges ∨ e ∈ E₁₂.edges) {e_bad : Sym2 V}
    (he_bad_E : e_bad ∈ E₁₂.edges) (he_bad_γ : e_bad ∈ γ.edges) (he_bad_not_A₁ : e_bad ∉ A₁.edges)
    (he_bad_not_A₂ : e_bad ∉ A₂.edges) (he_bad_not_T : e_bad ∉ (T x).edgeSet)
    (hE_other_T : ∀ e ∈ E₁₂.edges, e ≠ e_bad → e ∈ (T x).edgeSet)
    (hE_mid : ∀ z ∈ E₁₂.support, z ≠ y₁ → z ≠ y₂ → z ∈ cycleVerts γ ∧ z ≠ x ∧
      z ∉ A₁.support ∧ z ∉ A₂.support ∧
      z ∉ (((hT x).isTree.uniquePath x y₁).mapLe (hT x).le).support ∧
      z ∉ (((hT x).isTree.uniquePath x y₂).mapLe (hT x).le).support)
    {α : V} {P₀T : (T x).Walk x α} {P₁tT : (T x).Walk α y₁} {P₂tT : (T x).Walk α y₂}
    (hP₁T_eq : (hT x).isTree.uniquePath x y₁ = P₀T.append P₁tT)
    (hP₂T_eq : (hT x).isTree.uniquePath x y₂ = P₀T.append P₂tT)
    (h₁₂T_eq : (hT x).isTree.uniquePath y₁ y₂ = P₁tT.reverse.append P₂tT)
    (hT_dv : ∀ z ∈ P₁tT.support, z ∈ P₂tT.support → z = α)
    {C_opp : SimpleCycle G} (hC_mem : C_opp ∈ fundamentalCycleSet G T)
    (hC_edges : C_opp.edges = E₁₂.edges.toFinset ∪
      (P₁tT.mapLe (hT x).le).edges.toFinset ∪ (P₂tT.mapLe (hT x).le).edges.toFinset) :
    ∃ γ' ∈ candidateCycleSet G T, IsShortestTwosided G scheme γ' := by
  let hTx := hT x; let hxG := hTx.le; let hxT := hTx.isTree
  let P₁ := (hxT.uniquePath x y₁).mapLe hxG; let P₂ := (hxT.uniquePath x y₂).mapLe hxG
  let P₀ := P₀T.mapLe hxG; let P₁t := P₁tT.mapLe hxG; let P₂t := P₂tT.mapLe hxG
  have hP₁_len : P₁.length = G.dist x y₁ := isBfsTree_uniquePath_mapLe_length hTx y₁
  have hP₂_len : P₂.length = G.dist x y₂ := isBfsTree_uniquePath_mapLe_length hTx y₂
  have hiso_y₁ := (isIsometricCycle_iff G γ).mp hiso x hx y₁ hy₁C
  have hiso_y₂ := (isIsometricCycle_iff G γ).mp hiso x hx y₂ hy₂C
  have hP₁_split : P₁ = P₀.append P₁t := by
    dsimp only [P₁, P₀, P₁t]; rw [hP₁T_eq, walk_mapLe_append]
  have hP₂_split : P₂ = P₀.append P₂t := by
    dsimp only [P₂, P₀, P₂t]; rw [hP₂T_eq, walk_mapLe_append]
  have hPt_dv : ∀ z ∈ P₁t.support, z ∈ P₂t.support → z = α := fun z h1 h2 ↦
    hT_dv z (walk_support_mapLe hxG P₁tT ▸ h1) (walk_support_mapLe hxG P₂tT ▸ h2)
  have hd_t : Disjoint P₁t.edges.toFinset P₂t.edges.toFinset :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦ by
      rw [List.mem_toFinset, Walk.edges_mapLe_eq_edges] at h1 h2
      have hnd := (hxT.uniquePath_isPath y₁ y₂).isTrail.edges_nodup
      rw [h₁₂T_eq, Walk.edges_append, List.nodup_append] at hnd
      exact hnd.2.2 e (by rwa [Walk.edges_reverse, List.mem_reverse]) e h2 rfl
  let S₀ : Finset V := (cycleVerts_finite γ).toFinset ∪ P₁.support.toFinset ∪ P₂.support.toFinset
  obtain ⟨scheme', heq, hsig⟩ := gaugeNormalization_on_finset scheme hxT x S₀
  have hC_sub_S₀ : ∀ e ∈ C_opp.edges, e ≠ e_bad → e ∈ (T x).edgeSet ∧ ∀ z ∈ e, z ∈ S₀ := by
    intro e he hne
    rw [hC_edges, Finset.mem_union, Finset.mem_union, List.mem_toFinset, List.mem_toFinset,
      List.mem_toFinset] at he
    rcases he with (hm | hm) | hm
    · exact ⟨hE_other_T e hm hne, fun z hz ↦ Finset.mem_union_left _ (Finset.mem_union_left _
        ((cycleVerts_finite γ).mem_toFinset.mpr (mem_cycleVerts_of_mem_edges (hE_sub e hm) hz)))⟩
    · exact ⟨P₁tT.edges_subset_edgeSet (by rwa [← Walk.edges_mapLe_eq_edges hxG P₁tT]),
        fun z hz ↦ Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr
          (hP₁_split ▸ Walk.support_subset_support_append_right _ _
            (walk_mem_support_of_mem_edges_mem hm hz))))⟩
    · exact ⟨P₂tT.edges_subset_edgeSet (by rwa [← Walk.edges_mapLe_eq_edges hxG P₂tT]),
        fun z hz ↦ Finset.mem_union_right _ (List.mem_toFinset.mpr (hP₂_split ▸
          Walk.support_subset_support_append_right _ _ (walk_mem_support_of_mem_edges_mem hm hz)))⟩
  have he_bad_C : e_bad ∈ C_opp.edges :=
    hC_edges ▸ Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr he_bad_E))
  have hC_sign : edgeFinsetSign scheme'.sig C_opp.edges = scheme'.sig e_bad := by
    have h_er := edgeFinsetSign_eq_one_of_subset_tree hsig fun e he ↦
      have hm := Finset.mem_erase.mp he; hC_sub_S₀ e hm.2 hm.1
    rw [← Finset.insert_erase he_bad_C, edgeFinsetSign_insert _ (Finset.notMem_erase _ _),
      h_er, mul_one]
  rcases Int.units_eq_one_or (scheme'.sig e_bad) with hs_1 | hs_n1
  · have hC_tw : scheme.IsTwosided C_opp :=
      (heq C_opp).mp (by rw [GeneralizedEmbeddingScheme.isTwosided_iff, hC_sign, hs_1])
    have hC_len : C_opp.length ≤ γ.length := by
      rw [SimpleCycle.length_def, hC_edges]
      change (E₁₂.edges.toFinset ∪ P₁t.edges.toFinset ∪ P₂t.edges.toFinset).card ≤ γ.length
      have h1 := Finset.card_union_le (E₁₂.edges.toFinset ∪ P₁t.edges.toFinset) P₂t.edges.toFinset
      have h2 := Finset.card_union_le E₁₂.edges.toFinset P₁t.edges.toFinset
      have hcE := List.toFinset_card_le E₁₂.edges; have hc1 := List.toFinset_card_le P₁t.edges
      have hc2 := List.toFinset_card_le P₂t.edges; rw [Walk.length_edges] at hcE hc1 hc2
      have hl1 : P₀.length + P₁t.length = P₁.length := by
        have := congrArg Walk.length hP₁_split.symm; rwa [Walk.length_append] at this
      have hl2 : P₀.length + P₂t.length = P₂.length := by
        have := congrArg Walk.length hP₂_split.symm; rwa [Walk.length_append] at this
      omega
    exact ⟨C_opp, mem_candidateCycleSet_of_mem_fundamentalCycleSet hC_mem,
      (isShortestTwosided_iff G scheme C_opp).mpr ⟨hC_tw, fun σ hσ ↦
        hC_len.trans (((isShortestTwosided_iff G scheme γ).mp hshort).2 σ hσ)⟩⟩
  · have hC_one : scheme'.IsOnesided C_opp := by
      rw [GeneralizedEmbeddingScheme.isOnesided_iff, hC_sign, hs_n1]
    have hE_pos : 1 ≤ E₁₂.length := Nat.pos_of_ne_zero fun h ↦ hy₁₂ (Walk.eq_of_length_eq_zero h)
    have h_not_both : (∃ e ∈ P₁.edges, e ∉ γ.edges) ∨ (∃ e ∈ P₂.edges, e ∉ γ.edges) := by
      by_contra hboth; push Not at hboth
      have hP₁_eq := half_path_eq_arc hx hy₁C hy₁x.symm hA₁_p hA₁_s (by omega)
        (P₁.isPath_of_length_eq_dist hP₁_len) (by omega) hboth.1
      have hP₂_eq := half_path_eq_arc hx hy₂C hy₂x.symm hA₂_p hA₂_s (by omega)
        (P₂.isPath_of_length_eq_dist hP₂_len) (by omega) hboth.2
      have hγ_er := edgeFinsetSign_eq_one_of_subset_tree hsig fun e he ↦ by
        obtain ⟨hne, heγ⟩ := Finset.mem_erase.mp he
        refine ⟨?_, fun z hz ↦ Finset.mem_union_left _ (Finset.mem_union_left _
          ((cycleVerts_finite γ).mem_toFinset.mpr (mem_cycleVerts_of_mem_edges heγ hz)))⟩
        rcases hγ_cov e heγ with hm | hm | hm
        · have heP₁ : e ∈ P₁.edges := hP₁_eq ▸ hm; rw [Walk.edges_mapLe_eq_edges] at heP₁
          exact (hxT.uniquePath x y₁).edges_subset_edgeSet heP₁
        · have heP₂ : e ∈ P₂.edges := hP₂_eq ▸ hm; rw [Walk.edges_mapLe_eq_edges] at heP₂
          exact (hxT.uniquePath x y₂).edges_subset_edgeSet heP₂
        · exact hE_other_T e hm hne
      have hγ_tw' := (heq γ).mpr ((isShortestTwosided_iff G scheme γ).mp hshort).1
      rw [GeneralizedEmbeddingScheme.isTwosided_iff, ← Finset.insert_erase he_bad_γ,
        edgeFinsetSign_insert _ (Finset.notMem_erase _ _), hs_n1, hγ_er, mul_one] at hγ_tw'
      exact absurd hγ_tw' (by decide)
    have hP₁_arc := arc_support_subset hiso hx hy₁C hy₂C hy₁₂ hy₂x hA₁_p hA₂_p hA₁_s hA₂_s
      hA_dv hA₁_l hA₂_l hP₁_len fun e heγ z hze he1 he2 hzP ↦ by
        have hzE := walk_mem_support_of_mem_edges_mem
          (((hγ_cov e heγ).resolve_left he1).resolve_left he2) hze
        by_contra hnot; push Not at hnot; exact (hE_mid z hzE hnot.1 hnot.2).2.2.2.2.1 hzP
    have hP₂_arc := arc_support_subset hiso hx hy₂C hy₁C hy₁₂.symm hy₁x hA₂_p hA₁_p hA₂_s hA₁_s
      (fun w h1 h2 ↦ hA_dv w h2 h1) hA₂_l hA₁_l hP₂_len fun e heγ z hze he2 he1 hzP ↦ by
        have hzE := walk_mem_support_of_mem_edges_mem
          (((hγ_cov e heγ).resolve_left he1).resolve_left he2) hze
        by_contra hnot; push Not at hnot; exact (hE_mid z hzE hnot.2 hnot.1).2.2.2.2.2 hzP
    rcases h_not_both with hP₁_not | hP₂_not
    · obtain ⟨γ', hm, hs⟩ := detour_xor_shortestTwosided scheme scheme' heq hT hshort hiso hx hy₁C
        hy₂C hy₁₂ A₁ A₂ hA₁_p hA₂_p hA₁_s hA₂_s hA_dv hA₁_l hA₂_l hd_y₁ hd_y₂ hP₁_not hP₁_arc
        hP₁_split hP₂_split hPt_dv hd_t E₁₂.reverse ((Walk.isPath_reverse_iff _).mpr hE_p)
        (fun e he ↦ hE_sub e (by rwa [Walk.edges_reverse, List.mem_reverse] at he))
        (by rw [hA₁_l, Walk.length_reverse]; exact hE_len)
        (fun z hz hzy₁ hzy₂ ↦ by
          rw [Walk.support_reverse, List.mem_reverse] at hz
          have h := hE_mid z hz hzy₁ hzy₂; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
        ⟨e_bad, by rw [Walk.edges_reverse, List.mem_reverse]; exact he_bad_E, he_bad_not_A₁,
          he_bad_not_T⟩ hC_mem hC_one (by rw [hC_edges, Walk.edges_reverse, List.toFinset_reverse])
      exact ⟨γ', mem_candidateCycleSet_of_mem_twoCycleXorSet hm, hs⟩
    · obtain ⟨γ', hm, hs⟩ := detour_xor_shortestTwosided scheme scheme' heq hT hshort hiso hx hy₂C
        hy₁C hy₁₂.symm A₂ A₁ hA₂_p hA₁_p hA₂_s hA₁_s (fun w h1 h2 ↦ hA_dv w h2 h1) hA₂_l hA₁_l
        hd_y₂ hd_y₁ hP₂_not hP₂_arc hP₂_split hP₁_split (fun w h1 h2 ↦ hPt_dv w h2 h1) hd_t.symm
        E₁₂ hE_p hE_sub (by rw [hA₂_l]; exact hE_len)
        (fun z hz hzy₂ hzy₁ ↦ by
          have h := hE_mid z hz hzy₁ hzy₂; exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩)
        ⟨e_bad, he_bad_E, he_bad_not_A₂, he_bad_not_T⟩ hC_mem hC_one (by rw [hC_edges]; ac_rfl)
      exact ⟨γ', mem_candidateCycleSet_of_mem_twoCycleXorSet hm, hs⟩

private lemma lemma3_even_subcase1 [DecidableEq V] {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) {T : V → SimpleGraph V}
    (hT : ∀ z : V, IsBfsTree G z (T z)) {γ : SimpleCycle G}
    (hshort : IsShortestTwosided G scheme γ) (hiso : IsIsometricCycle G γ) {n : ℕ} (hn : 2 ≤ n)
    (hlen : γ.length = 2 * n) {x y y₁ y₂ : V} (h₁ : G.Adj y₁ y) (h₂ : G.Adj y₂ y)
    (A₁ : G.Walk x y₁) (A₂ : G.Walk x y₂) (hy₁₂ : y₁ ≠ y₂) (hyx : y ≠ x) (hy₁x : y₁ ≠ x)
    (hy₂x : y₂ ≠ x) (hA₁_p : A₁.IsPath) (hA₂_p : A₂.IsPath) (hA₁_l : A₁.length = n - 1)
    (hA₂_l : A₂.length = n - 1) (hy_A₁ : y ∉ A₁.support) (hy_A₂ : y ∉ A₂.support)
    (hA_dv : ∀ z ∈ A₁.support, z ∈ A₂.support → z = x) (hs₁_γ : s(y₁, y) ∈ γ.edges)
    (hs₂_γ : s(y₂, y) ∈ γ.edges) (hs₂_not_A₁ : s(y₂, y) ∉ A₁.edges)
    (hs₂_not_A₂ : s(y₂, y) ∉ A₂.edges)
    (hγ_eq : γ.edges = insert s(y₁, y) (insert s(y₂, y) (A₁.edges.toFinset ∪ A₂.edges.toFinset)))
    (hx : x ∈ cycleVerts γ) (hyC : y ∈ cycleVerts γ) (hy₁C : y₁ ∈ cycleVerts γ)
    (hy₂C : y₂ ∈ cycleVerts γ) (hd_y : cycleDist γ x y = n) (hd_y₁ : cycleDist γ x y₁ = n - 1)
    (hd_y₂ : cycleDist γ x y₂ = n - 1) (h₁T : (T x).Adj y₁ y)
    (hs₂_not_T : s(y₂, y) ∉ (T x).edgeSet) :
    ∃ γ' ∈ candidateCycleSet G T, IsShortestTwosided G scheme γ' := by
  let hTx := hT x; let hxG := hTx.le; let hxT := hTx.isTree
  obtain ⟨α, P₀T, P₁tT, P₂tT, hP₁T_eq, hP₂T_eq, h₁₂T_eq, _, _, _, hT_dv, _, _, _⟩ :=
    tree_branched_vertex_split hxT x y₁ y₂
  have hy_not_P₁ := notMem_uniquePath_of_cycleDist_lt hiso hTx hx hy₁C hyC (by omega)
  have hy_not_P₂ := notMem_uniquePath_of_cycleDist_lt hiso hTx hx hy₂C hyC (by omega)
  have hy₂y_T : hxT.uniquePath y₂ y = ((P₁tT.reverse.append P₂tT).reverse).concat h₁T := by
    have hy_not_12 : y ∉ (P₁tT.reverse.append P₂tT).support := fun hm ↦ by
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hm
      rcases hm with hm | hm
      · exact hy_not_P₁ (by
          rw [walk_support_mapLe, hP₁T_eq]; exact Walk.support_subset_support_append_right _ _ hm)
      · exact hy_not_P₂ (by
          rw [walk_support_mapLe, hP₂T_eq]; exact Walk.support_subset_support_append_right _ _ hm)
    have hp_path : (((P₁tT.reverse.append P₂tT).reverse).concat h₁T).IsPath := by
      rw [Walk.isPath_def, Walk.support_concat, ← List.concat_eq_append, List.nodup_concat]
      refine ⟨?_,
        ((Walk.isPath_reverse_iff _).mpr (h₁₂T_eq ▸ hxT.uniquePath_isPath y₁ y₂)).support_nodup⟩
      rwa [Walk.support_reverse, List.mem_reverse]
    exact (hxT.uniquePath_eq_of_isPath hp_path).symm
  have hc₂ : (G.coTree (T x)).Adj y₂ y := (G.coTree_adj _ _ _).mpr ⟨h₂, hs₂_not_T⟩
  have he₂_co : s(y₂, y) ∈ (G.coTree (T x)).edgeSet := (G.coTree (T x)).mem_edgeSet.mpr hc₂
  let C₂ := fundamentalSimpleCycle G hxG hxT s(y₂, y) he₂_co
  let E₁₂ : G.Walk y₁ y₂ := Walk.cons h₁ (Walk.cons h₂.symm .nil)
  have hC₂_edges : C₂.edges = E₁₂.edges.toFinset ∪
      (P₁tT.mapLe hxG).edges.toFinset ∪ (P₂tT.mapLe hxG).edges.toFinset := by
    ext e; rw [mem_edges_fundamentalSimpleCycle_mk_iff hxG hxT hc₂, hy₂y_T]
    simp only [E₁₂, Walk.edges_concat, Walk.edges_append, Walk.edges_reverse, Walk.edges_cons,
      Walk.edges_nil, List.concat_eq_append, List.mem_append, List.mem_reverse, List.mem_cons,
      List.not_mem_nil, or_false, Finset.mem_union, List.mem_toFinset, Walk.edges_mapLe_eq_edges]
    rw [Sym2.eq_swap (a := y₂) (b := y)]; tauto
  refine lemma3_single_bad_edge scheme hT hshort hiso hx hy₁C hy₂C hy₁₂ hy₁x hy₂x hA₁_p hA₂_p
    (by omega) (by omega) hA_dv (by omega) (by omega) (isPath_two_step h₁ h₂.symm hy₁₂)
    (fun e he ↦ by
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> [exact hs₁_γ; (rw [Sym2.eq_swap]; exact hs₂_γ)])
    (by simp; omega)
    (fun e he ↦ hγ_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (List.mem_toFinset.mpr he))))
    (fun e he ↦ hγ_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (List.mem_toFinset.mpr he))))
    (fun e he ↦ by
      rw [hγ_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_union, List.mem_toFinset,
        List.mem_toFinset] at he
      rcases he with rfl | rfl | hm | hm
      exacts [Or.inr (Or.inr (by simp)), Or.inr (Or.inr (by simp [Sym2.eq_swap])), Or.inl hm,
        Or.inr (Or.inl hm)])
    (by simp [Sym2.eq_swap]) hs₂_γ hs₂_not_A₁ hs₂_not_A₂ hs₂_not_T
    (fun e he hne ↦ by
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;>
        [exact h₁T; exact (hne (Sym2.eq_swap (a := y) (b := y₂))).elim])
    (fun z hz hzy₁ hzy₂ ↦ by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl | rfl
      exacts [(hzy₁ rfl).elim, ⟨hyC, hyx, hy_A₁, hy_A₂, hy_not_P₁, hy_not_P₂⟩, (hzy₂ rfl).elim])
    hP₁T_eq hP₂T_eq h₁₂T_eq hT_dv
    ((mem_fundamentalCycleSet_iff G T C₂).mpr ⟨x, hxG, hxT, s(y₂, y), he₂_co, rfl⟩) hC₂_edges

private lemma lemma3_even_subcase2 [DecidableEq V] {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) {T : V → SimpleGraph V}
    (hT : ∀ z : V, IsBfsTree G z (T z)) {γ : SimpleCycle G}
    (hshort : IsShortestTwosided G scheme γ) (hiso : IsIsometricCycle G γ) {n : ℕ} (hn : 2 ≤ n)
    (hlen : γ.length = 2 * n) {x y y₁ y₂ : V} (h₁ : G.Adj y₁ y) (h₂ : G.Adj y₂ y) (hy₁₂ : y₁ ≠ y₂)
    (hx : x ∈ cycleVerts γ) (hyC : y ∈ cycleVerts γ) (hy₁C : y₁ ∈ cycleVerts γ)
    (hy₂C : y₂ ∈ cycleVerts γ) (hd_y : cycleDist γ x y = n) (hd_y₁ : cycleDist γ x y₁ = n - 1)
    (hd_y₂ : cycleDist γ x y₂ = n - 1) (hs₁_not_T : s(y₁, y) ∉ (T x).edgeSet)
    (hs₂_not_T : s(y₂, y) ∉ (T x).edgeSet) :
    ∃ γ' ∈ candidateCycleSet G T, IsShortestTwosided G scheme γ' := by
  let hTx := hT x; let hxG := hTx.le; let hxT := hTx.isTree
  let P := (hxT.uniquePath x y).mapLe hxG
  let P₁ := (hxT.uniquePath x y₁).mapLe hxG; let P₂ := (hxT.uniquePath x y₂).mapLe hxG
  have hP_len : P.length = G.dist x y := isBfsTree_uniquePath_mapLe_length hTx y
  have hP₁_len : P₁.length = G.dist x y₁ := isBfsTree_uniquePath_mapLe_length hTx y₁
  have hP₂_len : P₂.length = G.dist x y₂ := isBfsTree_uniquePath_mapLe_length hTx y₂
  have hiso_y := (isIsometricCycle_iff G γ).mp hiso x hx y hyC
  have hiso_y₁ := (isIsometricCycle_iff G γ).mp hiso x hx y₁ hy₁C
  have hiso_y₂ := (isIsometricCycle_iff G γ).mp hiso x hx y₂ hy₂C
  have hc₁ : (G.coTree (T x)).Adj y₁ y := (G.coTree_adj _ _ _).mpr ⟨h₁, hs₁_not_T⟩
  have hc₂ : (G.coTree (T x)).Adj y₂ y := (G.coTree_adj _ _ _).mpr ⟨h₂, hs₂_not_T⟩
  have he₁_co : s(y₁, y) ∈ (G.coTree (T x)).edgeSet := (G.coTree (T x)).mem_edgeSet.mpr hc₁
  have he₂_co : s(y₂, y) ∈ (G.coTree (T x)).edgeSet := (G.coTree (T x)).mem_edgeSet.mpr hc₂
  let C₁ := fundamentalSimpleCycle G hxG hxT s(y₁, y) he₁_co
  let C₂ := fundamentalSimpleCycle G hxG hxT s(y₂, y) he₂_co
  have hC₁_mem : C₁ ∈ fundamentalCycleSet G T :=
    (mem_fundamentalCycleSet_iff G T C₁).mpr ⟨x, hxG, hxT, s(y₁, y), he₁_co, rfl⟩
  have hC₂_mem : C₂ ∈ fundamentalCycleSet G T :=
    (mem_fundamentalCycleSet_iff G T C₂).mpr ⟨x, hxG, hxT, s(y₂, y), he₂_co, rfl⟩
  have hC₁_symm : C₁.edges = {s(y₁, y)} ∆ (P.edges.toFinset ∆ P₁.edges.toFinset) := by
    rw [edges_fundamentalSimpleCycle_symmDiff hxG hxT x hc₁, symmDiff_comm P.edges.toFinset]
  have hC₂_symm : C₂.edges = {s(y₂, y)} ∆ (P.edges.toFinset ∆ P₂.edges.toFinset) := by
    rw [edges_fundamentalSimpleCycle_symmDiff hxG hxT x hc₂, symmDiff_comm P.edges.toFinset]
  let S₀ : Finset V := P.support.toFinset ∪ P₁.support.toFinset ∪ P₂.support.toFinset
  obtain ⟨scheme', heq, hsig⟩ := gaugeNormalization_on_finset scheme hxT x S₀
  have hP_sign : edgeFinsetSign scheme'.sig P.edges.toFinset = 1 :=
    edgeFinsetSign_walk_eq_one hsig hxG hxT fun z hz ↦
      Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hz))
  have hC₁_sign : edgeFinsetSign scheme'.sig C₁.edges = scheme'.sig s(y₁, y) := by
    rw [hC₁_symm, edgeFinsetSign_symmDiff, edgeFinsetSign_symmDiff, edgeFinsetSign_singleton,
      hP_sign, edgeFinsetSign_walk_eq_one hsig hxG hxT (fun z hz ↦
        Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hz))),
      mul_one, mul_one]
  have hC₂_sign : edgeFinsetSign scheme'.sig C₂.edges = scheme'.sig s(y₂, y) := by
    rw [hC₂_symm, edgeFinsetSign_symmDiff, edgeFinsetSign_symmDiff, edgeFinsetSign_singleton,
      hP_sign, edgeFinsetSign_walk_eq_one hsig hxG hxT (fun z hz ↦
        Finset.mem_union_right _ (List.mem_toFinset.mpr hz)), mul_one, mul_one]
  have hpos : ∀ {yi : V} {Ci : SimpleCycle G} {Pi : G.Walk x yi},
      Ci ∈ fundamentalCycleSet G T →
      Ci.edges = {s(yi, y)} ∆ (P.edges.toFinset ∆ Pi.edges.toFinset) →
      edgeFinsetSign scheme'.sig Ci.edges = scheme'.sig s(yi, y) → Pi.length = n - 1 →
      scheme'.sig s(yi, y) = 1 → ∃ γ' ∈ candidateCycleSet G T, IsShortestTwosided G scheme γ' :=
    fun {yi Ci Pi} hCi hsymm hsign hlen_i hsig1 ↦ by
      have htw : scheme.IsTwosided Ci :=
        (heq Ci).mp (by rw [GeneralizedEmbeddingScheme.isTwosided_iff, hsign, hsig1])
      have hlen_le : Ci.length ≤ γ.length := by
        rw [SimpleCycle.length_def, hsymm]
        have h1 := card_symmDiff_le {s(yi, y)} (P.edges.toFinset ∆ Pi.edges.toFinset)
        have h2 := card_symmDiff_le P.edges.toFinset Pi.edges.toFinset
        have h3 := List.toFinset_card_le P.edges; have h4 := List.toFinset_card_le Pi.edges
        rw [Walk.length_edges] at h3 h4; rw [Finset.card_singleton] at h1; omega
      exact ⟨Ci, mem_candidateCycleSet_of_mem_fundamentalCycleSet hCi,
        (isShortestTwosided_iff G scheme Ci).mpr ⟨htw, fun σ hσ ↦
          hlen_le.trans (((isShortestTwosided_iff G scheme γ).mp hshort).2 σ hσ)⟩⟩
  rcases Int.units_eq_one_or (scheme'.sig s(y₁, y)) with hs₁_1 | hs₁_n1
  · exact hpos hC₁_mem hC₁_symm hC₁_sign (by omega) hs₁_1
  · rcases Int.units_eq_one_or (scheme'.sig s(y₂, y)) with hs₂_1 | hs₂_n1
    · exact hpos hC₂_mem hC₂_symm hC₂_sign (by omega) hs₂_1
    · have hC₁_one : scheme'.IsOnesided C₁ := by
        rw [GeneralizedEmbeddingScheme.isOnesided_iff, hC₁_sign, hs₁_n1]
      have hC₂_one : scheme'.IsOnesided C₂ := by
        rw [GeneralizedEmbeddingScheme.isOnesided_iff, hC₂_sign, hs₂_n1]
      obtain ⟨α, P₀T, P₁tT, P₂tT, hP₁T_eq, hP₂T_eq, h₁₂T_eq, _, _, _, _, _, _, _, hT_symm⟩ :=
        tree_branched_vertex_split hxT x y₁ y₂
      let P₀ := P₀T.mapLe hxG; let P₁t := P₁tT.mapLe hxG; let P₂t := P₂tT.mapLe hxG
      have hP₁_split : P₁ = P₀.append P₁t := by
        dsimp only [P₁, P₀, P₁t]; rw [hP₁T_eq, walk_mapLe_append]
      have hP₂_split : P₂ = P₀.append P₂t := by
        dsimp only [P₂, P₀, P₂t]; rw [hP₂T_eq, walk_mapLe_append]
      let E₁₂ : G.Walk y₁ y₂ := Walk.cons h₁ (Walk.cons h₂.symm .nil)
      let T₁₂ : G.Walk y₁ y₂ := P₁t.reverse.append P₂t
      have heq_t : T₁₂ = (hxT.uniquePath y₁ y₂).mapLe hxG := by
        dsimp only [T₁₂, P₁t, P₂t]; rw [h₁₂T_eq, walk_mapLe_append, walk_mapLe_reverse]
      have hy_not_P₁ := notMem_uniquePath_of_cycleDist_lt hiso hTx hx hy₁C hyC (by omega)
      have hy_not_P₂ := notMem_uniquePath_of_cycleDist_lt hiso hTx hx hy₂C hyC (by omega)
      have hdv_ET : ∀ z ∈ E₁₂.support, z ∈ T₁₂.support → z = y₁ ∨ z = y₂ := fun z hzE hzT ↦ by
        simp only [E₁₂, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hzE
        rcases hzE with rfl | rfl | rfl
        · exact Or.inl rfl
        · exfalso; rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hzT
          rcases hzT with hm | hm
          · exact hy_not_P₁ (by
              rw [hP₁T_eq, walk_mapLe_append]
              exact Walk.support_subset_support_append_right _ _ hm)
          · exact hy_not_P₂ (by
              rw [hP₂T_eq, walk_mapLe_append]
              exact Walk.support_subset_support_append_right _ _ hm)
        · exact Or.inr rfl
      have hne_ET : E₁₂.edges.toFinset ≠ T₁₂.edges.toFinset := fun heq_e ↦ by
        have hm : s(y₁, y) ∈ T₁₂.edges.toFinset :=
          heq_e ▸ List.mem_toFinset.mpr (by simp [E₁₂])
        rw [List.mem_toFinset, Walk.edges_append, Walk.edges_reverse, List.mem_append,
          List.mem_reverse, Walk.edges_mapLe_eq_edges, Walk.edges_mapLe_eq_edges] at hm
        exact hs₁_not_T (hm.elim (P₁tT.edges_subset_edgeSet ·) (P₂tT.edges_subset_edgeSet ·))
      obtain ⟨γ', hγ'e, hγ'len, hdisj_ET⟩ := simpleCycle_of_two_paths hy₁₂
        (isPath_two_step h₁ h₂.symm hy₁₂) (heq_t ▸ (hxT.uniquePath_isPath y₁ y₂).mapLe hxG)
        hdv_ET hne_ET
      have hT₁₂_symm : T₁₂.edges.toFinset = P₁.edges.toFinset ∆ P₂.edges.toFinset := by
        rw [heq_t, Walk.edges_mapLe_eq_edges, Walk.edges_mapLe_eq_edges,
          Walk.edges_mapLe_eq_edges, hT_symm]
      have hE₁₂_e : E₁₂.edges.toFinset = {s(y₁, y)} ∆ {s(y₂, y)} := by
        have hne_s : s(y₁, y) ≠ s(y₂, y) := fun h ↦ hy₁₂ (sym2_mk_right_inj h)
        ext e; simp only [E₁₂, Walk.edges_cons, Walk.edges_nil, List.mem_toFinset, List.mem_cons,
          List.not_mem_nil, or_false, Finset.mem_symmDiff, Finset.mem_singleton]
        rw [Sym2.eq_swap (a := y) (b := y₂)]
        exact ⟨by rintro (rfl | rfl) <;>
            [exact Or.inl ⟨rfl, hne_s⟩; exact Or.inr ⟨rfl, hne_s.symm⟩],
          by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp⟩
      have hsymm : γ'.edges = C₁.edges ∆ C₂.edges := by
        rw [hγ'e, hC₁_symm, hC₂_symm, symmDiff_cancel_mid, ← hE₁₂_e, ← hT₁₂_symm]
        exact hdisj_ET.symmDiff_eq_sup.symm
      have hγ'_tw : scheme.IsTwosided γ' := by
        rw [GeneralizedEmbeddingScheme.isOnesided_def] at hC₁_one hC₂_one
        exact (heq γ').mp ((isTwosided_iff_of_symmDiff scheme' hsymm).mpr
          ⟨fun h ↦ (hC₁_one h).elim, fun h ↦ (hC₂_one h).elim⟩)
      have hγ'_ge := ((isShortestTwosided_iff G scheme γ).mp hshort).2 γ' hγ'_tw
      have h1 : P₀.length + P₁t.length = P₁.length := by
        have := congrArg Walk.length hP₁_split.symm; rwa [Walk.length_append] at this
      have h2 : P₀.length + P₂t.length = P₂.length := by
        have := congrArg Walk.length hP₂_split.symm; rwa [Walk.length_append] at this
      have hE : E₁₂.length = 2 := rfl
      have hT' : T₁₂.length = P₁t.length + P₂t.length := by
        simp [T₁₂, Walk.length_append, Walk.length_reverse]
      rw [hE, hT'] at hγ'len
      have hγ'_eq : γ'.length = γ.length := by omega
      exact ⟨γ', mem_candidateCycleSet_of_mem_twoCycleXorSet
        ((mem_twoCycleXorSet_iff G T γ').mpr ⟨C₁, hC₁_mem, C₂, hC₂_mem, hsymm⟩),
        (isShortestTwosided_iff G scheme γ').mpr ⟨hγ'_tw, fun σ hσ ↦
          hγ'_eq ▸ ((isShortestTwosided_iff G scheme γ).mp hshort).2 σ hσ⟩⟩

private lemma lemma3_odd_case [DecidableEq V] {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) {T : V → SimpleGraph V}
    (hT : ∀ z : V, IsBfsTree G z (T z)) {γ : SimpleCycle G}
    (hshort : IsShortestTwosided G scheme γ) (hiso : IsIsometricCycle G γ)
    {n : ℕ} (hn : 1 ≤ n) (hlen : γ.length = 2 * n + 1) {x : V} (hx : x ∈ cycleVerts γ) :
    ∃ γ' ∈ candidateCycleSet G T, IsShortestTwosided G scheme γ' := by
  obtain ⟨y₁, y₂, h₁₂, A₁, A₂, hy₁₂, hy₁x, hy₂x, hA₁_p, hA₂_p, hA₁_l, hA₂_l, hA_dv, hs_γ, _,
    hs_not_A₁, hs_not_A₂, hγ_eq, hy₁C, hy₂C, hd_y₁, hd_y₂⟩ :=
    exists_odd_opposite_vertices γ hn hlen hx
  let hTx := hT x; let hxG := hTx.le; let hxT := hTx.isTree
  have hiso_y₁ := (isIsometricCycle_iff G γ).mp hiso x hx y₁ hy₁C
  have hiso_y₂ := (isIsometricCycle_iff G γ).mp hiso x hx y₂ hy₂C
  have hs_not_T : s(y₁, y₂) ∉ (T x).edgeSet := fun hadj ↦ by
    rw [SimpleGraph.mem_edgeSet] at hadj
    rcases (hxT.adj_iff_isChild_or_isChild (o := x)).mp hadj with hc | hc <;>
      rw [hxT.isChild_iff_adj_and_dist_eq, hTx.dist_eq, hTx.dist_eq] at hc <;> omega
  have hc₁₂ : (G.coTree (T x)).Adj y₁ y₂ := (G.coTree_adj _ _ _).mpr ⟨h₁₂, hs_not_T⟩
  have he_co : s(y₁, y₂) ∈ (G.coTree (T x)).edgeSet := (G.coTree (T x)).mem_edgeSet.mpr hc₁₂
  let C_opp := fundamentalSimpleCycle G hxG hxT s(y₁, y₂) he_co
  obtain ⟨α, P₀T, P₁tT, P₂tT, hP₁T_eq, hP₂T_eq, h₁₂T_eq, _, _, _, hT_dv, _, _, _⟩ :=
    tree_branched_vertex_split hxT x y₁ y₂
  let E₁₂ : G.Walk y₁ y₂ := Walk.cons h₁₂ .nil
  have hC_edges : C_opp.edges = E₁₂.edges.toFinset ∪
      (P₁tT.mapLe hxG).edges.toFinset ∪ (P₂tT.mapLe hxG).edges.toFinset := by
    ext e; rw [mem_edges_fundamentalSimpleCycle_mk_iff hxG hxT hc₁₂, h₁₂T_eq]
    simp only [E₁₂, Walk.edges_cons, Walk.edges_nil, Walk.edges_append, Walk.edges_reverse,
      List.mem_append, List.mem_reverse, List.mem_singleton, Finset.mem_union, List.mem_toFinset,
      Walk.edges_mapLe_eq_edges]; tauto
  refine lemma3_single_bad_edge scheme hT hshort hiso hx hy₁C hy₂C hy₁₂ hy₁x hy₂x hA₁_p hA₂_p
    (by omega) (by omega) hA_dv (by omega) (by omega) (Walk.IsPath.of_adj h₁₂)
    (fun e he ↦ by
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
      exact he ▸ hs_γ)
    (by simp; omega)
    (fun e he ↦ hγ_eq ▸ Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (List.mem_toFinset.mpr he)))
    (fun e he ↦ hγ_eq ▸ Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (List.mem_toFinset.mpr he)))
    (fun e he ↦ by
      rw [hγ_eq, Finset.mem_insert, Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at he
      rcases he with rfl | hm | hm
      exacts [Or.inr (Or.inr (by simp)), Or.inl hm, Or.inr (Or.inl hm)])
    (by simp) hs_γ hs_not_A₁ hs_not_A₂ hs_not_T
    (fun e he hne ↦ by
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
      exact (hne he).elim)
    (fun z hz hzy₁ hzy₂ ↦ by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl <;> [exact (hzy₁ rfl).elim; exact (hzy₂ rfl).elim])
    hP₁T_eq hP₂T_eq h₁₂T_eq hT_dv
    ((mem_fundamentalCycleSet_iff G T C_opp).mpr ⟨x, hxG, hxT, s(y₁, y₂), he_co, rfl⟩) hC_edges

/-- **Lemma 3 (`arXiv:0807.1620`, Section 2, `main.tex:284-370`)**: if a shortest
`Π`-twosided cycle `γ` satisfies the isometric distance condition `(1)`, then
`candidateCycleSet G T` (`\mathcal{C}(T)`) contains a shortest `Π`-twosided cycle. -/
theorem lemma3_isometric_shortestTwosided [DecidableEq V] {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) {T : V → SimpleGraph V}
    (hT : ∀ x : V, IsBfsTree G x (T x)) {γ : SimpleCycle G}
    (hshort : IsShortestTwosided G scheme γ) (hiso : IsIsometricCycle G γ) :
    ∃ γ' ∈ candidateCycleSet G T, IsShortestTwosided G scheme γ' := by
  have hγ3 := γ.three_le_length
  obtain ⟨e_any, he_any⟩ : γ.edges.Nonempty := by
    rw [← Finset.card_pos, ← SimpleCycle.length_def]; omega
  let x : V := e_any.out.1
  have hx : x ∈ cycleVerts γ := mem_cycleVerts_of_mem_edges he_any (Sym2.out_fst_mem e_any)
  rcases Nat.even_or_odd γ.length with ⟨n, hn_eq⟩ | ⟨n, hn_eq⟩
  · have hlen : γ.length = 2 * n := by omega
    have hn : 2 ≤ n := by omega
    obtain ⟨y, y₁, y₂, h₁, h₂, A₁, A₂, hy₁₂, hyx, hy₁x, hy₂x, hA₁_p, hA₂_p, hA₁_l, hA₂_l,
      hy_A₁, hy_A₂, hA_dv, hs₁_γ, hs₂_γ, _, hs₁_not_A₁, hs₁_not_A₂, hs₂_not_A₁, hs₂_not_A₂,
      hγ_eq, hyC, hy₁C, hy₂C, hd_y, hd_y₁, hd_y₂⟩ := exists_even_opposite_vertices γ hn hlen hx
    have hiso_y := (isIsometricCycle_iff G γ).mp hiso x hx y hyC
    have hiso_y₁ := (isIsometricCycle_iff G γ).mp hiso x hx y₁ hy₁C
    have hiso_y₂ := (isIsometricCycle_iff G γ).mp hiso x hx y₂ hy₂C
    by_cases hs₁_T : s(y₁, y) ∈ (T x).edgeSet
    · have h₁T : (T x).Adj y₁ y := (SimpleGraph.mem_edgeSet _).mp hs₁_T
      have hs₂_not_T : s(y₂, y) ∉ (T x).edgeSet := fun hs₂_T ↦
        not_both_adj_tree_of_dist (hT x) hy₁₂ (by omega) (by omega)
          ⟨h₁T, (SimpleGraph.mem_edgeSet _).mp hs₂_T⟩
      exact lemma3_even_subcase1 scheme hT hshort hiso hn hlen h₁ h₂ A₁ A₂ hy₁₂ hyx hy₁x hy₂x
        hA₁_p hA₂_p hA₁_l hA₂_l hy_A₁ hy_A₂ hA_dv hs₁_γ hs₂_γ hs₂_not_A₁ hs₂_not_A₂
        hγ_eq hx hyC hy₁C hy₂C hd_y hd_y₁ hd_y₂ h₁T hs₂_not_T
    · by_cases hs₂_T : s(y₂, y) ∈ (T x).edgeSet
      · have h₂T : (T x).Adj y₂ y := (SimpleGraph.mem_edgeSet _).mp hs₂_T
        have hγ_eq' : γ.edges =
            insert s(y₂, y) (insert s(y₁, y) (A₂.edges.toFinset ∪ A₁.edges.toFinset)) := by
          rw [hγ_eq, Finset.insert_comm s(y₁, y) s(y₂, y), Finset.union_comm A₁.edges.toFinset]
        exact lemma3_even_subcase1 scheme hT hshort hiso hn hlen h₂ h₁ A₂ A₁ hy₁₂.symm hyx
          hy₂x hy₁x hA₂_p hA₁_p hA₂_l hA₁_l hy_A₂ hy_A₁ (fun w h1 h2 ↦ hA_dv w h2 h1)
          hs₂_γ hs₁_γ hs₁_not_A₂ hs₁_not_A₁ hγ_eq' hx hyC hy₂C hy₁C hd_y hd_y₂ hd_y₁ h₂T hs₁_T
      · exact lemma3_even_subcase2 scheme hT hshort hiso hn hlen h₁ h₂ hy₁₂
          hx hyC hy₁C hy₂C hd_y hd_y₁ hd_y₂ hs₁_T hs₂_T
  · exact lemma3_odd_case scheme hT hshort hiso (n := n) (by omega) (by omega) hx

end Lemma3Proof

/-! ### 4. Theorem A (`main.tex:138-145`) -/

section TheoremA

variable {V : Type*}

/-- **Theorem A, Part (a) (`arXiv:0807.1620`, Section 1, `main.tex:140-141`)**: whenever a graph
`G` with generalized embedding scheme `scheme` admits at least one `Π`-twosided cycle,
`candidateCycleSet G T` (`\mathcal{C}(T)`) contains a shortest `Π`-twosided cycle of `G`. -/
theorem theoremA_partA [DecidableEq V] {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) {T : V → SimpleGraph V}
    (hT : ∀ x : V, IsBfsTree G x (T x)) (hex : ∃ γ : SimpleCycle G, scheme.IsTwosided γ) :
    ∃ γ' ∈ candidateCycleSet G T, IsShortestTwosided G scheme γ' := by
  classical
  have hex_len : ∃ n : ℕ, ∃ γ : SimpleCycle G, scheme.IsTwosided γ ∧ γ.length = n := by
    obtain ⟨γ, htw⟩ := hex; exact ⟨γ.length, γ, htw, rfl⟩
  obtain ⟨γ, hγ_tw, _⟩ := Nat.find_spec hex_len
  have hshort : IsShortestTwosided G scheme γ :=
    (isShortestTwosided_iff G scheme γ).mpr ⟨hγ_tw, fun σ hσ ↦ by
      by_contra hlt; exact Nat.find_min hex_len (by omega) ⟨σ, hσ, rfl⟩⟩
  by_cases hiso : IsIsometricCycle G γ
  · exact lemma3_isometric_shortestTwosided scheme hT hshort hiso
  · exact ⟨γ, lemma1_mem_candidateCycleSet hT hshort
      ((isIsometricCycle_iff_not_isNonIsometricCycle γ).not_left.mp hiso), hshort⟩

/-- **Theorem A, Part (b) (`arXiv:0807.1620`, Section 1, `main.tex:142-143`)**: every shortest
even simple cycle of `G` belongs to `candidateCycleSet G T` (`\mathcal{C}(T)`). -/
theorem theoremA_partB [DecidableEq V] {G : SimpleGraph V} {T : V → SimpleGraph V}
    (hT : ∀ x : V, IsBfsTree G x (T x)) {γ : SimpleCycle G} (hshort : IsShortestEven G γ) :
    γ ∈ candidateCycleSet G T := by
  classical
  have hshort' := (isShortestEven_iff G γ).mp hshort
  let sig : Sym2 V → ℤˣ := fun _ ↦ -1
  have hsig_eq : ∀ σ : SimpleCycle G, edgeFinsetSign sig σ.edges = (-1 : ℤˣ) ^ σ.length :=
    fun σ ↦ by rw [edgeFinsetSign_def, SimpleCycle.length_def]; exact Finset.prod_const _
  have hpow_even : ∀ k : ℕ, (-1 : ℤˣ) ^ k = 1 ↔ Even k := fun k ↦ by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨fun _ ↦ ⟨m, hm⟩, fun _ ↦ Units.ext (by rw [hm, ← two_mul, pow_mul]; norm_num)⟩
    · have h1 : (-1 : ℤˣ) ^ k = -1 := Units.ext (by rw [hm, pow_add, pow_mul, pow_one]; norm_num)
      exact ⟨fun h ↦ absurd (h1 ▸ h) (by decide), fun ⟨a, ha⟩ ↦ by omega⟩
  by_cases hnon : IsNonIsometricCycle G γ
  · obtain ⟨_, _, _, _, _, A₁, _, _, _, _, _, _, _, _, hforall⟩ :=
      exists_shortcut_split_of_isNonIsometricCycle hnon
    obtain ⟨P, hP_len⟩ := A₁.reachable.exists_walk_length_eq_dist
    obtain ⟨_, _, _, γ₁, γ₂, _, _, _, _, hlt₁, hlt₂, hsymm⟩ := hforall P hP_len
    have h_odd_iso : ∀ δ : SimpleCycle G, Odd δ.length → δ.length < γ.length →
        IsIsometricCycle G δ := fun δ hodd hlt ↦ by
      rw [isIsometricCycle_iff_not_isNonIsometricCycle]; intro hδ_non
      obtain ⟨_, _, _, _, _, B₁, _, _, _, _, _, _, _, _, hf⟩ :=
        exists_shortcut_split_of_isNonIsometricCycle hδ_non
      obtain ⟨Q, hQ_len⟩ := B₁.reachable.exists_walk_length_eq_dist
      obtain ⟨_, _, _, δ₁, δ₂, _, _, _, _, hl₁, hl₂, hsy⟩ := hf Q hQ_len
      have hneg : edgeFinsetSign sig δ.edges = -1 := by
        obtain ⟨m, hm⟩ := hodd; rw [hsig_eq, hm]; exact Units.ext (by simp [pow_add, pow_mul])
      have hprod : edgeFinsetSign sig δ₁.edges * edgeFinsetSign sig δ₂.edges = -1 := by
        rw [← edgeFinsetSign_symmDiff, ← hsy, hneg]
      rcases Int.units_eq_one_or (edgeFinsetSign sig δ₁.edges) with h1 | h1 <;>
        rcases Int.units_eq_one_or (edgeFinsetSign sig δ₂.edges) with h2 | h2
      · exact absurd (hshort'.2 δ₁ ((hpow_even _).mp (hsig_eq δ₁ ▸ h1))) (by omega)
      · exact absurd (hshort'.2 δ₁ ((hpow_even _).mp (hsig_eq δ₁ ▸ h1))) (by omega)
      · exact absurd (hshort'.2 δ₂ ((hpow_even _).mp (hsig_eq δ₂ ▸ h2))) (by omega)
      · simp [h1, h2] at hprod
    have hodd₁ : Odd γ₁.length := Nat.not_even_iff_odd.mp fun h ↦ by have := hshort'.2 γ₁ h; omega
    have hodd₂ : Odd γ₂.length := Nat.not_even_iff_odd.mp fun h ↦ by have := hshort'.2 γ₂ h; omega
    exact mem_candidateCycleSet_of_mem_twoCycleXorSet ((mem_twoCycleXorSet_iff G T γ).mpr
      ⟨γ₁, isometric_odd_lt_shortestEven_mem_fundamentalCycleSet hT (h_odd_iso γ₁ hodd₁ hlt₁) hodd₁
        fun σ hσ ↦ hlt₁.trans_le (hshort'.2 σ hσ),
       γ₂, isometric_odd_lt_shortestEven_mem_fundamentalCycleSet hT (h_odd_iso γ₂ hodd₂ hlt₂) hodd₂
        fun σ hσ ↦ hlt₂.trans_le (hshort'.2 σ hσ), hsymm⟩)
  · have hiso : IsIsometricCycle G γ := (isIsometricCycle_iff_not_isNonIsometricCycle γ).mpr hnon
    obtain ⟨n, hn_eq⟩ := hshort'.1; have hγ3 := γ.three_le_length
    have hlen : γ.length = 2 * n := by omega
    have hn : 2 ≤ n := by omega
    obtain ⟨e_any, he_any⟩ : γ.edges.Nonempty := by
      rw [← Finset.card_pos, ← SimpleCycle.length_def]; omega
    let x : V := e_any.out.1
    have hx : x ∈ cycleVerts γ := mem_cycleVerts_of_mem_edges he_any (Sym2.out_fst_mem e_any)
    obtain ⟨y, y₁, y₂, h₁, h₂, A₁, A₂, hy₁₂, hyx, hy₁x, hy₂x, hA₁_p, hA₂_p, hA₁_l, hA₂_l,
      hy_A₁, hy_A₂, hA_dv, hs₁_γ, hs₂_γ, hA_de, hs₁_not_A₁, hs₁_not_A₂, hs₂_not_A₁, hs₂_not_A₂,
      hγ_eq, hyC, hy₁C, hy₂C, hd_y, hd_y₁, hd_y₂⟩ := exists_even_opposite_vertices γ hn hlen hx
    let hTx := hT x; let hxG := hTx.le; let hxT := hTx.isTree
    let P := (hxT.uniquePath x y).mapLe hxG
    let P₁ := (hxT.uniquePath x y₁).mapLe hxG; let P₂ := (hxT.uniquePath x y₂).mapLe hxG
    have hP_len : P.length = G.dist x y := isBfsTree_uniquePath_mapLe_length hTx y
    have hP₁_len : P₁.length = G.dist x y₁ := isBfsTree_uniquePath_mapLe_length hTx y₁
    have hP₂_len : P₂.length = G.dist x y₂ := isBfsTree_uniquePath_mapLe_length hTx y₂
    have hiso_y := (isIsometricCycle_iff G γ).mp hiso x hx y hyC
    have hiso_y₁ := (isIsometricCycle_iff G γ).mp hiso x hx y₁ hy₁C
    have hiso_y₂ := (isIsometricCycle_iff G γ).mp hiso x hx y₂ hy₂C
    have hy_not_P₁ := notMem_uniquePath_of_cycleDist_lt hiso hTx hx hy₁C hyC (by omega)
    have hy_not_P₂ := notMem_uniquePath_of_cycleDist_lt hiso hTx hx hy₂C hyC (by omega)
    have hA₁_s : ∀ e ∈ A₁.edges, e ∈ γ.edges := fun e he ↦ hγ_eq ▸ Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (List.mem_toFinset.mpr he)))
    have hA₂_s : ∀ e ∈ A₂.edges, e ∈ γ.edges := fun e he ↦ hγ_eq ▸ Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ (List.mem_toFinset.mpr he)))
    have hPi_eq : ∀ {yi} (hyiC : yi ∈ cycleVerts γ) {Ai Pi : G.Walk x yi},
        Ai.IsPath → (∀ e ∈ Ai.edges, e ∈ γ.edges) → Ai.length = n - 1 →
        (∀ z ∈ Pi.support, z ∈ cycleVerts γ → z ∈ Ai.support) → Pi.length = G.dist x yi →
        cycleDist γ x yi = n - 1 → Pi = Ai :=
      fun {yi} hyiC {Ai Pi} hAi_p hAi_s hAi_l hPi_arc hPi_l hdi ↦ by
        by_contra hne
        have := (isIsometricCycle_iff G γ).mp hiso x hx _ hyiC
        obtain ⟨_, _, _, _, _, _, _, _, _, _, A_seg, δ, _, _, _, _, _, _, _, _, _, _, _, _,
          hδ_l, _⟩ := exists_detour_in_arc_of_isometric hiso hx hyiC Pi Ai hPi_l hAi_p hAi_s
            (by omega) (by omega) hPi_arc hne
        have := hshort'.2 δ ⟨A_seg.length, by omega⟩; omega
    have hP₁_eq_A₁ : P₁ = A₁ := hPi_eq hy₁C hA₁_p hA₁_s hA₁_l
      (even_arc_support_subset hiso hx hy₁C hy₂C hy₁₂ hy₂x hA₁_p hA₂_p hA₁_s hA₂_s hA_dv
        (by omega) (by omega) hγ_eq hP₁_len hy_not_P₁) hP₁_len hd_y₁
    have hγ_eq' : γ.edges =
        insert s(y₂, y) (insert s(y₁, y) (A₂.edges.toFinset ∪ A₁.edges.toFinset)) := by
      rw [hγ_eq, Finset.insert_comm s(y₁, y) s(y₂, y), Finset.union_comm A₁.edges.toFinset]
    have hP₂_eq_A₂ : P₂ = A₂ := hPi_eq hy₂C hA₂_p hA₂_s hA₂_l
      (even_arc_support_subset hiso hx hy₂C hy₁C hy₁₂.symm hy₁x hA₂_p hA₁_p hA₂_s hA₁_s
        (fun w h1 h2 ↦ hA_dv w h2 h1) (by omega) (by omega) hγ_eq' hP₂_len hy_not_P₂) hP₂_len hd_y₂
    have hA₁_T : ∀ e ∈ A₁.edges, e ∈ (T x).edgeSet := fun e he ↦ by
      have heP₁ : e ∈ P₁.edges := hP₁_eq_A₁ ▸ he
      rw [Walk.edges_mapLe_eq_edges] at heP₁; exact (hxT.uniquePath x y₁).edges_subset_edgeSet heP₁
    have hA₂_T : ∀ e ∈ A₂.edges, e ∈ (T x).edgeSet := fun e he ↦ by
      have heP₂ : e ∈ P₂.edges := hP₂_eq_A₂ ▸ he
      rw [Walk.edges_mapLe_eq_edges] at heP₂; exact (hxT.uniquePath x y₂).edges_subset_edgeSet heP₂
    by_cases hP_sub : ∀ e ∈ P.edges, e ∈ γ.edges
    · let B₁ : G.Walk x y := A₁.concat h₁; let B₂ : G.Walk x y := A₂.concat h₂
      have hB₁_p : B₁.IsPath := by
        rw [Walk.isPath_def, Walk.support_concat, ← List.concat_eq_append, List.nodup_concat]
        exact ⟨hy_A₁, hA₁_p.support_nodup⟩
      have hB₂_p : B₂.IsPath := by
        rw [Walk.isPath_def, Walk.support_concat, ← List.concat_eq_append, List.nodup_concat]
        exact ⟨hy_A₂, hA₂_p.support_nodup⟩
      have hB_dv : ∀ z ∈ B₁.support, z ∈ B₂.support → z = x ∨ z = y := fun z hz1 hz2 ↦ by
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz1 hz2
        rcases hz1 with hz1 | rfl
        · rcases hz2 with hz2 | rfl <;> [exact Or.inl (hA_dv z hz1 hz2); exact (hy_A₁ hz1).elim]
        · exact Or.inr rfl
      have hB_u : B₁.edges.toFinset ∪ B₂.edges.toFinset = γ.edges := by
        ext e; rw [hγ_eq]
        simp only [B₁, B₂, Walk.edges_concat, List.concat_eq_append, List.mem_toFinset,
          List.mem_append, List.mem_singleton, Finset.mem_union, Finset.mem_insert]; tauto
      have hP_T : ∀ e ∈ P.edges, e ∈ (T x).edgeSet := fun e he ↦ by
        rw [Walk.edges_mapLe_eq_edges] at he; exact (hxT.uniquePath x y).edges_subset_edgeSet he
      have h_fund : ∀ {s_miss : Sym2 V}, s_miss ∈ γ.edges →
          (∀ e ∈ γ.edges, e ≠ s_miss → e ∈ (T x).edgeSet) → γ ∈ candidateCycleSet G T :=
        fun hm hc ↦ mem_candidateCycleSet_of_mem_fundamentalCycleSet
          (mem_fundamentalCycleSet_of_all_edges_but_one hTx hm hc)
      rcases cycle_path_eq_arc_or_arc hyx.symm hB₁_p hB₂_p hB_dv hB_u
        (P.isPath_of_length_eq_dist hP_len) hP_sub with hP1 | hP2
      · refine h_fund hs₂_γ fun e he hne ↦ ?_
        rw [hγ_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_union, List.mem_toFinset,
          List.mem_toFinset] at he
        rcases he with rfl | h2 | h1 | h2
        exacts [hP_T _ (hP1 ▸ by simp [B₁]), (hne h2).elim, hA₁_T e h1, hA₂_T e h2]
      · refine h_fund hs₁_γ fun e he hne ↦ ?_
        rw [hγ_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_union, List.mem_toFinset,
          List.mem_toFinset] at he
        rcases he with h1 | rfl | h1 | h2
        exacts [(hne h1).elim, hP_T _ (hP2 ▸ by simp [B₂]), hA₁_T e h1, hA₂_T e h2]
    · push Not at hP_sub
      obtain ⟨a, b, haC, hbC, hab, Q, B₁, B₂, δ₁, δ₂, hQ_sub, _, hQ_dist, hQ_le,
        hB₁_p, hB₂_p, hBu, hdB, hdQ, _, hBlen, _, _, hδ₁_l, hδ₂_l, _⟩ :=
        exists_detour_cycle_of_walk_not_subset hx hyC hP_len hP_sub
      obtain ⟨C₁, C₂, hC₁, hC₂, hdvC, _, huC, _, _, _⟩ := exists_arc_split γ haC hbC hab
      have hB₁_s : ∀ e ∈ B₁.edges, e ∈ γ.edges :=
        fun e he ↦ hBu ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr he)
      have hB₂_s : ∀ e ∈ B₂.edges, e ∈ γ.edges :=
        fun e he ↦ hBu ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr he)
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
      have hQ_eq_min : Q.length = min B₁.length B₂.length := by
        rw [hQ_dist, ← (isIsometricCycle_iff G γ).mp hiso a haC b hbC,
          cycleDist_eq_min_arc_length hab hC₁ hC₂ hdvC huC, hmin_eq]
      have hQ_eq_P : Q.length = P.length := by
        by_contra hne_len; have hlt_P : Q.length < P.length := lt_of_le_of_ne hQ_le hne_len
        rcases le_total B₁.length B₂.length with h12 | h21
        · have := min_eq_left h12; have := hshort'.2 δ₁ ⟨Q.length, by omega⟩; omega
        · have := min_eq_right h21; have := hshort'.2 δ₂ ⟨Q.length, by omega⟩; omega
      obtain ⟨P_pre, P_suf, hP_split⟩ := hQ_sub
      have hP_len_split := congrArg Walk.length hP_split
      simp only [Walk.length_append] at hP_len_split
      have hpre_nil : P_pre.length = 0 := by omega
      have hsuf_nil : P_suf.length = 0 := by omega
      have hax : a = x := (Walk.eq_of_length_eq_zero hpre_nil).symm
      have hby : b = y := Walk.eq_of_length_eq_zero hsuf_nil
      have hP_disj_γ : Disjoint P.edges.toFinset γ.edges := by
        dsimp only [P] at hP_split ⊢; subst hax hby
        cases P_pre with | cons _ _ => simp at hpre_nil | nil =>
        cases P_suf with | cons _ _ => simp at hsuf_nil | nil =>
        rw [Walk.nil_append, Walk.append_nil] at hP_split; rwa [hP_split]
      have h_not_T : ∀ {yi} (hi : G.Adj yi y),
          G.dist x yi + 1 = G.dist x y → s(yi, y) ∈ γ.edges → s(yi, y) ∉ (T x).edgeSet :=
        fun {yi} hi hdi hsi hs_T ↦ by
          have hPT := uniquePath_concat_of_adj_dist hTx ((SimpleGraph.mem_edgeSet _).mp hs_T) hdi
          have hP_eq : P = ((hxT.uniquePath x yi).mapLe hxG).concat hi := by
            dsimp only [P]; rw [hPT, walk_mapLe_concat]
          exact Finset.disjoint_left.mp hP_disj_γ (List.mem_toFinset.mpr (by rw [hP_eq]; simp)) hsi
      have hc₁ : (G.coTree (T x)).Adj y₁ y :=
        (G.coTree_adj _ _ _).mpr ⟨h₁, h_not_T h₁ (by omega) hs₁_γ⟩
      have hc₂ : (G.coTree (T x)).Adj y₂ y :=
        (G.coTree_adj _ _ _).mpr ⟨h₂, h_not_T h₂ (by omega) hs₂_γ⟩
      have he₁_co : s(y₁, y) ∈ (G.coTree (T x)).edgeSet := (G.coTree (T x)).mem_edgeSet.mpr hc₁
      have he₂_co : s(y₂, y) ∈ (G.coTree (T x)).edgeSet := (G.coTree (T x)).mem_edgeSet.mpr hc₂
      let C₁ := fundamentalSimpleCycle G hxG hxT s(y₁, y) he₁_co
      let C₂ := fundamentalSimpleCycle G hxG hxT s(y₂, y) he₂_co
      have hsymm : γ.edges = C₁.edges ∆ C₂.edges := by
        have hdisj_12 : Disjoint ({s(y₁, y)} : Finset (Sym2 V)) {s(y₂, y)} :=
          Finset.disjoint_singleton.mpr fun h ↦ hy₁₂ (sym2_mk_right_inj h)
        have hdisj_s : Disjoint ({s(y₁, y)} ∆ {s(y₂, y)})
            (A₁.edges.toFinset ∪ A₂.edges.toFinset) := Finset.disjoint_left.mpr fun e he1 he2 ↦ by
          rw [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_singleton] at he1
          rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at he2
          rcases he1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
          exacts [he2.elim hs₁_not_A₁ hs₁_not_A₂, he2.elim hs₂_not_A₁ hs₂_not_A₂]
        rw [edges_fundamentalSimpleCycle_symmDiff hxG hxT x hc₁,
          edges_fundamentalSimpleCycle_symmDiff hxG hxT x hc₂, symmDiff_comm P₁.edges.toFinset,
          symmDiff_comm P₂.edges.toFinset, symmDiff_cancel_mid, hP₁_eq_A₁, hP₂_eq_A₂,
          hA_de.symmDiff_eq_sup, hdisj_s.symmDiff_eq_sup, hdisj_12.symmDiff_eq_sup, hγ_eq]
        ext e; simp [Finset.mem_insert, Finset.mem_union]
      exact mem_candidateCycleSet_of_mem_twoCycleXorSet ((mem_twoCycleXorSet_iff G T γ).mpr
        ⟨C₁, (mem_fundamentalCycleSet_iff G T C₁).mpr ⟨x, hxG, hxT, s(y₁, y), he₁_co, rfl⟩,
         C₂, (mem_fundamentalCycleSet_iff G T C₂).mpr ⟨x, hxG, hxT, s(y₂, y), he₂_co, rfl⟩, hsymm⟩)

/-- **Theorem A, Part (c) (`arXiv:0807.1620`, Section 1, `main.tex:144-145`)**: if a shortest
simple cycle `γ₀` of `G` has odd length, then every shortest odd simple cycle `γ` of `G` belongs
to `fundamentalCycleSet G T` (`\mathcal{C}_1(T)`). -/
theorem theoremA_partC {G : SimpleGraph V} {T : V → SimpleGraph V}
    (hT : ∀ x : V, IsBfsTree G x (T x)) {γ₀ : SimpleCycle G}
    (hshort₀ : IsShortestCycle G γ₀) (hodd₀ : Odd γ₀.length)
    {γ : SimpleCycle G} (hodd : Odd γ.length)
    (hmin_odd : ∀ γ' : SimpleCycle G, Odd γ'.length → γ.length ≤ γ'.length) :
    γ ∈ fundamentalCycleSet G T := by
  have hle1 : γ₀.length ≤ γ.length := ((isShortestCycle_iff G γ₀).mp hshort₀) γ
  have hle2 : γ.length ≤ γ₀.length := hmin_odd γ₀ hodd₀
  have hshort : IsShortestCycle G γ := (isShortestCycle_iff G γ).mpr fun γ' ↦ by
    have := ((isShortestCycle_iff G γ₀).mp hshort₀) γ'; omega
  refine isometric_odd_lt_shortestEven_mem_fundamentalCycleSet hT
    (isIsometricCycle_of_isShortestCycle hshort) hodd fun σ ⟨m, hm⟩ ↦ ?_
  have hle := ((isShortestCycle_iff G γ).mp hshort) σ; obtain ⟨a, ha⟩ := hodd; omega

/-- **Theorem A (`arXiv:0807.1620`, Section 1, `main.tex:138-145`)**: for any graph `G` with
generalized embedding scheme `scheme` and BFS spanning-tree family `T : V → SimpleGraph V`:
(a) if `G` has a `Π`-twosided cycle, `\mathcal{C}(T)` contains a shortest `Π`-twosided cycle;
(b) every shortest even cycle of `G` belongs to `\mathcal{C}(T)`;
(c) if a shortest cycle of `G` is odd, every shortest odd cycle belongs to `\mathcal{C}_1(T)`. -/
theorem theoremA [DecidableEq V] {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) {T : V → SimpleGraph V}
    (hT : ∀ x : V, IsBfsTree G x (T x)) :
    ((∃ γ : SimpleCycle G, scheme.IsTwosided γ) →
      ∃ γ' ∈ candidateCycleSet G T, IsShortestTwosided G scheme γ') ∧
    (∀ {γ : SimpleCycle G}, IsShortestEven G γ → γ ∈ candidateCycleSet G T) ∧
    (∀ {γ₀ : SimpleCycle G}, IsShortestCycle G γ₀ → Odd γ₀.length →
      ∀ {γ : SimpleCycle G}, Odd γ.length →
        (∀ γ' : SimpleCycle G, Odd γ'.length → γ.length ≤ γ'.length) →
        γ ∈ fundamentalCycleSet G T) :=
  ⟨theoremA_partA scheme hT, theoremA_partB hT, theoremA_partC hT⟩

end TheoremA

end Papers.arxiv_0807_1620
