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

public import Papers.arxiv_0807_1620.GraphMasks
public import PaperLib.Combinatorics.SimpleGraph.QueueBfs

/-!
# Computable BFS Layers, `computableBfsTree`, and Root-Path Masks

This module implements computable breadth-first search over flat `n × n` adjacency masks for
Ren and Cao (`arXiv:0807.1620`, Section 1):

1. **BFS distance layers (`bfsInitLayer`, `bfsReachLayer`, `bfsDistLayers`)**: reachability and
   shortest-path distance characterization (`bfsDistLayers_getD_iff`), plus a bridge to
   `SimpleGraph.bfsQueueSearch` (`bfsDistLayers_full_iff_mem_bfsQueueSearch`).
2. **Distances and parent pointers (`bfsDistMask`, `isBfsParentCand`, `bfsParentOf`,
   `bfsParentIdx`)**: exact equality `bfsDistMask_eq_dist` on connected graphs and parent
   characterization.
3. **Computable BFS spanning tree & root paths (`computableBfsTree`, `treeRootPathMask`)**:
   proof of `IsBfsTree G x (computableBfsTree n G x)` (`computableBfsTree_isBfsTree`) and exact
   unique-path edge-set correspondence (`edgeMaskToFinset_treeRootPathMask`).

## Source correspondence

`main.tex` (`arXiv:0807.1620`, Section 1):
* Construction of the BFS spanning trees $T_x$ and root-to-vertex tree paths for $\mathcal{C}_1$.
-/

public section

namespace Papers.arxiv_0807_1620

open SimpleGraph
open scoped symmDiff

/-! ### 2. Computable BFS Layers, `computableBfsTree`, and Root-Path Masks -/

section ComputableBfs

/-- Initial BFS layer mask containing only vertex `x`. -/
def bfsInitLayer (n x : ℕ) : List Bool := (List.range n).map fun i ↦ decide (i = x)

lemma bfsInitLayer_def (n x : ℕ) :
    bfsInitLayer n x = (List.range n).map fun i ↦ decide (i = x) := by rfl

@[simp] lemma length_bfsInitLayer (n x : ℕ) :
    (bfsInitLayer n x).length = n := by simp [bfsInitLayer]

/-- One BFS layer expansion step on adjacency mask `adj` from reachable mask `prev`. -/
def bfsReachLayer (n : ℕ) (adj prev : List Bool) : List Bool :=
  (List.range n).map fun v ↦
    prev.getD v false || (List.range n).any fun u ↦ prev.getD u false && edgeMaskGet n adj u v

lemma bfsReachLayer_def (n : ℕ) (adj prev : List Bool) :
    bfsReachLayer n adj prev =
      (List.range n).map fun v ↦
        prev.getD v false ||
          (List.range n).any fun u ↦ prev.getD u false && edgeMaskGet n adj u v := by rfl

@[simp] lemma length_bfsReachLayer (n : ℕ) (adj prev : List Bool) :
    (bfsReachLayer n adj prev).length = n := by simp [bfsReachLayer]

/-- Reachable vertex mask after `k` BFS layers from root `x`. -/
def bfsDistLayers (n : ℕ) (adj : List Bool) (x : ℕ) : ℕ → List Bool
  | 0 => bfsInitLayer n x
  | k + 1 => bfsReachLayer n adj (bfsDistLayers n adj x k)

@[simp] lemma bfsDistLayers_zero (n : ℕ) (adj : List Bool) (x : ℕ) :
    bfsDistLayers n adj x 0 = bfsInitLayer n x := by rfl

@[simp] lemma bfsDistLayers_succ (n : ℕ) (adj : List Bool) (x k : ℕ) :
    bfsDistLayers n adj x (k + 1) = bfsReachLayer n adj (bfsDistLayers n adj x k) := by rfl

@[simp] lemma length_bfsDistLayers (n : ℕ) (adj : List Bool) (x k : ℕ) :
    (bfsDistLayers n adj x k).length = n := by cases k <;> simp

lemma bfsDistLayers_congr {n : ℕ} {adj₁ adj₂ : List Bool}
    (hadj : ∀ u v, u < n → v < n → edgeMaskGet n adj₁ u v = edgeMaskGet n adj₂ u v)
    (x k : ℕ) : bfsDistLayers n adj₁ x k = bfsDistLayers n adj₂ x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bfsDistLayers_succ, bfsDistLayers_succ, ih, bfsReachLayer_def, bfsReachLayer_def]
    refine List.map_congr_left fun v hv ↦ ?_; congr 1; apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
    have hv' := List.mem_range.mp hv
    exact ⟨fun ⟨u, hu, h1, h2⟩ ↦ ⟨u, hu, h1, hadj u v hu hv' ▸ h2⟩,
      fun ⟨u, hu, h1, h2⟩ ↦ ⟨u, hu, h1, (hadj u v hu hv').symm ▸ h2⟩⟩

private lemma getD_bfsInitLayer {n x v : ℕ} (hv : v < n) :
    (bfsInitLayer n x).getD v false = decide (v = x) := by
  rw [bfsInitLayer_def, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [hv])]; simp

private lemma getD_bfsReachLayer {n : ℕ} {adj prev : List Bool} {v : ℕ} (hv : v < n) :
    (bfsReachLayer n adj prev).getD v false =
      (prev.getD v false ||
        (List.range n).any fun u ↦ prev.getD u false && edgeMaskGet n adj u v) := by
  rw [bfsReachLayer_def, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [hv])]; simp

private lemma bfsDistLayers_getD_iff_walk {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n) (k : ℕ) (v : Fin n) :
    (bfsDistLayers n (adjMaskOfSimpleGraph n G) x.1 k).getD v.1 false = true ↔
      ∃ w : G.Walk x v, w.length ≤ k := by
  induction k generalizing v with
  | zero =>
    rw [bfsDistLayers_zero, getD_bfsInitLayer v.2, decide_eq_true_eq, ← Fin.ext_iff]
    exact ⟨by rintro rfl; exact ⟨.nil, le_rfl⟩,
      fun ⟨w, hw⟩ ↦ (Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)).symm⟩
  | succ k ih =>
    rw [bfsDistLayers_succ, getD_bfsReachLayer v.2, Bool.or_eq_true, List.any_eq_true]
    constructor
    · rintro (hprev | ⟨u, hu, hstep⟩)
      · obtain ⟨w, hw⟩ := (ih v).mp hprev; exact ⟨w, hw.trans (Nat.le_succ k)⟩
      · simp only [List.mem_range, Bool.and_eq_true] at hu hstep
        have hadj : G.Adj ⟨u, hu⟩ v := by
          have hget : edgeMaskGet n (adjMaskOfSimpleGraph n G) (⟨u, hu⟩ : Fin n).1 v.1 = true :=
            hstep.2
          rwa [edgeMaskGet_adjMaskOfSimpleGraph, decide_eq_true_eq] at hget
        obtain ⟨w, hw⟩ := (ih ⟨u, hu⟩).mp hstep.1
        exact ⟨w.concat hadj, by rw [Walk.length_concat]; omega⟩
    · rintro ⟨w, hw⟩; by_cases hle : w.length ≤ k
      · exact Or.inl ((ih v).mpr ⟨w, hle⟩)
      · right; cases hrev : w.reverse with
        | nil =>
          have hlen : w.length = 0 := by rw [← Walk.length_reverse, hrev, Walk.length_nil]
          omega
        | @cons _ u _ hadj r =>
          have hr_len : r.length ≤ k := by
            have := congrArg Walk.length hrev; rw [Walk.length_reverse, Walk.length_cons] at this
            omega
          refine ⟨u.1, List.mem_range.mpr u.2, Bool.and_eq_true_iff.mpr
            ⟨(ih u).mpr ⟨r.reverse, by rwa [Walk.length_reverse]⟩, ?_⟩⟩
          rw [edgeMaskGet_adjMaskOfSimpleGraph, decide_eq_true_eq]; exact hadj.symm

theorem bfsDistLayers_getD_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n) (k : ℕ) (v : Fin n) :
    (bfsDistLayers n (adjMaskOfSimpleGraph n G) x.1 k).getD v.1 false = true ↔
      G.Reachable x v ∧ G.dist x v ≤ k := by
  rw [bfsDistLayers_getD_iff_walk]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w.reachable, (G.dist_le w).trans hw⟩, fun ⟨hr, hd⟩ ↦ ?_⟩
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist; exact ⟨w, hw.symm ▸ hd⟩

lemma dist_lt_card_fin {n : ℕ} {G : SimpleGraph (Fin n)} {x v : Fin n}
    (hr : G.Reachable x v) : G.dist x v < n := by
  obtain ⟨w, _⟩ := hr.exists_walk_length_eq_dist
  have hlen : w.toPath.1.length + 1 ≤ n := by
    rw [← Walk.length_support]; simpa using w.toPath.2.support_nodup.length_le_card
  have hd := G.dist_le w.toPath.1; omega

/-- Bridge between computable bit-mask BFS reachability and `SimpleGraph.bfsQueueSearch`. -/
theorem bfsDistLayers_full_iff_mem_bfsQueueSearch {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (x v : Fin n) :
    (bfsDistLayers n (adjMaskOfSimpleGraph n G) x.1 n).getD v.1 false = true ↔
      v ∈ (G.bfsQueueSearch x (fun _ ↦ false)).2 := by
  have hnone : (G.bfsQueueSearch x (fun _ ↦ false)).1 = none := by
    cases h : (G.bfsQueueSearch x (fun _ ↦ false)).1 with
    | none => rfl
    | some t => have ht := G.isTarget_of_bfsQueueSearch_fst_eq_some h; simp at ht
  rw [G.mem_bfsQueueSearch_snd_iff_reachable_of_fst_eq_none hnone, bfsDistLayers_getD_iff]
  exact ⟨fun h ↦ h.1, fun hr ↦ ⟨hr, (dist_lt_card_fin hr).le⟩⟩

/-- Shortest-path distance from `x` to `v` decoded from BFS layers. -/
def bfsDistMask (n : ℕ) (adj : List Bool) (x v : ℕ) : ℕ :=
  ((List.range n).filter fun k ↦ !(bfsDistLayers n adj x k).getD v false).length

lemma bfsDistMask_def (n : ℕ) (adj : List Bool) (x v : ℕ) :
    bfsDistMask n adj x v =
      ((List.range n).filter fun k ↦ !(bfsDistLayers n adj x k).getD v false).length := by rfl

lemma count_lt_range_eq {n d : ℕ} (hd : d ≤ n) :
    ((List.range n).filter fun k ↦ decide (k < d)).length = d := by
  induction n with
  | zero => simp [show d = 0 by omega]
  | succ n ih =>
    by_cases h : d ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < d) = false by simp; omega]; simpa using ih h
    · obtain rfl : d = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun k hk ↦ by simp only [List.mem_range] at hk; simp [hk],
        List.length_range]

theorem bfsDistMask_eq_dist {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) (x v : Fin n) :
    bfsDistMask n (adjMaskOfSimpleGraph n G) x.1 v.1 = G.dist x v := by
  have hd_lt : G.dist x v < n := dist_lt_card_fin (hG x v)
  have hcongr :
      ((List.range n).filter fun k ↦
          !(bfsDistLayers n (adjMaskOfSimpleGraph n G) x.1 k).getD v.1 false) =
        ((List.range n).filter fun k ↦ decide (k < G.dist x v)) := by
    refine List.filter_congr fun k _ ↦ ?_
    rw [Bool.eq_iff_iff, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decide_eq_true_eq,
      bfsDistLayers_getD_iff]; simp only [hG x v, true_and]; omega
  rw [bfsDistMask_def, hcongr, count_lt_range_eq hd_lt.le]

/-- Predicate testing whether `u` is a BFS parent candidate of `v` from root `x`. -/
def isBfsParentCand (n : ℕ) (adj : List Bool) (x v u : ℕ) : Bool :=
  edgeMaskGet n adj u v && decide (bfsDistMask n adj x u + 1 = bfsDistMask n adj x v)

lemma isBfsParentCand_def (n : ℕ) (adj : List Bool) (x v u : ℕ) :
    isBfsParentCand n adj x v u =
      (edgeMaskGet n adj u v &&
        decide (bfsDistMask n adj x u + 1 = bfsDistMask n adj x v)) := by rfl

/-- Smallest `u < n` satisfying `isBfsParentCand n adj x v u`, or `none` if none exists. -/
def bfsParentOf (n : ℕ) (adj : List Bool) (x v : ℕ) : Option ℕ :=
  (List.range n).find? (isBfsParentCand n adj x v)

lemma bfsParentOf_def (n : ℕ) (adj : List Bool) (x v : ℕ) :
    bfsParentOf n adj x v = (List.range n).find? (isBfsParentCand n adj x v) := by rfl

/-- Unary-count index of `bfsParentOf`: equals the smallest `u < n` satisfying `isBfsParentCand`,
or `n` when no parent exists. -/
def bfsParentIdx (n : ℕ) (adj : List Bool) (x v : ℕ) : ℕ :=
  ((List.range n).filter fun k ↦
    !((List.range (k + 1)).any (isBfsParentCand n adj x v))).length

lemma bfsParentIdx_def (n : ℕ) (adj : List Bool) (x v : ℕ) :
    bfsParentIdx n adj x v =
      ((List.range n).filter fun k ↦
        !((List.range (k + 1)).any (isBfsParentCand n adj x v))).length := by rfl

lemma bfsParentIdx_le (n : ℕ) (adj : List Bool) (x v : ℕ) :
    bfsParentIdx n adj x v ≤ n := (List.length_filter_le _ _).trans_eq List.length_range

private lemma find?_range_eq_ite {n : ℕ} (P : ℕ → Bool) :
    let idx := ((List.range n).filter fun k ↦ !((List.range (k + 1)).any P)).length
    (List.range n).find? P = if idx < n then some idx else none := by
  intro idx; by_cases hany : (List.range n).any P = true
  · have hex : ∃ u < n, P u = true := by simpa [List.any_eq_true] using hany
    let u₀ := Nat.find hex; have hu₀ : u₀ < n ∧ P u₀ = true := Nat.find_spec hex
    have hmin : ∀ k < u₀, P k = false := fun k hk ↦
      Bool.eq_false_iff.mpr fun hpk ↦ Nat.find_min hex hk ⟨hk.trans hu₀.1, hpk⟩
    have hidx : idx = u₀ := by
      have hcongr : ((List.range n).filter fun k ↦ !((List.range (k + 1)).any P)) =
          ((List.range n).filter fun k ↦ decide (k < u₀)) := by
        refine List.filter_congr fun k _ ↦ ?_
        rw [Bool.eq_iff_iff, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true,
          decide_eq_true_eq]
        refine ⟨fun hno ↦ by_contra fun hge ↦ hno ⟨u₀, List.mem_range.mpr (by omega), hu₀.2⟩,
          fun hku ⟨j, hj, hpj⟩ ↦ ?_⟩
        rw [List.mem_range] at hj; exact Bool.false_ne_true ((hmin j (by omega)).symm.trans hpj)
      dsimp only [idx]; rw [hcongr, count_lt_range_eq hu₀.1.le]
    rw [hidx, ite_eq_left_iff.mpr fun h ↦ (h hu₀.1).elim, List.find?_eq_some_iff_getElem]
    exact ⟨hu₀.2, u₀, by simpa using hu₀.1, by simp, fun j hj ↦ by
      rw [List.getElem_range]; simp [hmin j hj]⟩
  · have hno : ∀ k < n, P k = false := fun k hk ↦
      Bool.eq_false_iff.mpr fun hpk ↦ hany (List.any_eq_true.mpr ⟨k, List.mem_range.mpr hk, hpk⟩)
    have hidx : idx = n := by
      dsimp only [idx]; rw [List.filter_eq_self.mpr fun k hk ↦ ?_, List.length_range]
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true]
      rintro ⟨j, hj, hpj⟩; rw [List.mem_range] at hk hj
      exact Bool.false_ne_true ((hno j (by omega)).symm.trans hpj)
    rw [hidx, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl n h).elim, List.find?_eq_none]
    intro k hk; simp [hno k (List.mem_range.mp hk)]

lemma bfsParentOf_eq_ite_bfsParentIdx (n : ℕ) (adj : List Bool) (x v : ℕ) :
    bfsParentOf n adj x v =
      if bfsParentIdx n adj x v < n then some (bfsParentIdx n adj x v) else none :=
  find?_range_eq_ite (isBfsParentCand n adj x v)

lemma bfsParentOf_eq_some_iff_bfsParentIdx_eq {n : ℕ} (adj : List Bool) (x v : ℕ)
    {b : ℕ} (hb : b < n) : bfsParentOf n adj x v = some b ↔ bfsParentIdx n adj x v = b := by
  rw [bfsParentOf_eq_ite_bfsParentIdx]
  split_ifs with h <;> [simp; exact ⟨by simp, fun heq ↦ (h (heq ▸ hb)).elim⟩]

private lemma bfsParentOf_eq_some_spec {n : ℕ} {adj : List Bool} {x v u : ℕ}
    (h : bfsParentOf n adj x v = some u) :
    u < n ∧ edgeMaskGet n adj u v = true ∧ bfsDistMask n adj x u + 1 = bfsDistMask n adj x v := by
  rw [bfsParentOf_def, List.find?_eq_some_iff_getElem] at h
  rcases h with ⟨hcand, i, hi, heq, _⟩
  simp only [List.length_range, List.getElem_range] at hi heq; rw [heq] at hi
  rw [isBfsParentCand_def, Bool.and_eq_true, decide_eq_true_eq] at hcand
  exact ⟨hi, hcand.1, hcand.2⟩

private lemma bfsParentOf_root {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (x : Fin n) :
    bfsParentOf n (adjMaskOfSimpleGraph n G) x.1 x.1 = none := by
  rw [bfsParentOf_def, List.find?_eq_none]; intro u hu; rw [List.mem_range] at hu
  simp only [isBfsParentCand_def, Bool.and_eq_true, decide_eq_true_eq, not_and]
  intro _; rw [bfsDistMask_eq_dist hG x ⟨u, hu⟩, bfsDistMask_eq_dist hG x x, dist_self]; omega

private lemma bfsParentOf_some_of_ne {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) {x v : Fin n} (hv : v ≠ x) :
    ∃ u : Fin n, bfsParentOf n (adjMaskOfSimpleGraph n G) x.1 v.1 = some u.1 ∧
      G.Adj u v ∧ G.dist x u + 1 = G.dist x v := by
  let adj := adjMaskOfSimpleGraph n G
  have hex_cand : ∃ u₀ : Fin n, isBfsParentCand n adj x.1 v.1 u₀.1 = true := by
    obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist x v
    cases hrev : w.reverse with
    | nil =>
      have : w.length = 0 := by rw [← Walk.length_reverse, hrev, Walk.length_nil]
      exact (hv (Walk.eq_of_length_eq_zero this).symm).elim
    | @cons _ u₀ _ hadj q =>
      have hlen : q.length + 1 = G.dist x v := by
        have := congrArg Walk.length hrev; rw [Walk.length_reverse, hw, Walk.length_cons] at this
        exact this.symm
      have hle : G.dist x u₀ ≤ q.length := by simpa using G.dist_le q.reverse
      have htri : G.dist x v ≤ G.dist x u₀ + 1 :=
        (hG.dist_triangle (v := u₀)).trans_eq (by rw [dist_eq_one_iff_adj.mpr hadj.symm])
      refine ⟨u₀, ?_⟩
      rw [isBfsParentCand_def, Bool.and_eq_true, edgeMaskGet_adjMaskOfSimpleGraph,
        decide_eq_true_eq, decide_eq_true_eq, bfsDistMask_eq_dist hG x u₀,
        bfsDistMask_eq_dist hG x v]
      exact ⟨hadj.symm, by omega⟩
  obtain ⟨u₀, hu₀⟩ := hex_cand
  cases hres : bfsParentOf n adj x.1 v.1 with
  | none =>
    rw [bfsParentOf_def, List.find?_eq_none] at hres
    exact absurd hu₀ (hres u₀.1 (List.mem_range.mpr u₀.2))
  | some u =>
    obtain ⟨hu_lt, hedge, hdist_m⟩ := bfsParentOf_eq_some_spec hres
    have hadj : G.Adj ⟨u, hu_lt⟩ v := by
      have h1 : edgeMaskGet n (adjMaskOfSimpleGraph n G) (⟨u, hu_lt⟩ : Fin n).1 v.1 = true :=
        hedge
      rwa [edgeMaskGet_adjMaskOfSimpleGraph, decide_eq_true_eq] at h1
    have hdist : G.dist x ⟨u, hu_lt⟩ + 1 = G.dist x v := by
      rwa [bfsDistMask_eq_dist hG x ⟨u, hu_lt⟩, bfsDistMask_eq_dist hG x v] at hdist_m
    exact ⟨⟨u, hu_lt⟩, rfl, hadj, hdist⟩

/-- Computable BFS spanning tree rooted at `x : Fin n`, built from `bfsParentOf`. -/
def computableBfsTree (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) :
    SimpleGraph (Fin n) where
  Adj u v :=
    let adj := adjMaskOfSimpleGraph n G
    bfsParentOf n adj x.1 u.1 = some v.1 ∨ bfsParentOf n adj x.1 v.1 = some u.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by
    rcases h with h | h <;> · obtain ⟨_, _, hd⟩ := bfsParentOf_eq_some_spec h; omega⟩

lemma computableBfsTree_adj_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x u v : Fin n) :
    (computableBfsTree n G x).Adj u v ↔
      bfsParentOf n (adjMaskOfSimpleGraph n G) x.1 u.1 = some v.1 ∨
        bfsParentOf n (adjMaskOfSimpleGraph n G) x.1 v.1 = some u.1 := Iff.rfl

/-- Scoped decidability instance for `(computableBfsTree n G x).Adj`. -/
scoped instance instDecidableRelComputableBfsTreeAdj {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (x : Fin n) : DecidableRel (computableBfsTree n G x).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (bfsParentOf n (adjMaskOfSimpleGraph n G) x.1 u.1 = some v.1 ∨
      bfsParentOf n (adjMaskOfSimpleGraph n G) x.1 v.1 = some u.1))

private lemma adj_of_bfsParentOf_eq_some {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {x v : Fin n} {u : ℕ} (h : bfsParentOf n (adjMaskOfSimpleGraph n G) x.1 v.1 = some u) :
    ∃ hu : u < n, G.Adj ⟨u, hu⟩ v := by
  obtain ⟨hu, hedge, _⟩ := bfsParentOf_eq_some_spec h
  have hget : edgeMaskGet n (adjMaskOfSimpleGraph n G) (⟨u, hu⟩ : Fin n).1 v.1 = true := hedge
  rw [edgeMaskGet_adjMaskOfSimpleGraph, decide_eq_true_eq] at hget; exact ⟨hu, hget⟩

/-- Correctness of `computableBfsTree`: whenever `G : SimpleGraph (Fin n)` is connected,
`computableBfsTree n G x` is a BFS spanning tree of `G` rooted at `x`. -/
theorem computableBfsTree_isBfsTree {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) (x : Fin n) : IsBfsTree G x (computableBfsTree n G x) := by
  let T := computableBfsTree n G x; let adj := adjMaskOfSimpleGraph n G
  have hTG : T ≤ G := fun u v huv ↦ by
    rw [computableBfsTree_adj_iff] at huv
    rcases huv with h | h <;> [exact (adj_of_bfsParentOf_eq_some h).2.symm;
      exact (adj_of_bfsParentOf_eq_some h).2]
  have hparent_spec : ∀ {v : Fin n}, v ≠ x →
      ∃ u : Fin n, bfsParentOf n adj x.1 v.1 = some u.1 ∧
        T.Adj u v ∧ G.dist x u + 1 = G.dist x v := fun hv ↦ by
    obtain ⟨u, hpar, _, hdist⟩ := bfsParentOf_some_of_ne hG hv; exact ⟨u, hpar, Or.inr hpar, hdist⟩
  have hT_dist_diff : ∀ {u v : Fin n}, T.Adj u v →
      (G.dist x u + 1 = G.dist x v ∧ bfsParentOf n adj x.1 v.1 = some u.1 ∧ v ≠ x) ∨
      (G.dist x v + 1 = G.dist x u ∧ bfsParentOf n adj x.1 u.1 = some v.1 ∧ u ≠ x) := by
    intro u v huv; rw [computableBfsTree_adj_iff] at huv
    rcases huv with h | h
    · have hux : u ≠ x := fun hu ↦ by rw [hu, bfsParentOf_root G hG x] at h; cases h
      obtain ⟨p, hpar, _, hpdist⟩ := hparent_spec hux
      obtain rfl : p = v := Fin.ext (Option.some.inj (hpar.symm.trans h))
      exact Or.inr ⟨hpdist, h, hux⟩
    · have hvx : v ≠ x := fun hv ↦ by rw [hv, bfsParentOf_root G hG x] at h; cases h
      obtain ⟨p, hpar, _, hpdist⟩ := hparent_spec hvx
      obtain rfl : p = u := Fin.ext (Option.some.inj (hpar.symm.trans h))
      exact Or.inl ⟨hpdist, h, hvx⟩
  have hT_reach : ∀ k : ℕ, ∀ v : Fin n, G.dist x v = k →
      ∃ w : T.Walk x v, w.length = G.dist x v := by
    intro k; induction k with
    | zero =>
      intro v h0; obtain rfl : v = x := ((hG.dist_eq_zero_iff (u := x) (v := v)).mp h0).symm
      exact ⟨.nil, by simp⟩
    | succ k ih =>
      intro v hk; have hvx : v ≠ x := fun h ↦ by subst h; simp at hk
      obtain ⟨u, _, hTadj, hdist⟩ := hparent_spec hvx; obtain ⟨w, hwlen⟩ := ih u (by omega)
      exact ⟨w.concat hTadj, by rw [Walk.length_concat, hwlen, hdist]⟩
  have hT_conn : T.Connected := by
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨x⟩ }
    obtain ⟨w₁, _⟩ := hT_reach (G.dist x u) u rfl; obtain ⟨w₂, _⟩ := hT_reach (G.dist x v) v rfl
    exact w₁.reverse.reachable.trans w₂.reachable
  have hT_acyclic : T.IsAcyclic := by
    intro v c hc
    obtain ⟨m, hm_mem, hm_max⟩ := c.support.toFinset.exists_max_image (G.dist x)
      ⟨v, List.mem_toFinset.mpr (Walk.start_mem_support c)⟩
    have hmc : m ∈ c.support := List.mem_toFinset.mp hm_mem
    let c' := c.rotate m hmc; have hc' : c'.IsCycle := hc.rotate hmc
    cases hc'_w : c' with
    | nil => exact hc'.ne_nil hc'_w
    | @cons _ a _ h1 q =>
      rw [hc'_w] at hc'; rcases (Walk.cons_isCycle_iff q h1).mp hc' with ⟨hq, hnot⟩
      cases hqr : q.reverse with
      | nil => exact h1.ne rfl
      | @cons _ b _ h2 r =>
        have ham : a ∈ c.support := (Walk.mem_support_rotate_iff c m hmc).mp
          (by change a ∈ c'.support; rw [hc'_w]; simp)
        have hbm : b ∈ c.support := by
          have hb_q : b ∈ q.support := by
            have : b ∈ q.reverse.support := by rw [hqr]; simp
            simpa [Walk.support_reverse] using this
          refine (Walk.mem_support_rotate_iff c m hmc).mp ?_
          change b ∈ c'.support; rw [hc'_w, Walk.support_cons]; exact List.mem_cons_of_mem _ hb_q
        have hda := hm_max a (List.mem_toFinset.mpr ham)
        have hdb := hm_max b (List.mem_toFinset.mpr hbm)
        rcases hT_dist_diff h1 with ⟨_, _, _⟩ | ⟨_, h1eq, _⟩
        · omega
        · rcases hT_dist_diff h2.symm with ⟨_, h2eq, _⟩ | ⟨_, _, _⟩
          · obtain rfl : a = b := Fin.ext (Option.some.inj (h1eq.symm.trans h2eq))
            have hmem_q : s(m, a) ∈ q.edges := by
              have hmem_rev : s(a, m) ∈ q.reverse.edges := by rw [hqr]; simp
              rw [Walk.edges_reverse, List.mem_reverse] at hmem_rev
              simpa [Sym2.eq_swap] using hmem_rev
            exact hnot hmem_q
          · omega
  rw [isBfsTree_iff]; refine ⟨hTG, ⟨hT_conn, hT_acyclic⟩, fun v ↦ le_antisymm ?_ ?_⟩
  · obtain ⟨w, hw⟩ := hT_reach (G.dist x v) v rfl; exact (T.dist_le w).trans_eq hw
  · obtain ⟨w, hw⟩ := hT_conn.exists_walk_length_eq_dist x v
    exact (G.dist_le (w.mapLe hTG)).trans_eq (by simpa using hw)

/-- One parent-climb step from `(curr, mask)` along `bfsParentOf`. -/
def treeRootPathStep (n : ℕ) (adj : List Bool) (x : ℕ) (st : ℕ × List Bool) :
    ℕ × List Bool :=
  match bfsParentOf n adj x st.1 with
  | some u => (u, edgeMaskSetSym n st.2 st.1 u true) | none => st

lemma treeRootPathStep_def (n : ℕ) (adj : List Bool) (x : ℕ) (st : ℕ × List Bool) :
    treeRootPathStep n adj x st =
      match bfsParentOf n adj x st.1 with
      | some u => (u, edgeMaskSetSym n st.2 st.1 u true) | none => st := by rfl

lemma treeRootPathStep_eq_ite (n : ℕ) (adj : List Bool) (x : ℕ) (st : ℕ × List Bool) :
    treeRootPathStep n adj x st =
      let u := bfsParentIdx n adj x st.1
      if u < n then (u, edgeMaskSetSym n st.2 st.1 u true) else st := by
  rw [treeRootPathStep_def, bfsParentOf_eq_ite_bfsParentIdx]; dsimp only; split_ifs <;> rfl

/-- Bounded `k`-step parent-climb loop returning the accumulated root-path edge mask. -/
def treeRootPathAux (n : ℕ) (adj : List Bool) (x : ℕ) : ℕ → ℕ → List Bool → List Bool
  | 0, _, mask => mask
  | k + 1, curr, mask =>
    let st' := treeRootPathStep n adj x (curr, mask)
    treeRootPathAux n adj x k st'.1 st'.2

@[simp] lemma treeRootPathAux_zero (n : ℕ) (adj : List Bool) (x curr : ℕ) (mask : List Bool) :
    treeRootPathAux n adj x 0 curr mask = mask := by rfl

@[simp] lemma treeRootPathAux_succ (n : ℕ) (adj : List Bool) (x k curr : ℕ)
    (mask : List Bool) :
    treeRootPathAux n adj x (k + 1) curr mask =
      let st' := treeRootPathStep n adj x (curr, mask)
      treeRootPathAux n adj x k st'.1 st'.2 := by rfl

/-- Flat `n * n` edge mask of the unique tree path from root `x` to `v`. -/
def treeRootPathMask (n : ℕ) (adj : List Bool) (x v : ℕ) : List Bool :=
  if v < n then treeRootPathAux n adj x n v (emptyEdgeMask n) else emptyEdgeMask n

lemma treeRootPathMask_def (n : ℕ) (adj : List Bool) (x v : ℕ) :
    treeRootPathMask n adj x v =
      if v < n then treeRootPathAux n adj x n v (emptyEdgeMask n)
      else emptyEdgeMask n := by rfl

private lemma length_treeRootPathAux {n : ℕ} {adj : List Bool} {x k curr : ℕ}
    {mask : List Bool} (hm : mask.length = n * n) :
    (treeRootPathAux n adj x k curr mask).length = n * n := by
  induction k generalizing curr mask with
  | zero => exact hm
  | succ k ih =>
    rw [treeRootPathAux_succ, treeRootPathStep_def]
    cases bfsParentOf n adj x curr <;> exact ih (by simpa using hm)

@[simp] lemma length_treeRootPathMask (n : ℕ) (adj : List Bool) (x v : ℕ) :
    (treeRootPathMask n adj x v).length = n * n := by
  rw [treeRootPathMask_def]; split_ifs
  · exact length_treeRootPathAux (length_emptyEdgeMask n)
  · exact length_emptyEdgeMask n

private lemma isSymmIrreflMask_treeRootPathAux {n : ℕ} {adj : List Bool} {x k curr : ℕ}
    (hcurr : curr < n) {mask : List Bool} (hm : IsSymmIrreflMask n mask) :
    IsSymmIrreflMask n (treeRootPathAux n adj x k curr mask) := by
  induction k generalizing curr mask with
  | zero => exact hm
  | succ k ih =>
    rw [treeRootPathAux_succ, treeRootPathStep_def]
    cases hu : bfsParentOf n adj x curr with
    | none => exact ih hcurr hm
    | some u =>
      obtain ⟨hu_lt, _, hdist⟩ := bfsParentOf_eq_some_spec hu
      exact ih hu_lt (isSymmIrreflMask_edgeMaskSetSym hm hcurr hu_lt
        fun h ↦ by dsimp only at h; rw [h] at hdist; omega)

lemma isSymmIrreflMask_treeRootPathMask (n : ℕ) (adj : List Bool) (x v : ℕ) :
    IsSymmIrreflMask n (treeRootPathMask n adj x v) := by
  rw [treeRootPathMask_def]; split_ifs with hv
  · exact isSymmIrreflMask_treeRootPathAux hv (isSymmIrreflMask_emptyEdgeMask n)
  · exact isSymmIrreflMask_emptyEdgeMask n

private lemma edgeMaskToFinset_treeRootPathAux {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.Connected) (x : Fin n) :
    ∀ (k : ℕ) (v : Fin n) (mask : List Bool),
      IsSymmIrreflMask n mask → G.dist x v ≤ k →
      edgeMaskToFinset n (treeRootPathAux n (adjMaskOfSimpleGraph n G) x.1 k v.1 mask) =
        edgeMaskToFinset n mask ∪
          (((computableBfsTree_isBfsTree hG x).isTree.uniquePath x v).mapLe
            (computableBfsTree_isBfsTree hG x).le).edges.toFinset := by
  intro k; set hBfs := computableBfsTree_isBfsTree hG x
  set T := computableBfsTree n G x; set hT := hBfs.isTree; set hTG := hBfs.le
  induction k with
  | zero =>
    intro v mask _ hdist
    obtain rfl : v = x := ((hG.dist_eq_zero_iff (u := x) (v := v)).mp (by omega)).symm
    simp
  | succ k ih =>
    intro v mask hmask hdist
    rw [treeRootPathAux_succ, treeRootPathStep_def]
    by_cases hvx : v = x
    · subst hvx; rw [bfsParentOf_root G hG v, ih v mask hmask (by simp)]
    · obtain ⟨u, hpar, _, hdist_u⟩ := bfsParentOf_some_of_ne hG hvx; rw [hpar]
      have huv_ne : v ≠ u := fun h ↦ by subst h; omega
      have hT_adj : T.Adj u v := (computableBfsTree_adj_iff G x u v).mpr (Or.inr hpar)
      have hnot_mem : v ∉ (hT.uniquePath x u).support := fun hm ↦ by
        have h1 := (T.dist_le ((hT.uniquePath x u).takeUntil v hm)).trans
          ((hT.uniquePath x u).length_takeUntil_le_length hm)
        rw [hT.uniquePath_length_eq_dist, hBfs.dist_eq u, hBfs.dist_eq v] at h1; omega
      have hpath : ((hT.uniquePath x u).concat hT_adj).IsPath := by
        rw [Walk.isPath_def, Walk.support_concat, ← List.concat_eq_append, List.nodup_concat]
        exact ⟨hnot_mem, (hT.uniquePath_isPath x u).support_nodup⟩
      have hedges : ((hT.uniquePath x v).mapLe hTG).edges.toFinset =
          insert s(v, u) (((hT.uniquePath x u).mapLe hTG).edges.toFinset) := by
        rw [← hT.uniquePath_eq_of_isPath hpath]; ext e
        simp [Walk.edges_concat, List.concat_eq_append, Sym2.eq_swap]
      have hmask' := isSymmIrreflMask_edgeMaskSetSym hmask v.2 u.2 (fun h ↦ huv_ne (Fin.ext h))
      rw [ih u _ hmask' (by omega), edgeMaskToFinset_edgeMaskSetSym_true hmask huv_ne, hedges]
      ext e; simp only [Finset.mem_union, Finset.mem_insert]; tauto

theorem edgeMaskToFinset_treeRootPathMask {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.Connected) (x v : Fin n) :
    edgeMaskToFinset n (treeRootPathMask n (adjMaskOfSimpleGraph n G) x.1 v.1) =
      (((computableBfsTree_isBfsTree hG x).isTree.uniquePath x v).mapLe
        (computableBfsTree_isBfsTree hG x).le).edges.toFinset := by
  rw [treeRootPathMask_def, ite_eq_left_iff.mpr fun h ↦ (h v.2).elim,
    edgeMaskToFinset_treeRootPathAux hG x n v _ (isSymmIrreflMask_emptyEdgeMask n)
      (dist_lt_card_fin (hG x v)).le,
    edgeMaskToFinset_emptyEdgeMask, Finset.empty_union]

end ComputableBfs

end Papers.arxiv_0807_1620
