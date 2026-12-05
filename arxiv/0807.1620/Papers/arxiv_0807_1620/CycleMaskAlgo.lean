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

public import Papers.arxiv_0807_1620.BfsMasks

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.SymmDiff

/-!
# Simple-Cycle Mask Recognition and Candidate Cycle Enumeration

This module implements computable simple-cycle recognition and candidate cycle enumeration over
flat `n × n` Boolean masks for Ren and Cao (`arXiv:0807.1620`, Section 1):

1. **Simple-cycle recognition (`maskDeg`, `isSimpleCycleMask`)**: computable 2-regularity and
   active-component connectivity test proved equivalent to `G.IsSimpleCycleEdgeSet`
   (`isSimpleCycleMask_iff_isSimpleCycleEdgeSet`).
2. **Candidate families (`fundCycleMask`, `isChordTriple`, `computableC1Masks`,
   `computableC2Masks`, `computableCandidateMasks`)**: exact bijection between computable
   candidate masks and `candidateCycleSet G (computableBfsTree n G)`
   (`mem_candidateMasks_iff_mem_candidateCycleSet`, `simpleCycle_mem_candidateCycleSet_iff`), plus
   explicit polynomial size bounds (`#C_1 ≤ n^3`, `#C_2 ≤ n^6`, total `≤ n^3 + n^6`).

## Source correspondence

`main.tex` (`arXiv:0807.1620`, Section 1):
* Construction and polynomial-size enumeration of $\mathcal{C}_1$, $\mathcal{C}_2$, and
  $\mathcal{C} = \mathcal{C}_1 \cup \mathcal{C}_2$.
-/

public section

namespace Papers.arxiv_0807_1620

open SimpleGraph
open scoped symmDiff

/-! ### 3. Simple-Cycle Recognition on Flat Edge Masks -/

section SimpleCycleRecognition

/-- Degree of vertex `v` in an `n × n` flat edge mask `m`. -/
def maskDeg (n : ℕ) (m : List Bool) (v : ℕ) : ℕ :=
  ((List.range n).filter fun u ↦ edgeMaskGet n m v u).length
lemma maskDeg_def (n : ℕ) (m : List Bool) (v : ℕ) :
    maskDeg n m v = ((List.range n).filter fun u ↦ edgeMaskGet n m v u).length := by rfl

/-- Computable test checking whether `m` is an `n × n` symmetric irreflexive subgraph of `adj`
forming a single nonempty 2-regular connected cycle component. -/
def isSimpleCycleMask (n : ℕ) (adj m : List Bool) : Bool :=
  decide (m.length = n * n) &&
  ((List.range n).all fun i ↦ (List.range n).all fun j ↦
    !(edgeMaskGet n m i j) ||
      (decide (i ≠ j) && edgeMaskGet n m j i && edgeMaskGet n adj i j)) &&
  ((List.range n).any fun i ↦ (List.range n).any fun j ↦ edgeMaskGet n m i j) &&
  ((List.range n).all fun v ↦ decide (maskDeg n m v = 0) || decide (maskDeg n m v = 2)) &&
  ((List.range n).all fun u ↦ (List.range n).all fun v ↦
    !(decide (maskDeg n m u = 2) && decide (maskDeg n m v = 2)) ||
      (bfsDistLayers n m u n).getD v false)
lemma isSimpleCycleMask_def (n : ℕ) (adj m : List Bool) :
    isSimpleCycleMask n adj m =
      (decide (m.length = n * n) &&
      ((List.range n).all fun i ↦ (List.range n).all fun j ↦
        !(edgeMaskGet n m i j) ||
          (decide (i ≠ j) && edgeMaskGet n m j i && edgeMaskGet n adj i j)) &&
      ((List.range n).any fun i ↦ (List.range n).any fun j ↦ edgeMaskGet n m i j) &&
      ((List.range n).all fun v ↦ decide (maskDeg n m v = 0) || decide (maskDeg n m v = 2)) &&
      ((List.range n).all fun u ↦ (List.range n).all fun v ↦
        !(decide (maskDeg n m u = 2) && decide (maskDeg n m v = 2)) ||
          (bfsDistLayers n m u n).getD v false)) := by rfl

private lemma maskDeg_eq_degree {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {m : List Bool} (hadj : ∀ u v : Fin n, H.Adj u v ↔ edgeMaskGet n m u.1 v.1 = true)
    (v : Fin n) : maskDeg n m v.1 = H.degree v := by
  rw [maskDeg_def, ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    ← H.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u hu ↦
      ⟨u, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hu)).1⟩)
    (fun u hu ↦ (H.mem_neighborFinset v _).mpr ((hadj v _).mpr
      (List.mem_filter.mp (List.mem_toFinset.mp hu)).2))
    (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun w hw ↦ ⟨w.1, by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, w.2, true_and]
      exact (hadj v w).mp ((H.mem_neighborFinset v w).mp hw), rfl⟩)

private lemma degree_eq_card_filter_edgeFinset {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (v : Fin n) :
    H.degree v = (H.edgeFinset.filter fun e ↦ v ∈ e).card := by
  rw [← H.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ s(v, w))
    (fun w hw ↦ Finset.mem_filter.mpr
      ⟨mem_edgeFinset.mpr ((H.mem_neighborFinset v w).mp hw), Sym2.mem_mk_left v w⟩)
    (fun a ha b _ h ↦ (Sym2.eq_iff.mp h).elim (fun k ↦ k.2)
      (fun k ↦ (((H.mem_neighborFinset v a).mp ha).ne k.2.symm).elim))
    (fun e he ↦ by
      induction e using Sym2.ind with | _ a b =>
      simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff] at he
      rcases he.2 with rfl | rfl
      · exact ⟨b, (H.mem_neighborFinset v b).mpr he.1, rfl⟩
      · exact ⟨a, (H.mem_neighborFinset v a).mpr he.1.symm, Sym2.eq_swap⟩)

/-- Exact bridge between computable `isSimpleCycleMask` and `G.IsSimpleCycleEdgeSet`. -/
theorem isSimpleCycleMask_iff_isSimpleCycleEdgeSet {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (m : List Bool) :
    isSimpleCycleMask n (adjMaskOfSimpleGraph n G) m = true ↔
      G.IsSimpleCycleEdgeSet (edgeMaskToFinset n m) ∧
        m = finsetToEdgeMask n (edgeMaskToFinset n m) := by
  classical
  constructor
  · intro his
    simp only [isSimpleCycleMask_def, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq] at his
    rcases his with ⟨⟨⟨⟨hm_len, hm_sym⟩, hm_ne⟩, hm_deg⟩, hm_conn⟩
    have hm_sym_irrefl : IsSymmIrreflMask n m := by
      rw [isSymmIrreflMask_def]
      refine ⟨hm_len, fun i j hi hj h ↦ ?_⟩
      have h1 := hm_sym i hi j hj; rw [h] at h1
      rcases h1 with hfalse | ⟨⟨hne, hji⟩, _⟩ <;> [cases hfalse; exact ⟨hne, hji⟩]
    have hm_sub : ∀ i j : Fin n, edgeMaskGet n m i.1 j.1 = true → G.Adj i j := fun i j h ↦ by
      have h1 := hm_sym i.1 i.2 j.1 j.2; rw [h] at h1
      rcases h1 with hfalse | ⟨_, hadj⟩
      · cases hfalse
      · rwa [edgeMaskGet_adjMaskOfSimpleGraph, decide_eq_true_eq] at hadj
    let H : SimpleGraph (Fin n) :=
      SimpleGraph.fromEdgeSet (edgeMaskToFinset n m : Set (Sym2 (Fin n)))
    have hH_adj : ∀ u v : Fin n, H.Adj u v ↔ edgeMaskGet n m u.1 v.1 = true := fun u v ↦ by
      rw [fromEdgeSet_adj, Finset.mem_coe, mem_edgeMaskToFinset_iff hm_sym_irrefl]
      exact ⟨fun h ↦ h.1, fun h ↦
        ⟨h, fun heq ↦ (((isSymmIrreflMask_def n m).mp hm_sym_irrefl).2
          u.1 v.1 u.2 v.2 h).1 (congrArg Fin.val heq)⟩⟩
    have hHG : H ≤ G := fun u v huv ↦ hm_sub u v ((hH_adj u v).mp huv)
    have hH_deg : ∀ v : Fin n, maskDeg n m v.1 = H.degree v := maskDeg_eq_degree H hH_adj
    have hdeg_dich : ∀ v : Fin n, H.degree v = 0 ∨ H.degree v = 2 := fun v ↦ by
      rw [← hH_deg v]; exact hm_deg v.1 v.2
    let S : Set (Fin n) := {v : Fin n | H.degree v = 2}
    have hS_ne : Nonempty S := by
      rcases hm_ne with ⟨i, hi, j, hj, hij⟩
      have hpos : 0 < H.degree ⟨i, hi⟩ :=
        Finset.card_pos.mpr ⟨⟨j, hj⟩, (H.mem_neighborFinset _ _).mpr ((hH_adj _ _).mpr hij)⟩
      exact ⟨⟨⟨i, hi⟩, (hdeg_dich ⟨i, hi⟩).resolve_left (by omega)⟩⟩
    let K : SimpleGraph S := H.induce S
    have hK_deg : ∀ x : S, K.degree x = 2 := fun x ↦ by
      have hcard_eq : (K.neighborFinset x).card = (H.neighborFinset x.1).card :=
        Finset.card_bij (fun y _ ↦ y.1)
          (fun y hy ↦ (H.mem_neighborFinset _ _).mpr ((K.mem_neighborFinset _ _).mp hy))
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun w hw ↦ by
            have hwx := (H.mem_neighborFinset _ _).mp hw
            have hpos : 0 < H.degree w :=
              Finset.card_pos.mpr ⟨x.1, (H.mem_neighborFinset _ _).mpr hwx.symm⟩
            exact ⟨⟨w, (hdeg_dich w).resolve_left (by omega)⟩,
              (K.mem_neighborFinset _ _).mpr hwx, rfl⟩)
      rw [← K.card_neighborFinset_eq_degree, hcard_eq, H.card_neighborFinset_eq_degree]; exact x.2
    have hK_le : Nat.card S ≤ K.edgeSet.ncard := by
      have hsum := K.sum_degrees_eq_twice_card_edges
      have h2 : ∑ _x : S, K.degree _x = 2 * Fintype.card S := by
        rw [Finset.sum_congr rfl (fun x _ ↦ hK_deg x), Finset.sum_const, Finset.card_univ,
          smul_eq_mul, mul_comm]
      rw [h2, SimpleGraph.edgeFinset_card] at hsum
      have hns : Nat.card S = Fintype.card S := Nat.card_eq_fintype_card
      have hne : K.edgeSet.ncard = Fintype.card K.edgeSet := Nat.card_eq_fintype_card
      omega
    obtain ⟨x₀, cK, hcK⟩ := K.exists_isCycle_of_card_le hK_le
    let cH : H.Walk x₀.1 x₀.1 := cK.map (Embedding.induce S).toHom
    have hcH : cH.IsCycle := hcK.map Subtype.coe_injective
    let γH := SimpleCycle.ofWalk cH hcH
    have hstep_supp :
        ∀ w ∈ cH.support, ∀ z, H.Adj w z → z ∈ cH.support ∧ s(w, z) ∈ γH.edges := by
      intro w hw z hwz
      have hrot : ∃ e ∈ γH.edges, w ∈ e := by
        let cr := cH.rotate w hw; have hcr := hcH.rotate hw
        cases hcrw : cr with
        | nil => exact (hcr.ne_nil hcrw).elim
        | @cons _ b _ hadj _ =>
          have he : s(w, b) ∈ cr.edges := by rw [hcrw]; simp
          rw [(cH.rotate_edges w hw).mem_iff] at he; exact ⟨s(w, b), he, Sym2.mem_mk_left w b⟩
      have hw_deg2 : H.degree w = 2 := (hdeg_dich w).resolve_left (by
        have hpos : 0 < H.degree w := Finset.card_pos.mpr ⟨z, (H.mem_neighborFinset w z).mpr hwz⟩
        omega)
      have hsub_card : ((H.neighborFinset w).filter fun u ↦ s(w, u) ∈ γH.edges).card = 2 := by
        rw [← γH.card_edges_incident_of_mem hrot]
        refine Finset.card_bij (fun u _ ↦ s(w, u))
          (fun u hu ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, Sym2.mem_mk_left w u⟩)
          (fun a ha b _ h ↦ (Sym2.eq_iff.mp h).elim (fun k ↦ k.2)
            (fun k ↦ (((H.mem_neighborFinset w a).mp
              (Finset.mem_filter.mp ha).1).ne k.2.symm).elim))
          (fun e he ↦ by
            rw [Finset.mem_filter] at he; have heH : e ∈ H.edgeSet := γH.edges_subset_edgeSet he.1
            induction e using Sym2.ind with | _ a b =>
            rcases Sym2.mem_iff.mp he.2 with rfl | rfl
            · exact ⟨b, Finset.mem_filter.mpr ⟨(H.mem_neighborFinset w b).mpr heH, he.1⟩, rfl⟩
            · exact ⟨a, Finset.mem_filter.mpr
                ⟨(H.mem_neighborFinset w a).mpr heH.symm, Sym2.eq_swap ▸ he.1⟩, Sym2.eq_swap⟩)
      have hflt_eq : ((H.neighborFinset w).filter fun u ↦ s(w, u) ∈ γH.edges) =
          H.neighborFinset w := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [hsub_card, H.card_neighborFinset_eq_degree, hw_deg2])
      have hz_mem : z ∈ (H.neighborFinset w).filter fun u ↦ s(w, u) ∈ γH.edges := by
        rw [hflt_eq]; exact (H.mem_neighborFinset w z).mpr hwz
      have hedge : s(w, z) ∈ γH.edges := (Finset.mem_filter.mp hz_mem).2
      exact ⟨cH.snd_mem_support_of_mem_edges
        ((SimpleCycle.mem_edges_ofWalk_iff cH hcH _).mp hedge), hedge⟩
    have hwalk_supp : ∀ {u a : Fin n} (q : H.Walk u a), u ∈ cH.support → a ∈ cH.support := by
      intro u a q; induction q with
      | nil => exact id
      | @cons u v _ huv _ ih => exact fun hu ↦ ih (hstep_supp u hu v huv).1
    refine ⟨⟨x₀.1, cH.mapLe hHG, hcH.mapLe hHG, fun e ↦ ?_⟩,
      (finsetToEdgeMask_edgeMaskToFinset hm_sym_irrefl).symm⟩
    rw [Walk.edges_mapLe_eq_edges]; constructor
    · intro he; induction e using Sym2.ind with | _ a b =>
      have hab : H.Adj a b := (hH_adj a b).mpr ((mem_edgeMaskToFinset_iff hm_sym_irrefl a b).mp he)
      have ha_pos : 0 < H.degree a := Finset.card_pos.mpr ⟨b, (H.mem_neighborFinset a b).mpr hab⟩
      have ha2 : maskDeg n m a.1 = 2 := by
        rw [hH_deg a]; exact (hdeg_dich a).resolve_left (by omega)
      have hx2 : maskDeg n m x₀.1.1 = 2 := by rw [hH_deg x₀.1]; exact x₀.2
      have hreach_bool : (bfsDistLayers n m x₀.1.1 n).getD a.1 false = true := by
        have h1 := hm_conn x₀.1.1 x₀.1.2 a.1 a.2; rw [hx2, ha2] at h1; simpa using h1
      have hcongr : bfsDistLayers n m x₀.1.1 n =
          bfsDistLayers n (adjMaskOfSimpleGraph n H) x₀.1.1 n :=
        bfsDistLayers_congr (fun u v hu hv ↦ by
          rw [edgeMaskGet_adjMaskOfSimpleGraph H ⟨u, hu⟩ ⟨v, hv⟩, Bool.eq_iff_iff,
            decide_eq_true_eq]
          exact (hH_adj ⟨u, hu⟩ ⟨v, hv⟩).symm) x₀.1.1 n
      rw [hcongr, bfsDistLayers_getD_iff] at hreach_bool
      exact (SimpleCycle.mem_edges_ofWalk_iff cH hcH _).mp
        (hstep_supp a (hwalk_supp hreach_bool.1.some cH.start_mem_support) b hab).2
    · intro he; have heH : e ∈ H.edgeSet := cH.edges_subset_edgeSet he
      rw [edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe] at heH; exact heH.1
  · rintro ⟨⟨u₀, c, hc, hmem⟩, hm_eq⟩
    let s := edgeMaskToFinset n m
    have hm_len : m.length = n * n := hm_eq ▸ length_finsetToEdgeMask n s
    have hm_get : ∀ i j : Fin n, edgeMaskGet n m i.1 j.1 = decide (i ≠ j ∧ s(i, j) ∈ s) :=
      fun i j ↦ by rw [hm_eq, edgeMaskGet_finsetToEdgeMask]
    let H : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin n)))
    have hH_adj : ∀ u v : Fin n, H.Adj u v ↔ edgeMaskGet n m u.1 v.1 = true := fun u v ↦ by
      rw [fromEdgeSet_adj, Finset.mem_coe, hm_get u v, decide_eq_true_eq, and_comm]
    have hH_deg : ∀ v : Fin n, maskDeg n m v.1 = H.degree v := maskDeg_eq_degree H hH_adj
    have hdeg_s : ∀ v : Fin n, H.degree v = (s.filter fun e ↦ v ∈ e).card := fun v ↦ by
      rw [degree_eq_card_filter_edgeFinset]
      refine congrArg Finset.card (Finset.ext fun e ↦ ?_)
      simp only [H, Finset.mem_filter, mem_edgeFinset, edgeSet_fromEdgeSet, Set.mem_sdiff,
        Finset.mem_coe, Sym2.mem_diagSet]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦
        ⟨⟨h1, G.not_isDiag_of_mem_edgeSet (c.edges_subset_edgeSet ((hmem e).mp h1))⟩, h2⟩⟩
    have hm_sym_irrefl : IsSymmIrreflMask n m := by
      rw [isSymmIrreflMask_def]
      refine ⟨hm_len, fun i j hi hj h ↦ ?_⟩
      rw [hm_get ⟨i, hi⟩ ⟨j, hj⟩, decide_eq_true_eq] at h
      refine ⟨fun heq ↦ h.1 (Fin.ext heq), ?_⟩
      rw [hm_get ⟨j, hj⟩ ⟨i, hi⟩, decide_eq_true_eq, Sym2.eq_swap]
      exact ⟨fun heq ↦ h.1 heq.symm, h.2⟩
    have hm_ne : ∃ i < n, ∃ j < n, edgeMaskGet n m i j = true := by
      cases hc_w : c with
      | nil => exact (hc.ne_nil hc_w).elim
      | @cons _ v₁ _ hadj _ =>
        exact ⟨u₀.1, u₀.2, v₁.1, v₁.2, by
          rw [hm_get, decide_eq_true_eq]; exact ⟨hadj.ne, (hmem _).mpr (by rw [hc_w]; simp)⟩⟩
    have hdeg_val : ∀ v : Fin n, maskDeg n m v.1 = 0 ∨ maskDeg n m v.1 = 2 := fun v ↦ by
      rw [hH_deg v, hdeg_s v]
      by_cases hv : ∃ e ∈ s, v ∈ e
      · right; have heq : s = (SimpleCycle.ofWalk c hc).edges := by ext e; exact hmem e
        rw [heq]; exact (SimpleCycle.ofWalk c hc).card_edges_incident_of_mem (heq ▸ hv)
      · left; have : (s.filter fun e ↦ v ∈ e) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          exact fun he hve ↦ hv ⟨e, he, hve⟩
        rw [this, Finset.card_empty]
    have hsupp_of_deg2 : ∀ v : Fin n, maskDeg n m v.1 = 2 → v ∈ c.support := fun v hv ↦ by
      rw [hH_deg v, hdeg_s v] at hv
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (s.filter fun e ↦ v ∈ e).card)
      rw [Finset.mem_filter] at he; induction e using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp he.2 with rfl | rfl
      · exact c.fst_mem_support_of_mem_edges ((hmem _).mp he.1)
      · exact c.snd_mem_support_of_mem_edges ((hmem _).mp he.1)
    have hcH_reach : ∀ u v : Fin n, maskDeg n m u.1 = 2 → maskDeg n m v.1 = 2 →
        H.Reachable u v := fun u v hu hv ↦ by
      let p : G.Walk u v :=
        (c.takeUntil u (hsupp_of_deg2 u hu)).reverse.append (c.takeUntil v (hsupp_of_deg2 v hv))
      exact ⟨p.transfer H fun e he ↦ by
        have hec : e ∈ c.edges := by
          simp only [p, Walk.edges_append, Walk.edges_reverse, List.mem_append,
            List.mem_reverse] at he
          rcases he with h | h <;> exact c.edges_takeUntil_subset_edges _ h
        rw [edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
        exact ⟨(hmem e).mpr hec, G.not_isDiag_of_mem_edgeSet (c.edges_subset_edgeSet hec)⟩⟩
    simp only [isSimpleCycleMask_def, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    refine ⟨⟨⟨⟨hm_len, fun i hi j hj ↦ ?_⟩, hm_ne⟩, fun v hv ↦ hdeg_val ⟨v, hv⟩⟩,
      fun u hu v hv ↦ ?_⟩
    · cases hij : edgeMaskGet n m i j
      · exact Or.inl rfl
      · right; refine ⟨((isSymmIrreflMask_def n m).mp hm_sym_irrefl).2 i j hi hj hij, ?_⟩
        rw [hm_get ⟨i, hi⟩ ⟨j, hj⟩, decide_eq_true_eq] at hij
        change edgeMaskGet n (adjMaskOfSimpleGraph n G) (⟨i, hi⟩ : Fin n).1 (⟨j, hj⟩ : Fin n).1 =
          true
        rw [edgeMaskGet_adjMaskOfSimpleGraph, decide_eq_true_eq]
        exact c.edges_subset_edgeSet ((hmem _).mp hij.2)
    · by_cases h2 : maskDeg n m u = 2 ∧ maskDeg n m v = 2
      · right; let u' : Fin n := ⟨u, hu⟩; let v' : Fin n := ⟨v, hv⟩
        have hcongr : bfsDistLayers n m u'.1 n =
            bfsDistLayers n (adjMaskOfSimpleGraph n H) u'.1 n :=
          bfsDistLayers_congr (fun a b ha hb ↦ by
            rw [edgeMaskGet_adjMaskOfSimpleGraph H ⟨a, ha⟩ ⟨b, hb⟩, Bool.eq_iff_iff,
              decide_eq_true_eq]
            exact (hH_adj ⟨a, ha⟩ ⟨b, hb⟩).symm) u'.1 n
        have hr := hcH_reach u' v' h2.1 h2.2
        change (bfsDistLayers n m u'.1 n).getD v'.1 false = true
        rw [hcongr, bfsDistLayers_getD_iff]; exact ⟨hr, (dist_lt_card_fin hr).le⟩
      · left; exact Bool.and_eq_false_iff.mpr
          (by rw [decide_eq_false_iff_not, decide_eq_false_iff_not]; exact not_and_or.mp h2)

lemma length_pos_of_isSimpleCycleMask {n : ℕ} {adj m : List Bool}
    (h : isSimpleCycleMask n adj m = true) : 0 < m.length := by
  rw [isSimpleCycleMask_def, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h.1.1.2 with ⟨i, hi, _⟩
  rw [h.1.1.1.1]; exact Nat.mul_pos (Nat.pos_of_ne_zero fun h0 ↦ by
    simp [h0] at hi) (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hi)

end SimpleCycleRecognition

/-! ### 4a. Candidate Families $\mathcal{C}_1, \mathcal{C}_2$ and Polynomial Bounds -/

section CandidateMasks

/-- Flat `n * n` edge mask of the fundamental cycle `C(T_x, {a, b})` in the BFS tree at `x`. -/
def fundCycleMask (n : ℕ) (adj : List Bool) (x a b : ℕ) : List Bool :=
  xorMask (singleEdgeMask n a b)
    (xorMask (treeRootPathMask n adj x a) (treeRootPathMask n adj x b))
lemma fundCycleMask_def (n : ℕ) (adj : List Bool) (x a b : ℕ) :
    fundCycleMask n adj x a b =
      xorMask (singleEdgeMask n a b)
        (xorMask (treeRootPathMask n adj x a) (treeRootPathMask n adj x b)) := by rfl
@[simp] lemma length_fundCycleMask (n : ℕ) (adj : List Bool) (x a b : ℕ) :
    (fundCycleMask n adj x a b).length = n * n := by simp [fundCycleMask_def]

lemma isSymmIrreflMask_fundCycleMask {n : ℕ} (adj : List Bool) {x a b : ℕ}
    (ha : a < n) (hb : b < n) : IsSymmIrreflMask n (fundCycleMask n adj x a b) :=
  isSymmIrreflMask_xorMask (isSymmIrreflMask_singleEdgeMask ha hb)
    (isSymmIrreflMask_xorMask (isSymmIrreflMask_treeRootPathMask n adj x a)
      (isSymmIrreflMask_treeRootPathMask n adj x b))

theorem edgeMaskToFinset_fundCycleMask {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) (x a b : Fin n) (hc : (G.coTree (computableBfsTree n G x)).Adj a b) :
    edgeMaskToFinset n (fundCycleMask n (adjMaskOfSimpleGraph n G) x.1 a.1 b.1) =
      (fundamentalSimpleCycle G (computableBfsTree_isBfsTree hG x).le
        (computableBfsTree_isBfsTree hG x).isTree s(a, b)
        ((G.coTree _).mem_edgeSet.mpr hc)).edges := by
  rw [fundCycleMask_def,
    edgeMaskToFinset_xorMask (isSymmIrreflMask_singleEdgeMask a.2 b.2)
      (isSymmIrreflMask_xorMask (isSymmIrreflMask_treeRootPathMask _ _ _ _)
        (isSymmIrreflMask_treeRootPathMask _ _ _ _)),
    edgeMaskToFinset_xorMask (isSymmIrreflMask_treeRootPathMask _ _ _ _)
      (isSymmIrreflMask_treeRootPathMask _ _ _ _),
    edgeMaskToFinset_singleEdgeMask hc.ne, edgeMaskToFinset_treeRootPathMask hG x a,
    edgeMaskToFinset_treeRootPathMask hG x b, edges_fundamentalSimpleCycle_symmDiff _ _ x hc]

/-- Boolean check that `(x, a, b)` is an oriented chord `a < b` of `adj` outside the BFS tree
rooted at `x`. -/
def isChordTriple (n : ℕ) (adj : List Bool) (x a b : ℕ) : Bool :=
  decide (a < b) && edgeMaskGet n adj a b &&
    decide (bfsParentOf n adj x a ≠ some b) && decide (bfsParentOf n adj x b ≠ some a)
lemma isChordTriple_def (n : ℕ) (adj : List Bool) (x a b : ℕ) :
    isChordTriple n adj x a b =
      (decide (a < b) && edgeMaskGet n adj a b &&
        decide (bfsParentOf n adj x a ≠ some b) &&
        decide (bfsParentOf n adj x b ≠ some a)) := by rfl

lemma isChordTriple_eq_idx {n : ℕ} (adj : List Bool) (x : ℕ) {a b : ℕ}
    (ha : a < n) (hb : b < n) :
    isChordTriple n adj x a b =
      (decide (a < b) && edgeMaskGet n adj a b &&
        !(decide (bfsParentIdx n adj x a = b)) && !(decide (bfsParentIdx n adj x b = a))) := by
  rw [isChordTriple_def]; simp only [decide_not,
    bfsParentOf_eq_some_iff_bfsParentIdx_eq adj x a hb,
    bfsParentOf_eq_some_iff_bfsParentIdx_eq adj x b ha]

lemma isChordTriple_iff_coTree_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x a b : Fin n) :
    isChordTriple n (adjMaskOfSimpleGraph n G) x.1 a.1 b.1 = true ↔
      a.1 < b.1 ∧ (G.coTree (computableBfsTree n G x)).Adj a b := by
  rw [isChordTriple_def]
  simp only [Bool.and_eq_true, decide_eq_true_eq, edgeMaskGet_adjMaskOfSimpleGraph,
    coTree_adj, computableBfsTree_adj_iff, not_or]; tauto

/-- Number of `(x, a, b) ∈ [0..n)^3` root-chord triples (`= n ^ 3`). -/
def tripleCount (n : ℕ) : ℕ := n * n * n
lemma tripleCount_def (n : ℕ) : tripleCount n = n * n * n := by rfl
lemma tripleCount_eq_pow (n : ℕ) : tripleCount n = n ^ 3 := by rw [tripleCount_def]; ring

/-- Number of ordered pairs `(t₁, t₂)` of triple indices (`= n ^ 6`). -/
def pairCount (n : ℕ) : ℕ := tripleCount n * tripleCount n
lemma pairCount_def (n : ℕ) : pairCount n = tripleCount n * tripleCount n := by rfl
lemma pairCount_eq_pow (n : ℕ) : pairCount n = n ^ 6 := by
  rw [pairCount_def, tripleCount_eq_pow]; ring

/-- Total number of `C_1` and `C_2` candidate indices (`= n ^ 3 + n ^ 6`). -/
def totalCandCount (n : ℕ) : ℕ := tripleCount n + pairCount n
lemma totalCandCount_def (n : ℕ) : totalCandCount n = tripleCount n + pairCount n := by rfl
lemma totalCandCount_eq_pow (n : ℕ) : totalCandCount n = n ^ 3 + n ^ 6 := by
  rw [totalCandCount_def, tripleCount_eq_pow, pairCount_eq_pow]

/-- Decode root vertex `x` from triple index `idx ∈ [0..n^3)`. -/
def tripleX (n idx : ℕ) : ℕ := idx / (n * n)
lemma tripleX_def (n idx : ℕ) : tripleX n idx = idx / (n * n) := by rfl

/-- Decode first endpoint `a` from triple index `idx ∈ [0..n^3)`. -/
def tripleA (n idx : ℕ) : ℕ := (idx / n) % n
lemma tripleA_def (n idx : ℕ) : tripleA n idx = (idx / n) % n := by rfl

/-- Decode second endpoint `b` from triple index `idx ∈ [0..n^3)`. -/
def tripleB (n idx : ℕ) : ℕ := idx % n
lemma tripleB_def (n idx : ℕ) : tripleB n idx = idx % n := by rfl

private lemma pos_of_lt_tripleCount {n t : ℕ} (ht : t < tripleCount n) : 0 < n :=
  Nat.pos_of_ne_zero fun h0 ↦ by simp [h0, tripleCount_def] at ht

lemma tripleX_lt {n t : ℕ} (ht : t < tripleCount n) : tripleX n t < n := by
  have hn := pos_of_lt_tripleCount ht
  rw [tripleX_def, Nat.div_lt_iff_lt_mul (Nat.mul_pos hn hn)]; rwa [← mul_assoc, ← tripleCount_def]

lemma tripleA_lt {n t : ℕ} (ht : t < tripleCount n) : tripleA n t < n :=
  Nat.mod_lt _ (pos_of_lt_tripleCount ht)

lemma tripleB_lt {n t : ℕ} (ht : t < tripleCount n) : tripleB n t < n :=
  Nat.mod_lt _ (pos_of_lt_tripleCount ht)

lemma tripleIdx_spec {n : ℕ} (x a b : Fin n) :
    let t := (x.1 * n + a.1) * n + b.1
    t < tripleCount n ∧ tripleX n t = x.1 ∧ tripleA n t = a.1 ∧ tripleB n t = b.1 := by
  intro t
  have hlt : t < tripleCount n := by
    rw [tripleCount_def]; exact rowMajor_rect_lt (rowMajor_lt x.2 a.2) b.2
  have hdiv : t / n = x.1 * n + a.1 := rowMajor_div b.2
  refine ⟨hlt, ?_, ?_, rowMajor_mod b.2⟩
  · rw [tripleX_def, ← Nat.div_div_eq_div_mul, hdiv, rowMajor_div a.2]
  · rw [tripleA_def, hdiv, rowMajor_mod a.2]

/-- Boolean check that triple index `t` encodes a valid BFS chord triple. -/
def isValidTriple (n : ℕ) (adj : List Bool) (t : ℕ) : Bool :=
  isChordTriple n adj (tripleX n t) (tripleA n t) (tripleB n t)
lemma isValidTriple_def (n : ℕ) (adj : List Bool) (t : ℕ) :
    isValidTriple n adj t =
      isChordTriple n adj (tripleX n t) (tripleA n t) (tripleB n t) := by rfl

/-- Fundamental-cycle `n × n` edge mask associated with triple index `t`. -/
def candMaskOfTriple (n : ℕ) (adj : List Bool) (t : ℕ) : List Bool :=
  fundCycleMask n adj (tripleX n t) (tripleA n t) (tripleB n t)
lemma candMaskOfTriple_def (n : ℕ) (adj : List Bool) (t : ℕ) :
    candMaskOfTriple n adj t =
      fundCycleMask n adj (tripleX n t) (tripleA n t) (tripleB n t) := by rfl
@[simp] lemma length_candMaskOfTriple (n : ℕ) (adj : List Bool) (t : ℕ) :
    (candMaskOfTriple n adj t).length = n * n := by simp [candMaskOfTriple_def]

/-- Candidate `n × n` edge mask at index `c ∈ [0..n^3 + n^6)`. -/
def candidateMaskAt (n : ℕ) (adj : List Bool) (c : ℕ) : List Bool :=
  if c < tripleCount n then candMaskOfTriple n adj c
  else let p := c - tripleCount n
    xorMask (candMaskOfTriple n adj (p / tripleCount n))
      (candMaskOfTriple n adj (p % tripleCount n))
lemma candidateMaskAt_def (n : ℕ) (adj : List Bool) (c : ℕ) :
    candidateMaskAt n adj c =
      if c < tripleCount n then candMaskOfTriple n adj c
      else let p := c - tripleCount n
        xorMask (candMaskOfTriple n adj (p / tripleCount n))
          (candMaskOfTriple n adj (p % tripleCount n)) := by rfl
@[simp] lemma length_candidateMaskAt (n : ℕ) (adj : List Bool) (c : ℕ) :
    (candidateMaskAt n adj c).length = n * n := by
  rw [candidateMaskAt_def]; split_ifs <;> simp

/-- Validity check for candidate index `c ∈ [0..n^3 + n^6)`: underlying chord triple(s) are
valid and the resulting mask represents a simple cycle of `adj`. -/
def isValidCandIdx (n : ℕ) (adj : List Bool) (c : ℕ) : Bool :=
  (if c < tripleCount n then isValidTriple n adj c
    else let p := c - tripleCount n
      isValidTriple n adj (p / tripleCount n) && isValidTriple n adj (p % tripleCount n)) &&
  isSimpleCycleMask n adj (candidateMaskAt n adj c)
lemma isValidCandIdx_def (n : ℕ) (adj : List Bool) (c : ℕ) :
    isValidCandIdx n adj c =
      ((if c < tripleCount n then isValidTriple n adj c
        else let p := c - tripleCount n
          isValidTriple n adj (p / tripleCount n) &&
          isValidTriple n adj (p % tripleCount n)) &&
       isSimpleCycleMask n adj (candidateMaskAt n adj c)) := by rfl

/-- Computable list of valid `n × n` edge masks in $\mathcal{C}_1$. -/
def computableC1Masks (n : ℕ) (adj : List Bool) : List (List Bool) :=
  ((List.range (tripleCount n)).filter fun t ↦
    isValidTriple n adj t && isSimpleCycleMask n adj (candMaskOfTriple n adj t)).map
    (candMaskOfTriple n adj)
lemma computableC1Masks_def (n : ℕ) (adj : List Bool) :
    computableC1Masks n adj =
      ((List.range (tripleCount n)).filter fun t ↦
        isValidTriple n adj t && isSimpleCycleMask n adj (candMaskOfTriple n adj t)).map
        (candMaskOfTriple n adj) := by rfl

/-- Computable list of valid `n × n` edge masks in $\mathcal{C}_2$. -/
def computableC2Masks (n : ℕ) (adj : List Bool) : List (List Bool) :=
  ((List.range (pairCount n)).filter fun p ↦
    let t₁ := p / tripleCount n; let t₂ := p % tripleCount n
    isValidTriple n adj t₁ && isValidTriple n adj t₂ &&
      isSimpleCycleMask n adj
        (xorMask (candMaskOfTriple n adj t₁) (candMaskOfTriple n adj t₂))).map fun p ↦
    xorMask (candMaskOfTriple n adj (p / tripleCount n))
      (candMaskOfTriple n adj (p % tripleCount n))
lemma computableC2Masks_def (n : ℕ) (adj : List Bool) :
    computableC2Masks n adj =
      ((List.range (pairCount n)).filter fun p ↦
        let t₁ := p / tripleCount n; let t₂ := p % tripleCount n
        isValidTriple n adj t₁ && isValidTriple n adj t₂ &&
          isSimpleCycleMask n adj
            (xorMask (candMaskOfTriple n adj t₁) (candMaskOfTriple n adj t₂))).map fun p ↦
        xorMask (candMaskOfTriple n adj (p / tripleCount n))
          (candMaskOfTriple n adj (p % tripleCount n)) := by rfl

/-- Computable candidate mask list $\mathcal{C}_1 \cup \mathcal{C}_2$. -/
def computableCandidateMasks (n : ℕ) (adj : List Bool) : List (List Bool) :=
  computableC1Masks n adj ++ computableC2Masks n adj
lemma computableCandidateMasks_def (n : ℕ) (adj : List Bool) :
    computableCandidateMasks n adj = computableC1Masks n adj ++ computableC2Masks n adj := by rfl

lemma mem_computableCandidateMasks_iff (n : ℕ) (adj m : List Bool) :
    m ∈ computableCandidateMasks n adj ↔
      ∃ c < totalCandCount n, isValidCandIdx n adj c = true ∧ candidateMaskAt n adj c = m := by
  rw [computableCandidateMasks_def, computableC1Masks_def, computableC2Masks_def, List.mem_append,
    List.mem_map, List.mem_map]
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨p, hp, rfl⟩)
    · simp only [List.mem_filter, List.mem_range, Bool.and_eq_true] at ht
      exact ⟨t, lt_of_lt_of_le ht.1 (by rw [totalCandCount_def]; omega),
        by simp [isValidCandIdx_def, candidateMaskAt_def, ht.1, ht.2],
        by simp [candidateMaskAt_def, ht.1]⟩
    · simp only [List.mem_filter, List.mem_range, Bool.and_eq_true] at hp
      exact ⟨tripleCount n + p, by rw [totalCandCount_def]; omega,
        by simp [isValidCandIdx_def, candidateMaskAt_def, hp.2], by simp [candidateMaskAt_def]⟩
  · rintro ⟨c, hc, hval, rfl⟩; by_cases hlt : c < tripleCount n
    · left; refine ⟨c, ?_, by simp [candidateMaskAt_def, hlt]⟩
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, hlt, true_and]
      simpa [isValidCandIdx_def, candidateMaskAt_def, hlt] using hval
    · right; have hp_lt : c - tripleCount n < pairCount n := by rw [totalCandCount_def] at hc; omega
      refine ⟨c - tripleCount n, ?_, by simp [candidateMaskAt_def, hlt]⟩
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, hp_lt, true_and]
      simp only [isValidCandIdx_def, candidateMaskAt_def, hlt, ↓reduceIte, Bool.and_eq_true] at hval
      exact ⟨⟨hval.1.1, hval.1.2⟩, hval.2⟩

private lemma isSymmIrreflMask_candMaskOfTriple {n : ℕ} (adj : List Bool) {t : ℕ}
    (ht : t < tripleCount n) : IsSymmIrreflMask n (candMaskOfTriple n adj t) :=
  isSymmIrreflMask_fundCycleMask adj (tripleA_lt ht) (tripleB_lt ht)

private lemma validTriple_to_fundamental {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) {t : ℕ} (ht : t < tripleCount n)
    (hval : isValidTriple n (adjMaskOfSimpleGraph n G) t = true) :
    ∃ γ ∈ fundamentalCycleSet G (computableBfsTree n G),
      edgeMaskToFinset n (candMaskOfTriple n (adjMaskOfSimpleGraph n G) t) = γ.edges ∧
      candMaskOfTriple n (adjMaskOfSimpleGraph n G) t = finsetToEdgeMask n γ.edges := by
  let x : Fin n := ⟨tripleX n t, tripleX_lt ht⟩
  let a : Fin n := ⟨tripleA n t, tripleA_lt ht⟩; let b : Fin n := ⟨tripleB n t, tripleB_lt ht⟩
  rw [isValidTriple_def] at hval
  change isChordTriple n (adjMaskOfSimpleGraph n G) x.1 a.1 b.1 = true at hval
  rw [isChordTriple_iff_coTree_adj] at hval
  let hBfs := computableBfsTree_isBfsTree hG x
  let γ := fundamentalSimpleCycle G hBfs.le hBfs.isTree s(a, b)
    ((G.coTree _).mem_edgeSet.mpr hval.2)
  have hfin := edgeMaskToFinset_fundCycleMask hG x a b hval.2
  refine ⟨γ, (mem_fundamentalCycleSet_iff G (computableBfsTree n G) _).mpr
    ⟨x, hBfs.le, hBfs.isTree, s(a, b), (G.coTree _).mem_edgeSet.mpr hval.2, rfl⟩, hfin, ?_⟩
  rw [← hfin, candMaskOfTriple_def,
    finsetToEdgeMask_edgeMaskToFinset (isSymmIrreflMask_fundCycleMask _ a.2 b.2)]

private lemma fundamental_to_validTriple {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) {γ : SimpleCycle G}
    (hγ : γ ∈ fundamentalCycleSet G (computableBfsTree n G)) :
    ∃ t < tripleCount n,
      isValidTriple n (adjMaskOfSimpleGraph n G) t = true ∧
      isSimpleCycleMask n (adjMaskOfSimpleGraph n G)
        (candMaskOfTriple n (adjMaskOfSimpleGraph n G) t) = true ∧
      candMaskOfTriple n (adjMaskOfSimpleGraph n G) t = finsetToEdgeMask n γ.edges := by
  rw [mem_fundamentalCycleSet_iff] at hγ
  rcases hγ with ⟨x, hxle, hxtree, e, he, rfl⟩
  induction e using Sym2.ind with | _ u v =>
  have hco_uv : (G.coTree (computableBfsTree n G x)).Adj u v := he
  obtain ⟨a, b, hab_lt, he_eq, hco_ab⟩ :
      ∃ a b : Fin n, a.1 < b.1 ∧ s(a, b) = s(u, v) ∧
        (G.coTree (computableBfsTree n G x)).Adj a b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hco_uv.ne) with h | h
    · exact ⟨u, v, h, rfl, hco_uv⟩
    · exact ⟨v, u, h, Sym2.eq_swap, hco_uv.symm⟩
  let t := (x.1 * n + a.1) * n + b.1; obtain ⟨ht, hx, ha, hb⟩ := tripleIdx_spec x a b
  have hval : isValidTriple n (adjMaskOfSimpleGraph n G) t = true := by
    rw [isValidTriple_def, hx, ha, hb, isChordTriple_iff_coTree_adj]; exact ⟨hab_lt, hco_ab⟩
  have he_edges :
      (fundamentalSimpleCycle G (computableBfsTree_isBfsTree hG x).le
        (computableBfsTree_isBfsTree hG x).isTree s(a, b)
        ((G.coTree _).mem_edgeSet.mpr hco_ab)).edges =
      (fundamentalSimpleCycle G hxle hxtree s(u, v) he).edges := by
    ext e'
    rw [mem_edges_fundamentalSimpleCycle_mk_iff _ _ hco_ab,
      mem_edges_fundamentalSimpleCycle_mk_iff _ _ hco_uv]
    rcases Sym2.eq_iff.mp he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [Sym2.eq_swap, ← hxtree.uniquePath_reverse, Walk.edges_reverse, List.mem_reverse]
  have hm_eq : candMaskOfTriple n (adjMaskOfSimpleGraph n G) t =
      finsetToEdgeMask n (fundamentalSimpleCycle G hxle hxtree s(u, v) he).edges := by
    have hcand : candMaskOfTriple n (adjMaskOfSimpleGraph n G) t =
        fundCycleMask n (adjMaskOfSimpleGraph n G) x.1 a.1 b.1 := by
      rw [candMaskOfTriple_def, hx, ha, hb]
    have h1 := edgeMaskToFinset_fundCycleMask hG x a b hco_ab
    rw [← hcand] at h1
    rw [← he_edges, ← h1,
      finsetToEdgeMask_edgeMaskToFinset (isSymmIrreflMask_candMaskOfTriple _ ht)]
  refine ⟨t, ht, hval, ?_, hm_eq⟩
  rw [isSimpleCycleMask_iff_isSimpleCycleEdgeSet, hm_eq,
    edgeMaskToFinset_finsetToEdgeMask _
      (fun _ he' ↦ (fundamentalSimpleCycle G hxle hxtree s(u, v) he).not_isDiag_of_mem_edges he')]
  exact ⟨(fundamentalSimpleCycle G hxle hxtree s(u, v) he).isSimpleCycleEdgeSet, rfl⟩

theorem mem_candidateMasks_iff_mem_candidateCycleSet {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.Connected) (m : List Bool) :
    m ∈ computableCandidateMasks n (adjMaskOfSimpleGraph n G) ↔
      ∃ γ ∈ candidateCycleSet G (computableBfsTree n G), m = finsetToEdgeMask n γ.edges := by
  rw [mem_computableCandidateMasks_iff]; constructor
  · rintro ⟨c, hc, hval, rfl⟩
    have his : isSimpleCycleMask n (adjMaskOfSimpleGraph n G)
        (candidateMaskAt n (adjMaskOfSimpleGraph n G) c) = true := by
      rw [isValidCandIdx_def, Bool.and_eq_true] at hval; exact hval.2
    obtain ⟨hcyc, hm_eq⟩ := (isSimpleCycleMask_iff_isSimpleCycleEdgeSet G _).mp his
    let γ : SimpleCycle G :=
      ⟨edgeMaskToFinset n (candidateMaskAt n (adjMaskOfSimpleGraph n G) c), hcyc⟩
    refine ⟨γ, ?_, hm_eq⟩
    by_cases hlt : c < tripleCount n
    · have ht : isValidTriple n (adjMaskOfSimpleGraph n G) c = true := by
        simp only [isValidCandIdx_def, hlt, ↓reduceIte, Bool.and_eq_true] at hval
        exact hval.1
      obtain ⟨γ₁, hγ₁, hfin, _⟩ := validTriple_to_fundamental hG hlt ht
      have hsub : candidateMaskAt n (adjMaskOfSimpleGraph n G) c =
          candMaskOfTriple n (adjMaskOfSimpleGraph n G) c := by simp [candidateMaskAt_def, hlt]
      have heq : γ = γ₁ := SimpleCycle.ext (by simp [γ, hsub, hfin])
      exact mem_candidateCycleSet_of_mem_fundamentalCycleSet (heq ▸ hγ₁)
    · have hp_lt : c - tripleCount n < pairCount n := by rw [totalCandCount_def] at hc; omega
      have htc_pos : 0 < tripleCount n :=
        Nat.pos_of_ne_zero fun h0 ↦ by simp [pairCount_def, h0] at hp_lt
      let p := c - tripleCount n
      have ht₁ : p / tripleCount n < tripleCount n := by
        rw [Nat.div_lt_iff_lt_mul htc_pos]; rwa [← pairCount_def]
      have ht₂ : p % tripleCount n < tripleCount n := Nat.mod_lt p htc_pos
      have hv12 : isValidTriple n (adjMaskOfSimpleGraph n G) (p / tripleCount n) = true ∧
          isValidTriple n (adjMaskOfSimpleGraph n G) (p % tripleCount n) = true := by
        simp only [isValidCandIdx_def, hlt, ↓reduceIte, Bool.and_eq_true] at hval; exact hval.1
      obtain ⟨γ₁, hγ₁, hf1, _⟩ := validTriple_to_fundamental hG ht₁ hv12.1
      obtain ⟨γ₂, hγ₂, hf2, _⟩ := validTriple_to_fundamental hG ht₂ hv12.2
      refine mem_candidateCycleSet_of_mem_twoCycleXorSet
        ((mem_twoCycleXorSet_iff G (computableBfsTree n G) _).mpr ⟨γ₁, hγ₁, γ₂, hγ₂, ?_⟩)
      have hsub : candidateMaskAt n (adjMaskOfSimpleGraph n G) c =
          xorMask (candMaskOfTriple n (adjMaskOfSimpleGraph n G) (p / tripleCount n))
            (candMaskOfTriple n (adjMaskOfSimpleGraph n G) (p % tripleCount n)) := by
        simp [candidateMaskAt_def, hlt, p]
      change edgeMaskToFinset n (candidateMaskAt n (adjMaskOfSimpleGraph n G) c) =
        γ₁.edges ∆ γ₂.edges
      rw [hsub, edgeMaskToFinset_xorMask (isSymmIrreflMask_candMaskOfTriple _ ht₁)
        (isSymmIrreflMask_candMaskOfTriple _ ht₂), hf1, hf2]
  · rintro ⟨γ, hγ, rfl⟩
    rw [mem_candidateCycleSet_iff] at hγ
    rcases hγ with hγ | hγ
    · obtain ⟨t, ht, hval, his, hm⟩ := fundamental_to_validTriple hG hγ
      exact ⟨t, lt_of_lt_of_le ht (by rw [totalCandCount_def]; omega),
        by simp [isValidCandIdx_def, candidateMaskAt_def, ht, hval, his],
        by simp [candidateMaskAt_def, ht, hm]⟩
    · rw [mem_twoCycleXorSet_iff] at hγ; rcases hγ with ⟨γ₁, hγ₁, γ₂, hγ₂, hxor⟩
      obtain ⟨t₁, ht₁, hv₁, _, hm₁⟩ := fundamental_to_validTriple hG hγ₁
      obtain ⟨t₂, ht₂, hv₂, _, hm₂⟩ := fundamental_to_validTriple hG hγ₂
      let p := t₁ * tripleCount n + t₂; let c := tripleCount n + p
      have hp_lt : p < pairCount n := by rw [pairCount_def]; exact rowMajor_lt ht₁ ht₂
      have hp_div : p / tripleCount n = t₁ := rowMajor_div ht₂
      have hp_mod : p % tripleCount n = t₂ := rowMajor_mod ht₂
      have hm_xor : xorMask (candMaskOfTriple n (adjMaskOfSimpleGraph n G) t₁)
          (candMaskOfTriple n (adjMaskOfSimpleGraph n G) t₂) = finsetToEdgeMask n γ.edges := by
        have hx1 := isSymmIrreflMask_candMaskOfTriple (adjMaskOfSimpleGraph n G) ht₁
        have hx2 := isSymmIrreflMask_candMaskOfTriple (adjMaskOfSimpleGraph n G) ht₂
        have hfin : edgeMaskToFinset n (xorMask (candMaskOfTriple n (adjMaskOfSimpleGraph n G) t₁)
            (candMaskOfTriple n (adjMaskOfSimpleGraph n G) t₂)) = γ.edges := by
          rw [edgeMaskToFinset_xorMask hx1 hx2, hm₁, hm₂,
            edgeMaskToFinset_finsetToEdgeMask _ (fun _ he ↦ γ₁.not_isDiag_of_mem_edges he),
            edgeMaskToFinset_finsetToEdgeMask _ (fun _ he ↦ γ₂.not_isDiag_of_mem_edges he), hxor]
        rw [← hfin, finsetToEdgeMask_edgeMaskToFinset (isSymmIrreflMask_xorMask hx1 hx2)]
      have his : isSimpleCycleMask n (adjMaskOfSimpleGraph n G)
          (finsetToEdgeMask n γ.edges) = true := by
        rw [isSimpleCycleMask_iff_isSimpleCycleEdgeSet,
          edgeMaskToFinset_finsetToEdgeMask _ (fun _ he ↦ γ.not_isDiag_of_mem_edges he)]
        exact ⟨γ.isSimpleCycleEdgeSet, rfl⟩
      exact ⟨c, by rw [totalCandCount_def]; omega,
        by simp [isValidCandIdx_def, candidateMaskAt_def, c, p,
          show ¬ (tripleCount n + p < tripleCount n) by omega,
          show tripleCount n + p - tripleCount n = p by omega, hp_div, hp_mod, hv₁, hv₂,
          hm_xor, his],
        by simp [candidateMaskAt_def, c, p, show ¬ (tripleCount n + p < tripleCount n) by omega,
          hp_div, hp_mod, hm_xor]⟩

theorem simpleCycle_mem_candidateCycleSet_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.Connected) (γ : SimpleCycle G) :
    γ ∈ candidateCycleSet G (computableBfsTree n G) ↔
      finsetToEdgeMask n γ.edges ∈ computableCandidateMasks n (adjMaskOfSimpleGraph n G) := by
  rw [mem_candidateMasks_iff_mem_candidateCycleSet hG]; constructor
  · exact fun h ↦ ⟨γ, h, rfl⟩
  · rintro ⟨γ', hγ', heq⟩
    have hedges : γ.edges = γ'.edges := by
      have h1 := congrArg (edgeMaskToFinset n) heq
      rwa [edgeMaskToFinset_finsetToEdgeMask _ (fun _ he ↦ γ.not_isDiag_of_mem_edges he),
        edgeMaskToFinset_finsetToEdgeMask _ (fun _ he ↦ γ'.not_isDiag_of_mem_edges he)] at h1
    exact (SimpleCycle.ext hedges) ▸ hγ'

/-- Explicit polynomial upper bounds on candidate triple/pair/union sizes: `#triples = n^3`,
`#C_1 ≤ n^3`, `#C_2 ≤ n^6`, and `|C_1 ∪ C_2| ≤ n^3 + n^6`. -/
theorem candidateMasks_poly_bounds (n : ℕ) (adj : List Bool) :
    tripleCount n = n ^ 3 ∧
    (computableC1Masks n adj).length ≤ n ^ 3 ∧
    (computableC2Masks n adj).length ≤ n ^ 6 ∧
    (computableCandidateMasks n adj).length ≤ n ^ 3 + n ^ 6 := by
  have hc1 : (computableC1Masks n adj).length ≤ n ^ 3 := by
    rw [computableC1Masks_def, List.length_map, ← tripleCount_eq_pow]
    exact (List.length_filter_le _ _).trans_eq List.length_range
  have hc2 : (computableC2Masks n adj).length ≤ n ^ 6 := by
    rw [computableC2Masks_def, List.length_map, ← pairCount_eq_pow]
    exact (List.length_filter_le _ _).trans_eq List.length_range
  refine ⟨tripleCount_eq_pow n, hc1, hc2, ?_⟩
  rw [computableCandidateMasks_def, List.length_append]; exact Nat.add_le_add hc1 hc2

end CandidateMasks

end Papers.arxiv_0807_1620
