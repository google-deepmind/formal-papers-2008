module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Wu, Yue-Jin Tan, Hong-Zhong Deng, Yong
   Li, Bin Liu, Xin Lv, "Spectral Measure of Robustness in Complex Networks", arXiv:0802.2564
   (v1), https://arxiv.org/abs/0802.2564. Original paper copyright (c) 2008 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.EstradaIndex
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.SimpleGraph.Energy
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Closed Walks, Redundancy Sum, and Natural Connectivity

This module formalizes the foundational definitions and spectral identities from
Wu, Tan, Deng, Li, Liu, and Lv, *"Spectral Measure of Robustness in Complex Networks"*
(`arXiv:0802.2564v1`, Eqs. (1)–(3)), on top of `SimpleGraph.estradaIndex`,
`SimpleGraph.adjEigenvalues`, and `TauCeti.Analysis.Matrix.Spectrum`, under standard Lean axioms.

## Main declarations

- **Closed walk counts (Eq. (1))**: `closedWalkCount`, `closedWalkCount_def`,
  `closedWalkCount_eq_sum_fintypeCard`, `closedWalkCount_eq_sum_ncard`,
  `closedWalkCount_eq_trace_adjMatrix_nat`, `closedWalkCount_eq_trace_adjMatrix_real`,
  `closedWalkCount_zero`, `closedWalkCount_one`, `closedWalkCount_isEmpty`,
  `closedWalkCount_eq_sum_adjMatrix_prod`, `closedWalkCount_eq_sum_adjEigenvalues_pow`,
  `closedWalkCount_two_eq_sum_degrees`, `closedWalkCount_two_eq_two_mul_card_edgeFinset`,
  `Iso.closedWalkCount_eq`.
- **Redundancy sum (Eq. (2))**: `redundancyIndex`, `redundancyIndex_def`,
  `redundancyIndex_eq_estradaIndex`, `redundancyIndex_nonneg`, `redundancyIndex_pos`,
  `redundancyIndex_isEmpty`, `redundancyIndex_pos_iff`, `redundancyIndex_bot`,
  `hasSum_closedWalkCount_div_factorial`, `redundancyIndex_eq_tsum_closedWalkCount`,
  `hasSum_sum_adjEigenvalues_pow_div_factorial`, `redundancyIndex_eq_sum_exp_adjEigenvalues`,
  `tsum_closedWalkCount_eq_sum_exp_adjEigenvalues`, `Iso.redundancyIndex_eq`.
- **Natural connectivity (Eq. (3))**: `naturalConnectivity`, `naturalConnectivity_def`,
  `naturalConnectivity_eq_log_estradaIndex`,
  `naturalConnectivity_eq_log_sum_exp_adjEigenvalues`,
  `naturalConnectivity_eq_log_tsum_closedWalkCount`, `naturalConnectivity_isEmpty`,
  `naturalConnectivity_bot`, `exp_naturalConnectivity`, `exp_naturalConnectivity_mul_card`,
  `naturalConnectivity_lt_iff_redundancyIndex_lt`,
  `naturalConnectivity_le_iff_redundancyIndex_le`, `Iso.naturalConnectivity_eq`.
-/

public section

namespace Papers.arxiv_0802_2564

/-! ### 1. Closed Walk Counts and Eq. (1) -/

section ClosedWalks

private def walkTuple {V : Type*} (u v : V) {m : ℕ} (g : Fin m → V) : Fin (m + 2) → V :=
  fun i ↦
    if h0 : i.1 = 0 then u
    else if hm : i.1 = m + 1 then v
    else g ⟨i.1 - 1, have := i.isLt; by omega⟩

private lemma walkTuple_zero {V : Type*} (u v : V) {m : ℕ} (g : Fin m → V) :
    walkTuple u v g 0 = u := by
  simp [walkTuple]

private lemma walkTuple_last {V : Type*} (u v : V) {m : ℕ} (g : Fin m → V) :
    walkTuple u v g (Fin.last (m + 1)) = v := by
  simp [walkTuple]

private lemma walkTuple_snoc_castSucc {V : Type*} (u v w : V) {m : ℕ} (g : Fin m → V)
    (l : Fin (m + 1)) :
    walkTuple u v (Fin.snoc g w) l.castSucc.castSucc = walkTuple u w g l.castSucc := by
  simp only [walkTuple, Fin.val_castSucc]
  by_cases hl0 : l.1 = 0
  · simp [hl0]
  · have h1 : l.1 ≠ m + 2 := by have := l.isLt; omega
    have h2 : l.1 ≠ m + 1 := by have := l.isLt; omega
    have hlt : l.1 - 1 < m := by have := l.isLt; omega
    simp only [hl0, ↓reduceDIte, h1, h2]
    have hs := Fin.snoc_castSucc (α := fun _ ↦ V) w g ⟨l.1 - 1, hlt⟩
    simpa [Fin.castSucc_mk] using hs

private lemma walkTuple_snoc_succ {V : Type*} (u v w : V) {m : ℕ} (g : Fin m → V)
    (l : Fin (m + 1)) :
    walkTuple u v (Fin.snoc g w) l.castSucc.succ = walkTuple u w g l.succ := by
  simp only [walkTuple, Fin.val_succ, Fin.val_castSucc]
  have hne0 : l.1 + 1 ≠ 0 := by omega
  have hne2 : l.1 + 1 ≠ m + 2 := by have := l.isLt; omega
  simp only [hne0, ↓reduceDIte, hne2]
  by_cases hlm : l.1 = m
  · have hm1 : l.1 + 1 = m + 1 := by omega
    simp only [hm1, ↓reduceDIte]
    change Fin.snoc (α := fun _ ↦ V) g w (Fin.last m) = w
    exact Fin.snoc_last (α := fun _ ↦ V) w g
  · have hne1 : l.1 + 1 ≠ m + 1 := by omega
    have hlt : l.1 < m := by have := l.isLt; omega
    simp only [hne1, ↓reduceDIte]
    have hs := Fin.snoc_castSucc (α := fun _ ↦ V) w g ⟨l.1, hlt⟩
    simpa [Fin.castSucc_mk] using hs

private lemma walkTuple_snoc_last_castSucc {V : Type*} (u v w : V) {m : ℕ} (g : Fin m → V) :
    walkTuple u v (Fin.snoc g w) (Fin.last (m + 1)).castSucc = w := by
  simp only [walkTuple, Fin.val_castSucc, Fin.val_last]
  have hne0 : m + 1 ≠ 0 := by omega
  have hne2 : m + 1 ≠ m + 2 := by omega
  simp only [hne0, ↓reduceDIte, hne2]
  simpa [Fin.last] using Fin.snoc_last (α := fun _ ↦ V) w g

private def finSnocEquiv {V : Type*} (m : ℕ) : (Fin m → V) × V ≃ (Fin (m + 1) → V) where
  toFun x := Fin.snoc x.1 x.2
  invFun h := (Fin.init h, h (Fin.last m))
  left_inv x :=
    Prod.ext (Fin.init_snoc (α := fun _ ↦ V) x.2 x.1) (Fin.snoc_last (α := fun _ ↦ V) x.2 x.1)
  right_inv h := Fin.snoc_init_self h

private def finConsEquiv {V : Type*} (m : ℕ) : V × (Fin m → V) ≃ (Fin (m + 1) → V) where
  toFun x := Fin.cons x.1 x.2
  invFun h := (h 0, Fin.tail h)
  left_inv x :=
    Prod.ext (Fin.cons_zero (α := fun _ ↦ V) x.1 x.2) (Fin.tail_cons (α := fun _ ↦ V) x.1 x.2)
  right_inv h := Fin.cons_self_tail h

private lemma matrix_pow_succ_apply {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]
    (A : Matrix V V R) (m : ℕ) (u v : V) :
    (A ^ (m + 1)) u v =
      ∑ g : Fin m → V,
        ∏ j : Fin (m + 1), A (walkTuple u v g j.castSucc) (walkTuple u v g j.succ) := by
  induction m generalizing v with
  | zero =>
    rw [pow_one, Fintype.sum_unique, Fin.prod_univ_one]
    simp [walkTuple]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    calc
      ∑ w : V, (A ^ (m + 1)) u w * A w v
          = ∑ w : V, (∑ g : Fin m → V,
              ∏ l : Fin (m + 1), A (walkTuple u w g l.castSucc) (walkTuple u w g l.succ)) *
              A w v := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [ih w]
      _ = ∑ w : V, ∑ g : Fin m → V,
            (∏ l : Fin (m + 1), A (walkTuple u w g l.castSucc) (walkTuple u w g l.succ)) *
              A w v := by
            refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_mul _ _ _
      _ = ∑ x : (Fin m → V) × V,
            (∏ l : Fin (m + 1),
              A (walkTuple u x.2 x.1 l.castSucc) (walkTuple u x.2 x.1 l.succ)) *
              A x.2 v :=
            (Fintype.sum_prod_type_right fun x : (Fin m → V) × V ↦
              (∏ l : Fin (m + 1),
                A (walkTuple u x.2 x.1 l.castSucc) (walkTuple u x.2 x.1 l.succ)) *
                A x.2 v).symm
      _ = ∑ h : Fin (m + 1) → V,
            ∏ j : Fin (m + 2), A (walkTuple u v h j.castSucc) (walkTuple u v h j.succ) := by
            refine Fintype.sum_equiv (finSnocEquiv m) _ _ fun ⟨g, w⟩ ↦ ?_
            dsimp only [finSnocEquiv, Equiv.coe_fn_mk]
            conv_rhs => rw [Fin.prod_univ_castSucc]
            congr 1
            · refine Finset.prod_congr rfl fun l _ ↦ ?_
              rw [walkTuple_snoc_castSucc, walkTuple_snoc_succ]
            · rw [walkTuple_snoc_last_castSucc]
              have hlast : walkTuple u v (Fin.snoc g w) (Fin.last (m + 1)).succ = v := by
                simpa [Fin.succ_last] using walkTuple_last u v (Fin.snoc g w)
              rw [hlast]

private lemma trace_matrix_pow_succ {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]
    (A : Matrix V V R) (m : ℕ) :
    (A ^ (m + 1)).trace =
      ∑ f : Fin (m + 1) → V,
        ∏ i : Fin (m + 1), A (f i) (f ⟨(i.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩) := by
  rw [Matrix.trace]
  calc
    ∑ u : V, (A ^ (m + 1)) u u
        = ∑ u : V, ∑ g : Fin m → V,
            ∏ i : Fin (m + 1), A (walkTuple u u g i.castSucc) (walkTuple u u g i.succ) := by
          refine Finset.sum_congr rfl fun u _ ↦ matrix_pow_succ_apply A m u u
    _ = ∑ x : V × (Fin m → V),
          ∏ i : Fin (m + 1),
            A (walkTuple x.1 x.1 x.2 i.castSucc) (walkTuple x.1 x.1 x.2 i.succ) :=
          (Fintype.sum_prod_type fun x : V × (Fin m → V) ↦
            ∏ i : Fin (m + 1),
              A (walkTuple x.1 x.1 x.2 i.castSucc) (walkTuple x.1 x.1 x.2 i.succ)).symm
    _ = ∑ f : Fin (m + 1) → V,
          ∏ i : Fin (m + 1),
            A (f i) (f ⟨(i.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩) := by
          refine Fintype.sum_equiv (finConsEquiv m) _ _ fun ⟨u, g⟩ ↦ ?_
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have h1 : walkTuple u u g i.castSucc = Fin.cons (α := fun _ ↦ V) u g i := by
            by_cases hi0 : i.1 = 0
            · have hi : i = 0 := Fin.ext hi0
              subst hi
              simp [walkTuple_zero]
            · have hnem : i.1 ≠ m + 1 := by have := i.isLt; omega
              have hmk : i = Fin.succ ⟨i.1 - 1, by have := i.isLt; omega⟩ :=
                Fin.ext (by simp; omega)
              simp only [walkTuple, Fin.val_castSucc, hi0, ↓reduceDIte, hnem]
              conv_rhs => rw [hmk, Fin.cons_succ]
          have h2 :
              walkTuple u u g i.succ =
                Fin.cons (α := fun _ ↦ V) u g
                  ⟨(i.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ := by
            simp only [walkTuple, Fin.val_succ]
            have hne0 : i.1 + 1 ≠ 0 := by omega
            simp only [hne0, ↓reduceDIte]
            by_cases him : i.1 = m
            · have hm1 : i.1 + 1 = m + 1 := by omega
              simp [hm1]
            · have hnem : i.1 + 1 ≠ m + 1 := by omega
              have hlt : i.1 + 1 < m + 1 := by have := i.isLt; omega
              have hmod : (i.1 + 1) % (m + 1) = i.1 + 1 := Nat.mod_eq_of_lt hlt
              simp only [hnem, ↓reduceDIte, hmod]
              have hmk : (⟨i.1 + 1, hlt⟩ : Fin (m + 1)) = Fin.succ ⟨i.1, by omega⟩ := rfl
              rw [hmk, Fin.cons_succ]
              simp
          dsimp only [finConsEquiv, Equiv.coe_fn_mk]
          rw [h1, h2]

variable {V : Type*} [Fintype V]

/-- Total number `n_k(G)` of closed walks of length `k` in a finite simple graph `G`, summed over
all starting vertices `u : V`. -/
noncomputable def closedWalkCount (G : SimpleGraph V) (k : ℕ) : ℕ :=
  ∑ u : V, Nat.card {p : G.Walk u u | p.length = k}

/-- Definitional expansion of `closedWalkCount`. -/
theorem closedWalkCount_def (G : SimpleGraph V) (k : ℕ) :
    closedWalkCount G k = ∑ u : V, Nat.card {p : G.Walk u u | p.length = k} := by
  rfl

/-- Express `closedWalkCount G k` using `Fintype.card`. -/
theorem closedWalkCount_eq_sum_fintypeCard [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    closedWalkCount G k = ∑ u : V, Fintype.card {p : G.Walk u u | p.length = k} := by
  rw [closedWalkCount_def]
  refine Finset.sum_congr rfl fun u _ ↦ Nat.card_eq_fintype_card

/-- Express `closedWalkCount G k` using `Set.ncard`. -/
theorem closedWalkCount_eq_sum_ncard (G : SimpleGraph V) (k : ℕ) :
    closedWalkCount G k = ∑ u : V, {p : G.Walk u u | p.length = k}.ncard := by
  rw [closedWalkCount_def]
  refine Finset.sum_congr rfl fun u _ ↦ (Set.ncard_ofPred fun p : G.Walk u u ↦ p.length = k).symm

/-- **Eq. (1)** (combinatorial trace over `ℕ`): `closedWalkCount G k = tr(A(G)^k)`. -/
theorem closedWalkCount_eq_trace_adjMatrix_nat [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    closedWalkCount G k = ((G.adjMatrix ℕ) ^ k).trace := by
  rw [closedWalkCount_eq_sum_fintypeCard, Matrix.trace]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact (G.adjMatrix_pow_apply_eq_card_walk (α := ℕ) k u u).symm

/-- **Eq. (1)** (real trace): `(closedWalkCount G k : ℝ) = tr(A(G)^k)`. -/
theorem closedWalkCount_eq_trace_adjMatrix_real [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    (closedWalkCount G k : ℝ) = ((G.adjMatrix ℝ) ^ k).trace := by
  rw [closedWalkCount_eq_sum_fintypeCard, Matrix.trace, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact (G.adjMatrix_pow_apply_eq_card_walk (α := ℝ) k u u).symm

/-- The number of closed walks of length `0` in `G` equals `#V`. -/
@[simp]
theorem closedWalkCount_zero (G : SimpleGraph V) :
    closedWalkCount G 0 = Fintype.card V := by
  classical
  rw [closedWalkCount_eq_trace_adjMatrix_nat, pow_zero, Matrix.trace_one, Nat.cast_id]

/-- A simple graph has no closed walks of length `1`. -/
@[simp]
theorem closedWalkCount_one (G : SimpleGraph V) :
    closedWalkCount G 1 = 0 := by
  classical
  rw [closedWalkCount_eq_trace_adjMatrix_nat, pow_one, G.trace_adjMatrix ℕ]

/-- On an empty vertex type, every closed walk count is `0`. -/
@[simp]
theorem closedWalkCount_isEmpty [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    closedWalkCount G k = 0 := by
  rw [closedWalkCount_def]
  simp

/-- **Eq. (1)** (entrywise product expansion for `k ≥ 1`):
`n_k(G) = ∑_{i₁,...,i_k} a_{i₁ i₂} a_{i₂ i₃} ⋯ a_{i_k i₁}`. -/
theorem closedWalkCount_eq_sum_adjMatrix_prod (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    (closedWalkCount G k : ℝ) =
      ∑ f : Fin k → V,
        ∏ i : Fin k, G.adjMatrix ℝ (f i) (f ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [closedWalkCount_eq_trace_adjMatrix_real, trace_matrix_pow_succ]

/-- **Eq. (1)** (spectral moment identity): `n_k(G) = ∑ i, λ_i(G)^k`. -/
theorem closedWalkCount_eq_sum_adjEigenvalues_pow [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    (closedWalkCount G k : ℝ) = ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ k := by
  rw [closedWalkCount_eq_trace_adjMatrix_real]
  have htr : ((G.adjMatrix ℝ) ^ k).trace =
      ∑ v : V, G.isHermitian_adjMatrix_real.eigenvalues v ^ k := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      G.isHermitian_adjMatrix_real.trace_pow_eq_sum_eigenvalues_pow k
  rw [htr]
  refine (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) _ _
    fun i ↦ ?_).symm
  rw [G.adjEigenvalues_def, G.isHermitian_adjMatrix_real.eigenvalues_apply_equivOfCardEq]

/-- Closed walks of length `2` count the sum of vertex degrees: `n_2(G) = ∑ v, deg_G(v)`. -/
theorem closedWalkCount_two_eq_sum_degrees (G : SimpleGraph V) [DecidableRel G.Adj] :
    closedWalkCount G 2 = ∑ v : V, G.degree v := by
  classical
  rw [closedWalkCount_eq_trace_adjMatrix_nat, G.trace_adjMatrix_sq_eq_sum_degrees ℕ]
  simp

/-- Closed walks of length `2` count twice the number of edges: `n_2(G) = 2 * #E(G)`. -/
theorem closedWalkCount_two_eq_two_mul_card_edgeFinset (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    closedWalkCount G 2 = 2 * G.edgeFinset.card := by
  rw [closedWalkCount_two_eq_sum_degrees, G.sum_degrees_eq_twice_card_edges]

/-- Graph isomorphisms preserve closed walk counts of every length. -/
theorem Iso.closedWalkCount_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) :
    closedWalkCount G k = closedWalkCount H k := by
  classical
  rw [closedWalkCount_eq_trace_adjMatrix_nat, closedWalkCount_eq_trace_adjMatrix_nat]
  have hpow : (G.adjMatrix ℕ ^ k).reindex e e = H.adjMatrix ℕ ^ k := by
    have hm := map_pow (Matrix.reindexAlgEquiv ℕ ℕ (e : V ≃ W)) (G.adjMatrix ℕ) k
    rw [Matrix.coe_reindexAlgEquiv] at hm
    rw [hm, e.reindex_adjMatrix ℕ]
  rw [← hpow, Matrix.trace, Matrix.trace]
  exact (Equiv.sum_comp (e : V ≃ W).symm fun v ↦ (G.adjMatrix ℕ ^ k) v v).symm

end ClosedWalks

/-! ### 2. Redundancy Sum `S(G)` and Eq. (2) -/

section RedundancyIndex

variable {V : Type*} [Fintype V]

/-- The **redundancy of alternative paths** `S(G) = ∑_{k=0}^∞ n_k(G) / k! = EE(G)` of a finite
simple graph `G`, coinciding with `SimpleGraph.estradaIndex` independently of a `DecidableRel`
instance. -/
noncomputable def redundancyIndex (G : SimpleGraph V) : ℝ :=
  let _ := Classical.decRel G.Adj
  G.estradaIndex

/-- Definitional expansion of `redundancyIndex`. -/
theorem redundancyIndex_def (G : SimpleGraph V) :
    redundancyIndex G = let _ := Classical.decRel G.Adj; G.estradaIndex := by
  rfl

/-- Under any `[DecidableRel G.Adj]` instance, `redundancyIndex G` equals `G.estradaIndex`. -/
@[simp]
theorem redundancyIndex_eq_estradaIndex (G : SimpleGraph V) [DecidableRel G.Adj] :
    redundancyIndex G = G.estradaIndex :=
  SimpleGraph.estradaIndex_congr _ _

/-- The redundancy sum `redundancyIndex G` is nonnegative for every finite simple graph `G`. -/
theorem redundancyIndex_nonneg (G : SimpleGraph V) : 0 ≤ redundancyIndex G := by
  classical
  rw [redundancyIndex_eq_estradaIndex]
  exact G.estradaIndex_nonneg

/-- On a nonempty finite vertex type, `redundancyIndex G` is strictly positive. -/
theorem redundancyIndex_pos [Nonempty V] (G : SimpleGraph V) : 0 < redundancyIndex G := by
  classical
  rw [redundancyIndex_eq_estradaIndex]
  exact G.estradaIndex_pos

/-- On an empty vertex type, `redundancyIndex G = 0`. -/
@[simp]
theorem redundancyIndex_isEmpty [IsEmpty V] (G : SimpleGraph V) : redundancyIndex G = 0 := by
  classical
  rw [redundancyIndex_eq_estradaIndex, G.estradaIndex_isEmpty]

/-- The redundancy sum `redundancyIndex G` is strictly positive if and only if `V` is nonempty. -/
@[simp]
theorem redundancyIndex_pos_iff (G : SimpleGraph V) : 0 < redundancyIndex G ↔ Nonempty V := by
  classical
  rw [redundancyIndex_eq_estradaIndex, G.estradaIndex_pos_iff]

/-- The redundancy sum of the edgeless graph `⊥` equals `Fintype.card V`. -/
theorem redundancyIndex_bot : redundancyIndex (⊥ : SimpleGraph V) = Fintype.card V := by
  classical
  rw [redundancyIndex_eq_estradaIndex, SimpleGraph.estradaIndex_bot]

/-- The factorial-weighted closed walk series `∑_{k=0}^∞ n_k(G) / k!` converges to
`redundancyIndex G`. -/
theorem hasSum_closedWalkCount_div_factorial (G : SimpleGraph V) :
    HasSum (fun k : ℕ ↦ (closedWalkCount G k : ℝ) / (k.factorial : ℝ)) (redundancyIndex G) := by
  classical
  rw [redundancyIndex_eq_estradaIndex]
  simpa only [div_eq_inv_mul, closedWalkCount_eq_trace_adjMatrix_real] using
    G.estradaIndex_hasSum_trace_pow

/-- `redundancyIndex G` equals the `tsum` `∑' k, n_k(G) / k!`. -/
theorem redundancyIndex_eq_tsum_closedWalkCount (G : SimpleGraph V) :
    redundancyIndex G = ∑' k : ℕ, (closedWalkCount G k : ℝ) / (k.factorial : ℝ) :=
  (hasSum_closedWalkCount_div_factorial G).tsum_eq.symm

/-- **Eq. (2)** (eigenvalue series interchange): `∑_{k=0}^∞ ∑_i λ_i^k / k! = ∑_i e^{λ_i}`. -/
theorem hasSum_sum_adjEigenvalues_pow_div_factorial [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    HasSum
      (fun k : ℕ ↦ ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ k / (k.factorial : ℝ))
      (∑ i : Fin (Fintype.card V), Real.exp (G.adjEigenvalues i)) := by
  refine hasSum_sum fun i _ ↦ ?_
  have hexp :
      HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * (G.adjEigenvalues i) ^ k)
        (Real.exp (G.adjEigenvalues i)) := by
    simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (G.adjEigenvalues i)
  simpa only [div_eq_mul_inv, mul_comm] using hexp

/-- **Eq. (2)**: `redundancyIndex G = ∑ i, exp(λ_i(G))`. -/
theorem redundancyIndex_eq_sum_exp_adjEigenvalues [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    redundancyIndex G = ∑ i : Fin (Fintype.card V), Real.exp (G.adjEigenvalues i) := by
  rw [redundancyIndex_eq_estradaIndex, G.estradaIndex_eq_sum_exp_adjEigenvalues]

/-- **Eq. (2)** (`tsum` form): `∑' k, n_k(G) / k! = ∑ i, exp(λ_i(G))`. -/
theorem tsum_closedWalkCount_eq_sum_exp_adjEigenvalues [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑' k : ℕ, (closedWalkCount G k : ℝ) / (k.factorial : ℝ)) =
      ∑ i : Fin (Fintype.card V), Real.exp (G.adjEigenvalues i) := by
  rw [← redundancyIndex_eq_tsum_closedWalkCount, redundancyIndex_eq_sum_exp_adjEigenvalues]

/-- Graph isomorphisms preserve the redundancy sum `redundancyIndex`. -/
theorem Iso.redundancyIndex_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    redundancyIndex G = redundancyIndex H := by
  classical
  rw [redundancyIndex_eq_estradaIndex, redundancyIndex_eq_estradaIndex]
  exact e.estradaIndex_eq

end RedundancyIndex

/-! ### 3. Natural Connectivity `λ̄(G)` and Eq. (3) -/

section NaturalConnectivity

variable {V : Type*} [Fintype V]

/-- The **natural connectivity** (natural eigenvalue) of a finite simple graph `G`:
`λ̄(G) = ln(S(G) / |V|)`. (On an empty vertex type, division by `0` and `Real.log 0` totalize
to `0`.) -/
noncomputable def naturalConnectivity (G : SimpleGraph V) : ℝ :=
  Real.log (redundancyIndex G / (Fintype.card V : ℝ))

/-- Definitional expansion of `naturalConnectivity`. -/
theorem naturalConnectivity_def (G : SimpleGraph V) :
    naturalConnectivity G = Real.log (redundancyIndex G / (Fintype.card V : ℝ)) := by
  rfl

/-- Express `naturalConnectivity G` in terms of `SimpleGraph.estradaIndex`. -/
theorem naturalConnectivity_eq_log_estradaIndex (G : SimpleGraph V) [DecidableRel G.Adj] :
    naturalConnectivity G = Real.log (G.estradaIndex / (Fintype.card V : ℝ)) := by
  rw [naturalConnectivity_def, redundancyIndex_eq_estradaIndex]

/-- **Eq. (3)**: `naturalConnectivity G = ln((∑ i, exp(λ_i(G))) / |V|)`. -/
theorem naturalConnectivity_eq_log_sum_exp_adjEigenvalues [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    naturalConnectivity G =
      Real.log ((∑ i : Fin (Fintype.card V), Real.exp (G.adjEigenvalues i)) /
        (Fintype.card V : ℝ)) := by
  rw [naturalConnectivity_def, redundancyIndex_eq_sum_exp_adjEigenvalues]

/-- Express `naturalConnectivity G` via the closed-walk factorial series `∑' k, n_k(G) / k!`. -/
theorem naturalConnectivity_eq_log_tsum_closedWalkCount (G : SimpleGraph V) :
    naturalConnectivity G =
      Real.log ((∑' k : ℕ, (closedWalkCount G k : ℝ) / (k.factorial : ℝ)) /
        (Fintype.card V : ℝ)) := by
  rw [naturalConnectivity_def, redundancyIndex_eq_tsum_closedWalkCount]

/-- On an empty vertex type, `naturalConnectivity G = 0`
(by Lean's totalized `Real.log 0 = 0`). -/
@[simp]
theorem naturalConnectivity_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    naturalConnectivity G = 0 := by
  rw [naturalConnectivity_def, redundancyIndex_isEmpty, zero_div, Real.log_zero]

/-- The natural connectivity of the edgeless graph `⊥` is `0`. -/
@[simp]
theorem naturalConnectivity_bot : naturalConnectivity (⊥ : SimpleGraph V) = 0 := by
  rw [naturalConnectivity_def, redundancyIndex_bot]
  by_cases hV : (Fintype.card V : ℝ) = 0
  · simp [hV]
  · rw [div_self hV, Real.log_one]

/-- Exponential recovery of the normalized redundancy sum: `exp(λ̄(G)) = S(G) / |V|`. -/
theorem exp_naturalConnectivity [Nonempty V] (G : SimpleGraph V) :
    Real.exp (naturalConnectivity G) = redundancyIndex G / (Fintype.card V : ℝ) := by
  rw [naturalConnectivity_def, Real.exp_log]
  exact div_pos (redundancyIndex_pos G) (Nat.cast_pos.mpr Fintype.card_pos)

/-- Exponential recovery of the redundancy sum: `exp(λ̄(G)) * |V| = S(G)`. -/
theorem exp_naturalConnectivity_mul_card [Nonempty V] (G : SimpleGraph V) :
    Real.exp (naturalConnectivity G) * (Fintype.card V : ℝ) = redundancyIndex G := by
  rw [exp_naturalConnectivity, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- On a nonempty finite vertex type, `λ̄(G) < λ̄(H) ↔ S(G) < S(H)`. -/
theorem naturalConnectivity_lt_iff_redundancyIndex_lt [Nonempty V] (G H : SimpleGraph V) :
    naturalConnectivity G < naturalConnectivity H ↔ redundancyIndex G < redundancyIndex H := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [naturalConnectivity_def, naturalConnectivity_def,
    Real.log_lt_log_iff (div_pos (redundancyIndex_pos G) hcard)
      (div_pos (redundancyIndex_pos H) hcard),
    div_lt_div_iff_of_pos_right hcard]

/-- On a nonempty finite vertex type, `λ̄(G) ≤ λ̄(H) ↔ S(G) ≤ S(H)`. -/
theorem naturalConnectivity_le_iff_redundancyIndex_le [Nonempty V] (G H : SimpleGraph V) :
    naturalConnectivity G ≤ naturalConnectivity H ↔ redundancyIndex G ≤ redundancyIndex H := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [naturalConnectivity_def, naturalConnectivity_def,
    Real.log_le_log_iff (div_pos (redundancyIndex_pos G) hcard)
      (div_pos (redundancyIndex_pos H) hcard),
    div_le_div_iff_of_pos_right hcard]

/-- Graph isomorphisms preserve natural connectivity. -/
theorem Iso.naturalConnectivity_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    naturalConnectivity G = naturalConnectivity H := by
  rw [naturalConnectivity_def, naturalConnectivity_def, Iso.redundancyIndex_eq e,
    Fintype.card_congr e.toEquiv]

end NaturalConnectivity

end Papers.arxiv_0802_2564
