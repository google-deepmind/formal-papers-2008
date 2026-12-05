module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.StdBasis

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Zero-Sum Cones and Criteria for Absolute-Value Linear Inequalities

Formalization under standard Lean axioms of Sections 4 and 5 of Darij Grinberg,
*Generalizations of Popoviciu's inequality* (`arXiv:0803.2958v1`, `main.tex`, lines 573–1505):

1. **Zero-sum subspace and sign supports** (`zeroSum`, `posSupport`, `negSupport`): the subspace
   $V_n = \{ x \in \mathbb{R}^n \mid \sum_{i=1}^n x_i = 0 \}$ together with the positive and
   negative coordinate support finsets $I(x)$ and $J(x)$.
2. **Conical decomposition of zero-sum vectors** (`exists_nonneg_sum_basis_sub_of_mem_zeroSum`):
   every $x \in V_n$ is a nonnegative linear combination of basis differences $e_i - e_j$ indexed
   by $(i, j) \in I(x) \times J(x)$.
3. **Reduction of absolute-value inequalities on $V_n$ to basis differences**
   (`nonneg_zeroSum_abs_linear_iff`): for real coefficients $a_u$, linear functionals
   $r_s \in (\mathbb{R}^n)^*$, and nonnegative weights $b_s$ ($s \in S$), nonnegativity of
   $\sum_u a_u |x_u| - \sum_{s \in S} b_s |r_s x|$ on $V_n$ is equivalent to nonnegativity on
   $e_i - e_j$ for all distinct $i, j$.
4. **Unconstrained extension on $\mathbb{R}^{n-1}$ and $\mathbb{R}^n$**
   (`nonneg_abs_sum_sub_linear_pred_iff`, `nonneg_abs_sum_add_abs_total_iff`,
   `sum_abs_weighted_nonneg`): lifting Theorem 11 via the canonical embedding
   $\phi_n : \mathbb{R}^{n-1} \to V_n$ and projection $\psi_n : \mathbb{R}^n \to \mathbb{R}^{n-1}$
   to characterize nonnegativity of
   $\sum_u a_u |x_u| + a_0 |\sum_u x_u| - \sum_{s \in S} b_s |r_s x|$ on all of $\mathbb{R}^n$,
   and deducing the explicit weighted-coefficient criterion.

## Main declarations

All declarations live in `namespace Papers.«arxiv-0803.2958»`:

- `zeroSum`, `zeroSum_def`, `mem_zeroSum`, `basisFun_sub_mem_zeroSum`
- `posSupport`, `posSupport_def`, `mem_posSupport`, `negSupport`, `negSupport_def`,
  `mem_negSupport`, `disjoint_posSupport_negSupport`
- `exists_nonneg_sum_basis_sub_of_mem_zeroSum`
- `nonneg_zeroSum_abs_linear_iff`
- `nonneg_abs_sum_sub_linear_pred_iff`
- `nonneg_abs_sum_add_abs_total_iff`
- `sum_abs_weighted_nonneg`

## Source correspondence

Corresponds to `main.tex` (`arXiv:0803.2958v1`), Sections 4 and 5
(lines 573–1505):

- Section 4 definitions (`main.tex`, lines 595–620): `zeroSum`, `basisFun_sub_mem_zeroSum`,
  `posSupport`, `negSupport`, `disjoint_posSupport_negSupport`.
- Section 4, Theorem 10 (`main.tex`, lines 625–838):
  `exists_nonneg_sum_basis_sub_of_mem_zeroSum` (the redundant $n > 0$ hypothesis in Theorem 10 is
  omitted, as the identity holds vacuously for $n = 0$).
- Section 4, Theorem 11 (`main.tex`, lines 843–1008): `nonneg_zeroSum_abs_linear_iff` (the unused
  $n > 0$ and $a_u \ge 0$ hypotheses are omitted, strictly generalizing the statement).
- Section 5, Theorem 12b (`main.tex`, lines 1062–1340): `nonneg_abs_sum_sub_linear_pred_iff` (the
  unused $a_u \ge 0$ hypothesis is omitted).
- Section 5, Theorem 12 (`main.tex`, lines 1018–1095, 1342): `nonneg_abs_sum_add_abs_total_iff`
  (the unused $a_u \ge 0$ and $a_0 \ge 0$ hypotheses are omitted).
- Section 5, Theorem 13 (`main.tex`, lines 1347–1504): `sum_abs_weighted_nonneg` (the unused
  $a_i \ge 0$ and $a_0 \ge 0$ hypotheses are omitted).
-/

public section

namespace Papers.arxiv_0803_2958

/-- The finset of coordinates of `x : Fin n → ℝ` that are strictly positive. -/
noncomputable def posSupport {n : ℕ} (x : Fin n → ℝ) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun k ↦ 0 < x k

/-- Definitional characterization of `posSupport`. -/
theorem posSupport_def {n : ℕ} (x : Fin n → ℝ) :
    posSupport x = by classical exact Finset.univ.filter fun k ↦ 0 < x k := by
  rfl

/-- Membership characterization for `posSupport`. -/
@[local simp]
theorem mem_posSupport {n : ℕ} {x : Fin n → ℝ} {k : Fin n} :
    k ∈ posSupport x ↔ 0 < x k := by
  classical simp [posSupport]

/-- The finset of coordinates of `x : Fin n → ℝ` that are strictly negative. -/
noncomputable def negSupport {n : ℕ} (x : Fin n → ℝ) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun k ↦ x k < 0

/-- Definitional characterization of `negSupport`. -/
theorem negSupport_def {n : ℕ} (x : Fin n → ℝ) :
    negSupport x = by classical exact Finset.univ.filter fun k ↦ x k < 0 := by
  rfl

/-- Membership characterization for `negSupport`. -/
@[local simp]
theorem mem_negSupport {n : ℕ} {x : Fin n → ℝ} {k : Fin n} :
    k ∈ negSupport x ↔ x k < 0 := by
  classical simp [negSupport]

/-- For every vector `x : Fin n → ℝ`, `posSupport x` and `negSupport x` are disjoint. -/
theorem disjoint_posSupport_negSupport {n : ℕ} (x : Fin n → ℝ) :
    Disjoint (posSupport x) (negSupport x) := by
  rw [Finset.disjoint_left]
  intro k hkpos hkneg
  rw [mem_posSupport] at hkpos
  rw [mem_negSupport] at hkneg
  linarith

/-- The subspace of vectors in `Fin n → ℝ` whose coordinates sum to zero. -/
def zeroSum (n : ℕ) : Submodule ℝ (Fin n → ℝ) where
  carrier := { x | ∑ i, x i = 0 }
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change ∑ i, x i = 0 at hx
    change ∑ i, y i = 0 at hy
    change ∑ i, (x + y) i = 0
    simp [Finset.sum_add_distrib, hx, hy]
  smul_mem' c {x} hx := by
    change ∑ i, x i = 0 at hx
    change ∑ i, (c • x) i = 0
    simp [← Finset.mul_sum, hx]

/-- Definitional carrier characterization of `zeroSum`. -/
theorem zeroSum_def (n : ℕ) :
    (zeroSum n : Set (Fin n → ℝ)) = { x | ∑ i, x i = 0 } := by
  rfl

/-- Membership characterization for `zeroSum`. -/
@[local simp]
theorem mem_zeroSum {n : ℕ} {x : Fin n → ℝ} :
    x ∈ zeroSum n ↔ ∑ i, x i = 0 := by
  rfl

/-- Every difference of standard basis vectors belongs to `zeroSum n`. -/
theorem basisFun_sub_mem_zeroSum {n : ℕ} (i j : Fin n) :
    Pi.basisFun ℝ (Fin n) i - Pi.basisFun ℝ (Fin n) j ∈ zeroSum n := by
  rw [mem_zeroSum]
  simp [Pi.basisFun_apply, Pi.single_apply]

private lemma posSupport_and_negSupport_nonempty_of_zeroSum {n : ℕ} {z : Fin n → ℝ}
    (hz : z ∈ zeroSum n) (hr : 0 < (posSupport z).card + (negSupport z).card) :
    (posSupport z).Nonempty ∧ (negSupport z).Nonempty := by
  have hzsum : ∑ k, z k = 0 := mem_zeroSum.mp hz
  refine ⟨?_, ?_⟩
  · by_contra hI
    have hIempty : posSupport z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    have hnonpos : ∀ k, 0 ≤ -z k := by
      intro k
      have hk : k ∉ posSupport z := by simp [hIempty]
      rw [mem_posSupport, not_lt] at hk
      linarith
    have hneg_sum : ∑ k : Fin n, (-z k) = 0 := by simp [hzsum]
    have hzero : ∀ k ∈ (Finset.univ : Finset (Fin n)), -z k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnonpos k).mp hneg_sum
    have hJempty : negSupport z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      rw [mem_negSupport] at hk
      have hzk := hzero k (Finset.mem_univ k)
      linarith
    simp [hIempty, hJempty] at hr
  · by_contra hJ
    have hJempty : negSupport z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
    have hnonneg : ∀ k, 0 ≤ z k := by
      intro k
      have hk : k ∉ negSupport z := by simp [hJempty]
      rw [mem_negSupport, not_lt] at hk
      exact hk
    have hzero : ∀ k ∈ (Finset.univ : Finset (Fin n)), z k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnonneg k).mp hzsum
    have hIempty : posSupport z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      rw [mem_posSupport] at hk
      have hzk := hzero k (Finset.mem_univ k)
      linarith
    simp [hIempty, hJempty] at hr

private lemma exists_extend_sum_pair {n : ℕ} {S S' : Finset (Fin n × Fin n)}
    (hsub : S' ⊆ S) {u v : Fin n} (hmem : (u, v) ∈ S) (hnot : (u, v) ∉ S')
    {z z' : Fin n → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (hzz' : z = z' + w • (Pi.basisFun ℝ (Fin n) u - Pi.basisFun ℝ (Fin n) v))
    (ha' : ∃ a' : Fin n → Fin n → ℝ,
      (∀ p ∈ S', 0 ≤ a' p.1 p.2) ∧
      z' = ∑ p ∈ S',
        a' p.1 p.2 • (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2)) :
    ∃ a : Fin n → Fin n → ℝ,
      (∀ p ∈ S, 0 ≤ a p.1 p.2) ∧
      z = ∑ p ∈ S,
        a p.1 p.2 • (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2) := by
  classical
  rcases ha' with ⟨a', hnonneg', hsum'⟩
  refine ⟨fun i j ↦ if (i, j) ∈ S' then a' i j else if (i, j) = (u, v) then w else 0, ?_, ?_⟩
  · intro p _
    dsimp only
    split_ifs with h1 h2
    · exact hnonneg' p h1
    · exact hw
    · exact le_rfl
  · have hinsert : insert (u, v) S' ⊆ S := Finset.insert_subset_iff.mpr ⟨hmem, hsub⟩
    have hsum_sub :
        ∑ p ∈ S,
          (if (p.1, p.2) ∈ S' then a' p.1 p.2 else if (p.1, p.2) = (u, v) then w else 0) •
            (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2) =
        ∑ p ∈ insert (u, v) S',
          (if (p.1, p.2) ∈ S' then a' p.1 p.2 else if (p.1, p.2) = (u, v) then w else 0) •
            (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2) := by
      refine (Finset.sum_subset hinsert ?_).symm
      intro p _ hpnot
      have hp1 : (p.1, p.2) ∉ S' := fun h ↦ hpnot (Finset.mem_insert_of_mem h)
      have hp2 : (p.1, p.2) ≠ (u, v) := fun h ↦
        hpnot (Finset.mem_insert.mpr (Or.inl (by ext <;> simp_all)))
      simp [hp1, hp2]
    rw [hsum_sub, Finset.sum_insert hnot]
    have hterm_uv :
        (if (u, v) ∈ S' then a' u v else if (u, v) = (u, v) then w else 0) •
          (Pi.basisFun ℝ (Fin n) u - Pi.basisFun ℝ (Fin n) v) =
        w • (Pi.basisFun ℝ (Fin n) u - Pi.basisFun ℝ (Fin n) v) := by
      simp [hnot]
    have hterm_S' :
        ∑ p ∈ S',
          (if (p.1, p.2) ∈ S' then a' p.1 p.2 else if (p.1, p.2) = (u, v) then w else 0) •
            (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2) =
        ∑ p ∈ S',
          a' p.1 p.2 • (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp' : (p.1, p.2) ∈ S' := by simpa using hp
      simp [hp']
    rw [hterm_uv, hterm_S', ← hsum', add_comm, ← hzz']

/-- Every vector `x ∈ zeroSum n` is a nonnegative linear combination of basis
differences `Pi.basisFun ℝ (Fin n) i - Pi.basisFun ℝ (Fin n) j` over
`(i, j) ∈ posSupport x ×ˢ negSupport x`. -/
theorem exists_nonneg_sum_basis_sub_of_mem_zeroSum {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ zeroSum n) :
    ∃ a : Fin n → Fin n → ℝ,
      (∀ i ∈ posSupport x, ∀ j ∈ negSupport x, 0 ≤ a i j) ∧
      x = ∑ p ∈ posSupport x ×ˢ negSupport x,
        a p.1 p.2 • (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2) := by
  suffices h : ∀ r : ℕ, ∀ z : Fin n → ℝ, z ∈ zeroSum n →
      (posSupport z).card + (negSupport z).card = r →
      ∃ a : Fin n → Fin n → ℝ,
        (∀ p ∈ posSupport z ×ˢ negSupport z, 0 ≤ a p.1 p.2) ∧
        z = ∑ p ∈ posSupport z ×ˢ negSupport z,
          a p.1 p.2 • (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2) by
    rcases h ((posSupport x).card + (negSupport x).card) x hx rfl with
      ⟨a, ha_nonneg, hx_eq⟩
    exact ⟨a, fun i hi j hj ↦ ha_nonneg (i, j) (Finset.mem_product.mpr ⟨hi, hj⟩), hx_eq⟩
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro z hz hr
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · have hcards : (posSupport z).card = 0 ∧ (negSupport z).card = 0 := by omega
      have hpos_empty : posSupport z = ∅ := Finset.card_eq_zero.mp hcards.1
      have hneg_empty : negSupport z = ∅ := Finset.card_eq_zero.mp hcards.2
      have hz_zero : z = 0 := by
        ext k
        simp only [Pi.zero_apply]
        have hkpos : ¬ 0 < z k := by
          rw [← mem_posSupport, hpos_empty]
          simp
        have hkneg : ¬ z k < 0 := by
          rw [← mem_negSupport, hneg_empty]
          simp
        linarith
      refine ⟨fun _ _ ↦ 0, ?_, ?_⟩
      · intro p hp
        simp [hpos_empty] at hp
      · simp [hz_zero]
    · obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ :=
        posSupport_and_negSupport_nonempty_of_zeroSum hz (hr ▸ hrpos)
      have hzu : 0 < z u := mem_posSupport.mp hu
      have hzv : z v < 0 := mem_negSupport.mp hv
      have huv : u ≠ v := fun h ↦
        Finset.disjoint_left.mp (disjoint_posSupport_negSupport z) hu (h ▸ hv)
      rcases le_total 0 (z u + z v) with hcase | hcase
      · let z' := z + z v • (Pi.basisFun ℝ (Fin n) u - Pi.basisFun ℝ (Fin n) v)
        have hz'mem : z' ∈ zeroSum n :=
          (zeroSum n).add_mem hz ((zeroSum n).smul_mem _ (basisFun_sub_mem_zeroSum u v))
        have hz'u : z' u = z u + z v := by
          simp [z', Pi.basisFun_apply, huv]
        have hz'v : z' v = 0 := by
          simp [z', Pi.basisFun_apply, huv.symm]
        have hz'other : ∀ k, k ≠ u → k ≠ v → z' k = z k := by
          intro k hku hkv
          simp [z', Pi.basisFun_apply, hku.symm, hkv.symm]
        have hpos_sub : posSupport z' ⊆ posSupport z := by
          intro k hk
          rw [mem_posSupport] at hk ⊢
          by_cases hku : k = u
          · subst hku; exact hzu
          · by_cases hkv : k = v
            · subst hkv; linarith [hz'v]
            · rw [hz'other k hku hkv] at hk; exact hk
        have hneg_sub : negSupport z' ⊆ negSupport z := by
          intro k hk
          rw [mem_negSupport] at hk ⊢
          by_cases hku : k = u
          · subst hku; linarith [hz'u, hcase]
          · by_cases hkv : k = v
            · subst hkv; linarith [hz'v]
            · rw [hz'other k hku hkv] at hk; exact hk
        have hv_not : v ∉ negSupport z' := by
          rw [mem_negSupport, hz'v]
          exact lt_irrefl 0
        have hneg_ssub : negSupport z' ⊂ negSupport z :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hneg_sub, fun h ↦ hv_not (h.symm ▸ hv)⟩
        have hcard_lt : (posSupport z').card + (negSupport z').card < r := by
          rw [← hr]
          exact Nat.add_lt_add_of_le_of_lt (Finset.card_le_card hpos_sub)
            (Finset.card_lt_card hneg_ssub)
        have ha' := ih ((posSupport z').card + (negSupport z').card) hcard_lt z' hz'mem rfl
        have hnot_prod : (u, v) ∉ posSupport z' ×ˢ negSupport z' := by
          simp [hv_not]
        have hzz' : z = z' + (-z v) • (Pi.basisFun ℝ (Fin n) u - Pi.basisFun ℝ (Fin n) v) := by
          dsimp [z']
          rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
        exact exists_extend_sum_pair (Finset.product_subset_product hpos_sub hneg_sub)
          (Finset.mem_product.mpr ⟨hu, hv⟩) hnot_prod (neg_nonneg.mpr hzv.le) hzz' ha'
      · let z' := z - z u • (Pi.basisFun ℝ (Fin n) u - Pi.basisFun ℝ (Fin n) v)
        have hz'mem : z' ∈ zeroSum n :=
          (zeroSum n).sub_mem hz ((zeroSum n).smul_mem _ (basisFun_sub_mem_zeroSum u v))
        have hz'u : z' u = 0 := by
          simp [z', Pi.basisFun_apply, huv]
        have hz'v : z' v = z u + z v := by
          simp [z', Pi.basisFun_apply, huv.symm]
          ring
        have hz'other : ∀ k, k ≠ u → k ≠ v → z' k = z k := by
          intro k hku hkv
          simp [z', Pi.basisFun_apply, hku.symm, hkv.symm]
        have hpos_sub : posSupport z' ⊆ posSupport z := by
          intro k hk
          rw [mem_posSupport] at hk ⊢
          by_cases hku : k = u
          · subst hku; linarith [hz'u]
          · by_cases hkv : k = v
            · subst hkv; linarith [hz'v, hcase]
            · rw [hz'other k hku hkv] at hk; exact hk
        have hneg_sub : negSupport z' ⊆ negSupport z := by
          intro k hk
          rw [mem_negSupport] at hk ⊢
          by_cases hku : k = u
          · subst hku; linarith [hz'u]
          · by_cases hkv : k = v
            · subst hkv; exact hzv
            · rw [hz'other k hku hkv] at hk; exact hk
        have hu_not : u ∉ posSupport z' := by
          rw [mem_posSupport, hz'u]
          exact lt_irrefl 0
        have hpos_ssub : posSupport z' ⊂ posSupport z :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hpos_sub, fun h ↦ hu_not (h.symm ▸ hu)⟩
        have hcard_lt : (posSupport z').card + (negSupport z').card < r := by
          rw [← hr]
          exact Nat.add_lt_add_of_lt_of_le (Finset.card_lt_card hpos_ssub)
            (Finset.card_le_card hneg_sub)
        have ha' := ih ((posSupport z').card + (negSupport z').card) hcard_lt z' hz'mem rfl
        have hnot_prod : (u, v) ∉ posSupport z' ×ˢ negSupport z' := by
          simp [hu_not]
        have hzz' : z = z' + z u • (Pi.basisFun ℝ (Fin n) u - Pi.basisFun ℝ (Fin n) v) := by
          dsimp [z']
          exact (sub_add_cancel z _).symm
        exact exists_extend_sum_pair (Finset.product_subset_product hpos_sub hneg_sub)
          (Finset.mem_product.mpr ⟨hu, hv⟩) hnot_prod hzu.le hzz' ha'

private lemma abs_coord_eq_sum_of_eq_sum_basis_sub {n : ℕ} {x : Fin n → ℝ}
    {c : Fin n → Fin n → ℝ}
    (hx : x = ∑ p ∈ posSupport x ×ˢ negSupport x,
      c p.1 p.2 • (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2))
    (u : Fin n) :
    |x u| = ∑ p ∈ posSupport x ×ˢ negSupport x,
      c p.1 p.2 * |(Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2) u| := by
  have hx_u : x u = ∑ p ∈ posSupport x ×ˢ negSupport x,
      c p.1 p.2 * (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2) u := by
    conv_lhs => rw [hx]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rcases le_or_gt 0 (x u) with hxu | hxu
  · rw [abs_of_nonneg hxu, hx_u]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_neg : x p.2 < 0 := mem_negSupport.mp (Finset.mem_product.mp hp).2
    have hup2 : p.2 ≠ u := fun h ↦ by subst h; linarith
    have hterm_nonneg : 0 ≤ (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2) u := by
      simp [Pi.basisFun_apply, Pi.single_apply, hup2]
      split_ifs <;> norm_num
    rw [abs_of_nonneg hterm_nonneg]
  · rw [abs_of_neg hxu, hx_u, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_pos : 0 < x p.1 := mem_posSupport.mp (Finset.mem_product.mp hp).1
    have hup1 : p.1 ≠ u := fun h ↦ by subst h; linarith
    have hterm_nonpos : (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2) u ≤ 0 := by
      simp [Pi.basisFun_apply, Pi.single_apply, hup1]
      split_ifs <;> norm_num
    rw [abs_of_nonpos hterm_nonpos, mul_neg]

/-- When `0 ≤ b s` for all `s ∈ S`, nonnegativity of `∑ u, a u * |x u| - ∑ s ∈ S, b s * |r s x|`
on `zeroSum n` is equivalent to nonnegativity on all differences
`Pi.basisFun ℝ (Fin n) i - Pi.basisFun ℝ (Fin n) j` for `i ≠ j`. -/
theorem nonneg_zeroSum_abs_linear_iff {n : ℕ} {ι : Type*} (S : Finset ι) (a : Fin n → ℝ)
    (r : ι → (Fin n → ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ) (hb : ∀ s ∈ S, 0 ≤ b s) :
    (∀ x ∈ zeroSum n, 0 ≤ ∑ u, a u * |x u| - ∑ s ∈ S, b s * |r s x|) ↔
      (∀ i j : Fin n, i ≠ j →
        0 ≤ ∑ u, a u * |(Pi.basisFun ℝ (Fin n) i - Pi.basisFun ℝ (Fin n) j) u| -
          ∑ s ∈ S, b s * |r s (Pi.basisFun ℝ (Fin n) i - Pi.basisFun ℝ (Fin n) j)|) := by
  constructor
  · intro h i j _
    exact h _ (basisFun_sub_mem_zeroSum i j)
  · intro h x hx
    obtain ⟨c, hc_nonneg, hx_eq⟩ := exists_nonneg_sum_basis_sub_of_mem_zeroSum hx
    set T := posSupport x ×ˢ negSupport x
    have hpos_sum :
        ∑ u, a u * |x u| =
          ∑ p ∈ T, c p.1 p.2 *
            ∑ u, a u * |(Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2) u| := by
      calc ∑ u, a u * |x u|
          = ∑ u, a u * ∑ p ∈ T,
              c p.1 p.2 * |(Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2) u| := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [abs_coord_eq_sum_of_eq_sum_basis_sub hx_eq u]
        _ = ∑ u, ∑ p ∈ T,
              c p.1 p.2 * (a u * |(Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2) u|) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ by ring
        _ = ∑ p ∈ T, ∑ u,
              c p.1 p.2 * (a u * |(Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2) u|) :=
            Finset.sum_comm
        _ = ∑ p ∈ T, c p.1 p.2 *
              ∑ u, a u * |(Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2) u| := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [← Finset.mul_sum]
    have hneg_sum :
        ∑ s ∈ S, b s * |r s x| ≤
          ∑ p ∈ T, c p.1 p.2 *
            ∑ s ∈ S, b s * |r s (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2)| := by
      have hterm : ∀ s ∈ S, b s * |r s x| ≤
          b s * ∑ p ∈ T, c p.1 p.2 *
            |r s (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2)| := by
        intro s hs
        refine mul_le_mul_of_nonneg_left ?_ (hb s hs)
        have hrs :
            r s x = ∑ p ∈ T,
              c p.1 p.2 * r s (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2) := by
          conv_lhs => rw [hx_eq]
          simp [map_sum, map_smul, smul_eq_mul]
        rw [hrs]
        calc |∑ p ∈ T, c p.1 p.2 * r s (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2)|
            ≤ ∑ p ∈ T,
                |c p.1 p.2 * r s (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ p ∈ T,
                c p.1 p.2 * |r s (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2)| := by
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              have hp' := Finset.mem_product.mp hp
              rw [abs_mul, abs_of_nonneg (hc_nonneg p.1 hp'.1 p.2 hp'.2)]
      calc ∑ s ∈ S, b s * |r s x|
          ≤ ∑ s ∈ S, b s * ∑ p ∈ T,
              c p.1 p.2 * |r s (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2)| :=
            Finset.sum_le_sum hterm
        _ = ∑ s ∈ S, ∑ p ∈ T,
              c p.1 p.2 *
                (b s * |r s (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2)|) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ by ring
        _ = ∑ p ∈ T, ∑ s ∈ S,
              c p.1 p.2 *
                (b s * |r s (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2)|) :=
            Finset.sum_comm
        _ = ∑ p ∈ T, c p.1 p.2 *
              ∑ s ∈ S, b s * |r s (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2)| := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [← Finset.mul_sum]
    have hdiff :
        ∑ p ∈ T, c p.1 p.2 *
            (∑ u, a u * |(Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2) u| -
              ∑ s ∈ S, b s * |r s (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2)|) ≤
          ∑ u, a u * |x u| - ∑ s ∈ S, b s * |r s x| := by
      have hsub_eq :
          ∑ p ∈ T, c p.1 p.2 *
              (∑ u, a u * |(Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2) u| -
                ∑ s ∈ S, b s * |r s (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2)|) =
            ∑ p ∈ T, c p.1 p.2 *
                ∑ u, a u * |(Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2) u| -
              ∑ p ∈ T, c p.1 p.2 *
                ∑ s ∈ S, b s * |r s (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2)| := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hsub_eq, ← hpos_sum]
      exact sub_le_sub_left hneg_sum _
    have hnonneg :
        0 ≤ ∑ p ∈ T, c p.1 p.2 *
          (∑ u, a u * |(Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2) u| -
            ∑ s ∈ S, b s * |r s (Pi.basisFun ℝ (Fin n) p.1 - Pi.basisFun ℝ (Fin n) p.2)|) := by
      refine Finset.sum_nonneg fun p hp ↦ ?_
      have hp' := Finset.mem_product.mp hp
      have hpne : p.1 ≠ p.2 := fun h ↦
        Finset.disjoint_left.mp (disjoint_posSupport_negSupport x) hp'.1 (h ▸ hp'.2)
      exact mul_nonneg (hc_nonneg p.1 hp'.1 p.2 hp'.2) (h p.1 p.2 hpne)
    exact hnonneg.trans hdiff

private noncomputable def zeroSumLift (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toFun x := Fin.snoc x (-∑ u, x u)
  map_add' x y := by
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp [Finset.sum_add_distrib]; ring
    · simp
  map_smul' c x := by
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp [Finset.mul_sum]
    · simp

private noncomputable def initLinear (m : ℕ) : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun x := Fin.init x
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

private lemma initLinear_zeroSumLift {m : ℕ} (x : Fin m → ℝ) :
    initLinear m (zeroSumLift m x) = x := by
  ext i
  change (zeroSumLift m x) i.castSucc = x i
  simp [zeroSumLift]

private lemma zeroSumLift_basisFun {m : ℕ} (i : Fin m) :
    zeroSumLift m (Pi.basisFun ℝ (Fin m) i) =
      Pi.basisFun ℝ (Fin (m + 1)) i.castSucc - Pi.basisFun ℝ (Fin (m + 1)) (Fin.last m) := by
  ext k
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp [zeroSumLift, Pi.basisFun_apply, Pi.single_apply, Fin.castSucc_ne_last]
  · simp [zeroSumLift, Pi.basisFun_apply, Pi.single_apply, Fin.castSucc_inj]

private lemma sum_abs_zeroSumLift {m : ℕ} (a : Fin (m + 1) → ℝ) (x : Fin m → ℝ) :
    ∑ u : Fin (m + 1), a u * |zeroSumLift m x u| =
      (∑ u : Fin m, a u.castSucc * |x u|) + a (Fin.last m) * |∑ u, x u| := by
  rw [Fin.sum_univ_castSucc]
  simp [zeroSumLift, abs_neg]

private lemma nonneg_abs_sum_succ_iff {m : ℕ} {ι : Type*} (S : Finset ι)
    (a : Fin (m + 1) → ℝ) (r : ι → (Fin m → ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (hb : ∀ s ∈ S, 0 ≤ b s) :
    (∀ x : Fin m → ℝ,
      0 ≤ (∑ u : Fin m, a u.castSucc * |x u|) + a (Fin.last m) * |∑ u, x u| -
        ∑ s ∈ S, b s * |r s x|) ↔
      (∀ i : Fin m,
        0 ≤ (∑ u : Fin m, a u.castSucc * |Pi.basisFun ℝ (Fin m) i u|) +
          a (Fin.last m) * |∑ u, Pi.basisFun ℝ (Fin m) i u| -
          ∑ s ∈ S, b s * |r s (Pi.basisFun ℝ (Fin m) i)|) ∧
      (∀ i j : Fin m, i ≠ j →
        0 ≤ (∑ u : Fin m,
            a u.castSucc * |(Pi.basisFun ℝ (Fin m) i - Pi.basisFun ℝ (Fin m) j) u|) +
          a (Fin.last m) * |∑ u, (Pi.basisFun ℝ (Fin m) i - Pi.basisFun ℝ (Fin m) j) u| -
          ∑ s ∈ S, b s * |r s (Pi.basisFun ℝ (Fin m) i - Pi.basisFun ℝ (Fin m) j)|) := by
  constructor
  · intro h
    exact ⟨fun i ↦ h _, fun i j _ ↦ h _⟩
  · rintro ⟨h1, h2⟩
    let r' : ι → (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ := fun s ↦ (r s).comp (initLinear m)
    let f : (Fin (m + 1) → ℝ) → ℝ :=
      fun y ↦ ∑ u, a u * |y u| - ∑ s ∈ S, b s * |r' s y|
    have hf_neg : ∀ y, f (-y) = f y := by
      intro y
      simp [f, abs_neg, map_neg]
    have hf_lift : ∀ x : Fin m → ℝ,
        f (zeroSumLift m x) =
          (∑ u : Fin m, a u.castSucc * |x u|) + a (Fin.last m) * |∑ u, x u| -
            ∑ s ∈ S, b s * |r s x| := by
      intro x
      dsimp [f, r']
      rw [sum_abs_zeroSumLift]
      simp only [initLinear_zeroSumLift]
    have hf_basis : ∀ i j : Fin (m + 1), i ≠ j →
        0 ≤ f (Pi.basisFun ℝ (Fin (m + 1)) i - Pi.basisFun ℝ (Fin (m + 1)) j) := by
      intro i j hij
      revert hij
      refine Fin.lastCases (fun hij ↦ ?_) (fun i' hij ↦ ?_) i
      · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun j' _ ↦ ?_) j hij
        have hsub :
            Pi.basisFun ℝ (Fin (m + 1)) (Fin.last m) - Pi.basisFun ℝ (Fin (m + 1)) j'.castSucc =
              -zeroSumLift m (Pi.basisFun ℝ (Fin m) j') := by
          rw [zeroSumLift_basisFun]
          abel
        rw [hsub, hf_neg, hf_lift]
        exact h1 j'
      · refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij' ↦ ?_) j hij
        · have hsub :
              Pi.basisFun ℝ (Fin (m + 1)) i'.castSucc - Pi.basisFun ℝ (Fin (m + 1)) (Fin.last m) =
                zeroSumLift m (Pi.basisFun ℝ (Fin m) i') :=
            (zeroSumLift_basisFun i').symm
          rw [hsub, hf_lift]
          exact h1 i'
        · have hij'' : i' ≠ j' := fun h ↦ hij' (by simp [h])
          have hsub :
              Pi.basisFun ℝ (Fin (m + 1)) i'.castSucc - Pi.basisFun ℝ (Fin (m + 1)) j'.castSucc =
                zeroSumLift m (Pi.basisFun ℝ (Fin m) i' - Pi.basisFun ℝ (Fin m) j') := by
            rw [map_sub, zeroSumLift_basisFun, zeroSumLift_basisFun]
            abel
          rw [hsub, hf_lift]
          exact h2 i' j' hij''
    have hf_zeroSum : ∀ y ∈ zeroSum (m + 1), 0 ≤ f y :=
      (nonneg_zeroSum_abs_linear_iff S a r' b hb).mpr hf_basis
    intro x
    have hmem : zeroSumLift m x ∈ zeroSum (m + 1) := by
      rw [mem_zeroSum, Fin.sum_univ_castSucc]
      simp [zeroSumLift]
    rw [← hf_lift x]
    exact hf_zeroSum _ hmem

/-- For `0 < n` and `0 ≤ b s` (`s ∈ S`), nonnegativity on `Fin (n - 1) → ℝ` of
`(∑ u, a (Fin.castLE (Nat.sub_le n 1) u) * |x u|) + a ⟨n - 1, _⟩ * |∑ u, x u| -`
`∑ s ∈ S, b s * |r s x|` is equivalent to nonnegativity on all standard basis vectors and all
pairwise differences of distinct standard basis vectors in `Fin (n - 1) → ℝ`. -/
theorem nonneg_abs_sum_sub_linear_pred_iff {n : ℕ} (hn : 0 < n) {ι : Type*} (S : Finset ι)
    (a : Fin n → ℝ) (r : ι → (Fin (n - 1) → ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (hb : ∀ s ∈ S, 0 ≤ b s) :
    (∀ x : Fin (n - 1) → ℝ,
      0 ≤ (∑ u : Fin (n - 1), a (Fin.castLE (Nat.sub_le n 1) u) * |x u|) +
        a ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ * |∑ u, x u| -
        ∑ s ∈ S, b s * |r s x|) ↔
      (∀ i : Fin (n - 1),
        0 ≤ (∑ u : Fin (n - 1),
            a (Fin.castLE (Nat.sub_le n 1) u) * |Pi.basisFun ℝ (Fin (n - 1)) i u|) +
          a ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ *
            |∑ u, Pi.basisFun ℝ (Fin (n - 1)) i u| -
          ∑ s ∈ S, b s * |r s (Pi.basisFun ℝ (Fin (n - 1)) i)|) ∧
      (∀ i j : Fin (n - 1), i ≠ j →
        0 ≤ (∑ u : Fin (n - 1),
            a (Fin.castLE (Nat.sub_le n 1) u) *
              |(Pi.basisFun ℝ (Fin (n - 1)) i - Pi.basisFun ℝ (Fin (n - 1)) j) u|) +
          a ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ *
            |∑ u, (Pi.basisFun ℝ (Fin (n - 1)) i - Pi.basisFun ℝ (Fin (n - 1)) j) u| -
          ∑ s ∈ S, b s *
            |r s (Pi.basisFun ℝ (Fin (n - 1)) i - Pi.basisFun ℝ (Fin (n - 1)) j)|) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact nonneg_abs_sum_succ_iff S a r b hb

/-- When `0 ≤ b s` for all `s ∈ S`, nonnegativity on `Fin n → ℝ` of
`(∑ u, a u * |x u|) + a₀ * |∑ u, x u| - ∑ s ∈ S, b s * |r s x|` is equivalent to nonnegativity on
all standard basis vectors and all pairwise differences of distinct standard basis vectors in
`Fin n → ℝ`. -/
theorem nonneg_abs_sum_add_abs_total_iff {n : ℕ} {ι : Type*} (S : Finset ι)
    (a : Fin n → ℝ) (a₀ : ℝ) (r : ι → (Fin n → ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (hb : ∀ s ∈ S, 0 ≤ b s) :
    (∀ x : Fin n → ℝ,
      0 ≤ (∑ u, a u * |x u|) + a₀ * |∑ u, x u| - ∑ s ∈ S, b s * |r s x|) ↔
      (∀ i : Fin n,
        0 ≤ (∑ u, a u * |Pi.basisFun ℝ (Fin n) i u|) +
          a₀ * |∑ u, Pi.basisFun ℝ (Fin n) i u| -
          ∑ s ∈ S, b s * |r s (Pi.basisFun ℝ (Fin n) i)|) ∧
      (∀ i j : Fin n, i ≠ j →
        0 ≤ (∑ u, a u * |(Pi.basisFun ℝ (Fin n) i - Pi.basisFun ℝ (Fin n) j) u|) +
          a₀ * |∑ u, (Pi.basisFun ℝ (Fin n) i - Pi.basisFun ℝ (Fin n) j) u| -
          ∑ s ∈ S, b s * |r s (Pi.basisFun ℝ (Fin n) i - Pi.basisFun ℝ (Fin n) j)|) := by
  have hpred :=
    nonneg_abs_sum_sub_linear_pred_iff (Nat.succ_pos n) S (Fin.snoc a a₀) r b hb
  have hcast : ∀ u : Fin n, Fin.castLE (Nat.sub_le (n + 1) 1) u = u.castSucc := fun _ ↦ rfl
  have hlast :
      (⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) Nat.zero_lt_one⟩ : Fin (n + 1)) = Fin.last n := rfl
  simp_rw [hcast, hlast, Fin.snoc_castSucc, Fin.snoc_last] at hpred
  exact hpred

/-- If `r s i ≥ 0`, `b s ≥ 0` for `s ∈ S`, `∑ s ∈ S, b s * r s i ≤ a i + a₀` for every `i`, and
`∑ s ∈ S, b s * |r s i - r s j| ≤ a i + a j` for all `i ≠ j`, then
`0 ≤ (∑ i, a i * |y i|) + a₀ * |∑ v, y v| - ∑ s ∈ S, b s * |∑ v, r s v * y v|` for every
`y : Fin n → ℝ`. -/
theorem sum_abs_weighted_nonneg {n : ℕ} {ι : Type*} (S : Finset ι) (a : Fin n → ℝ)
    (a₀ : ℝ) (r : ι → Fin n → ℝ) (b : ι → ℝ)
    (hr : ∀ s ∈ S, ∀ i, 0 ≤ r s i) (hb : ∀ s ∈ S, 0 ≤ b s)
    (hsingle : ∀ i, ∑ s ∈ S, b s * r s i ≤ a i + a₀)
    (hpair : ∀ i j : Fin n, i ≠ j → ∑ s ∈ S, b s * |r s i - r s j| ≤ a i + a j)
    (y : Fin n → ℝ) :
    0 ≤ (∑ i, a i * |y i|) + a₀ * |∑ v, y v| - ∑ s ∈ S, b s * |∑ v, r s v * y v| := by
  let rLin : ι → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun s ↦
    { toFun := fun x ↦ ∑ v, r s v * x v
      map_add' := fun x₁ x₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by ring }
  refine ((nonneg_abs_sum_add_abs_total_iff S a a₀ rLin b hb).mpr ⟨?_, ?_⟩) y
  · intro i
    have hsum_a : ∑ u : Fin n, a u * |Pi.basisFun ℝ (Fin n) i u| = a i := by
      rw [Finset.sum_eq_single i]
      · simp [Pi.basisFun_apply]
      · intro u _ hui
        simp [Pi.basisFun_apply, hui]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hsum_tot : |∑ u : Fin n, Pi.basisFun ℝ (Fin n) i u| = 1 := by
      simp [Pi.basisFun_apply, Pi.single_apply]
    have hsum_r :
        ∑ s ∈ S, b s * |rLin s (Pi.basisFun ℝ (Fin n) i)| = ∑ s ∈ S, b s * r s i := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hval : rLin s (Pi.basisFun ℝ (Fin n) i) = r s i := by
        simp [rLin, Pi.basisFun_apply, Pi.single_apply]
      rw [hval, abs_of_nonneg (hr s hs i)]
    rw [hsum_a, hsum_tot, hsum_r]
    linarith [hsingle i]
  · intro i j hij
    have hsum_a :
        ∑ u : Fin n, a u * |(Pi.basisFun ℝ (Fin n) i - Pi.basisFun ℝ (Fin n) j) u| =
          a i + a j := by
      have hcoord : ∀ u : Fin n,
          a u * |(Pi.basisFun ℝ (Fin n) i - Pi.basisFun ℝ (Fin n) j) u| =
            (if u = i then a u else 0) + (if u = j then a u else 0) := by
        intro u
        simp only [Pi.sub_apply, Pi.basisFun_apply, Pi.single_apply]
        by_cases hi : u = i <;> by_cases hj : u = j
        · exact absurd (hi.symm.trans hj) hij
        · simp [hi, hij]
        · simp [hj, hij.symm]
        · simp [hi, hj]
      simp_rw [hcoord, Finset.sum_add_distrib]
      simp
    have hsum_tot :
        |∑ u : Fin n, (Pi.basisFun ℝ (Fin n) i - Pi.basisFun ℝ (Fin n) j) u| = 0 := by
      simp [Pi.basisFun_apply, Pi.single_apply]
    have hsum_r :
        ∑ s ∈ S, b s * |rLin s (Pi.basisFun ℝ (Fin n) i - Pi.basisFun ℝ (Fin n) j)| =
          ∑ s ∈ S, b s * |r s i - r s j| := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hval : rLin s (Pi.basisFun ℝ (Fin n) i - Pi.basisFun ℝ (Fin n) j) = r s i - r s j := by
        simp [rLin, Pi.basisFun_apply, Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hval]
    rw [hsum_a, hsum_tot, hsum_r]
    linarith [hpair i j hij]

end Papers.arxiv_0803_2958

end
