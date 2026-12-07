module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hao Pan and Li-Lu Zhao, "Clique numbers of graphs and irreducible exact m-covers of Z",
arXiv:0804.0901v3 (2008-04-06), https://arxiv.org/abs/0804.0901. Original paper copyright (c) 2008
the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Data.Int.CoveringSystem
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Papers.arxiv_0804_0901.CliquePartition
import TauCeti.Data.Int.ChineseRemainder

/-!
# Intersection Graphs and Irreducible Exact `m`-Covers of `ℤ` (Sections 1 and 3)

Formalizes the covering-system constructions and theorems from Sections 1 and 3 of Hao Pan and
Li-Lu Zhao, *Clique numbers of graphs and irreducible exact $m$-covers of $\mathbb{Z}$*
(`arXiv:0804.0901v3`), `main.tex`:

- `coveringWeight`: the covering multiplicity function $w_{\mathcal{A}}(x)$ counting how many
  congruence classes in `A` cover `x : ℤ`.
- `maxCoveringWeight`: the maximum covering multiplicity $\omega_{\mathcal{A}}$ over `x : ℤ`.
- `IsMCover`, `IsExactMCover`: definitions of an $m$-cover and an exact $m$-cover of `ℤ`.
- `IsIntersectionGraph`: the relation expressing that a finite simple graph `G` is an intersection
  graph of a system `A` of congruence classes.
- `cliqueNum_eq_maxCoveringWeight`: Helly/Chinese-Remainder-Theorem bridge showing
  `G.cliqueNum = maxCoveringWeight A` whenever `G` is an intersection graph of `A`.
- `exists_intersectionGraph_system` (`\label{l31}`): Zhang's Lemma 3.1 showing every finite simple
  graph is the intersection graph of a system of congruence classes with positive moduli.
- `exists_exactMCover_not_union_two_oneCovers` (`\label{cover}`): Theorem 1.3 showing that for
  every `m ≥ 2`, there exists an exact `m`-cover of `ℤ` that is not the union of two `1`-covers.
- `choiExactTwoCover`, `isExactMCover_choiExactTwoCover`,
  `choiExactTwoCover_not_union_two_oneCovers`: Choi's explicit `m = 2` example (`main.tex:121`).

## Main declarations

- `Papers.«arxiv-0804.0901».coveringWeight`, `Papers.«arxiv-0804.0901».coveringWeight_def`
- `Papers.«arxiv-0804.0901».maxCoveringWeight`, `Papers.«arxiv-0804.0901».maxCoveringWeight_def`
- `Papers.«arxiv-0804.0901».IsMCover`, `Papers.«arxiv-0804.0901».isMCover_def`,
  `Papers.«arxiv-0804.0901».isMCover_append`
- `Papers.«arxiv-0804.0901».IsExactMCover`, `Papers.«arxiv-0804.0901».isExactMCover_def`,
  `Papers.«arxiv-0804.0901».isExactMCover_append`
- `Papers.«arxiv-0804.0901».IsIntersectionGraph`, `Papers.«arxiv-0804.0901».isIntersectionGraph_def`
- `Papers.«arxiv-0804.0901».cliqueNum_eq_maxCoveringWeight`
- `Papers.«arxiv-0804.0901».exists_intersectionGraph_system`
- `Papers.«arxiv-0804.0901».exists_exactMCover_not_union_two_oneCovers`
- `Papers.«arxiv-0804.0901».exists_exactMCover_not_union_two_exactCovers`
- `Papers.«arxiv-0804.0901».choiExactTwoCover`,
  `Papers.«arxiv-0804.0901».isExactMCover_choiExactTwoCover`,
  `Papers.«arxiv-0804.0901».choiExactTwoCover_not_union_two_oneCovers`

## Source correspondence

- `main.tex`:
  - Covering function $w_\mathcal{A}(x)$, $m$-cover, exact $m$-cover (Section 1):
    `coveringWeight`, `IsMCover`, `isMCover_append`, `IsExactMCover`, `isExactMCover_append`
  - Choi's `m = 2` example (Section 1, `main.tex:121`): `choiExactTwoCover`,
    `isExactMCover_choiExactTwoCover`, `choiExactTwoCover_not_union_two_oneCovers`
  - Intersection graph definition (Section 3): `IsIntersectionGraph`
  - Lemma 3.1 (`\label{l31}`): `exists_intersectionGraph_system`
  - Clique-number / covering-multiplicity identity (Section 3):
    `cliqueNum_eq_maxCoveringWeight`
  - Theorem 1.3 (`\label{cover}`): `exists_exactMCover_not_union_two_oneCovers`
  - Porubský's exact-split formulation (Section 1, `main.tex:116-119`):
    `exists_exactMCover_not_union_two_exactCovers`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_0804_0901

open Finset Function

section Definitions

/-- The covering multiplicity `w_A(x)` of an integer `x : ℤ` in a finite congruence-class system
`A : List Int.CongruenceClass`, i.e. the number of indices `i : Fin A.length` with
`(A.get i).Covers x`. -/
def coveringWeight (A : List Int.CongruenceClass) (x : ℤ) : ℕ :=
  (Finset.univ.filter fun i : Fin A.length ↦ (A.get i).Covers x).card

/-- Definitional unfolding of `coveringWeight`. -/
theorem coveringWeight_def (A : List Int.CongruenceClass) (x : ℤ) :
    coveringWeight A x =
      (Finset.univ.filter fun i : Fin A.length ↦ (A.get i).Covers x).card := rfl

/-- The covering multiplicity `coveringWeight A x` is at most `A.length`. -/
theorem coveringWeight_le_length (A : List Int.CongruenceClass) (x : ℤ) :
    coveringWeight A x ≤ A.length := by
  rw [coveringWeight_def]
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin A.length))
    (fun i ↦ (A.get i).Covers x)

/-- Every integer's covering multiplicity in `A` is bounded above by `A.length`. -/
theorem bddAbove_range_coveringWeight (A : List Int.CongruenceClass) :
    BddAbove (Set.range (coveringWeight A)) := by
  refine ⟨A.length, ?_⟩
  rintro k ⟨x, rfl⟩
  exact coveringWeight_le_length A x

/-- The maximum covering multiplicity `ω_A = max_{x ∈ ℤ} w_A(x)`. -/
noncomputable def maxCoveringWeight (A : List Int.CongruenceClass) : ℕ :=
  sSup (Set.range (coveringWeight A))

/-- Definitional unfolding of `maxCoveringWeight`. -/
theorem maxCoveringWeight_def (A : List Int.CongruenceClass) :
    maxCoveringWeight A = sSup (Set.range (coveringWeight A)) := rfl

/-- For every `x : ℤ`, `coveringWeight A x ≤ maxCoveringWeight A`. -/
theorem coveringWeight_le_maxCoveringWeight (A : List Int.CongruenceClass) (x : ℤ) :
    coveringWeight A x ≤ maxCoveringWeight A :=
  le_csSup (bddAbove_range_coveringWeight A) ⟨x, rfl⟩

/-- There exists an integer `x : ℤ` attaining `coveringWeight A x = maxCoveringWeight A`. -/
theorem exists_coveringWeight_eq_maxCoveringWeight (A : List Int.CongruenceClass) :
    ∃ x : ℤ, coveringWeight A x = maxCoveringWeight A :=
  Nat.sSup_mem (Set.range_nonempty (coveringWeight A)) (bddAbove_range_coveringWeight A)

/-- `coveringWeight [] x = 0`. -/
@[simp] theorem coveringWeight_nil (x : ℤ) : coveringWeight [] x = 0 := by
  simp [coveringWeight]

/-- `coveringWeight (c :: A) x` splits into `(if c.Covers x then 1 else 0) + coveringWeight A x`.
-/
theorem coveringWeight_cons (c : Int.CongruenceClass) (A : List Int.CongruenceClass) (x : ℤ) :
    coveringWeight (c :: A) x = (if c.Covers x then 1 else 0) + coveringWeight A x := by
  classical
  simp only [coveringWeight, Finset.card_filter]
  exact Fin.sum_univ_succ (fun i : Fin (c :: A).length ↦ if ((c :: A).get i).Covers x then 1 else 0)

/-- `coveringWeight (A ++ B) x = coveringWeight A x + coveringWeight B x`. -/
theorem coveringWeight_append (A B : List Int.CongruenceClass) (x : ℤ) :
    coveringWeight (A ++ B) x = coveringWeight A x + coveringWeight B x := by
  induction A with
  | nil => simp
  | cons c A ih =>
    rw [List.cons_append, coveringWeight_cons, coveringWeight_cons, ih, add_assoc]

/-- Reindexing `coveringWeight` along a list permutation preserves the covering count. -/
theorem coveringWeight_of_perm {A B : List Int.CongruenceClass} (hperm : A.Perm B) (x : ℤ) :
    coveringWeight A x = coveringWeight B x := by
  induction hperm with
  | nil => rfl
  | cons c _ ih => simp [coveringWeight_cons, ih]
  | swap c d l => simp [coveringWeight_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Periodicity of `coveringWeight`: shifting by `M` when every modulus divides `M`. -/
theorem coveringWeight_add_multiple {A : List Int.CongruenceClass} {M : ℤ}
    (hdvd : ∀ c ∈ A, (c.modulus : ℤ) ∣ M) (x : ℤ) :
    coveringWeight A (x + M) = coveringWeight A x := by
  simp only [coveringWeight]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Int.CongruenceClass.covers_add_multiple_iff (hdvd _ (A.get_mem i)) x

/-- `A` is an `m`-cover of `ℤ` if all moduli are positive and every integer `x : ℤ` is covered at
least `m` times by `A`. -/
def IsMCover (m : ℕ) (A : List Int.CongruenceClass) : Prop :=
  (∀ c ∈ A, 0 < c.modulus) ∧ ∀ x : ℤ, m ≤ coveringWeight A x

/-- Definitional unfolding of `IsMCover`. -/
lemma isMCover_def (m : ℕ) (A : List Int.CongruenceClass) :
    IsMCover m A = ((∀ c ∈ A, 0 < c.modulus) ∧ ∀ x : ℤ, m ≤ coveringWeight A x) := rfl

/-- Characterization of `IsMCover`. -/
@[simp, grind =] lemma isMCover_iff (m : ℕ) (A : List Int.CongruenceClass) :
    IsMCover m A ↔ (∀ c ∈ A, 0 < c.modulus) ∧ ∀ x : ℤ, m ≤ coveringWeight A x := Iff.rfl

/-- The union (append) of an `m₁`-cover and an `m₂`-cover is an `(m₁ + m₂)`-cover
(`main.tex:114-115`). -/
theorem isMCover_append {m₁ m₂ : ℕ} {A₁ A₂ : List Int.CongruenceClass}
    (h₁ : IsMCover m₁ A₁) (h₂ : IsMCover m₂ A₂) :
    IsMCover (m₁ + m₂) (A₁ ++ A₂) := by
  refine ⟨fun c hc ↦ (List.mem_append.mp hc).elim (h₁.1 c) (h₂.1 c), fun x ↦ ?_⟩
  rw [coveringWeight_append]
  exact Nat.add_le_add (h₁.2 x) (h₂.2 x)

/-- `A` is an exact `m`-cover of `ℤ` if all moduli are positive and every integer `x : ℤ` is
covered exactly `m` times by `A`. -/
def IsExactMCover (m : ℕ) (A : List Int.CongruenceClass) : Prop :=
  (∀ c ∈ A, 0 < c.modulus) ∧ ∀ x : ℤ, coveringWeight A x = m

/-- Definitional unfolding of `IsExactMCover`. -/
lemma isExactMCover_def (m : ℕ) (A : List Int.CongruenceClass) :
    IsExactMCover m A = ((∀ c ∈ A, 0 < c.modulus) ∧ ∀ x : ℤ, coveringWeight A x = m) := rfl

/-- Characterization of `IsExactMCover`. -/
@[simp, grind =] lemma isExactMCover_iff (m : ℕ) (A : List Int.CongruenceClass) :
    IsExactMCover m A ↔ (∀ c ∈ A, 0 < c.modulus) ∧ ∀ x : ℤ, coveringWeight A x = m := Iff.rfl

/-- The union (append) of an exact `m₁`-cover and an exact `m₂`-cover is an exact
`(m₁ + m₂)`-cover. -/
theorem isExactMCover_append {m₁ m₂ : ℕ} {A₁ A₂ : List Int.CongruenceClass}
    (h₁ : IsExactMCover m₁ A₁) (h₂ : IsExactMCover m₂ A₂) :
    IsExactMCover (m₁ + m₂) (A₁ ++ A₂) := by
  refine ⟨fun c hc ↦ (List.mem_append.mp hc).elim (h₁.1 c) (h₂.1 c), fun x ↦ ?_⟩
  rw [coveringWeight_append, h₁.2 x, h₂.2 x]

/-- `IsIntersectionGraph G A` holds when `A` has length `|V|` (indexed by `e : V ≃ Fin A.length`)
with positive moduli such that distinct vertices `u ≠ v` are adjacent in `G` if and only if the
congruence classes `A.get (e u)` and `A.get (e v)` intersect. -/
def IsIntersectionGraph {V : Type*} (G : SimpleGraph V) (A : List Int.CongruenceClass) : Prop :=
  (∀ c ∈ A, 0 < c.modulus) ∧
  ∃ e : V ≃ Fin A.length, ∀ ⦃u v : V⦄, u ≠ v →
    (G.Adj u v ↔ ¬ (A.get (e u)).Disjoint (A.get (e v)))

/-- Definitional unfolding of `IsIntersectionGraph`. -/
lemma isIntersectionGraph_def {V : Type*} (G : SimpleGraph V) (A : List Int.CongruenceClass) :
    IsIntersectionGraph G A =
      ((∀ c ∈ A, 0 < c.modulus) ∧
        ∃ e : V ≃ Fin A.length, ∀ ⦃u v : V⦄, u ≠ v →
          (G.Adj u v ↔ ¬ (A.get (e u)).Disjoint (A.get (e v)))) := rfl

/-- Characterization of `IsIntersectionGraph`. -/
@[simp, grind =] lemma isIntersectionGraph_iff {V : Type*} (G : SimpleGraph V)
    (A : List Int.CongruenceClass) :
    IsIntersectionGraph G A ↔
      (∀ c ∈ A, 0 < c.modulus) ∧
      ∃ e : V ≃ Fin A.length, ∀ ⦃u v : V⦄, u ≠ v →
        (G.Adj u v ↔ ¬ (A.get (e u)).Disjoint (A.get (e v))) := Iff.rfl

end Definitions

section IntersectionGraphHelly

private lemma dvd_lcm_iff_of_pos {x a b : ℕ} (hx : x ∣ Nat.lcm a b) (ha : 0 < a) (hb : 0 < b) :
    ∀ p k : ℕ, p.Prime → p ^ k ∣ x → p ^ k ∣ a ∨ p ^ k ∣ b := by
  intro p k hp hpk
  have hl : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha.ne' hb.ne'
  have h1 : p ^ k ∣ Nat.lcm a b := hpk.trans hx
  rw [hp.pow_dvd_iff_le_factorization hl, Nat.factorization_lcm ha.ne' hb.ne'] at h1
  simp only [Finsupp.sup_apply, le_sup_iff] at h1
  rcases h1 with h | h
  · left; exact (hp.pow_dvd_iff_le_factorization ha.ne').mpr h
  · right; exact (hp.pow_dvd_iff_le_factorization hb.ne').mpr h

private lemma gcd_lcm_dvd_lcm_gcd {a b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    Nat.gcd a (Nat.lcm b c) ∣ Nat.lcm (Nat.gcd a b) (Nat.gcd a c) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  rw [Nat.dvd_gcd_iff] at hpk
  rcases dvd_lcm_iff_of_pos hpk.2 hb hc p k hp dvd_rfl with hpb | hpc
  · exact (Nat.dvd_gcd hpk.1 hpb).trans (Nat.dvd_lcm_left _ _)
  · exact (Nat.dvd_gcd hpk.1 hpc).trans (Nat.dvd_lcm_right _ _)

private lemma exists_common_covered_of_pairwise_not_disjoint
    (S : List Int.CongruenceClass) (hpos : ∀ c ∈ S, 0 < c.modulus)
    (hpair : ∀ i j : Fin S.length, ¬ (S.get i).Disjoint (S.get j)) :
    ∃ x : ℤ, ∀ i : Fin S.length, (S.get i).Covers x := by
  induction S with
  | nil => exact ⟨0, fun i ↦ Fin.elim0 i⟩
  | cons c T ih =>
    have hposT : ∀ d ∈ T, 0 < d.modulus := fun d hd ↦ hpos d (List.mem_cons_of_mem c hd)
    have hpairT : ∀ i j : Fin T.length, ¬ (T.get i).Disjoint (T.get j) :=
      fun i j ↦ hpair i.succ j.succ
    obtain ⟨y, hy⟩ := ih hposT hpairT
    let M := Int.CongruenceClass.lcmModuli T
    have hc_not_disj : ∀ j : Fin T.length, ¬ c.Disjoint (T.get j) := fun j ↦ hpair 0 j.succ
    have hmod_gcd : ∀ j : Fin T.length,
        c.residue ≡ y [ZMOD (Nat.gcd c.modulus (T.get j).modulus : ℤ)] := by
      intro j
      have hnot := hc_not_disj j
      rw [Int.CongruenceClass.disjoint_iff_not_modEq_gcd, not_not] at hnot
      have hjy : y ≡ (T.get j).residue [ZMOD ((T.get j).modulus : ℤ)] := hy j
      have hjy_gcd : y ≡ (T.get j).residue [ZMOD (Nat.gcd c.modulus (T.get j).modulus : ℤ)] :=
        hjy.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
      exact hnot.trans hjy_gcd.symm
    have hc_y_mod_gcdM : c.residue ≡ y [ZMOD ↑(Int.gcd (c.modulus : ℤ) (M : ℤ))] := by
      rw [Int.gcd_natCast_natCast, Int.modEq_iff_dvd]
      have hlist_dvd : ∀ d ∈ T, Nat.gcd c.modulus d.modulus ∣ (y - c.residue).natAbs := by
        intro d hd
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hd
        exact Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp (hmod_gcd j))
      have hfold_dvd : Nat.gcd c.modulus M ∣ (y - c.residue).natAbs := by
        have hM_dvd : ∀ (U : List Int.CongruenceClass),
            (∀ d ∈ U, 0 < d.modulus) →
            (∀ d ∈ U, Nat.gcd c.modulus d.modulus ∣ (y - c.residue).natAbs) →
            Nat.gcd c.modulus (Int.CongruenceClass.lcmModuli U) ∣
              (y - c.residue).natAbs := by
          intro U hUpos hU
          induction U with
          | nil =>
            rw [Int.CongruenceClass.lcmModuli_nil, Nat.gcd_one_right]
            exact one_dvd _
          | cons d U' ihU =>
            have hd_pos : 0 < d.modulus := hUpos d List.mem_cons_self
            have hU'_pos : ∀ e ∈ U', 0 < e.modulus :=
              fun e he ↦ hUpos e (List.mem_cons_of_mem d he)
            have hM'_pos : 0 < Int.CongruenceClass.lcmModuli U' :=
              Int.CongruenceClass.lcmModuli_pos hU'_pos
            rw [Int.CongruenceClass.lcmModuli_cons]
            exact (gcd_lcm_dvd_lcm_gcd hd_pos hM'_pos).trans
              (Nat.lcm_dvd (hU d List.mem_cons_self)
                (ihU hU'_pos fun e he ↦ hU e (List.mem_cons_of_mem d he)))
        exact hM_dvd T hposT hlist_dvd
      exact Int.natCast_dvd.mpr hfold_dvd
    obtain ⟨z, hzc, hzy⟩ := Int.exists_modEq_and_modEq_of_modEq_gcd hc_y_mod_gcdM
    refine ⟨z, fun i ↦ ?_⟩
    cases i using Fin.cases with
    | zero => exact hzc
    | succ j =>
      have hj_dvd : ((T.get j).modulus : ℤ) ∣ (M : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Int.CongruenceClass.dvd_lcmModuli (T.get_mem j))
      exact (hzy.of_dvd hj_dvd).trans (hy j)

/-- For a finite simple graph `G` that is an intersection graph of a congruence-class system
`A`, its clique number equals the maximum covering multiplicity `maxCoveringWeight A`. -/
theorem cliqueNum_eq_maxCoveringWeight {V : Type*} [Finite V] {G : SimpleGraph V}
    {A : List Int.CongruenceClass} (hinter : IsIntersectionGraph G A) :
    G.cliqueNum = maxCoveringWeight A := by
  classical
  have := Fintype.ofFinite V
  rcases hinter with ⟨hposA, e, hadj_iff⟩
  apply le_antisymm
  · obtain ⟨Ω, hΩ⟩ := G.exists_isNClique_cliqueNum
    let idxs : List (Fin A.length) := Ω.toList.map e
    let S : List Int.CongruenceClass := idxs.map A.get
    have hposS : ∀ d ∈ S, 0 < d.modulus := by
      intro d hd
      rw [List.mem_map] at hd
      obtain ⟨j, _, rfl⟩ := hd
      exact hposA _ (A.get_mem j)
    have hpairS : ∀ i j : Fin S.length, ¬ (S.get i).Disjoint (S.get j) := by
      intro i j
      have hi_mem : idxs[i.1]'(by simpa [S] using i.2) ∈ idxs := List.getElem_mem _
      have hj_mem : idxs[j.1]'(by simpa [S] using j.2) ∈ idxs := List.getElem_mem _
      rw [List.mem_map] at hi_mem hj_mem
      obtain ⟨u, hu, hu_eq⟩ := hi_mem
      obtain ⟨v, hv, hv_eq⟩ := hj_mem
      have huΩ : u ∈ Ω := Ω.mem_toList.mp hu
      have hvΩ : v ∈ Ω := Ω.mem_toList.mp hv
      have hSi : S.get i = A.get (e u) := by
        simp only [S, List.get_eq_getElem, List.getElem_map, hu_eq]
      have hSj : S.get j = A.get (e v) := by
        simp only [S, List.get_eq_getElem, List.getElem_map, hv_eq]
      rw [hSi, hSj]
      by_cases huv : u = v
      · subst huv
        intro hdisj
        exact hdisj (A.get (e u)).residue
          ⟨Int.CongruenceClass.covers_residue _, Int.CongruenceClass.covers_residue _⟩
      · exact (hadj_iff huv).mp (hΩ.isClique huΩ hvΩ huv)
    obtain ⟨x, hx⟩ := exists_common_covered_of_pairwise_not_disjoint S hposS hpairS
    let K : Finset (Fin A.length) := Ω.image e
    have hK_card : K.card = Ω.card := Finset.card_image_of_injective Ω e.injective
    have hK_sub : K ⊆ Finset.univ.filter (fun k : Fin A.length ↦ (A.get k).Covers x) := by
      intro k hk
      simp only [Finset.mem_image, K] at hk
      obtain ⟨u, huΩ, rfl⟩ := hk
      have hu_mem : e u ∈ idxs := List.mem_map.mpr ⟨u, Ω.mem_toList.mpr huΩ, rfl⟩
      obtain ⟨n, hn, hn_eq⟩ := List.mem_iff_getElem.mp hu_mem
      have hcov := hx ⟨n, by simpa [S] using hn⟩
      have hSn : S.get ⟨n, by simpa [S] using hn⟩ = A.get (e u) := by
        simp only [S, List.get_eq_getElem, List.getElem_map, hn_eq]
      rw [hSn] at hcov
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov⟩
    have hle_wt : Ω.card ≤ coveringWeight A x := by
      rw [← hK_card, coveringWeight_def]
      exact Finset.card_le_card hK_sub
    have hle_max := le_trans hle_wt (coveringWeight_le_maxCoveringWeight A x)
    rwa [hΩ.card_eq] at hle_max
  · obtain ⟨x, hx⟩ := exists_coveringWeight_eq_maxCoveringWeight A
    let K : Finset (Fin A.length) := Finset.univ.filter fun i : Fin A.length ↦ (A.get i).Covers x
    let Ω : Finset V := K.image e.symm
    have hΩ_card : Ω.card = maxCoveringWeight A := by
      rw [Finset.card_image_of_injective K e.symm.injective, ← hx, coveringWeight_def]
    have hΩ_clique : G.IsClique (Ω : Set V) := by
      intro u hu v hv huv
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, Ω, K] at hu hv
      obtain ⟨iu, hiu, rfl⟩ := hu
      obtain ⟨iv, hiv, rfl⟩ := hv
      refine (hadj_iff huv).mpr ?_
      intro hdisj
      simp only [Equiv.apply_symm_apply] at hdisj
      exact hdisj x ⟨hiu, hiv⟩
    rw [← hΩ_card]
    exact hΩ_clique.card_le_cliqueNum

end IntersectionGraphHelly

section Lemma31

private lemma exists_distinct_primes_gt (k M : ℕ) :
    ∃ p : Fin k → ℕ, Injective p ∧ ∀ i : Fin k, M < p i ∧ (p i).Prime := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun a _ _ ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩
  | succ k ih =>
    obtain ⟨p, hp_inj, hp_prop⟩ := ih
    let maxP := Finset.univ.sup p
    obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max M maxP + 1)
    let p' : Fin (k + 1) → ℕ := Fin.snoc p q
    have hlt_q : ∀ i : Fin k, p i < q := by
      intro i
      have h1 : p i ≤ maxP := Finset.le_sup (f := p) (Finset.mem_univ i)
      omega
    refine ⟨p', ?_, ?_⟩
    · intro i j hij
      cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => rfl
        | cast j' =>
          simp only [p', Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact absurd hij.symm (hlt_q j').ne
      | cast i' =>
        cases j using Fin.lastCases with
        | last =>
          simp only [p', Fin.snoc_castSucc, Fin.snoc_last] at hij
          exact absurd hij (hlt_q i').ne
        | cast j' =>
          simp only [p', Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (hp_inj hij)
    · intro i
      cases i using Fin.lastCases with
      | last =>
        simp only [p', Fin.snoc_last]
        exact ⟨by omega, hq_prime⟩
      | cast i' =>
        simp only [p', Fin.snoc_castSucc]
        exact hp_prop i'

private lemma not_dvd_of_lt_prime {m p : ℕ} (hm : 0 < m) (hmp : m < p) : ¬ p ∣ m := by
  intro hdvd
  have hle := Nat.le_of_dvd hm hdvd
  omega

private lemma mem_le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_max_left _ _
    · exact le_trans (ih hx') (le_max_right _ _)

private lemma intersectionGraph_succ_step {m : ℕ} (K : SimpleGraph (Fin (m + 1)))
    (A' : List Int.CongruenceClass) (hlen' : A'.length = m)
    (hpos' : ∀ c ∈ A', 0 < c.modulus)
    (hadj' : ∀ ⦃i j : Fin m⦄, i ≠ j →
      ((K.comap Fin.castSuccEmb).Adj i j ↔
        ¬ (A'.get (i.cast hlen'.symm)).Disjoint (A'.get (j.cast hlen'.symm)))) :
    ∃ A : List Int.CongruenceClass,
      ∃ hlen : A.length = m + 1, (∀ c ∈ A, 0 < c.modulus) ∧
      ∀ ⦃i j : Fin (m + 1)⦄, i ≠ j →
        (K.Adj i j ↔ ¬ (A.get (i.cast hlen.symm)).Disjoint (A.get (j.cast hlen.symm))) := by
  classical
  let maxMod := (A'.map Int.CongruenceClass.modulus).foldr max 0
  obtain ⟨p, hp_inj, hp_prop⟩ := exists_distinct_primes_gt m maxMod
  have hmod_lt : ∀ i k : Fin m, (A'.get (i.cast hlen'.symm)).modulus < p k := fun i k ↦
    lt_of_le_of_lt (mem_le_foldr_max (List.mem_map.mpr ⟨_, A'.get_mem _, rfl⟩)) (hp_prop k).1
  have hcop_mod_p : ∀ i k : Fin m,
      Nat.Coprime (A'.get (i.cast hlen'.symm)).modulus (p k) := fun i k ↦
    ((hp_prop k).2.coprime_iff_not_dvd.mpr
      (not_dvd_of_lt_prime (hpos' _ (A'.get_mem _)) (hmod_lt i k))).symm
  let newClass : Fin m → Int.CongruenceClass := fun i ↦
    let c' := A'.get (i.cast hlen'.symm)
    ⟨((Nat.chineseRemainder (hcop_mod_p i i)
      (Int.toNat (c'.residue % c'.modulus)) 1).1 : ℤ), c'.modulus * p i⟩
  have hnewClass_mod_old : ∀ i : Fin m,
      (newClass i).residue ≡ (A'.get (i.cast hlen'.symm)).residue
        [ZMOD ((A'.get (i.cast hlen'.symm)).modulus : ℤ)] := fun i ↦ by
    let c' := A'.get (i.cast hlen'.symm)
    have hc'_pos : (0 : ℤ) < c'.modulus := Nat.cast_pos.mpr (hpos' _ (A'.get_mem _))
    have hrem : ((c'.residue % (c'.modulus : ℤ)).toNat : ℤ) = c'.residue % c'.modulus :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hc'_pos.ne')
    have hz1 := Int.natCast_modEq_iff.mpr
      (Nat.chineseRemainder (hcop_mod_p i i) (Int.toNat (c'.residue % c'.modulus)) 1).2.1
    rw [hrem] at hz1
    exact hz1.trans (Int.mod_modEq c'.residue c'.modulus)
  have hnewClass_mod_p : ∀ i : Fin m, (newClass i).residue ≡ (1 : ℤ) [ZMOD (p i : ℤ)] :=
    fun i ↦ Int.natCast_modEq_iff.mpr (Nat.chineseRemainder (hcop_mod_p i i) _ 1).2.2
  let aLastTarget : Fin m → ℕ := fun i ↦ if K.Adj i.castSucc (Fin.last m) then 1 else 0
  have hp_pos_all : ∀ i ∈ (Finset.univ : Finset (Fin m)), p i ≠ 0 :=
    fun i _ ↦ (hp_prop i).2.ne_zero
  have hp_pair_coprime : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).Pairwise
      (Function.onFun Nat.Coprime p) := fun i _ j _ hij ↦
    (Nat.coprime_primes (hp_prop i).2 (hp_prop j).2).mpr (fun h ↦ hij (hp_inj h))
  let zLast := Nat.chineseRemainderOfFinset aLastTarget p Finset.univ hp_pos_all hp_pair_coprime
  let pProd : ℕ := ∏ i : Fin m, p i
  let cLast : Int.CongruenceClass := ⟨(zLast.1 : ℤ), pProd⟩
  let A : List Int.CongruenceClass := (List.ofFn newClass) ++ [cLast]
  have hlen : A.length = m + 1 := by simp [A]
  have hA_get_castSucc : ∀ i : Fin m, A.get (i.castSucc.cast hlen.symm) = newClass i := fun i ↦ by
    simp only [A, List.get_eq_getElem, Fin.val_cast, Fin.val_castSucc]
    rw [List.getElem_append_left (by simp [i.isLt]), List.getElem_ofFn]
  have hA_get_last : A.get ((Fin.last m).cast hlen.symm) = cLast := by
    simp only [A, List.get_eq_getElem, Fin.val_cast, Fin.val_last]
    rw [List.getElem_append_right (by simp)]
    simp
  have hgcd_last' : ∀ j : Fin m, Nat.gcd cLast.modulus (newClass j).modulus = p j := fun j ↦ by
    have hprod_eq : cLast.modulus = (∏ k ∈ Finset.univ.erase j, p k) * p j :=
      (Finset.prod_erase_mul Finset.univ p (Finset.mem_univ j)).symm
    have hcop_rest : Nat.Coprime (∏ k ∈ Finset.univ.erase j, p k) (newClass j).modulus := by
      refine Nat.Coprime.prod_left fun k hk ↦ ?_
      have hcop_pk_pj : Nat.Coprime (p k) (p j) :=
        (Nat.coprime_primes (hp_prop k).2 (hp_prop j).2).mpr
          (fun h ↦ Finset.ne_of_mem_erase hk (hp_inj h))
      exact (hcop_mod_p j k).symm.mul_right hcop_pk_pj
    change Nat.gcd pProd ((newClass j).modulus) = p j
    rw [show pProd = (∏ k ∈ Finset.univ.erase j, p k) * p j from hprod_eq,
      hcop_rest.gcd_mul_left_cancel (p j)]
    exact Nat.gcd_eq_left (Nat.dvd_mul_left _ _)
  have hgcd_pair : ∀ {i j : Fin m}, i ≠ j →
      Nat.gcd (newClass i).modulus (newClass j).modulus =
        Nat.gcd (A'.get (i.cast hlen'.symm)).modulus
          (A'.get (j.cast hlen'.symm)).modulus := fun {i j} hij ↦ by
    have hcop_pi_pj : Nat.Coprime (p i) (p j) :=
      (Nat.coprime_primes (hp_prop i).2 (hp_prop j).2).mpr (fun h ↦ hij (hp_inj h))
    have hcop_pi_nj : Nat.Coprime (p i) (newClass j).modulus :=
      (hcop_mod_p j i).symm.mul_right hcop_pi_pj
    change Nat.gcd ((A'.get (i.cast hlen'.symm)).modulus * p i)
      ((A'.get (j.cast hlen'.symm)).modulus * p j) =
      Nat.gcd (A'.get (i.cast hlen'.symm)).modulus (A'.get (j.cast hlen'.symm)).modulus
    rw [hcop_pi_nj.gcd_mul_right_cancel, (hcop_mod_p i j).symm.gcd_mul_right_cancel_right]
  have hlast_iff : ∀ j : Fin m,
      K.Adj j.castSucc (Fin.last m) ↔ ¬ cLast.Disjoint (newClass j) := fun j ↦ by
    rw [Int.CongruenceClass.disjoint_iff_not_modEq_gcd, not_not, hgcd_last' j]
    have hmod1 : cLast.residue ≡ (aLastTarget j : ℤ) [ZMOD (p j : ℤ)] :=
      Int.natCast_modEq_iff.mpr (zLast.2 j (Finset.mem_univ j))
    have hmod2 := hnewClass_mod_p j
    have hiff : cLast.residue ≡ (newClass j).residue [ZMOD (p j : ℤ)] ↔
        (aLastTarget j : ℤ) ≡ (1 : ℤ) [ZMOD (p j : ℤ)] :=
      ⟨fun h ↦ hmod1.symm.trans (h.trans hmod2), fun h ↦ hmod1.trans (h.trans hmod2.symm)⟩
    rw [hiff]
    by_cases hadj : K.Adj j.castSucc (Fin.last m)
    · simp [aLastTarget, hadj]
    · simp only [aLastTarget, hadj, ↓reduceIte, Nat.cast_zero]
      refine ⟨False.elim, fun h01 ↦ ?_⟩
      rw [Int.modEq_iff_dvd, sub_zero] at h01
      have hle := Int.le_of_dvd (by omega) h01
      have hp2 : 2 ≤ p j := (hp_prop j).2.two_le
      omega
  refine ⟨A, hlen, ?_, ?_⟩
  · intro c hc
    simp only [A, List.mem_append, List.mem_ofFn, List.mem_singleton] at hc
    rcases hc with ⟨i, rfl⟩ | rfl
    · exact Nat.mul_pos (hpos' _ (A'.get_mem _)) (hp_prop i).2.pos
    · exact Finset.prod_pos (s := Finset.univ) fun i _ ↦ (hp_prop i).2.pos
  · intro i j hij
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => exact (hij rfl).elim
      | cast j' => rw [hA_get_last, hA_get_castSucc j', K.adj_comm]; exact hlast_iff j'
    | cast i' =>
      cases j using Fin.lastCases with
      | last =>
        rw [hA_get_castSucc i', hA_get_last]
        have hcomm : ¬ (newClass i').Disjoint cLast ↔ ¬ cLast.Disjoint (newClass i') := by
          simp only [Int.CongruenceClass.disjoint_iff, and_comm]
        rw [hcomm]
        exact hlast_iff i'
      | cast j' =>
        have hij' : i' ≠ j' := fun h ↦ hij (congrArg Fin.castSucc h)
        rw [hA_get_castSucc i', hA_get_castSucc j']
        rw [show K.Adj i'.castSucc j'.castSucc ↔ (K.comap Fin.castSuccEmb).Adj i' j' from
          Iff.rfl, hadj' hij', Int.CongruenceClass.disjoint_iff_not_modEq_gcd,
          Int.CongruenceClass.disjoint_iff_not_modEq_gcd, not_not, not_not, hgcd_pair hij']
        have hi_mod := (hnewClass_mod_old i').of_dvd
          (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left
            (A'.get (i'.cast hlen'.symm)).modulus (A'.get (j'.cast hlen'.symm)).modulus))
        have hj_mod := (hnewClass_mod_old j').of_dvd
          (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right
            (A'.get (i'.cast hlen'.symm)).modulus (A'.get (j'.cast hlen'.symm)).modulus))
        exact ⟨fun h ↦ (hi_mod.trans h).trans hj_mod.symm,
          fun h ↦ (hi_mod.symm.trans h).trans hj_mod⟩

/-- Every finite simple graph `G` is an intersection graph of a finite system `A` of
congruence classes with positive moduli. -/
theorem exists_intersectionGraph_system {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ A : List Int.CongruenceClass, IsIntersectionGraph G A := by
  classical
  have := Fintype.ofFinite V
  let s := Fintype.card V
  let eV : V ≃ Fin s := Fintype.equivFin V
  let H : SimpleGraph (Fin s) := G.comap eV.symm
  have hfin : ∀ m : ℕ, ∀ K : SimpleGraph (Fin m),
      ∃ A : List Int.CongruenceClass,
        ∃ hlen : A.length = m, (∀ c ∈ A, 0 < c.modulus) ∧
        ∀ ⦃i j : Fin m⦄, i ≠ j →
          (K.Adj i j ↔ ¬ (A.get (i.cast hlen.symm)).Disjoint (A.get (j.cast hlen.symm))) := by
    intro m
    induction m with
    | zero => exact fun _ ↦ ⟨[], rfl, fun _ hc ↦ by simp at hc, fun i _ _ ↦ Fin.elim0 i⟩
    | succ m ih =>
      intro K
      obtain ⟨A', hlen', hpos', hadj'⟩ := ih (K.comap Fin.castSuccEmb)
      exact intersectionGraph_succ_step K A' hlen' hpos' hadj'
  obtain ⟨A, hlen, hpos, hadj⟩ := hfin s H
  refine ⟨A, hpos, eV.trans (finCongr hlen.symm), fun u v huv ↦ ?_⟩
  have heuv : eV u ≠ eV v := fun h ↦ huv (eV.injective h)
  have hG_iff : G.Adj u v ↔ H.Adj (eV u) (eV v) := by simp [H, eV]
  rw [hG_iff]
  exact hadj heuv

end Lemma31

section ExactMCoverTheorem

private lemma coveringWeight_const_replicate_lcm (A : List Int.CongruenceClass)
    (hpos : ∀ c ∈ A, 0 < c.modulus) (m : ℕ) (hm : maxCoveringWeight A = m) :
    ∃ B : List Int.CongruenceClass,
      (∀ c ∈ B, 0 < c.modulus) ∧
      ∀ x : ℤ, coveringWeight (A ++ B) x = m := by
  let N := Int.CongruenceClass.lcmModuli A
  have hN_pos : 0 < N := Int.CongruenceClass.lcmModuli_pos hpos
  have hN_dvd : ∀ c ∈ A, (c.modulus : ℤ) ∣ (N : ℤ) := fun c hc ↦
    Int.natCast_dvd_natCast.mpr (Int.CongruenceClass.dvd_lcmModuli hc)
  let padForRem : Fin N → List Int.CongruenceClass := fun r ↦
    List.replicate (m - coveringWeight A (r.1 : ℤ)) ⟨(r.1 : ℤ), N⟩
  let B : List Int.CongruenceClass := (List.finRange N).flatMap padForRem
  have hB_pos : ∀ c ∈ B, 0 < c.modulus := by
    intro c hc
    rw [List.mem_flatMap] at hc
    obtain ⟨r, _, hcr⟩ := hc
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hcr
    exact hN_pos
  have hcover_rep : ∀ (n : ℕ) (a : Int.CongruenceClass) (x : ℤ),
      coveringWeight (List.replicate n a) x = if a.Covers x then n else 0 := by
    intro n a x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, coveringWeight_cons, ih]
      split_ifs <;> omega
  have hcover_B_of_fin : ∀ r₀ : Fin N,
      coveringWeight B (r₀.1 : ℤ) = m - coveringWeight A (r₀.1 : ℤ) := by
    intro r₀
    have hflat_weight : ∀ (L : List (Fin N)) (f : Fin N → List Int.CongruenceClass) (x : ℤ),
        coveringWeight (L.flatMap f) x = (L.map (fun r ↦ coveringWeight (f r) x)).sum := by
      intro L f x
      induction L with
      | nil => simp
      | cons a L ih =>
        rw [List.flatMap_cons, List.map_cons, List.sum_cons, coveringWeight_append, ih]
    rw [hflat_weight]
    have hsum_fin : ((List.finRange N).map
        (fun r ↦ coveringWeight (padForRem r) (r₀.1 : ℤ))).sum =
        ∑ r : Fin N, coveringWeight (padForRem r) (r₀.1 : ℤ) := by
      rw [← List.sum_ofFn (f := fun i : Fin N ↦ coveringWeight (padForRem i) (r₀.1 : ℤ)),
        List.ofFn_eq_map]
    rw [hsum_fin, Finset.sum_eq_single r₀]
    · simp only [padForRem, hcover_rep]
      rw [ite_eq_left (Int.CongruenceClass.covers_residue _)]
    · intro r _ hrne
      simp only [padForRem, hcover_rep]
      split_ifs with hcov
      · exfalso
        have hmod : (r₀.1 : ℤ) ≡ (r.1 : ℤ) [ZMOD (N : ℤ)] := hcov
        have hmodN : r₀.1 ≡ r.1 [MOD N] := Int.natCast_modEq_iff.mp hmod
        exact hrne (Fin.ext (hmodN.eq_of_lt_of_lt r₀.2 r.2).symm)
      · rfl
    · intro hnot
      exact absurd (Finset.mem_univ r₀) hnot
  have hB_dvd : ∀ c ∈ B, (c.modulus : ℤ) ∣ (N : ℤ) := by
    intro c hc
    rw [List.mem_flatMap] at hc
    obtain ⟨r, _, hcr⟩ := hc
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hcr
    exact dvd_refl (N : ℤ)
  refine ⟨B, hB_pos, fun x ↦ ?_⟩
  have hN_zpos : (0 : ℤ) < N := Nat.cast_pos.mpr hN_pos
  let rval : ℕ := (x % (N : ℤ)).toNat
  have hrval_lt : rval < N :=
    (Int.toNat_lt (Int.emod_nonneg x hN_zpos.ne')).mpr (Int.emod_lt_of_pos x hN_zpos)
  let r₀ : Fin N := ⟨rval, hrval_lt⟩
  have hr₀_eq : (r₀.1 : ℤ) = x % (N : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg x hN_zpos.ne')
  have hx_decomp : x = (r₀.1 : ℤ) + (N : ℤ) * (x / (N : ℤ)) := by
    rw [hr₀_eq]
    have hed := Int.emod_add_mul_ediv x (N : ℤ)
    omega
  have hper_AB : ∀ c ∈ A ++ B, (c.modulus : ℤ) ∣ ((N : ℤ) * (x / (N : ℤ))) := by
    intro c hc
    have hc_dvd : (c.modulus : ℤ) ∣ (N : ℤ) := by
      rcases List.mem_append.mp hc with hcA | hcB
      · exact hN_dvd c hcA
      · exact hB_dvd c hcB
    exact dvd_mul_of_dvd_left hc_dvd _
  rw [hx_decomp, coveringWeight_add_multiple hper_AB (r₀.1 : ℤ), coveringWeight_append,
    hcover_B_of_fin r₀]
  have hle : coveringWeight A (r₀.1 : ℤ) ≤ m := by
    rw [← hm]
    exact coveringWeight_le_maxCoveringWeight A (r₀.1 : ℤ)
  omega

private lemma perm_append_split {α : Type*} :
    ∀ (X₁ X₂ Y₁ Y₂ : List α), (X₁ ++ X₂).Perm (Y₁ ++ Y₂) →
      ∃ C₁ C₂ D₁ D₂ : List α,
        X₁.Perm (C₁ ++ C₂) ∧ X₂.Perm (D₁ ++ D₂) ∧
        Y₁.Perm (C₁ ++ D₁) ∧ Y₂.Perm (C₂ ++ D₂) := by
  classical
  intro X₁
  induction X₁ with
  | nil =>
    intro X₂ Y₁ Y₂ hp
    exact ⟨[], [], Y₁, Y₂, List.Perm.refl [], by simpa using hp, List.Perm.refl _,
      List.Perm.refl _⟩
  | cons a X₁' ih =>
    intro X₂ Y₁ Y₂ hp
    have ha_mem : a ∈ Y₁ ++ Y₂ := hp.subset List.mem_cons_self
    rcases List.mem_append.mp ha_mem with ha1 | ha2
    · have hY₁' : Y₁.Perm (a :: Y₁.erase a) := List.perm_cons_erase ha1
      have hp_step : (a :: (X₁' ++ X₂)).Perm (a :: (Y₁.erase a ++ Y₂)) :=
        hp.trans (hY₁'.append_right Y₂)
      have hp' : (X₁' ++ X₂).Perm (Y₁.erase a ++ Y₂) := (List.perm_cons a).mp hp_step
      obtain ⟨C₁, C₂, D₁, D₂, hX₁, hX₂, hY₁, hY₂⟩ := ih X₂ (Y₁.erase a) Y₂ hp'
      refine ⟨a :: C₁, C₂, D₁, D₂, hX₁.cons a, hX₂, ?_, hY₂⟩
      exact hY₁'.trans (hY₁.cons a)
    · have hY₂' : Y₂.Perm (a :: Y₂.erase a) := List.perm_cons_erase ha2
      have hp_step : (a :: (X₁' ++ X₂)).Perm (a :: (Y₁ ++ Y₂.erase a)) :=
        hp.trans ((hY₂'.append_left Y₁).trans List.perm_middle)
      have hp' : (X₁' ++ X₂).Perm (Y₁ ++ Y₂.erase a) := (List.perm_cons a).mp hp_step
      obtain ⟨C₁, C₂, D₁, D₂, hX₁, hX₂, hY₁, hY₂⟩ := ih X₂ Y₁ (Y₂.erase a) hp'
      refine ⟨C₁, a :: C₂, D₁, D₂,
        (hX₁.cons a).trans (List.perm_middle (a := a) (l₁ := C₁) (l₂ := C₂)).symm,
        hX₂, hY₁, hY₂'.trans (hY₂.cons a)⟩

private lemma perm_map_exists {α β : Type*} (f : α → β) (X : List α) (Y : List β)
    (h : (X.map f).Perm Y) : ∃ X' : List α, X.Perm X' ∧ X'.map f = Y := by
  classical
  induction Y generalizing X with
  | nil =>
    have hm : X.map f = [] := List.perm_nil.mp h
    have hx : X = [] := List.map_eq_nil_iff.mp hm
    subst hx
    exact ⟨[], List.Perm.refl [], rfl⟩
  | cons y Y' ih =>
    have hy : y ∈ X.map f := h.symm.subset List.mem_cons_self
    obtain ⟨x, hxX, rfl⟩ := List.mem_map.mp hy
    have hX : X.Perm (x :: X.erase x) := List.perm_cons_erase hxX
    have hp : (f x :: (X.erase x).map f).Perm (f x :: Y') :=
      (hX.map f).symm.trans h
    have hp' : ((X.erase x).map f).Perm Y' := (List.perm_cons (f x)).mp hp
    obtain ⟨X', hX'p, hX'm⟩ := ih (X.erase x) hp'
    exact ⟨x :: X', hX.trans (hX'p.cons x), by simp [hX'm]⟩

private lemma maxCoveringWeight_mono_perm_append
    {A B : List Int.CongruenceClass} (h : ∃ C, B.Perm (A ++ C)) :
    maxCoveringWeight A ≤ maxCoveringWeight B := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨x, hx⟩ := exists_coveringWeight_eq_maxCoveringWeight A
  rw [← hx]
  have h1 : coveringWeight A x ≤ coveringWeight (A ++ C) x := by
    rw [coveringWeight_append]; omega
  have h2 : coveringWeight (A ++ C) x = coveringWeight B x :=
    coveringWeight_of_perm hC.symm x
  exact le_trans (by omega) (coveringWeight_le_maxCoveringWeight B x)

private lemma induce_cliqueNum_eq_maxCoveringWeight {V : Type*} [Finite V] {G : SimpleGraph V}
    {A : List Int.CongruenceClass} (hposA : ∀ c ∈ A, 0 < c.modulus) (he : V ≃ Fin A.length)
    (hadj_iff : ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ ¬ (A.get (he u)).Disjoint (A.get (he v))))
    (Vi : Set V) (Ji : List (Fin A.length)) (Ai : List Int.CongruenceClass)
    (hVi_iff : ∀ u, u ∈ Vi ↔ he u ∈ Ji) (hJi_nod : Ji.Nodup) (hJi_map : Ji.map A.get = Ai) :
    (G.induce Vi).cliqueNum = maxCoveringWeight Ai := by
  classical
  have hinter_i : IsIntersectionGraph (G.induce Vi) Ai := by
    refine ⟨fun c hc ↦ ?_, ?_⟩
    · rw [← hJi_map, List.mem_map] at hc
      obtain ⟨idx, _, rfl⟩ := hc
      exact hposA _ (A.get_mem idx)
    · let e1 : Vi ≃ {idx : Fin A.length // idx ∈ Ji} :=
        { toFun := fun u ↦ ⟨he u.1, (hVi_iff u.1).mp u.2⟩
          invFun := fun idx ↦ ⟨he.symm idx.1, (hVi_iff _).mpr (by simpa using idx.2)⟩
          left_inv := fun u ↦ Subtype.ext (he.symm_apply_apply u.1)
          right_inv := fun idx ↦ Subtype.ext (he.apply_symm_apply idx.1) }
      let e2 : Fin Ji.length ≃ {idx : Fin A.length // idx ∈ Ji} :=
        { toFun := fun k ↦ ⟨Ji.get k, Ji.get_mem k⟩
          invFun := fun idx ↦ ⟨Ji.idxOf idx.1, List.idxOf_lt_length_iff.mpr idx.2⟩
          left_inv := fun k ↦ Fin.ext (by
            simp only [List.get_eq_getElem]
            exact List.Nodup.idxOf_getElem hJi_nod k.1 k.2)
          right_inv := fun idx ↦ Subtype.ext (by
            simp only [List.get_eq_getElem, List.getElem_idxOf]) }
      have hlen_eq : Ji.length = Ai.length := by rw [← hJi_map, List.length_map]
      let eSub : Vi ≃ Fin Ai.length := (e1.trans e2.symm).trans (finCongr hlen_eq)
      refine ⟨eSub, fun u v huv ↦ ?_⟩
      have hget_eq : ∀ w : Vi, Ai.get (eSub w) = A.get (he w.1) := fun w ↦ by
        have he2_eq : Ji.get (e2.symm (e1 w)) = he w.1 :=
          congrArg Subtype.val (e2.apply_symm_apply (e1 w))
        have hidx_val : (eSub w).1 = (e2.symm (e1 w)).1 := by simp [eSub]
        have h1 : Ai[(eSub w).1] = (Ji.map A.get)[(e2.symm (e1 w)).1]'(by
            rw [List.length_map]; exact (e2.symm (e1 w)).2) := by
          subst hJi_map; simp only [hidx_val]
        simp only [List.get_eq_getElem, List.getElem_map] at h1 he2_eq ⊢
        rw [h1, he2_eq]
      rw [hget_eq u, hget_eq v]
      exact hadj_iff (fun h ↦ huv (Subtype.ext h))
  exact cliqueNum_eq_maxCoveringWeight hinter_i

/-- For every `m ≥ 2`, there exists an exact `m`-cover of `ℤ` that cannot be partitioned into
two `1`-covers (for every splitting `B.Perm (B₁ ++ B₂)`, not both `B₁` and `B₂` are `1`-covers).
-/
theorem exists_exactMCover_not_union_two_oneCovers (m : ℕ) (hm : 2 ≤ m) :
    ∃ B : List Int.CongruenceClass,
      IsExactMCover m B ∧
      ∀ B₁ B₂ : List Int.CongruenceClass,
        B.Perm (B₁ ++ B₂) → ¬ (IsMCover 1 B₁ ∧ IsMCover 1 B₂) := by
  classical
  obtain ⟨V, hV_fin, G, hG_cliq, hG_part⟩ :=
    exists_graph_cliqueNum_eq_partition m 2 (by omega) le_rfl
  obtain ⟨A, hinter⟩ := exists_intersectionGraph_system G
  have hposA : ∀ c ∈ A, 0 < c.modulus := hinter.1
  obtain ⟨he, hadj_iff⟩ := hinter.2
  have hmaxA : maxCoveringWeight A = m := by
    rw [← cliqueNum_eq_maxCoveringWeight hinter, hG_cliq]
  obtain ⟨Bpad, hposBpad, hcov_exact⟩ := coveringWeight_const_replicate_lcm A hposA m hmaxA
  let B := A ++ Bpad
  refine ⟨B, ⟨?_, hcov_exact⟩, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with hcA | hcB
    · exact hposA c hcA
    · exact hposBpad c hcB
  · intro B₁ B₂ hperm ⟨h1, h2⟩
    obtain ⟨A₁, A₂, D₁, D₂, hA_perm, _, hB₁_perm, hB₂_perm⟩ :=
      perm_append_split A Bpad B₁ B₂ hperm
    have hA_fin_eq : A = (List.finRange A.length).map A.get :=
      List.ext_getElem (by simp) fun n _ _ ↦ by simp
    obtain ⟨J, hJ_perm, hJ_map⟩ :=
      perm_map_exists A.get (List.finRange A.length) (A₁ ++ A₂) (hA_fin_eq ▸ hA_perm)
    let J₁ := J.take A₁.length
    let J₂ := J.drop A₁.length
    have hJ₁_map : J₁.map A.get = A₁ := by
      rw [List.map_take, hJ_map, List.take_left]
    have hJ₂_map : J₂.map A.get = A₂ := by
      rw [List.map_drop, hJ_map, List.drop_left]
    have hJ_split : J = J₁ ++ J₂ := (List.take_append_drop A₁.length J).symm
    have hJ_nodup : J.Nodup := hJ_perm.nodup_iff.mp (List.nodup_finRange A.length)
    have hJ₁_nodup : J₁.Nodup := (List.nodup_append.mp (hJ_split ▸ hJ_nodup)).1
    have hJ₂_nodup : J₂.Nodup := (List.nodup_append.mp (hJ_split ▸ hJ_nodup)).2.1
    have hJ_disj : J₁.Disjoint J₂ := fun x hx1 hx2 ↦
      (List.nodup_append.mp (hJ_split ▸ hJ_nodup)).2.2 x hx1 x hx2 rfl
    let V₁ : Set V := {u : V | he u ∈ J₁}
    let V₂ : Set V := {u : V | he u ∈ J₂}
    let U : Fin 2 → Set V := ![V₁, V₂]
    have hU_cov : (⋃ t, U t) = Set.univ := by
      ext u
      simp only [Set.mem_iUnion, Fin.exists_fin_two, U, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_univ, iff_true, V₁, V₂]
      exact (List.mem_append.mp (hJ_split ▸ hJ_perm.mem_iff.mp (List.mem_finRange (he u))))
    have hU_disj : Pairwise (Disjoint on U) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact Set.disjoint_left.mpr fun u hu1 hu2 ↦ hJ_disj hu1 hu2
      · exact Set.disjoint_left.mpr fun u hu1 hu2 ↦ hJ_disj hu2 hu1
      · exact (hij rfl).elim
    obtain ⟨t, ht⟩ := hG_part U hU_cov hU_disj
    have hmax_ge : m ≤ max (maxCoveringWeight A₁) (maxCoveringWeight A₂) := by
      fin_cases t
      · rw [← induce_cliqueNum_eq_maxCoveringWeight hposA he hadj_iff V₁ J₁ A₁
          (fun _ ↦ Iff.rfl) hJ₁_nodup hJ₁_map, show (G.induce V₁).cliqueNum = G.cliqueNum from ht,
          hG_cliq]
        exact le_max_left _ _
      · rw [← induce_cliqueNum_eq_maxCoveringWeight hposA he hadj_iff V₂ J₂ A₂
          (fun _ ↦ Iff.rfl) hJ₂_nodup hJ₂_map, show (G.induce V₂).cliqueNum = G.cliqueNum from ht,
          hG_cliq]
        exact le_max_right _ _
    have hmax_B₁B₂ : m ≤ max (maxCoveringWeight B₁) (maxCoveringWeight B₂) := by
      have hle1 := maxCoveringWeight_mono_perm_append ⟨D₁, hB₁_perm⟩
      have hle2 := maxCoveringWeight_mono_perm_append ⟨D₂, hB₂_perm⟩
      omega
    rcases le_max_iff.mp hmax_B₁B₂ with hm1 | hm2
    · obtain ⟨x, hx⟩ := exists_coveringWeight_eq_maxCoveringWeight B₁
      have hBx : coveringWeight B x = m := hcov_exact x
      have hsplit_x : coveringWeight B x = coveringWeight B₁ x + coveringWeight B₂ x := by
        rw [coveringWeight_of_perm hperm x, coveringWeight_append]
      have hB₂_ge1 : 1 ≤ coveringWeight B₂ x := h2.2 x
      have hB₁_ge_m : m ≤ coveringWeight B₁ x := hx ▸ hm1
      omega
    · obtain ⟨x, hx⟩ := exists_coveringWeight_eq_maxCoveringWeight B₂
      have hBx : coveringWeight B x = m := hcov_exact x
      have hsplit_x : coveringWeight B x = coveringWeight B₁ x + coveringWeight B₂ x := by
        rw [coveringWeight_of_perm hperm x, coveringWeight_append]
      have hB₁_ge1 : 1 ≤ coveringWeight B₁ x := h1.2 x
      have hB₂_ge_m : m ≤ coveringWeight B₂ x := hx ▸ hm2
      omega

/-- Corollary for Porubský's exact-split formulation (`main.tex:116-119`): for every `m ≥ 2`,
there exists an exact `m`-cover of `ℤ` that cannot be split into an exact `n₁`-cover and an exact
`n₂`-cover with `1 ≤ n₁` and `1 ≤ n₂` (in particular `n₁ = n` and `n₂ = m - n` for `1 ≤ n < m`).
-/
theorem exists_exactMCover_not_union_two_exactCovers (m : ℕ) (hm : 2 ≤ m) :
    ∃ B : List Int.CongruenceClass,
      IsExactMCover m B ∧
      ∀ n₁ n₂ : ℕ, 1 ≤ n₁ → 1 ≤ n₂ →
        ∀ B₁ B₂ : List Int.CongruenceClass,
          B.Perm (B₁ ++ B₂) → ¬ (IsExactMCover n₁ B₁ ∧ IsExactMCover n₂ B₂) := by
  obtain ⟨B, hB_exact, hB_not⟩ := exists_exactMCover_not_union_two_oneCovers m hm
  refine ⟨B, hB_exact, fun n₁ n₂ hn₁ hn₂ B₁ B₂ hperm ⟨h1, h2⟩ ↦ ?_⟩
  exact hB_not B₁ B₂ hperm
    ⟨⟨h1.1, fun x ↦ hn₁.trans (h1.2 x).ge⟩, ⟨h2.1, fun x ↦ hn₂.trans (h2.2 x).ge⟩⟩

/-- Choi's explicit exact `2`-cover of `ℤ` (`main.tex:121`):
`{1(2); 0(3); 2(6); 0,4,6,8(10); 1,2,4,7,10,13(15); 5,11,12,22,23,29(30)}`. -/
def choiExactTwoCover : List Int.CongruenceClass :=
  [⟨1, 2⟩, ⟨0, 3⟩, ⟨2, 6⟩,
   ⟨0, 10⟩, ⟨4, 10⟩, ⟨6, 10⟩, ⟨8, 10⟩,
   ⟨1, 15⟩, ⟨2, 15⟩, ⟨4, 15⟩, ⟨7, 15⟩, ⟨10, 15⟩, ⟨13, 15⟩,
   ⟨5, 30⟩, ⟨11, 30⟩, ⟨12, 30⟩, ⟨22, 30⟩, ⟨23, 30⟩, ⟨29, 30⟩]

private lemma choiExactTwoCover_covers_fin30 (r : Fin 30) :
    coveringWeight choiExactTwoCover (r.1 : ℤ) = 2 := by
  fin_cases r <;> decide

/-- Choi's system `choiExactTwoCover` is an exact `2`-cover of `ℤ`. -/
theorem isExactMCover_choiExactTwoCover : IsExactMCover 2 choiExactTwoCover := by
  refine ⟨by decide, fun x ↦ ?_⟩
  let rval : ℕ := (x % (30 : ℤ)).toNat
  have hrval_lt : rval < 30 :=
    (Int.toNat_lt (Int.emod_nonneg x (by decide))).mpr (Int.emod_lt_of_pos x (by decide))
  let r₀ : Fin 30 := ⟨rval, hrval_lt⟩
  have hr₀_eq : (r₀.1 : ℤ) = x % (30 : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg x (by decide))
  have hx_decomp : x = (r₀.1 : ℤ) + (30 : ℤ) * (x / (30 : ℤ)) := by
    rw [hr₀_eq]
    have hed := Int.emod_add_mul_ediv x (30 : ℤ)
    omega
  have hdvd : ∀ c ∈ choiExactTwoCover, (c.modulus : ℤ) ∣ ((30 : ℤ) * (x / (30 : ℤ))) := by
    intro c hc
    have hc30 : (c.modulus : ℤ) ∣ (30 : ℤ) := by
      revert c hc
      decide
    exact dvd_mul_of_dvd_left hc30 _
  rw [hx_decomp, coveringWeight_add_multiple hdvd (r₀.1 : ℤ)]
  exact choiExactTwoCover_covers_fin30 r₀

private lemma not_both_mem_of_coveringWeight_eq_two {B B₁ B₂ : List Int.CongruenceClass}
    (hperm : B.Perm (B₁ ++ B₂)) (h2 : IsMCover 1 B₂)
    {c₁ c₂ : Int.CongruenceClass} (hc₁ : c₁ ∈ B₁) (hc₂ : c₂ ∈ B₁) (hne : c₁ ≠ c₂)
    (x : ℤ) (hw : coveringWeight B x = 2) (hcov₁ : c₁.Covers x) (hcov₂ : c₂.Covers x) : False := by
  have hsplit : coveringWeight B x = coveringWeight B₁ x + coveringWeight B₂ x := by
    rw [coveringWeight_of_perm hperm x, coveringWeight_append]
  have hw2 : 1 ≤ coveringWeight B₂ x := h2.2 x
  have hw1_le : coveringWeight B₁ x ≤ 1 := by omega
  obtain ⟨i₁, hi₁⟩ := List.mem_iff_get.mp hc₁
  obtain ⟨i₂, hi₂⟩ := List.mem_iff_get.mp hc₂
  have hij : i₁ ≠ i₂ := fun h ↦ hne (hi₁.symm.trans ((congrArg B₁.get h).trans hi₂))
  let S : Finset (Fin B₁.length) := {i₁, i₂}
  have hS_sub : S ⊆ Finset.univ.filter (fun i : Fin B₁.length ↦ (B₁.get i).Covers x) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, S] at hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hi with rfl | rfl
    · rwa [hi₁]
    · rwa [hi₂]
  have hS_card : S.card = 2 := Finset.card_pair hij
  have hle : 2 ≤ coveringWeight B₁ x := by
    rw [← hS_card, coveringWeight_def]
    exact Finset.card_le_card hS_sub
  omega

/-- Choi's exact `2`-cover `choiExactTwoCover` cannot be split into two `1`-covers (`main.tex:121`):
the classes `1(2), 1(15), 6(10), 2(6), 2(15)` form a `5`-cycle of pairwise intersections at
`1, 16, 26, 2, 17`. -/
theorem choiExactTwoCover_not_union_two_oneCovers :
    ∀ B₁ B₂ : List Int.CongruenceClass,
      choiExactTwoCover.Perm (B₁ ++ B₂) → ¬ (IsMCover 1 B₁ ∧ IsMCover 1 B₂) := by
  intro B₁ B₂ hperm ⟨h1, h2⟩
  have hex := isExactMCover_choiExactTwoCover.2
  have hnodup : choiExactTwoCover.Nodup := by decide
  have hpart : ∀ c ∈ choiExactTwoCover, c ∈ B₁ ∨ c ∈ B₂ := fun c hc ↦
    List.mem_append.mp (hperm.subset hc)
  have h_step : ∀ {L₁ L₂ : List Int.CongruenceClass},
      choiExactTwoCover.Perm (L₁ ++ L₂) → IsMCover 1 L₂ →
      ∀ {c₁ c₂ : Int.CongruenceClass}, c₂ ∈ choiExactTwoCover → c₁ ≠ c₂ → ∀ x : ℤ,
        c₁.Covers x → c₂.Covers x → c₁ ∈ L₁ → c₂ ∈ L₂ := by
    intro L₁ L₂ hp hL2 c₁ c₂ hc₂ hne x hcov₁ hcov₂ hc₁L1
    rcases List.mem_append.mp (hp.subset hc₂) with hc₂L1 | hc₂L2
    · exact False.elim (not_both_mem_of_coveringWeight_eq_two hp hL2 hc₁L1 hc₂L1 hne x
        (hex x) hcov₁ hcov₂)
    · exact hc₂L2
  have h_chain : ∀ {L₁ L₂ : List Int.CongruenceClass},
      choiExactTwoCover.Perm (L₁ ++ L₂) → IsMCover 1 L₁ → IsMCover 1 L₂ →
      (⟨1, 2⟩ : Int.CongruenceClass) ∈ L₁ → False := by
    intro L₁ L₂ hp hL1 hL2 hc12
    have hp' : choiExactTwoCover.Perm (L₂ ++ L₁) := hp.trans List.perm_append_comm
    have hc1_15 : (⟨1, 15⟩ : Int.CongruenceClass) ∈ L₂ :=
      h_step hp hL2 (by decide) (by decide) 1 (by decide) (by decide) hc12
    have hc6_10 : (⟨6, 10⟩ : Int.CongruenceClass) ∈ L₁ :=
      h_step hp' hL1 (by decide) (by decide) 16 (by decide) (by decide) hc1_15
    have hc2_6 : (⟨2, 6⟩ : Int.CongruenceClass) ∈ L₂ :=
      h_step hp hL2 (by decide) (by decide) 26 (by decide) (by decide) hc6_10
    have hc2_15 : (⟨2, 15⟩ : Int.CongruenceClass) ∈ L₁ :=
      h_step hp' hL1 (by decide) (by decide) 2 (by decide) (by decide) hc2_6
    have hc12_L2 : (⟨1, 2⟩ : Int.CongruenceClass) ∈ L₂ :=
      h_step hp hL2 (by decide) (by decide) 17 (by decide) (by decide) hc2_15
    have hdisj := (List.nodup_append.mp (hp.nodup_iff.mp hnodup)).2.2
    exact hdisj ⟨1, 2⟩ hc12 ⟨1, 2⟩ hc12_L2 rfl
  rcases hpart ⟨1, 2⟩ (by decide) with hB1 | hB2
  · exact h_chain hperm h1 h2 hB1
  · exact h_chain (hperm.trans List.perm_append_comm) h2 h1 hB2

end ExactMCoverTheorem

end Papers.arxiv_0804_0901
