module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. A. Bokut, Yuqun Chen, Yongshan Chen,
   "Composition-Diamond Lemma for Tensor Product of Free Algebras", arXiv:0804.2115v1,
   https://arxiv.org/abs/0804.2115, DOI: https://doi.org/10.1016/j.jalgebra.2010.02.021.
   Original paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Papers.arxiv_0804_2115.Basic

import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import TauCeti.RingTheory.MvPolynomial.MonomialOrder

/-!
# Commutative-to-Noncommutative Bridge for Eisenbud–Peeva–Sturmfels Lifting

This module develops the word abelianization `γ`, its lexicographically sorted section `δ`, the
induced Eisenbud–Peeva–Sturmfels monomial order on `FreeMonoid X`, kernel reduction modulo the
commutator set `S₁`, and the middle-monomial decomposition used in Section 4 of Bokut, Chen, and
Chen (`arXiv:0804.2115v1`).

## Main declarations

- `Papers.arxiv_0804_2115.gammaWord`, `Papers.arxiv_0804_2115.deltaWord`: word abelianization
  `FreeMonoid X → (X →₀ ℕ)` and its lexicographically sorted section `(X →₀ ℕ) → FreeMonoid X`.
- `Papers.arxiv_0804_2115.gammaAlgHom`, `Papers.arxiv_0804_2115.deltaLinMap`: the natural
  algebra homomorphism `γ : k⟨X⟩ → k[X]` and its `k`-linear lexicographic splitting
  `δ : k[X] → k⟨X⟩`.
- `Papers.arxiv_0804_2115.epsOrder`, `Papers.arxiv_0804_2115.isMonomialOrder_epsOrder`: the
  Eisenbud–Peeva–Sturmfels monomial order on `FreeMonoid X` induced by a commutative monomial
  order `m : MonomialOrder X` and a linear order on `X`.
- `Papers.arxiv_0804_2115.commutatorSetX`,
  `Papers.arxiv_0804_2115.trivialModLT_commutatorSetX_of_gammaAlgHom_eq_zero`: the commutator
  set `S₁` and kernel reduction modulo `(S₁, w)`.
- `Papers.arxiv_0804_2115.middleMonomials`, `Papers.arxiv_0804_2115.eisenbudLiftSet`,
  `Papers.arxiv_0804_2115.leftPart`, `Papers.arxiv_0804_2115.midPart`,
  `Papers.arxiv_0804_2115.rightPart`: middle monomials `U(d)`, the lifted generating set
  `S' = {δ(u s) | s ∈ S, u ∈ U(s̄)} ∪ S₁`, and the left/middle/right monomial splitting.

## Source correspondence

Corresponds to `main.tex` (`arXiv:0804.2115v1`), Section 4,
lines 890–965. All proofs rely only on standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_0804_2115

section WordAbelianization

private lemma freeMonoid_ext {X : Type*} {u v : FreeMonoid X} (h : u.toList = v.toList) :
    u = v := by
  rw [← FreeMonoid.ofList_toList u, ← FreeMonoid.ofList_toList v, h]

/-- Word abelianization `γ : FreeMonoid X → (X →₀ ℕ)` counting occurrences of each letter. -/
def gammaWord {X : Type*} (u : FreeMonoid X) : X →₀ ℕ :=
  Multiplicative.toAdd (FreeMonoid.lift (fun x : X ↦ Multiplicative.ofAdd (Finsupp.single x 1)) u)

/-- `gammaWord 1 = 0`. -/
@[simp]
lemma gammaWord_one {X : Type*} : gammaWord (1 : FreeMonoid X) = 0 := by
  simp [gammaWord]

/-- `gammaWord (FreeMonoid.of x) = Finsupp.single x 1`. -/
@[simp]
lemma gammaWord_of {X : Type*} (x : X) : gammaWord (FreeMonoid.of x) = Finsupp.single x 1 := by
  simp [gammaWord]

/-- `gammaWord` sends word concatenation to exponent addition. -/
@[simp]
lemma gammaWord_mul {X : Type*} (u v : FreeMonoid X) :
    gammaWord (u * v) = gammaWord u + gammaWord v := by
  simp [gammaWord]

/-- Evaluation of `gammaWord u` at `x` equals the multiplicity of `x` in `u.toList`. -/
lemma gammaWord_apply_eq_count {X : Type*} [DecidableEq X] (u : FreeMonoid X) (x : X) :
    gammaWord u x = u.toList.count x := by
  rw [← FreeMonoid.ofList_toList u]
  generalize u.toList = l
  induction l with
  | nil => simp
  | cons y t ih =>
    rw [FreeMonoid.ofList_cons, gammaWord_mul, gammaWord_of, Finsupp.add_apply, ih,
      List.count_cons, Finsupp.single_apply]
    by_cases h : y = x
    · subst h; simp [Nat.add_comm]
    · simp [h]

/-- A letter belongs to `(gammaWord u).support` iff it occurs in `u.toList`. -/
lemma mem_support_gammaWord_iff {X : Type*} {u : FreeMonoid X} {x : X} :
    x ∈ (gammaWord u).support ↔ x ∈ u.toList := by
  classical
  rw [Finsupp.mem_support_iff, gammaWord_apply_eq_count, ne_eq, List.count_eq_zero, not_not]

/-- Two words have the same abelianization iff their letter lists are permutations. -/
lemma perm_iff_gammaWord_eq {X : Type*} {u v : FreeMonoid X} :
    u.toList.Perm v.toList ↔ gammaWord u = gammaWord v := by
  classical
  rw [List.perm_iff_count, Finsupp.ext_iff]
  simp only [gammaWord_apply_eq_count]

/-- Words with the same abelianization have equal length. -/
lemma length_eq_of_gammaWord_eq {X : Type*} {u v : FreeMonoid X}
    (h : gammaWord u = gammaWord v) : u.toList.length = v.toList.length :=
  (perm_iff_gammaWord_eq.mpr h).length_eq

/-- The total degree of `gammaWord u` equals the length of `u`. -/
lemma gammaWord_sum_eq_length {X : Type*} (u : FreeMonoid X) :
    (gammaWord u).sum (fun _ n ↦ n) = u.toList.length := by
  rw [← FreeMonoid.ofList_toList u]
  generalize u.toList = l
  induction l with
  | nil => simp
  | cons y t ih =>
    rw [FreeMonoid.ofList_cons, gammaWord_mul, gammaWord_of,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, ih, List.length_cons, Nat.add_comm]

/-- The lexicographically sorted (weakly increasing) word `δ(d) ∈ FreeMonoid X` with abelianization
`d : X →₀ ℕ`. -/
def deltaWord {X : Type*} [LinearOrder X] (d : X →₀ ℕ) : FreeMonoid X :=
  FreeMonoid.ofList ((d.support.sort (· ≤ ·)).flatMap fun x ↦ List.replicate (d x) x)

/-- `deltaWord 0 = 1`. -/
@[simp]
lemma deltaWord_zero {X : Type*} [LinearOrder X] : deltaWord (0 : X →₀ ℕ) = 1 := by
  simp [deltaWord]

/-- `deltaWord (Finsupp.single x 1) = FreeMonoid.of x`. -/
@[simp]
lemma deltaWord_single_one {X : Type*} [LinearOrder X] (x : X) :
    deltaWord (Finsupp.single x 1) = FreeMonoid.of x := by
  apply freeMonoid_ext
  simp [deltaWord]

/-- The letters of `deltaWord d` are weakly increasing. -/
lemma pairwise_le_deltaWord {X : Type*} [LinearOrder X] (d : X →₀ ℕ) :
    (deltaWord d).toList.Pairwise (· ≤ ·) := by
  rw [deltaWord, FreeMonoid.toList_ofList, List.pairwise_flatMap]
  refine ⟨fun a _ ↦ List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
  refine (d.support.pairwise_sort (· ≤ ·)).imp fun {a b} hab x hx y hy ↦ ?_
  rw [List.mem_replicate] at hx hy
  rw [hx.2, hy.2]
  exact hab

private lemma count_deltaWord {X : Type*} [LinearOrder X] (d : X →₀ ℕ) (x : X) :
    (deltaWord d).toList.count x = d x := by
  rw [deltaWord, FreeMonoid.toList_ofList, List.count_flatMap]
  have hnodup : (d.support.sort (· ≤ ·)).Nodup := d.support.sort_nodup (· ≤ ·)
  have hto : (d.support.sort (· ≤ ·)).toFinset = d.support := by
    ext a; simp
  have hsum := List.sum_toFinset (fun a ↦ (List.replicate (d a) a).count x) hnodup
  rw [hto] at hsum
  change (List.map (fun a ↦ (List.replicate (d a) a).count x) (d.support.sort (· ≤ ·))).sum = d x
  rw [← hsum]
  have hcongr : ∑ a ∈ d.support, (List.replicate (d a) a).count x =
      ∑ a ∈ d.support, (if a = x then d a else 0) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : a = x
    · subst h; simp
    · simp [h, List.count_replicate]
  rw [hcongr, Finset.sum_ite_eq' d.support x]
  by_cases hx : x ∈ d.support
  · simp [hx]
  · simp [hx, Finsupp.notMem_support_iff.mp hx]

/-- `gammaWord` is a left inverse to `deltaWord`. -/
@[simp]
lemma gammaWord_deltaWord {X : Type*} [LinearOrder X] (d : X →₀ ℕ) :
    gammaWord (deltaWord d) = d := by
  ext x
  rw [gammaWord_apply_eq_count, count_deltaWord]

/-- `deltaWord` is injective. -/
lemma deltaWord_injective {X : Type*} [LinearOrder X] :
    Function.Injective (deltaWord (X := X)) :=
  Function.LeftInverse.injective gammaWord_deltaWord

/-- A weakly increasing word equals `deltaWord` of its abelianization. -/
lemma eq_deltaWord_of_pairwise_le {X : Type*} [LinearOrder X] {u : FreeMonoid X}
    (hu : u.toList.Pairwise (· ≤ ·)) : u = deltaWord (gammaWord u) := by
  have hperm : u.toList.Perm (deltaWord (gammaWord u)).toList :=
    perm_iff_gammaWord_eq.mpr (by simp)
  exact freeMonoid_ext (hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hu
    (pairwise_le_deltaWord (gammaWord u)))

/-- A word equals `deltaWord (gammaWord u)` iff its letter list is weakly increasing. -/
lemma eq_deltaWord_gammaWord_iff {X : Type*} [LinearOrder X] {u : FreeMonoid X} :
    u = deltaWord (gammaWord u) ↔ u.toList.Pairwise (· ≤ ·) :=
  ⟨fun h ↦ h ▸ pairwise_le_deltaWord _, eq_deltaWord_of_pairwise_le⟩

/-- If every letter in `d₁` is `≤` every letter in `d₂`, then
`deltaWord (d₁ + d₂) = deltaWord d₁ * deltaWord d₂`. -/
lemma deltaWord_add_of_le {X : Type*} [LinearOrder X] {d₁ d₂ : X →₀ ℕ}
    (h : ∀ x ∈ d₁.support, ∀ y ∈ d₂.support, x ≤ y) :
    deltaWord (d₁ + d₂) = deltaWord d₁ * deltaWord d₂ := by
  have hp : (deltaWord d₁ * deltaWord d₂).toList.Pairwise (· ≤ ·) := by
    rw [FreeMonoid.toList_mul, List.pairwise_append]
    refine ⟨pairwise_le_deltaWord d₁, pairwise_le_deltaWord d₂, fun x hx y hy ↦ ?_⟩
    exact h x (by rwa [← gammaWord_deltaWord d₁, mem_support_gammaWord_iff])
      y (by rwa [← gammaWord_deltaWord d₂, mem_support_gammaWord_iff])
  have heq := eq_deltaWord_of_pairwise_le hp
  rw [gammaWord_mul, gammaWord_deltaWord, gammaWord_deltaWord] at heq
  exact heq.symm

/-- Any prefix and suffix of a sorted word are themselves sorted. -/
lemma deltaWord_mul_subword_eq {X : Type*} [LinearOrder X] {u a b : FreeMonoid X}
    (hu : u = deltaWord (gammaWord u)) (hab : u = a * b) :
    a = deltaWord (gammaWord a) ∧ b = deltaWord (gammaWord b) := by
  have hp : (a * b).toList.Pairwise (· ≤ ·) := by
    rw [← hab]; exact eq_deltaWord_gammaWord_iff.mp hu
  rw [FreeMonoid.toList_mul, List.pairwise_append] at hp
  exact ⟨eq_deltaWord_of_pairwise_le hp.1, eq_deltaWord_of_pairwise_le hp.2.1⟩

/-- If two sorted words overlap nontrivially inside `w = u * b = a * v`, then `w` is sorted. -/
lemma pairwise_le_of_overlap {X : Type*} [LinearOrder X] {u v a b w : FreeMonoid X}
    (hu : u.toList.Pairwise (· ≤ ·)) (hv : v.toList.Pairwise (· ≤ ·))
    (hwu : w = u * b) (hwv : w = a * v)
    (hoverlap : u.toList.length + v.toList.length > w.toList.length) :
    w.toList.Pairwise (· ≤ ·) := by
  have hweq : u.toList ++ b.toList = a.toList ++ v.toList := by
    rw [← FreeMonoid.toList_mul, ← hwu, hwv, FreeMonoid.toList_mul]
  have hal : a.toList.length < u.toList.length := by
    have hlen : w.toList.length = a.toList.length + v.toList.length := by
      rw [hwv, FreeMonoid.toList_mul, List.length_append]
    omega
  have htake : u.toList.take a.toList.length = a.toList := by
    have h1 := congrArg (List.take a.toList.length) hweq
    rw [List.take_append_of_le_length (le_of_lt hal), List.take_left] at h1
    exact h1
  set c : List X := u.toList.drop a.toList.length
  have huc : u.toList = a.toList ++ c := by rw [← htake, List.take_append_drop]
  have hvc : v.toList = c ++ b.toList := by
    rw [huc, List.append_assoc] at hweq
    exact (List.append_cancel_left hweq).symm
  have hcne : c ≠ [] := by
    intro hc0
    have hlen : c.length = u.toList.length - a.toList.length := List.length_drop
    rw [hc0, List.length_nil] at hlen; omega
  obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil c hcne
  rw [huc, List.pairwise_append] at hu
  rw [hvc, List.pairwise_append] at hv
  rw [hwu, FreeMonoid.toList_mul, huc, List.append_assoc, List.pairwise_append]
  refine ⟨hu.1, List.pairwise_append.mpr hv, fun x hx y hy ↦ ?_⟩
  rcases List.mem_append.mp hy with hyc | hyb
  · exact hu.2.2 x hx y hyc
  · exact le_trans (hu.2.2 x hx x₀ hx₀) (hv.2.2 x₀ hx₀ y hyb)

private lemma exists_adjacent_inversion_of_not_pairwise_le {X : Type*} [LinearOrder X] :
    ∀ l : List X, ¬ l.Pairwise (· ≤ ·) →
      ∃ (p : List X) (x y : X) (q : List X), l = p ++ [x, y] ++ q ∧ y < x
  | [], h => absurd List.Pairwise.nil h
  | [_], h => absurd (List.pairwise_singleton _ _) h
  | a :: b :: t, h => by
    by_cases hab : b < a
    · exact ⟨[], a, b, t, rfl, hab⟩
    · have hle : a ≤ b := not_lt.mp hab
      have hbt : ¬ (b :: t).Pairwise (· ≤ ·) := fun hp ↦ h <|
        List.pairwise_cons.mpr ⟨fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hzt
          · exact hle
          · exact le_trans hle (List.rel_of_pairwise_cons hp hzt), hp⟩
      obtain ⟨p, x, y, q, heq, hlt⟩ := exists_adjacent_inversion_of_not_pairwise_le (b :: t) hbt
      exact ⟨a :: p, x, y, q, by simp [heq], hlt⟩

end WordAbelianization

section GammaDeltaMaps

variable {k X : Type*} [CommSemiring k]

private lemma coeff_finset_sum {ι M : Type*} (s : Finset ι) (f : ι → MonoidAlgebra k M) (u : M) :
    (∑ i ∈ s, f i).coeff u = ∑ i ∈ s, (f i).coeff u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

/-- The natural `k`-algebra homomorphism `γ : k[X*] → k[X]` sending `single u c` to
`MvPolynomial.monomial (gammaWord u) c`. -/
def gammaAlgHom : MonoidAlgebra k (FreeMonoid X) →ₐ[k] MvPolynomial X k :=
  MonoidAlgebra.lift k (MvPolynomial X k) (FreeMonoid X)
    (FreeMonoid.lift (fun x : X ↦ (MvPolynomial.X x : MvPolynomial X k)))

private lemma freeMonoidLift_X (u : FreeMonoid X) :
    FreeMonoid.lift (fun x : X ↦ (MvPolynomial.X x : MvPolynomial X k)) u =
      MvPolynomial.monomial (gammaWord u) (1 : k) := by
  rw [← FreeMonoid.ofList_toList u]
  generalize u.toList = l
  induction l with
  | nil => simp [MvPolynomial.monomial_zero']
  | cons x t ih =>
    rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of, ih, gammaWord_mul,
      gammaWord_of, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]

/-- Evaluating `gammaAlgHom` on a single monomial `single u c`. -/
@[simp]
lemma gammaAlgHom_single (u : FreeMonoid X) (c : k) :
    gammaAlgHom (MonoidAlgebra.single u c) = MvPolynomial.monomial (gammaWord u) c := by
  change MonoidAlgebra.lift k (MvPolynomial X k) (FreeMonoid X) _ (MonoidAlgebra.single u c) = _
  rw [MonoidAlgebra.lift_single, freeMonoidLift_X, MvPolynomial.smul_monomial, smul_eq_mul,
    mul_one]

/-- The `k`-linear lexicographic splitting `δ : k[X] → k[X*]` sending `monomial d c` to
`single (deltaWord d) c`. -/
def deltaLinMap [LinearOrder X] : MvPolynomial X k →ₗ[k] MonoidAlgebra k (FreeMonoid X) where
  toFun f := ∑ d ∈ f.support, MonoidAlgebra.single (deltaWord d) (f.coeff d)
  map_add' f g := by
    classical
    have h1 : ∑ d ∈ (f + g).support, MonoidAlgebra.single (deltaWord d) ((f + g).coeff d) =
        ∑ d ∈ f.support ∪ g.support, MonoidAlgebra.single (deltaWord d) ((f + g).coeff d) :=
      Finset.sum_subset MvPolynomial.support_add fun d _ hd ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hd, MonoidAlgebra.single_zero]
    have h2 : ∑ d ∈ f.support, MonoidAlgebra.single (deltaWord d) (f.coeff d) =
        ∑ d ∈ f.support ∪ g.support, MonoidAlgebra.single (deltaWord d) (f.coeff d) :=
      Finset.sum_subset Finset.subset_union_left fun d _ hd ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hd, MonoidAlgebra.single_zero]
    have h3 : ∑ d ∈ g.support, MonoidAlgebra.single (deltaWord d) (g.coeff d) =
        ∑ d ∈ f.support ∪ g.support, MonoidAlgebra.single (deltaWord d) (g.coeff d) :=
      Finset.sum_subset Finset.subset_union_right fun d _ hd ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hd, MonoidAlgebra.single_zero]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.single_add]
  map_smul' c f := by
    classical
    simp only [RingHom.id_apply]
    have h1 : ∑ d ∈ (c • f).support, MonoidAlgebra.single (deltaWord d) ((c • f).coeff d) =
        ∑ d ∈ f.support, MonoidAlgebra.single (deltaWord d) ((c • f).coeff d) :=
      Finset.sum_subset MvPolynomial.support_smul fun d _ hd ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hd, MonoidAlgebra.single_zero]
    rw [h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MvPolynomial.coeff_smul, MonoidAlgebra.smul_single]

/-- Evaluating `deltaLinMap` on a single monomial `MvPolynomial.monomial d c`. -/
@[simp]
lemma deltaLinMap_monomial [LinearOrder X] (d : X →₀ ℕ) (c : k) :
    deltaLinMap (MvPolynomial.monomial d c) = MonoidAlgebra.single (deltaWord d) c := by
  classical
  change ∑ a ∈ (MvPolynomial.monomial d c).support,
    MonoidAlgebra.single (deltaWord a) ((MvPolynomial.monomial d c).coeff a) = _
  by_cases hc : c = 0
  · subst hc; simp
  · rw [MvPolynomial.support_monomial, ite_eq_right hc, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]

/-- `deltaLinMap` is a right inverse of `gammaAlgHom`. -/
@[simp]
lemma gammaAlgHom_deltaLinMap [LinearOrder X] (f : MvPolynomial X k) :
    gammaAlgHom (deltaLinMap f) = f := by
  change gammaAlgHom (∑ d ∈ f.support, MonoidAlgebra.single (deltaWord d) (f.coeff d)) = f
  rw [map_sum]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [gammaAlgHom_single, gammaWord_deltaWord]

/-- The coefficient of `deltaLinMap f` at a sorted word `deltaWord d` is `f.coeff d`. -/
@[simp]
lemma coeff_deltaLinMap_deltaWord [LinearOrder X] (f : MvPolynomial X k) (d : X →₀ ℕ) :
    (deltaLinMap f).coeff (deltaWord d) = f.coeff d := by
  classical
  change (∑ a ∈ f.support, MonoidAlgebra.single (deltaWord a) (f.coeff a)).coeff (deltaWord d) = _
  rw [coeff_finset_sum]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, deltaWord_injective.eq_iff]
  rw [Finset.sum_ite_eq' f.support d]
  by_cases hd : d ∈ f.support
  · simp [hd]
  · simp [hd, MvPolynomial.notMem_support_iff.mp hd]

/-- The coefficient of `deltaLinMap f` at a non-sorted word vanishes. -/
lemma coeff_deltaLinMap_eq_zero_of_ne [LinearOrder X] (f : MvPolynomial X k) {u : FreeMonoid X}
    (hu : u ≠ deltaWord (gammaWord u)) : (deltaLinMap f).coeff u = 0 := by
  change (∑ a ∈ f.support, MonoidAlgebra.single (deltaWord a) (f.coeff a)).coeff u = 0
  rw [coeff_finset_sum]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
  intro h
  exact hu (by rw [h, gammaWord_deltaWord])

/-- Membership in the support of `deltaLinMap f`. -/
lemma mem_support_deltaLinMap_iff [LinearOrder X] {f : MvPolynomial X k} {u : FreeMonoid X} :
    u ∈ (deltaLinMap f).coeff.support ↔ ∃ d ∈ f.support, u = deltaWord d := by
  rw [Finsupp.mem_support_iff]
  constructor
  · intro h
    by_cases hu : u = deltaWord (gammaWord u)
    · refine ⟨gammaWord u, MvPolynomial.mem_support_iff.mpr ?_, hu⟩
      rw [← coeff_deltaLinMap_deltaWord f (gammaWord u), ← hu]
      exact h
    · exact absurd (coeff_deltaLinMap_eq_zero_of_ne f hu) h
  · rintro ⟨d, hd, rfl⟩
    rw [coeff_deltaLinMap_deltaWord]
    exact MvPolynomial.mem_support_iff.mp hd

/-- `deltaLinMap f = 0` iff `f = 0`. -/
@[simp]
lemma deltaLinMap_eq_zero_iff [LinearOrder X] {f : MvPolynomial X k} :
    deltaLinMap f = 0 ↔ f = 0 :=
  ⟨fun h ↦ by simpa [h] using (gammaAlgHom_deltaLinMap f).symm, fun h ↦ by rw [h, map_zero]⟩

end GammaDeltaMaps

section EpsOrder

variable {X : Type*} [LinearOrder X]

/-- The Eisenbud–Peeva–Sturmfels monomial order on `FreeMonoid X` induced by a commutative
monomial order `m : MonomialOrder X`: compare abelianizations under `m`, breaking ties
lexicographically. -/
def epsOrder (m : MonomialOrder X) (u v : FreeMonoid X) : Prop :=
  m.toSyn (gammaWord u) < m.toSyn (gammaWord v) ∨
    (gammaWord u = gammaWord v ∧ List.Lex (· < ·) u.toList v.toList)

/-- Characterization of `epsOrder`. -/
@[simp]
lemma epsOrder_iff (m : MonomialOrder X) (u v : FreeMonoid X) :
    epsOrder m u v ↔
      m.toSyn (gammaWord u) < m.toSyn (gammaWord v) ∨
        (gammaWord u = gammaWord v ∧ List.Lex (· < ·) u.toList v.toList) :=
  Iff.rfl

private lemma list_lex_irrefl : ∀ l : List X, ¬ List.Lex (· < ·) l l
  | [], h => nomatch h
  | _ :: _, List.Lex.rel hlt => lt_irrefl _ hlt
  | _ :: t, List.Lex.cons h => list_lex_irrefl t h

private lemma list_lex_trans :
    ∀ {l₁ l₂ l₃ : List X}, List.Lex (· < ·) l₁ l₂ → List.Lex (· < ·) l₂ l₃ →
      List.Lex (· < ·) l₁ l₃
  | [], _ :: _, _ :: _, List.Lex.nil, _ => List.Lex.nil
  | _ :: _, _ :: _, _ :: _, List.Lex.rel h1, List.Lex.rel h2 => List.Lex.rel (lt_trans h1 h2)
  | _ :: _, _ :: _, _ :: _, List.Lex.rel h1, List.Lex.cons _ => List.Lex.rel h1
  | _ :: _, _ :: _, _ :: _, List.Lex.cons _, List.Lex.rel h2 => List.Lex.rel h2
  | _ :: _, _ :: _, _ :: _, List.Lex.cons h1, List.Lex.cons h2 =>
    List.Lex.cons (list_lex_trans h1 h2)

private lemma list_lex_trichotomy_of_length_eq :
    ∀ {l₁ l₂ : List X}, l₁.length = l₂.length →
      List.Lex (· < ·) l₁ l₂ ∨ l₁ = l₂ ∨ List.Lex (· < ·) l₂ l₁
  | [], [], _ => Or.inr (Or.inl rfl)
  | a :: t₁, b :: t₂, hlen => by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact Or.inl (List.Lex.rel hlt)
    · rcases list_lex_trichotomy_of_length_eq (Nat.succ.inj hlen) with h1 | rfl | h2
      · exact Or.inl (List.Lex.cons h1)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (List.Lex.cons h2))
    · exact Or.inr (Or.inr (List.Lex.rel hgt))

private lemma list_lex_append_left (a : List X) {l₁ l₂ : List X} (h : List.Lex (· < ·) l₁ l₂) :
    List.Lex (· < ·) (a ++ l₁) (a ++ l₂) := by
  induction a with
  | nil => exact h
  | cons _ _ ih => exact List.Lex.cons ih

private lemma list_lex_append_right_of_length_eq (b : List X) {l₁ l₂ : List X}
    (hlen : l₁.length = l₂.length) (h : List.Lex (· < ·) l₁ l₂) :
    List.Lex (· < ·) (l₁ ++ b) (l₂ ++ b) := by
  induction h with
  | nil => simp at hlen
  | rel hlt => exact List.Lex.rel hlt
  | cons _ ih => exact List.Lex.cons (ih (Nat.succ.inj hlen))

/-- The Eisenbud–Peeva–Sturmfels order `epsOrder m` is a monomial order on `FreeMonoid X`. -/
theorem isMonomialOrder_epsOrder (m : MonomialOrder X) : IsMonomialOrder (epsOrder m) where
  irrefl u hu := by
    rcases hu with hlt | ⟨_, hlex⟩
    · exact lt_irrefl _ hlt
    · exact list_lex_irrefl _ hlex
  trans {a b c} hab hbc := by
    rcases hab with h1 | ⟨he1, hl1⟩ <;> rcases hbc with h2 | ⟨he2, hl2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, list_lex_trans hl1 hl2⟩
  trichotomous a b := by
    rcases lt_trichotomy (m.toSyn (gammaWord a)) (m.toSyn (gammaWord b)) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · have hge : gammaWord a = gammaWord b := m.toSyn.injective heq
      rcases list_lex_trichotomy_of_length_eq (length_eq_of_gammaWord_eq hge) with h1 | h2 | h3
      · exact Or.inl (Or.inr ⟨hge, h1⟩)
      · exact Or.inr (Or.inl (freeMonoid_ext h2))
      · exact Or.inr (Or.inr (Or.inr ⟨hge.symm, h3⟩))
    · exact Or.inr (Or.inr (Or.inl hgt))
  wf := by
    classical
    refine WellFounded.intro fun u ↦ ?_
    suffices ∀ s : m.syn, ∀ v : FreeMonoid X, m.toSyn (gammaWord v) = s → Acc (epsOrder m) v from
      this (m.toSyn (gammaWord u)) u rfl
    intro s
    induction s using (wellFounded_lt (α := m.syn)).induction with
    | h s ihs =>
      set e : X →₀ ℕ := m.toSyn.symm s
      set S : Finset (FreeMonoid X) :=
        ((deltaWord e).toList.permutations.map FreeMonoid.ofList).toFinset
      have hmemS : ∀ v : FreeMonoid X, m.toSyn (gammaWord v) = s → v ∈ S := by
        intro v hv
        have hve : gammaWord v = e := m.toSyn.injective (by simp [e, hv])
        have hperm : v.toList.Perm (deltaWord e).toList :=
          perm_iff_gammaWord_eq.mpr (by simp [hve])
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨v.toList, List.mem_permutations.mpr hperm, FreeMonoid.ofList_toList v⟩
      suffices ∀ n : ℕ, ∀ v : FreeMonoid X, m.toSyn (gammaWord v) = s →
          (S.filter fun w ↦ List.Lex (· < ·) w.toList v.toList).card ≤ n →
          Acc (epsOrder m) v from
        fun v hv ↦ this _ v hv le_rfl
      intro n
      induction n with
      | zero =>
        intro v hv hcard
        refine Acc.intro v fun w hw ↦ ?_
        rcases hw with hlt | ⟨hge, hlex⟩
        · exact ihs _ (hv ▸ hlt) w rfl
        · have hwF : w ∈ S.filter fun z ↦ List.Lex (· < ·) z.toList v.toList :=
            Finset.mem_filter.mpr ⟨hmemS w (by rw [hge, hv]), hlex⟩
          have := Finset.card_pos.mpr ⟨w, hwF⟩
          omega
      | succ n ihn =>
        intro v hv hcard
        refine Acc.intro v fun w hw ↦ ?_
        rcases hw with hlt | ⟨hge, hlex⟩
        · exact ihs _ (hv ▸ hlt) w rfl
        · have hwv : m.toSyn (gammaWord w) = s := by rw [hge, hv]
          have hss : (S.filter fun z ↦ List.Lex (· < ·) z.toList w.toList) ⊂
              (S.filter fun z ↦ List.Lex (· < ·) z.toList v.toList) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
            · rw [Finset.mem_filter] at hz ⊢
              exact ⟨hz.1, list_lex_trans hz.2 hlex⟩
            · have hw1 : w ∈ S.filter fun z ↦ List.Lex (· < ·) z.toList v.toList :=
                Finset.mem_filter.mpr ⟨hmemS w hwv, hlex⟩
              rw [← heq, Finset.mem_filter] at hw1
              exact list_lex_irrefl _ hw1.2
          exact ihn w hwv (Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card hss) hcard))
  mul_lt_mul_both {a b} hab c d := by
    rcases hab with hlt | ⟨hge, hlex⟩
    · left
      simp only [gammaWord_mul, map_add]
      gcongr
    · right
      refine ⟨by simp [hge], ?_⟩
      simp only [FreeMonoid.toList_mul, List.append_assoc]
      exact list_lex_append_left c.toList
        (list_lex_append_right_of_length_eq d.toList (length_eq_of_gammaWord_eq hge) hlex)

private lemma epsOrder_swap_adjacent (m : MonomialOrder X) (a b : FreeMonoid X)
    {x y : X} (hyx : y < x) :
    epsOrder m (a * FreeMonoid.of y * FreeMonoid.of x * b)
      (a * FreeMonoid.of x * FreeMonoid.of y * b) := by
  have hbase : epsOrder m (FreeMonoid.of y * FreeMonoid.of x)
      (FreeMonoid.of x * FreeMonoid.of y) := by
    right
    refine ⟨by simp [add_comm], ?_⟩
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append]
    exact List.Lex.rel hyx
  simpa [mul_assoc] using (isMonomialOrder_epsOrder m).mul_lt_mul_both hbase a b

/-- Every word `u` with `gammaWord u = d` satisfies `deltaWord d ≤ u` in `epsOrder m`. -/
lemma deltaWord_le_of_gammaWord_eq (m : MonomialOrder X) {u : FreeMonoid X} {d : X →₀ ℕ}
    (h : gammaWord u = d) : u = deltaWord d ∨ epsOrder m (deltaWord d) u := by
  subst h
  induction u using (isMonomialOrder_epsOrder m).wf.induction with
  | h u ih =>
    by_cases hp : u.toList.Pairwise (· ≤ ·)
    · exact Or.inl (eq_deltaWord_of_pairwise_le hp)
    · obtain ⟨p, x, y, q, heq, hyx⟩ := exists_adjacent_inversion_of_not_pairwise_le u.toList hp
      set a := FreeMonoid.ofList p
      set b := FreeMonoid.ofList q
      have hu : u = a * FreeMonoid.of x * FreeMonoid.of y * b :=
        freeMonoid_ext (by simp [a, b, heq])
      set u' := a * FreeMonoid.of y * FreeMonoid.of x * b
      have hlt : epsOrder m u' u := hu ▸ epsOrder_swap_adjacent m a b hyx
      have hg : gammaWord u' = gammaWord u := by
        rw [hu]; simp only [u', gammaWord_mul, gammaWord_of]; abel
      right
      rcases ih u' hlt with h1 | h2
      · rw [hg] at h1; exact h1 ▸ hlt
      · rw [hg] at h2; exact (isMonomialOrder_epsOrder m).trans h2 hlt

/-- Any non-sorted word is strictly greater than `deltaWord (gammaWord u)` in `epsOrder m`. -/
lemma deltaWord_lt_of_not_pairwise_le (m : MonomialOrder X) {u : FreeMonoid X}
    (hu : ¬ u.toList.Pairwise (· ≤ ·)) : epsOrder m (deltaWord (gammaWord u)) u := by
  rcases deltaWord_le_of_gammaWord_eq m rfl with heq | hlt
  · exact absurd (eq_deltaWord_gammaWord_iff.mp heq) hu
  · exact hlt

/-- For every nonzero polynomial `f ∈ k[X]`,
`monoidLeadingWord (deltaLinMap f) = deltaWord (m.degree f)`. -/
theorem leadingWord_deltaLinMap {k : Type*} [CommSemiring k] (m : MonomialOrder X)
    {f : MvPolynomial X k} (hf : f ≠ 0) :
    monoidLeadingWord (isMonomialOrder_epsOrder m) (deltaLinMap f) = deltaWord (m.degree f) := by
  refine monoidLeadingWord_eq_of_mem_support_of_forall_le (isMonomialOrder_epsOrder m)
    (mem_support_deltaLinMap_iff.mpr ⟨m.degree f, m.degree_mem_support hf, rfl⟩) fun u hu ↦ ?_
  rcases mem_support_deltaLinMap_iff.mp hu with ⟨d, hd, rfl⟩
  rcases lt_or_eq_of_le (m.le_degree hd) with hlt | heq
  · exact Or.inl (Or.inl (by simpa using hlt))
  · exact Or.inr (congrArg deltaWord (m.toSyn.injective heq))

/-- For every nonzero polynomial `f ∈ k[X]`,
`monoidLeadingCoeff (deltaLinMap f) = m.leadingCoeff f`. -/
theorem leadingCoeff_deltaLinMap {k : Type*} [CommSemiring k] (m : MonomialOrder X)
    {f : MvPolynomial X k} (hf : f ≠ 0) :
    monoidLeadingCoeff (isMonomialOrder_epsOrder m) (deltaLinMap f) = m.leadingCoeff f := by
  rw [monoidLeadingCoeff_def, leadingWord_deltaLinMap m hf, coeff_deltaLinMap_deltaWord]
  rfl

/-- If `f ∈ k[X]` is nonzero with `m.leadingCoeff f = 1`, then `deltaLinMap f` is monic under
`epsOrder m`. -/
theorem isMonic_deltaLinMap {k : Type*} [CommSemiring k] (m : MonomialOrder X)
    {f : MvPolynomial X k} (hf : f ≠ 0) (hm : m.leadingCoeff f = 1) :
    IsMonic (isMonomialOrder_epsOrder m) (deltaLinMap f) := by
  rw [isMonic_iff]
  exact ⟨fun h0 ↦ hf (deltaLinMap_eq_zero_iff.mp h0), by rw [leadingCoeff_deltaLinMap m hf, hm]⟩

end EpsOrder

section CommutatorsAndMiddle

/-- The commutator set `S₁ = {x_i x_j - x_j x_i | x_i > x_j} ⊆ k[X*]`. -/
def commutatorSetX (k X : Type*) [Ring k] [LinearOrder X] :
    Set (MonoidAlgebra k (FreeMonoid X)) :=
  {h | ∃ x y : X, y < x ∧
    h = MonoidAlgebra.single (FreeMonoid.of x * FreeMonoid.of y) (1 : k) -
        MonoidAlgebra.single (FreeMonoid.of y * FreeMonoid.of x) (1 : k)}

/-- Membership characterization for `commutatorSetX`. -/
@[simp]
lemma mem_commutatorSetX_iff {k X : Type*} [Ring k] [LinearOrder X]
    {h : MonoidAlgebra k (FreeMonoid X)} :
    h ∈ commutatorSetX k X ↔
      ∃ x y : X, y < x ∧
        h = MonoidAlgebra.single (FreeMonoid.of x * FreeMonoid.of y) (1 : k) -
            MonoidAlgebra.single (FreeMonoid.of y * FreeMonoid.of x) (1 : k) :=
  Iff.rfl

/-- Each commutator `x y - y x` (`y < x`) is monic with leading word `x y` under `epsOrder m`. -/
lemma isMonic_and_leadingWord_commutator {k X : Type*} [Ring k] [Nontrivial k] [LinearOrder X]
    (m : MonomialOrder X) {x y : X} (hyx : y < x) :
    IsMonic (isMonomialOrder_epsOrder m)
        (MonoidAlgebra.single (FreeMonoid.of x * FreeMonoid.of y) (1 : k) -
          MonoidAlgebra.single (FreeMonoid.of y * FreeMonoid.of x) (1 : k)) ∧
      monoidLeadingWord (isMonomialOrder_epsOrder m)
        (MonoidAlgebra.single (FreeMonoid.of x * FreeMonoid.of y) (1 : k) -
          MonoidAlgebra.single (FreeMonoid.of y * FreeMonoid.of x) (1 : k)) =
        FreeMonoid.of x * FreeMonoid.of y := by
  classical
  have hmon := isMonic_single (k := k) (isMonomialOrder_epsOrder m)
    (FreeMonoid.of x * FreeMonoid.of y)
  have hlw := monoidLeadingWord_single (k := k) (isMonomialOrder_epsOrder m)
    (FreeMonoid.of x * FreeMonoid.of y) one_ne_zero
  have hsub := isMonic_sub_of_forall_lt (isMonomialOrder_epsOrder m) hmon
    (g := MonoidAlgebra.single (FreeMonoid.of y * FreeMonoid.of x) (1 : k)) fun u hu ↦ ?_
  · rwa [hlw] at hsub
  · rw [hlw]
    rw [MonoidAlgebra.coeff_single] at hu
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
    right
    refine ⟨by simp [add_comm], ?_⟩
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append]
    exact List.Lex.rel hyx

/-- Every element of `commutatorSetX k X` lies in the kernel of `gammaAlgHom`. -/
lemma gammaAlgHom_eq_zero_of_mem_commutatorSetX {k X : Type*} [CommRing k] [LinearOrder X]
    {h : MonoidAlgebra k (FreeMonoid X)} (hh : h ∈ commutatorSetX k X) :
    gammaAlgHom h = 0 := by
  rcases hh with ⟨x, y, _, rfl⟩
  simp [add_comm]

private lemma single_sub_deltaWord_trivialModLT {k X : Type*} [CommRing k] [Nontrivial k]
    [LinearOrder X] (m : MonomialOrder X) :
    ∀ u : FreeMonoid X, ∀ w : FreeMonoid X, epsOrder m u w →
      TrivialModLT (isMonomialOrder_epsOrder m) (commutatorSetX k X) w
        (MonoidAlgebra.single u (1 : k) -
          MonoidAlgebra.single (deltaWord (gammaWord u)) (1 : k)) := by
  intro u
  induction u using (isMonomialOrder_epsOrder m).wf.induction with
  | h u ih =>
    intro w huw
    by_cases hp : u.toList.Pairwise (· ≤ ·)
    · rw [← eq_deltaWord_of_pairwise_le hp, sub_self]
      exact trivialModLT_zero _ _ _
    · obtain ⟨p, x, y, q, heq, hyx⟩ := exists_adjacent_inversion_of_not_pairwise_le u.toList hp
      set a := FreeMonoid.ofList p
      set b := FreeMonoid.ofList q
      have hu : u = a * FreeMonoid.of x * FreeMonoid.of y * b :=
        freeMonoid_ext (by simp [a, b, heq])
      set u' := a * FreeMonoid.of y * FreeMonoid.of x * b
      have hlt : epsOrder m u' u := hu ▸ epsOrder_swap_adjacent m a b hyx
      have hg : gammaWord u' = gammaWord u := by
        rw [hu]; simp only [u', gammaWord_mul, gammaWord_of]; abel
      set hxy : MonoidAlgebra k (FreeMonoid X) :=
        MonoidAlgebra.single (FreeMonoid.of x * FreeMonoid.of y) (1 : k) -
          MonoidAlgebra.single (FreeMonoid.of y * FreeMonoid.of x) (1 : k)
      have hgen : TrivialModLT (isMonomialOrder_epsOrder m) (commutatorSetX k X) w
          (MonoidAlgebra.single a (1 : k) * hxy * MonoidAlgebra.single b (1 : k)) := by
        refine trivialModLT_of_gen (isMonomialOrder_epsOrder m)
          (mem_commutatorSetX_iff.mpr ⟨x, y, hyx, rfl⟩) a b ?_
        rw [(isMonic_and_leadingWord_commutator (k := k) m hyx).2]
        simpa [hu, mul_assoc] using huw
      have hmul : MonoidAlgebra.single a (1 : k) * hxy * MonoidAlgebra.single b (1 : k) =
          MonoidAlgebra.single u (1 : k) - MonoidAlgebra.single u' (1 : k) := by
        simp only [hxy, mul_sub, sub_mul, MonoidAlgebra.single_mul_single, one_mul, hu, u',
          mul_assoc]
      have hih : TrivialModLT (isMonomialOrder_epsOrder m) (commutatorSetX k X) w
          (MonoidAlgebra.single u' (1 : k) -
            MonoidAlgebra.single (deltaWord (gammaWord u)) (1 : k)) := by
        rw [← hg]
        exact ih u' hlt w ((isMonomialOrder_epsOrder m).trans hlt huw)
      have hdecomp :
          MonoidAlgebra.single u (1 : k) -
            MonoidAlgebra.single (deltaWord (gammaWord u)) (1 : k) =
          (MonoidAlgebra.single a (1 : k) * hxy * MonoidAlgebra.single b (1 : k)) +
            (MonoidAlgebra.single u' (1 : k) -
              MonoidAlgebra.single (deltaWord (gammaWord u)) (1 : k)) := by
        rw [hmul]; abel
      rw [hdecomp]
      exact hgen.add hih

/-- **Kernel reduction modulo `S₁`**: any element `h ∈ ker(gammaAlgHom)` whose support lies
strictly below `w` in `epsOrder m` is trivial modulo `(commutatorSetX k X, w)`. -/
theorem trivialModLT_commutatorSetX_of_gammaAlgHom_eq_zero {k X : Type*} [CommRing k]
    [LinearOrder X] (m : MonomialOrder X) {w : FreeMonoid X}
    {h : MonoidAlgebra k (FreeMonoid X)} (hker : gammaAlgHom h = 0)
    (hsupp : ∀ u ∈ h.coeff.support, epsOrder m u w) :
    TrivialModLT (isMonomialOrder_epsOrder m) (commutatorSetX k X) w h := by
  by_cases hsub : Subsingleton k
  · rw [Subsingleton.elim h 0]
    exact trivialModLT_zero _ _ _
  · have : Nontrivial k := not_subsingleton_iff_nontrivial.mp hsub
    have h1 : h = ∑ u ∈ h.coeff.support, MonoidAlgebra.single u (h.coeff u) :=
      (MonoidAlgebra.sum_coeff_single h).symm
    have h2 : (∑ u ∈ h.coeff.support,
        MonoidAlgebra.single (deltaWord (gammaWord u)) (h.coeff u)) = 0 := by
      have h3 : deltaLinMap (gammaAlgHom h) =
          ∑ u ∈ h.coeff.support, MonoidAlgebra.single (deltaWord (gammaWord u)) (h.coeff u) := by
        conv_lhs => rw [h1]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [gammaAlgHom_single, deltaLinMap_monomial]
      rw [← h3, hker, map_zero]
    have hsum : h = ∑ u ∈ h.coeff.support,
        h.coeff u • (MonoidAlgebra.single u (1 : k) -
          MonoidAlgebra.single (deltaWord (gammaWord u)) (1 : k)) := by
      calc h = (∑ u ∈ h.coeff.support, MonoidAlgebra.single u (h.coeff u)) -
            (∑ u ∈ h.coeff.support,
              MonoidAlgebra.single (deltaWord (gammaWord u)) (h.coeff u)) := by
            rw [h2, sub_zero, ← h1]
        _ = ∑ u ∈ h.coeff.support,
            h.coeff u • (MonoidAlgebra.single u (1 : k) -
              MonoidAlgebra.single (deltaWord (gammaWord u)) (1 : k)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [smul_sub, MonoidAlgebra.smul_single, MonoidAlgebra.smul_single, smul_eq_mul,
              mul_one]
    rw [hsum]
    refine trivialModLT_sum (isMonomialOrder_epsOrder m) (commutatorSetX k X) w _ _ fun u hu ↦ ?_
    exact (single_sub_deltaWord_trivialModLT m u w (hsupp u hu)).smul (h.coeff u)

/-- The set `U(d)` of middle monomials whose letters lie strictly between the minimum and maximum
letters of `d`. For `d = 0` or a power of a single variable, `middleMonomials d = {0}`. -/
def middleMonomials {X : Type*} [LinearOrder X] (d : X →₀ ℕ) : Set (X →₀ ℕ) :=
  {u | ∀ x ∈ u.support, (∃ a ∈ d.support, a < x) ∧ (∃ b ∈ d.support, x < b)}

/-- Membership characterization for `middleMonomials`. -/
@[simp]
lemma mem_middleMonomials_iff {X : Type*} [LinearOrder X] {d u : X →₀ ℕ} :
    u ∈ middleMonomials d ↔
      ∀ x ∈ u.support, (∃ a ∈ d.support, a < x) ∧ (∃ b ∈ d.support, x < b) :=
  Iff.rfl

/-- The empty monomial `0` belongs to `middleMonomials d` for every `d`. -/
lemma zero_mem_middleMonomials {X : Type*} [LinearOrder X] (d : X →₀ ℕ) :
    (0 : X →₀ ℕ) ∈ middleMonomials d := by
  simp [middleMonomials]

/-- `middleMonomials d` is closed under addition. -/
lemma add_mem_middleMonomials {X : Type*} [LinearOrder X] {d u v : X →₀ ℕ}
    (hu : u ∈ middleMonomials d) (hv : v ∈ middleMonomials d) :
    u + v ∈ middleMonomials d := fun x hx ↦
  (Finset.mem_union.mp (Finsupp.support_add hx)).elim (hu x) (hv x)

/-- The Eisenbud–Peeva–Sturmfels lifted generating set
`S' = {δ(u s) | s ∈ S, u ∈ U(s̄)} ∪ S₁ ⊆ k[X*]`. -/
def eisenbudLiftSet {k X : Type*} [CommRing k] [LinearOrder X]
    (m : MonomialOrder X) (S : Set (MvPolynomial X k)) :
    Set (MonoidAlgebra k (FreeMonoid X)) :=
  {f | ∃ s ∈ S, ∃ u ∈ middleMonomials (m.degree s),
      f = deltaLinMap (MvPolynomial.monomial u (1 : k) * s)} ∪ commutatorSetX k X

/-- Membership characterization for `eisenbudLiftSet`. -/
@[simp]
lemma mem_eisenbudLiftSet_iff {k X : Type*} [CommRing k] [LinearOrder X]
    (m : MonomialOrder X) (S : Set (MvPolynomial X k)) (f : MonoidAlgebra k (FreeMonoid X)) :
    f ∈ eisenbudLiftSet m S ↔
      (∃ s ∈ S, ∃ u ∈ middleMonomials (m.degree s),
        f = deltaLinMap (MvPolynomial.monomial u (1 : k) * s)) ∨
      f ∈ commutatorSetX k X :=
  Iff.rfl

/-- The commutator set `commutatorSetX k X` is a subset of `eisenbudLiftSet m S`. -/
lemma commutatorSetX_subset_eisenbudLiftSet {k X : Type*} [CommRing k] [LinearOrder X]
    (m : MonomialOrder X) (S : Set (MvPolynomial X k)) :
    commutatorSetX k X ⊆ eisenbudLiftSet m S :=
  Set.subset_union_right

/-- The left factor of a monomial `v` relative to `d`: letters `≤ min(supp(d))` (or `0` if
`d = 0`). -/
def leftPart {X : Type*} [LinearOrder X] (d v : X →₀ ℕ) : X →₀ ℕ :=
  if h : d.support.Nonempty then v.filter (· ≤ d.support.min' h) else 0

/-- The middle factor of a monomial `v` relative to `d`: letters strictly between `min(supp(d))`
and `max(supp(d))` (or `0` if `d = 0`). -/
def midPart {X : Type*} [LinearOrder X] (d v : X →₀ ℕ) : X →₀ ℕ :=
  if h : d.support.Nonempty then
    v.filter (fun x ↦ d.support.min' h < x ∧ x < d.support.max' h)
  else 0

/-- The right factor of a monomial `v` relative to `d`: letters `> min(supp(d))` and
`≥ max(supp(d))` (or `v` if `d = 0`). -/
def rightPart {X : Type*} [LinearOrder X] (d v : X →₀ ℕ) : X →₀ ℕ :=
  if h : d.support.Nonempty then
    v.filter (fun x ↦ d.support.min' h < x ∧ d.support.max' h ≤ x)
  else v

/-- The left, middle, and right parts of `v` relative to `d` sum to `v`. -/
lemma leftPart_add_midPart_add_rightPart {X : Type*} [LinearOrder X] (d v : X →₀ ℕ) :
    leftPart d v + midPart d v + rightPart d v = v := by
  by_cases h : d.support.Nonempty
  · ext x
    rw [Finsupp.add_apply, Finsupp.add_apply, leftPart, midPart, rightPart,
      dite_eq_left h, dite_eq_left h, dite_eq_left h,
      Finsupp.filter_apply, Finsupp.filter_apply, Finsupp.filter_apply]
    by_cases h1 : x ≤ d.support.min' h
    · have h2 : ¬ d.support.min' h < x := not_lt.mpr h1
      simp [h1, h2]
    · have h2 : d.support.min' h < x := not_le.mp h1
      by_cases h3 : x < d.support.max' h
      · have h4 : ¬ d.support.max' h ≤ x := not_le.mpr h3
        simp [h1, h2, h3, h4]
      · have h4 : d.support.max' h ≤ x := not_lt.mp h3
        simp [h1, h2, h3, h4]
  · rw [leftPart, midPart, rightPart, dite_eq_right h, dite_eq_right h, dite_eq_right h,
      zero_add, zero_add]

/-- The middle part of `v` relative to `d` belongs to `middleMonomials d`. -/
lemma midPart_mem_middleMonomials {X : Type*} [LinearOrder X] (d v : X →₀ ℕ) :
    midPart d v ∈ middleMonomials d := by
  by_cases h : d.support.Nonempty
  · intro x hx
    rw [midPart, dite_eq_left h, Finsupp.support_filter, Finset.mem_filter] at hx
    exact ⟨⟨d.support.min' h, Finset.min'_mem _ h, hx.2.1⟩,
      ⟨d.support.max' h, Finset.max'_mem _ h, hx.2.2⟩⟩
  · rw [midPart, dite_eq_right h]
    exact zero_mem_middleMonomials d

/-- Every letter in `leftPart d v` is `≤` every letter in `d`. -/
lemma leftPart_le_of_mem_support {X : Type*} [LinearOrder X] (d v : X →₀ ℕ)
    {x y : X} (hx : x ∈ (leftPart d v).support) (hy : y ∈ d.support) : x ≤ y := by
  have h : d.support.Nonempty := ⟨y, hy⟩
  rw [leftPart, dite_eq_left h, Finsupp.support_filter, Finset.mem_filter] at hx
  exact le_trans hx.2 (Finset.min'_le _ y hy)

/-- Every letter in `rightPart d v` is `≥` every letter in `d`. -/
lemma rightPart_ge_of_mem_support {X : Type*} [LinearOrder X] (d v : X →₀ ℕ)
    {x y : X} (hx : x ∈ (rightPart d v).support) (hy : y ∈ d.support) : y ≤ x := by
  have h : d.support.Nonempty := ⟨y, hy⟩
  rw [rightPart, dite_eq_left h, Finsupp.support_filter, Finset.mem_filter] at hx
  exact le_trans (Finset.le_max' _ y hy) hx.2.2

/-- Splitting `deltaWord (v + d)` into left, middle-plus-`d`, and right sorted word factors. -/
lemma deltaWord_leftPart_mul_midPart_mul_rightPart {X : Type*} [LinearOrder X]
    (d v : X →₀ ℕ) :
    deltaWord (leftPart d v) * deltaWord (midPart d v + d) * deltaWord (rightPart d v) =
      deltaWord (v + d) := by
  have h1 : deltaWord (leftPart d v + (midPart d v + d)) =
      deltaWord (leftPart d v) * deltaWord (midPart d v + d) := by
    refine deltaWord_add_of_le fun x hx y hy ↦ ?_
    rcases Finset.mem_union.mp (Finsupp.support_add hy) with hym | hyd
    · obtain ⟨⟨a, ha, hay⟩, _⟩ := midPart_mem_middleMonomials d v y hym
      exact le_of_lt (lt_of_le_of_lt (leftPart_le_of_mem_support d v hx ha) hay)
    · exact leftPart_le_of_mem_support d v hx hyd
  have h2 : deltaWord ((leftPart d v + (midPart d v + d)) + rightPart d v) =
      deltaWord (leftPart d v + (midPart d v + d)) * deltaWord (rightPart d v) := by
    refine deltaWord_add_of_le fun x hx y hy ↦ ?_
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with hxl | hxmd
    · by_cases hne : d.support.Nonempty
      · obtain ⟨a, ha⟩ := hne
        exact le_trans (leftPart_le_of_mem_support d v hxl ha)
          (rightPart_ge_of_mem_support d v hy ha)
      · rw [leftPart, dite_eq_right hne, Finsupp.support_zero] at hxl
        exact absurd hxl (Finset.notMem_empty _)
    · rcases Finset.mem_union.mp (Finsupp.support_add hxmd) with hxm | hxd
      · obtain ⟨_, ⟨b, hb, hxb⟩⟩ := midPart_mem_middleMonomials d v x hxm
        exact le_of_lt (lt_of_lt_of_le hxb (rightPart_ge_of_mem_support d v hy hb))
      · exact rightPart_ge_of_mem_support d v hy hxd
  rw [← h1, ← h2]
  congr 1
  have hsum := leftPart_add_midPart_add_rightPart d v
  calc leftPart d v + (midPart d v + d) + rightPart d v
      = (leftPart d v + midPart d v + rightPart d v) + d := by abel
    _ = v + d := by rw [hsum]

end CommutatorsAndMiddle

end Papers.arxiv_0804_2115

end
