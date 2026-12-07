module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. A. Bokut, Yuqun Chen, Yongshan Chen,
   "Composition-Diamond Lemma for Tensor Product of Free Algebras", arXiv:0804.2115v2,
   https://arxiv.org/abs/0804.2115, DOI: https://doi.org/10.1016/j.jalgebra.2010.02.021.
   Original paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_0804_2115.Basic

import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Tactic.Abel

/-!
# General Monoid-Algebra Reduction and Word Relative Positions

This module develops the general monoid-algebra reduction machinery and free-monoid word
classification underlying Section 3 of Bokut, Chen, and Chen (`arXiv:0804.2115v2`). All results
are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_0804_2115.mem_twoSidedIdeal_span_iff`: two-sided ideal span in `MonoidAlgebra k M`
  equals the `k`-linear span of two-sided monomial multiples `single a 1 * s * single b 1`.
- `Papers.arxiv_0804_2115.exists_reduction_decomp`: Lemma 3.3, decomposition of every element
  modulo a monic subset `S` into an `S`-combination with leading words `≤ f̄` plus an
  `S`-irreducible remainder.
- `Papers.arxiv_0804_2115.exists_mul_leadingWord_of_equivModLT_pair`: general `(1) ⇒ (2)`
  double-induction step for monoid algebras.
- `Papers.arxiv_0804_2115.linearIndependent_and_span_of_leadingWord_mem`: general `(2) ⇒ (3)`
  step producing linear independence and spanning of irreducible words in the quotient.
- `Papers.arxiv_0804_2115.WordRelativePos`, `Papers.arxiv_0804_2115.wordRelativePos_of_eq`:
  complete six-way classification of two word factorizations `a₁ * u₁ * b₁ = a₂ * u₂ * b₂`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:0804.2115v2`):

- Section 3 (`main.tex`, lines 759–846): Lemma 3.3 (`exists_reduction_decomp`) and the general
  reduction steps of Theorem 3.4.
-/

public section

noncomputable section

namespace Papers.arxiv_0804_2115

open MonoidAlgebra

section GeneralReduction

variable {k M : Type*} [CommRing k] [Monoid M]

omit [Monoid M] in
private lemma finsupp_finset_sum_apply {ι : Type*} (s : Finset ι) (g : ι → M →₀ k) (v : M) :
    (∑ i ∈ s, g i) v = ∑ i ∈ s, g i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha _ => simp [Finset.sum_insert ha]

omit [Monoid M] in
/-- Express an element of `MonoidAlgebra k M` as the finite sum of its single monomials. -/
lemma sum_single_coeff (f : MonoidAlgebra k M) :
    ∑ u ∈ f.coeff.support, single u (f.coeff u) = f := by
  classical
  apply coeff_inj.mp
  ext v
  simp only [coeff_sum, finsupp_finset_sum_apply, coeff_single, Finsupp.single_apply,
    Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with hv
  · rfl
  · exact (not_not.mp hv).symm

/-- Kernel characterization for the canonical quotient algebra map of a two-sided ideal. -/
lemma ringCon_mkₐ_eq_zero_iff (I : TwoSidedIdeal (MonoidAlgebra k M))
    (x : MonoidAlgebra k M) :
    I.ringCon.mkₐ k x = 0 ↔ x ∈ I := by
  change (x : I.ringCon.Quotient) = ((0 : MonoidAlgebra k M) : I.ringCon.Quotient) ↔ x ∈ I
  rw [RingCon.eq, TwoSidedIdeal.rel_iff, sub_zero]

/-- Reassociate nested two-sided monomial multiplications in `MonoidAlgebra k M`. -/
lemma single_mul_single_mul_factor (u p q v : M) (s : MonoidAlgebra k M) :
    single u (1 : k) * (single p (1 : k) * s * single q (1 : k)) * single v (1 : k) =
      single (u * p) (1 : k) * s * single (q * v) (1 : k) := by
  simp only [← mul_assoc, single_mul_single, one_mul]
  simp only [mul_assoc, single_mul_single, one_mul]

/-- Factor a common left/right monomial context `(u, v)` out of a difference of two-sided
monomial multiples. -/
lemma single_mul_sub_factor (u v a₁ b₁ a₂ b₂ p₁ q₁ p₂ q₂ : M)
    (s₁ s₂ : MonoidAlgebra k M)
    (ha₁ : u * p₁ = a₁) (hb₁ : q₁ * v = b₁) (ha₂ : u * p₂ = a₂) (hb₂ : q₂ * v = b₂) :
    single a₁ (1 : k) * s₁ * single b₁ (1 : k) - single a₂ (1 : k) * s₂ * single b₂ (1 : k) =
      single u (1 : k) *
        (single p₁ (1 : k) * s₁ * single q₁ (1 : k) -
          single p₂ (1 : k) * s₂ * single q₂ (1 : k)) * single v (1 : k) := by
  rw [mul_sub, sub_mul, single_mul_single_mul_factor, single_mul_single_mul_factor,
    ha₁, hb₁, ha₂, hb₂]

/-- An element of `MonoidAlgebra k M` lies in `TwoSidedIdeal.span S` if and only if it lies in
the `k`-linear span of two-sided monomial multiples `single a 1 * s * single b 1` (`s ∈ S`). -/
theorem mem_twoSidedIdeal_span_iff (S : Set (MonoidAlgebra k M)) (f : MonoidAlgebra k M) :
    f ∈ TwoSidedIdeal.span S ↔
      f ∈ Submodule.span k {q | ∃ s ∈ S, ∃ a b : M,
        q = single a (1 : k) * s * single b (1 : k)} := by
  set P : Submodule k (MonoidAlgebra k M) :=
    Submodule.span k {q | ∃ s ∈ S, ∃ a b : M, q = single a (1 : k) * s * single b (1 : k)}
  constructor
  · intro hf
    refine TwoSidedIdeal.span_induction
      (mem := fun s hs ↦ Submodule.subset_span ⟨s, hs, 1, 1, by rw [← one_def, one_mul, mul_one]⟩)
      (zero := P.zero_mem)
      (add := fun _ _ _ _ hx hy ↦ P.add_mem hx hy)
      (neg := fun _ _ hx ↦ P.neg_mem hx)
      (left_absorb := fun c x _ hx ↦ ?_)
      (right_absorb := fun d x _ hx ↦ ?_) hf
    · induction c using MonoidAlgebra.induction_on with
      | of u =>
        refine Submodule.span_induction (p := fun y _ ↦ of k M u * y ∈ P)
          (mem := fun q hq ↦ ?_)
          (zero := by rw [mul_zero]; exact P.zero_mem)
          (add := fun _ _ _ _ hy hz ↦ by rw [mul_add]; exact P.add_mem hy hz)
          (smul := fun r _ _ hy ↦ by rw [mul_smul_comm]; exact P.smul_mem r hy) hx
        rcases hq with ⟨s, hs, a, b, rfl⟩
        refine Submodule.subset_span ⟨s, hs, u * a, b, ?_⟩
        rw [of_apply, ← mul_assoc, ← mul_assoc, single_mul_single, one_mul]
      | add p q ihp ihq => rw [add_mul]; exact P.add_mem ihp ihq
      | smul r p ihp => rw [smul_mul_assoc]; exact P.smul_mem r ihp
    · induction d using MonoidAlgebra.induction_on with
      | of v =>
        refine Submodule.span_induction (p := fun y _ ↦ y * of k M v ∈ P)
          (mem := fun q hq ↦ ?_)
          (zero := by rw [zero_mul]; exact P.zero_mem)
          (add := fun _ _ _ _ hy hz ↦ by rw [add_mul]; exact P.add_mem hy hz)
          (smul := fun r _ _ hy ↦ by rw [smul_mul_assoc]; exact P.smul_mem r hy) hx
        rcases hq with ⟨s, hs, a, b, rfl⟩
        refine Submodule.subset_span ⟨s, hs, a, b * v, ?_⟩
        rw [of_apply, mul_assoc, single_mul_single, one_mul]
      | add p q ihp ihq => rw [mul_add]; exact P.add_mem ihp ihq
      | smul r p ihp => rw [mul_smul_comm]; exact P.smul_mem r ihp
  · intro hf
    refine Submodule.span_induction (p := fun x _ ↦ x ∈ TwoSidedIdeal.span S)
      (mem := fun q hq ↦ ?_)
      (zero := TwoSidedIdeal.zero_mem _)
      (add := fun _ _ _ _ hx hy ↦ TwoSidedIdeal.add_mem _ hx hy)
      (smul := fun c _ _ hx ↦ by
        rw [Algebra.smul_def]
        exact TwoSidedIdeal.mul_mem_left _ _ _ hx) hf
    rcases hq with ⟨s, hs, a, b, rfl⟩
    exact TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span hs))

/-- Every word in the support of an element trivial modulo `(S, w)` is strictly less than `w`. -/
lemma support_lt_of_trivialModLT {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    {S : Set (MonoidAlgebra k M)} {w : M} {r : MonoidAlgebra k M}
    (hr : TrivialModLT hlt S w r) :
    ∀ u ∈ r.coeff.support, lt u w := by
  classical
  rw [trivialModLT_iff, trivialModLTSubmodule_def] at hr
  refine Submodule.span_induction (p := fun x _ ↦ ∀ u ∈ x.coeff.support, lt u w)
    (mem := fun q hq u hu ↦ ?_)
    (zero := fun u hu ↦ by simp at hu)
    (add := fun x y _ _ hx hy u hu ↦ by
      rw [coeff_add] at hu
      rcases Finset.mem_union.mp (Finsupp.support_add hu) with hux | huy
      · exact hx u hux
      · exact hy u huy)
    (smul := fun c x _ hx u hu ↦ by
      rw [coeff_smul] at hu
      exact hx u (Finsupp.support_smul hu)) hr
  rcases hq with ⟨s, _, a, b, hltw, rfl⟩
  rcases support_single_mul_mul_single_le hlt s a b hu with h | rfl
  · exact hlt.trans h hltw
  · exact hltw

/-- For any monic subset `S ⊆ MonoidAlgebra k M`, every `f` decomposes as `f = g + h` where `g`
is a `k`-linear combination of `single a 1 * s * single b 1` with `a * s̄ * b ≤ f̄`, and `h` is
supported on `IrreducibleWords hlt S` with all support words `≤ f̄`. -/
theorem exists_reduction_decomp {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    {S : Set (MonoidAlgebra k M)} (hS : ∀ s ∈ S, IsMonic hlt s) (f : MonoidAlgebra k M) :
    ∃ g h : MonoidAlgebra k M,
      f = g + h ∧
      g ∈ Submodule.span k {q | ∃ s ∈ S, ∃ a b : M,
        (lt (a * monoidLeadingWord hlt s * b) (monoidLeadingWord hlt f) ∨
          a * monoidLeadingWord hlt s * b = monoidLeadingWord hlt f) ∧
        q = single a (1 : k) * s * single b (1 : k)} ∧
      h ∈ MonoidAlgebra.supported k k (IrreducibleWords hlt S) ∧
      ∀ u ∈ h.coeff.support,
        lt u (monoidLeadingWord hlt f) ∨ u = monoidLeadingWord hlt f := by
  classical
  suffices hmain : ∀ w : M, ∀ f : MonoidAlgebra k M, monoidLeadingWord hlt f = w →
      ∃ g h : MonoidAlgebra k M,
        f = g + h ∧
        g ∈ Submodule.span k {q | ∃ s ∈ S, ∃ a b : M,
          (lt (a * monoidLeadingWord hlt s * b) w ∨ a * monoidLeadingWord hlt s * b = w) ∧
          q = single a (1 : k) * s * single b (1 : k)} ∧
        h ∈ MonoidAlgebra.supported k k (IrreducibleWords hlt S) ∧
        ∀ u ∈ h.coeff.support, lt u w ∨ u = w from
    hmain (monoidLeadingWord hlt f) f rfl
  intro w
  induction w using hlt.wf.induction with
  | h w ih =>
    intro f hfw
    by_cases hf0 : f = 0
    · exact ⟨0, 0, by simp [hf0], Submodule.zero_mem _, Submodule.zero_mem _,
        fun _ hu ↦ by simp at hu⟩
    · set c := monoidLeadingCoeff hlt f
      have hspan_mono : ∀ {w₁ : M}, lt w₁ w →
          Submodule.span k {q : MonoidAlgebra k M | ∃ s ∈ S, ∃ a b : M,
            (lt (a * monoidLeadingWord hlt s * b) w₁ ∨ a * monoidLeadingWord hlt s * b = w₁) ∧
            q = single a (1 : k) * s * single b (1 : k)} ≤
          Submodule.span k {q : MonoidAlgebra k M | ∃ s ∈ S, ∃ a b : M,
            (lt (a * monoidLeadingWord hlt s * b) w ∨ a * monoidLeadingWord hlt s * b = w) ∧
            q = single a (1 : k) * s * single b (1 : k)} := by
        intro w₁ hw₁
        refine Submodule.span_mono ?_
        rintro q ⟨s, hs, a, b, hle, rfl⟩
        refine ⟨s, hs, a, b, Or.inl ?_, rfl⟩
        rcases hle with h1 | rfl
        · exact hlt.trans h1 hw₁
        · exact hw₁
      by_cases hirr : w ∈ IrreducibleWords hlt S
      · set f₁ := monoidTail hlt f
        have hdecomp : f = single w c + f₁ := by
          rw [← hfw]
          exact eq_leadingTerm_add_monoidTail hlt f
        have hsingle_irr : single w c ∈ MonoidAlgebra.supported k k (IrreducibleWords hlt S) := by
          rw [MonoidAlgebra.mem_supported]
          intro u hu
          rw [coeff_single] at hu
          rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hu)]
          exact hirr
        rcases monoidTail_eq_zero_or_leadingWord_lt hlt f with hf10 | hf1lt
        · refine ⟨0, single w c, by rw [hdecomp, show f₁ = 0 from hf10, add_zero, zero_add],
            Submodule.zero_mem _, hsingle_irr, fun u hu ↦ ?_⟩
          rw [coeff_single] at hu
          exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset hu))
        · rw [hfw] at hf1lt
          obtain ⟨g₁, h₁, hf1eq, hg₁, hh₁, hsupp₁⟩ := ih (monoidLeadingWord hlt f₁) hf1lt f₁ rfl
          refine ⟨g₁, single w c + h₁, by rw [hdecomp, hf1eq]; abel,
            hspan_mono hf1lt hg₁, Submodule.add_mem _ hsingle_irr hh₁, fun u hu ↦ ?_⟩
          rw [coeff_add] at hu
          rcases Finset.mem_union.mp (Finsupp.support_add hu) with hu1 | hu2
          · rw [coeff_single] at hu1
            exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset hu1))
          · rcases hsupp₁ u hu2 with h1 | rfl
            · exact Or.inl (hlt.trans h1 hf1lt)
            · exact Or.inl hf1lt
      · rw [mem_irreducibleWords_iff] at hirr
        push Not at hirr
        rcases hirr with ⟨s, hs, a, b, hws⟩
        set q := single a (1 : k) * s * single b (1 : k)
        have hq := leadingWord_mul_left_mul_right hlt (hS s hs) a b
        have hqlw : monoidLeadingWord hlt q = w := by
          rw [hq.2, hws]
        have hqmem : c • q ∈ Submodule.span k {p : MonoidAlgebra k M | ∃ s ∈ S, ∃ a b : M,
            (lt (a * monoidLeadingWord hlt s * b) w ∨ a * monoidLeadingWord hlt s * b = w) ∧
            p = single a (1 : k) * s * single b (1 : k)} :=
          Submodule.smul_mem _ c (Submodule.subset_span ⟨s, hs, a, b, Or.inr hws.symm, rfl⟩)
        set f₁ := f - c • q
        have hf1_eq : f₁ = monoidTail hlt f - c • monoidTail hlt q := by
          have h1 := eq_leadingTerm_add_monoidTail hlt f
          have h2 := eq_leadingTerm_add_monoidTail hlt q
          rw [hfw] at h1
          rw [hqlw, ((isMonic_iff hlt q).mp hq.1).2] at h2
          have hcq : c • q = single w c + c • monoidTail hlt q := by
            conv_lhs => rw [h2]
            rw [smul_add, smul_single, smul_eq_mul, mul_one]
          change f - c • q = _
          conv_lhs => rw [h1, hcq]
          change single w c + monoidTail hlt f - (single w c + c • monoidTail hlt q) = _
          abel
        have hf1_supp : ∀ u ∈ f₁.coeff.support, lt u w := by
          intro u hu
          rw [hf1_eq, coeff_sub] at hu
          rcases Finset.mem_union.mp (Finsupp.support_sub hu) with huf | huq
          · rw [← hfw]
            exact lt_monoidLeadingWord_of_mem_support_tail hlt f huf
          · rw [coeff_smul] at huq
            rw [← hqlw]
            exact lt_monoidLeadingWord_of_mem_support_tail hlt q (Finsupp.support_smul huq)
        rcases eq_zero_or_monoidLeadingWord_lt_of_forall hlt hf1_supp with hf10 | hf1lt
        · refine ⟨c • q, 0, ?_, hqmem, Submodule.zero_mem _, fun _ hu ↦ by simp at hu⟩
          have : f - c • q = 0 := hf10
          rw [add_zero, eq_of_sub_eq_zero this]
        · obtain ⟨g₁, h₁, hf1eq, hg₁, hh₁, hsupp₁⟩ := ih (monoidLeadingWord hlt f₁) hf1lt f₁ rfl
          refine ⟨c • q + g₁, h₁, ?_, Submodule.add_mem _ hqmem (hspan_mono hf1lt hg₁), hh₁,
            fun u hu ↦ ?_⟩
          · have hfeq' : f = c • q + f₁ := by
              change f = c • q + (f - c • q)
              abel
            rw [hfeq', hf1eq, add_assoc]
          · rcases hsupp₁ u hu with h1 | rfl
            · exact Or.inl (hlt.trans h1 hf1lt)
            · exact Or.inl hf1lt

private lemma exists_finset_max_lt {ι : Type*} {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    (t : Finset ι) (ht : t.Nonempty) (f : ι → M) :
    ∃ m ∈ t, ∀ i ∈ t, lt (f i) (f m) ∨ f i = f m := by
  classical
  induction t using Finset.induction with
  | empty => exact absurd ht Finset.not_nonempty_empty
  | @insert a s has ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmax⟩ := ih hs
      rcases hlt.trichotomous (f a) (f m) with h | h | h
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact Or.inl h
        · exact hmax i his
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact Or.inr h
        · exact hmax i his
      · refine ⟨a, Finset.mem_insert_self a s, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact Or.inr rfl
        · rcases hmax i his with h1 | h1
          · exact Or.inl (hlt.trans h1 h)
          · rw [h1]; exact Or.inl h
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun i hi ↦
        Or.inr (congrArg f (Finset.mem_singleton.mp hi))⟩

private lemma exists_finset_sum_of_mem_span_gens {S : Set (MonoidAlgebra k M)}
    {P : MonoidAlgebra k M → M → M → Prop} {x : MonoidAlgebra k M}
    (hx : x ∈ Submodule.span k {q | ∃ s ∈ S, ∃ a b : M, P s a b ∧
      q = single a (1 : k) * s * single b (1 : k)}) :
    ∃ (n : ℕ) (α : Fin n → k) (a b : Fin n → M) (s : Fin n → MonoidAlgebra k M),
      (∀ i, s i ∈ S ∧ P (s i) (a i) (b i)) ∧
      x = ∑ i : Fin n, α i • (single (a i) (1 : k) * s i * single (b i) (1 : k)) := by
  refine Submodule.span_induction (p := fun y _ ↦
      ∃ (n : ℕ) (α : Fin n → k) (a b : Fin n → M) (s : Fin n → MonoidAlgebra k M),
        (∀ i, s i ∈ S ∧ P (s i) (a i) (b i)) ∧
        y = ∑ i : Fin n, α i • (single (a i) (1 : k) * s i * single (b i) (1 : k)))
    (mem := fun q hq ↦ ?_)
    (zero := ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
      fun i ↦ Fin.elim0 i, by simp⟩)
    (add := fun y z _ _ hy hz ↦ ?_)
    (smul := fun c y _ hy ↦ ?_) hx
  · rcases hq with ⟨s, hs, a, b, hP, rfl⟩
    exact ⟨1, fun _ ↦ 1, fun _ ↦ a, fun _ ↦ b, fun _ ↦ s, fun _ ↦ ⟨hs, hP⟩, by simp⟩
  · rcases hy with ⟨n₁, α₁, a₁, b₁, s₁, h₁, rfl⟩
    rcases hz with ⟨n₂, α₂, a₂, b₂, s₂, h₂, rfl⟩
    refine ⟨n₁ + n₂, Fin.append α₁ α₂, Fin.append a₁ a₂, Fin.append b₁ b₂, Fin.append s₁ s₂,
      fun i ↦ Fin.addCases (fun j ↦ by simpa using h₁ j) (fun j ↦ by simpa using h₂ j) i,
      by rw [Fin.sum_univ_add]; simp⟩
  · rcases hy with ⟨n, α, a, b, s, h, rfl⟩
    refine ⟨n, fun i ↦ c * α i, a, b, s, h, ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_smul c (α i) _).symm

private lemma split_top_terms {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    {S : Set (MonoidAlgebra k M)} {n : ℕ} {α : Fin n → k} {a b : Fin n → M}
    {s : Fin n → MonoidAlgebra k M} (hs : ∀ i, s i ∈ S)
    {x : MonoidAlgebra k M}
    (hx : x = ∑ i : Fin n, α i • (single (a i) (1 : k) * s i * single (b i) (1 : k)))
    (hx0 : x ≠ 0) :
    ∃ (w : M) (l : ℕ) (α' : Fin l → k) (a' b' : Fin l → M) (s' : Fin l → MonoidAlgebra k M)
      (r : MonoidAlgebra k M),
      (∃ i : Fin n, w = a i * monoidLeadingWord hlt (s i) * b i) ∧
      (∀ j : Fin l, s' j ∈ S ∧ a' j * monoidLeadingWord hlt (s' j) * b' j = w) ∧
      TrivialModLT hlt S w r ∧
      x = (∑ j : Fin l, α' j • (single (a' j) (1 : k) * s' j * single (b' j) (1 : k))) + r := by
  classical
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hx0 (by rw [hx, h, Finset.sum_empty])
  let fw : Fin n → M := fun i ↦ a i * monoidLeadingWord hlt (s i) * b i
  obtain ⟨m, _, hmax⟩ := exists_finset_max_lt hlt Finset.univ hne fw
  set w := fw m
  let tEq := Finset.univ.filter (fun i : Fin n ↦ fw i = w)
  let tLt := Finset.univ.filter (fun i : Fin n ↦ fw i ≠ w)
  let e : Fin tEq.card ≃ tEq := tEq.equivFin.symm
  refine ⟨w, tEq.card, fun j ↦ α (e j).1, fun j ↦ a (e j).1, fun j ↦ b (e j).1,
    fun j ↦ s (e j).1,
    ∑ i ∈ tLt, α i • (single (a i) (1 : k) * s i * single (b i) (1 : k)),
    ⟨m, rfl⟩, fun j ↦ ⟨hs (e j).1, (Finset.mem_filter.mp (e j).2).2⟩, ?_, ?_⟩
  · refine trivialModLT_sum hlt S w tLt _ fun i hi ↦ ?_
    have hlt_w : lt (fw i) w :=
      (hmax i (Finset.mem_univ i)).resolve_right (Finset.mem_filter.mp hi).2
    exact (trivialModLT_of_gen hlt (hs i) (a i) (b i) hlt_w).smul (α i)
  · rw [hx, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ fw i = w)]
    congr 1
    rw [← Finset.sum_coe_sort tEq]
    exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

/-- General double-induction step on `(w, l)`: if `S` is monic and every coincident pair
`a₁ s̄₁ b₁ = w = a₂ s̄₂ b₂` satisfies `a₁ s₁ b₁ ≡ a₂ s₂ b₂ mod (S, w)`, then every nonzero
`f ∈ TwoSidedIdeal.span S` has `monoidLeadingWord hlt f = a * s̄ * b` for some `s ∈ S` and
`a, b ∈ M`. -/
theorem exists_mul_leadingWord_of_equivModLT_pair {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    {S : Set (MonoidAlgebra k M)} (hS : ∀ s ∈ S, IsMonic hlt s)
    (hpair : ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ a₁ b₁ a₂ b₂ w : M,
      a₁ * monoidLeadingWord hlt s₁ * b₁ = w →
      a₂ * monoidLeadingWord hlt s₂ * b₂ = w →
      EquivModLT hlt S w
        (single a₁ (1 : k) * s₁ * single b₁ (1 : k))
        (single a₂ (1 : k) * s₂ * single b₂ (1 : k)))
    {f : MonoidAlgebra k M} (hf : f ∈ TwoSidedIdeal.span S) (hf0 : f ≠ 0) :
    ∃ s ∈ S, ∃ a b : M, monoidLeadingWord hlt f = a * monoidLeadingWord hlt s * b := by
  classical
  have hclaim : ∀ w : M, ∀ l : ℕ, ∀ (α : Fin l → k) (a b : Fin l → M)
      (s : Fin l → MonoidAlgebra k M) (r f : MonoidAlgebra k M),
      f ≠ 0 →
      (∀ i : Fin l, s i ∈ S ∧ a i * monoidLeadingWord hlt (s i) * b i = w) →
      TrivialModLT hlt S w r →
      f = (∑ i : Fin l, α i • (single (a i) (1 : k) * s i * single (b i) (1 : k))) + r →
      ∃ s₀ ∈ S, ∃ a₀ b₀ : M, monoidLeadingWord hlt f = a₀ * monoidLeadingWord hlt s₀ * b₀ := by
    intro w
    induction w using hlt.wf.induction with
    | h w ihw =>
      have hfrom_triv : ∀ r : MonoidAlgebra k M, r ≠ 0 → TrivialModLT hlt S w r →
          ∃ s₀ ∈ S, ∃ a₀ b₀ : M,
            monoidLeadingWord hlt r = a₀ * monoidLeadingWord hlt s₀ * b₀ := by
        intro r hr0 hr
        rw [trivialModLT_iff, trivialModLTSubmodule_def] at hr
        obtain ⟨n, α, a, b, s, hspec, hreq⟩ := exists_finset_sum_of_mem_span_gens hr
        obtain ⟨w', l', α', a', b', s', r', ⟨i₀, hi₀⟩, hspec', hr', hreq'⟩ :=
          split_top_terms hlt (fun i ↦ (hspec i).1) hreq hr0
        exact ihw w' (hi₀ ▸ (hspec i₀).2) l' α' a' b' s' r' r hr0 hspec' hr' hreq'
      intro l
      induction l with
      | zero =>
        intro α a b s r f hf0 _ hr hfeq
        simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at hfeq
        rw [hfeq] at hf0 ⊢
        exact hfrom_triv r hf0 hr
      | succ l ihl =>
        cases l with
        | zero =>
          intro α a b s r f hf0 hspec hr hfeq
          rw [Fin.sum_univ_one] at hfeq
          by_cases hα : α 0 = 0
          · rw [hα, zero_smul, zero_add] at hfeq
            rw [hfeq] at hf0 ⊢
            exact hfrom_triv r hf0 hr
          · set q := single (a 0) (1 : k) * s 0 * single (b 0) (1 : k)
            have hq := leadingWord_mul_left_mul_right hlt (hS (s 0) (hspec 0).1) (a 0) (b 0)
            have hqlw : monoidLeadingWord hlt q = w := hq.2.trans (hspec 0).2
            have hrcw : r.coeff w = 0 := by
              by_contra hne
              exact hlt.irrefl w (support_lt_of_trivialModLT hlt hr w
                (Finsupp.mem_support_iff.mpr hne))
            have hfw_coeff : f.coeff w = α 0 := by
              rw [hfeq, coeff_add, coeff_smul, Finsupp.add_apply, Finsupp.smul_apply, hrcw,
                add_zero, smul_eq_mul]
              have hqc : q.coeff w = 1 := by
                rw [← hqlw, ← monoidLeadingCoeff_def hlt q]
                exact ((isMonic_iff hlt q).mp hq.1).2
              rw [hqc, mul_one]
            have hflw : monoidLeadingWord hlt f = w := by
              refine monoidLeadingWord_eq_of_mem_support_of_forall_le hlt
                (Finsupp.mem_support_iff.mpr (by rw [hfw_coeff]; exact hα)) fun u hu ↦ ?_
              rw [hfeq, coeff_add] at hu
              rcases Finset.mem_union.mp (Finsupp.support_add hu) with huq | hur
              · rw [coeff_smul] at huq
                have hqu := le_monoidLeadingWord_of_mem_support hlt (Finsupp.support_smul huq)
                rwa [hqlw] at hqu
              · exact Or.inl (support_lt_of_trivialModLT hlt hr u hur)
            exact ⟨s 0, (hspec 0).1, a 0, b 0, hflw.trans (hspec 0).2.symm⟩
        | succ n =>
          intro α a b s r f hf0 hspec hr hfeq
          set q₀ := single (a 0) (1 : k) * s 0 * single (b 0) (1 : k)
          set q₁ := single (a 1) (1 : k) * s 1 * single (b 1) (1 : k)
          have heq10 : TrivialModLT hlt S w (q₁ - q₀) := by
            rw [← equivModLT_iff]
            exact hpair (s 1) (hspec 1).1 (s 0) (hspec 0).1
              (a 1) (b 1) (a 0) (b 0) w (hspec 1).2 (hspec 0).2
          let α' : Fin (n + 1) → k := Fin.cons (α 0 + α 1) (fun j : Fin n ↦ α j.succ.succ)
          let a' : Fin (n + 1) → M := Fin.cons (a 0) (fun j : Fin n ↦ a j.succ.succ)
          let b' : Fin (n + 1) → M := Fin.cons (b 0) (fun j : Fin n ↦ b j.succ.succ)
          let s' : Fin (n + 1) → MonoidAlgebra k M :=
            Fin.cons (s 0) (fun j : Fin n ↦ s j.succ.succ)
          let r' := α 1 • (q₁ - q₀) + r
          refine ihl α' a' b' s' r' f hf0 ?_ ((heq10.smul (α 1)).add hr) ?_
          · intro j
            exact Fin.cases (hspec 0) (fun i ↦ hspec i.succ.succ) j
          · rw [hfeq, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
            simp only [α', a', b', s', r', Fin.cons_zero, Fin.cons_succ]
            have h01 : α 0 • q₀ + α 1 • q₁ = (α 0 + α 1) • q₀ + α 1 • (q₁ - q₀) := by
              rw [add_smul, smul_sub]
              abel
            set rest := ∑ x : Fin n, α x.succ.succ •
              (single (a x.succ.succ) (1 : k) * s x.succ.succ * single (b x.succ.succ) 1)
            change α 0 • q₀ + (α 1 • q₁ + rest) + r =
              (α 0 + α 1) • q₀ + rest + (α 1 • (q₁ - q₀) + r)
            have hrearr : α 0 • q₀ + (α 1 • q₁ + rest) + r =
                ((α 0 • q₀ + α 1 • q₁) + rest) + r := by abel
            rw [hrearr, h01]
            abel
  rw [mem_twoSidedIdeal_span_iff] at hf
  have hf' : f ∈ Submodule.span k {q | ∃ s ∈ S, ∃ a b : M, True ∧
      q = single a (1 : k) * s * single b (1 : k)} := by
    simpa using hf
  obtain ⟨n, α, a, b, s, hspec, hfeq⟩ := exists_finset_sum_of_mem_span_gens hf'
  obtain ⟨w, l, α', a', b', s', r, _, hspec', hr, hfeq'⟩ :=
    split_top_terms hlt (fun i ↦ (hspec i).1) hfeq hf0
  exact hclaim w l α' a' b' s' r f hf0 hspec' hr hfeq'

/-- Disjoint cancellation in any monoid algebra: for monic `s₁, s₂ ∈ S` and any middle word `c`,
`s₁ * single (c * s̄₂) 1 - single (s̄₁ * c) 1 * s₂` is trivial modulo `(S, s̄₁ * c * s̄₂)`. -/
lemma trivialModLT_disjoint_mul {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    {S : Set (MonoidAlgebra k M)} {s₁ s₂ : MonoidAlgebra k M}
    (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (hm₁ : IsMonic hlt s₁) (hm₂ : IsMonic hlt s₂) (c : M) :
    TrivialModLT hlt S (monoidLeadingWord hlt s₁ * c * monoidLeadingWord hlt s₂)
      (s₁ * single (c * monoidLeadingWord hlt s₂) (1 : k) -
        single (monoidLeadingWord hlt s₁ * c) (1 : k) * s₂) := by
  set w₁ := monoidLeadingWord hlt s₁
  set w₂ := monoidLeadingWord hlt s₂
  set t₁ := monoidTail hlt s₁
  set t₂ := monoidTail hlt s₂
  have h1 : s₁ = single w₁ (1 : k) + t₁ := by
    have := eq_leadingTerm_add_monoidTail hlt s₁
    rwa [((isMonic_iff hlt s₁).mp hm₁).2] at this
  have h2 : s₂ = single w₂ (1 : k) + t₂ := by
    have := eq_leadingTerm_add_monoidTail hlt s₂
    rwa [((isMonic_iff hlt s₂).mp hm₂).2] at this
  have hident :
      s₁ * single (c * w₂) (1 : k) - single (w₁ * c) (1 : k) * s₂ =
      t₁ * single c (1 : k) * s₂ - s₁ * single c (1 : k) * t₂ := by
    have hsplit1 : single (c * w₂) (1 : k) = single c (1 : k) * single w₂ (1 : k) := by
      rw [single_mul_single, one_mul]
    have hsplit2 : single (w₁ * c) (1 : k) = single w₁ (1 : k) * single c (1 : k) := by
      rw [single_mul_single, one_mul]
    have hs1_sub : single w₁ (1 : k) = s₁ - t₁ := by
      calc single w₁ (1 : k) = (single w₁ (1 : k) + t₁) - t₁ := by abel
        _ = s₁ - t₁ := by rw [← h1]
    have hs2_sub : single w₂ (1 : k) = s₂ - t₂ := by
      calc single w₂ (1 : k) = (single w₂ (1 : k) + t₂) - t₂ := by abel
        _ = s₂ - t₂ := by rw [← h2]
    rw [hsplit1, hsplit2, hs1_sub, hs2_sub, ← mul_assoc, mul_sub, sub_mul, sub_mul]
    abel
  rw [hident]
  have hpart1 : TrivialModLT hlt S (w₁ * c * w₂) (t₁ * single c (1 : k) * s₂) := by
    rw [← sum_single_coeff t₁, Finset.sum_mul, Finset.sum_mul]
    refine trivialModLT_sum hlt S _ _ _ fun u hu ↦ ?_
    have hterm : single u (t₁.coeff u) * single c (1 : k) * s₂ =
        t₁.coeff u • (single (u * c) (1 : k) * s₂ * single 1 (1 : k)) := by
      rw [single_mul_single, mul_one, ← one_def, mul_one, ← smul_mul_assoc, smul_single,
        smul_eq_mul, mul_one]
    rw [hterm]
    refine (trivialModLT_of_gen hlt hs₂ (u * c) 1 ?_).smul _
    rw [mul_one]
    exact hlt.mul_lt_mul_right
      (hlt.mul_lt_mul_right (lt_monoidLeadingWord_of_mem_support_tail hlt s₁ hu) c) w₂
  have hpart2 : TrivialModLT hlt S (w₁ * c * w₂) (s₁ * single c (1 : k) * t₂) := by
    rw [← sum_single_coeff t₂, Finset.mul_sum]
    refine trivialModLT_sum hlt S _ _ _ fun v hv ↦ ?_
    have hterm : s₁ * single c (1 : k) * single v (t₂.coeff v) =
        t₂.coeff v • (single 1 (1 : k) * s₁ * single (c * v) (1 : k)) := by
      rw [mul_assoc, single_mul_single, one_mul, ← one_def, one_mul, ← mul_smul_comm, smul_single,
        smul_eq_mul, mul_one]
    rw [hterm]
    refine (trivialModLT_of_gen hlt hs₁ 1 (c * v) ?_).smul _
    rw [one_mul, ← mul_assoc]
    exact hlt.mul_lt_mul_left (lt_monoidLeadingWord_of_mem_support_tail hlt s₂ hv) _
  exact hpart1.sub hpart2

/-- Support bound for differences of two two-sided monomial multiples of monic elements sharing
the same leading word `w`. -/
lemma support_sub_mul_lt {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    {f g : MonoidAlgebra k M} {u₁ v₁ u₂ v₂ w : M}
    (hf : IsMonic hlt f) (hg : IsMonic hlt g)
    (hw₁ : u₁ * monoidLeadingWord hlt f * v₁ = w)
    (hw₂ : u₂ * monoidLeadingWord hlt g * v₂ = w) :
    ∀ z ∈ (single u₁ (1 : k) * f * single v₁ (1 : k) -
      single u₂ (1 : k) * g * single v₂ (1 : k)).coeff.support, lt z w := by
  have h1 := leadingWord_mul_left_mul_right hlt hf u₁ v₁
  have h2 := leadingWord_mul_left_mul_right hlt hg u₂ v₂
  exact support_sub_lt_of_isMonic hlt h1.1 h2.1 (h1.2.trans hw₁) (h2.2.trans hw₂)

/-- Linear independence and spanning of irreducible words in the quotient of any monoid algebra
`MonoidAlgebra k M` when every nonzero ideal element has a reducible leading word. -/
lemma linearIndependent_and_span_of_leadingWord_mem {lt : M → M → Prop}
    (hlt : IsMonomialOrder lt) {S : Set (MonoidAlgebra k M)} (hS : ∀ s ∈ S, IsMonic hlt s)
    (h2 : ∀ f ∈ TwoSidedIdeal.span S, f ≠ 0 →
      ∃ s ∈ S, ∃ a b : M, monoidLeadingWord hlt f = a * monoidLeadingWord hlt s * b) :
    LinearIndependent k (fun u : IrreducibleWords hlt S ↦
      (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k))) ∧
    Submodule.span k (Set.range (fun u : IrreducibleWords hlt S ↦
      (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k)))) = ⊤ := by
  classical
  set π := (TwoSidedIdeal.span S).ringCon.mkₐ k
  constructor
  · rw [linearIndependent_iff']
    intro t g hsum
    set h : MonoidAlgebra k M := ∑ u ∈ t, single u.1 (g u)
    have hπh : π h = 0 := by
      rw [map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun u _ ↦ ?_) hsum
      have : single u.1 (g u) = g u • single u.1 (1 : k) := by
        rw [smul_single, smul_eq_mul, mul_one]
      rw [this, map_smul]
    have hhI : h ∈ TwoSidedIdeal.span S := (ringCon_mkₐ_eq_zero_iff _ h).mp hπh
    have hh0 : h = 0 := by
      by_contra hne
      obtain ⟨s, hs, a, b, hlw⟩ := h2 h hhI hne
      have hmem := monoidLeadingWord_mem_support hlt hne
      have hsupp : monoidLeadingWord hlt h ∈ Finset.image Subtype.val t := by
        have hnz : h.coeff (monoidLeadingWord hlt h) ≠ 0 := Finsupp.mem_support_iff.mp hmem
        by_contra hnot
        apply hnz
        simp only [h, coeff_sum, finsupp_finset_sum_apply, coeff_single, Finsupp.single_apply]
        refine Finset.sum_eq_zero fun u hu ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
        exact absurd (Finset.mem_image.mpr ⟨u, hu, heq⟩) hnot
      rcases Finset.mem_image.mp hsupp with ⟨u, _, hu⟩
      exact (mem_irreducibleWords_iff hlt S u.1).mp u.2 s hs a b (hu.trans hlw)
    intro u hu
    have hcoeff : h.coeff u.1 = g u := by
      simp only [h, coeff_sum, finsupp_finset_sum_apply, coeff_single, Finsupp.single_apply]
      rw [Finset.sum_eq_single u]
      · exact ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne
      · intro v _ hvu
        exact ite_eq_right_iff.mpr fun heq ↦ absurd (Subtype.ext heq) hvu
      · intro hnot
        exact absurd hu hnot
    rw [← hcoeff, hh0, coeff_zero, Finsupp.zero_apply]
  · rw [eq_top_iff]
    intro x _
    obtain ⟨f, rfl⟩ := Quotient.exists_rep x
    obtain ⟨g, h, hfeq, hg, hh, _⟩ := exists_reduction_decomp hlt hS f
    have hgI : g ∈ TwoSidedIdeal.span S := by
      rw [mem_twoSidedIdeal_span_iff]
      refine Submodule.span_mono ?_ hg
      rintro q ⟨s, hs, a, b, _, rfl⟩
      exact ⟨s, hs, a, b, rfl⟩
    have hπf : π f = π h := by
      rw [hfeq, map_add, (ringCon_mkₐ_eq_zero_iff _ g).mpr hgI, zero_add]
    change π f ∈ _
    rw [hπf, ← sum_single_coeff h, map_sum]
    refine Submodule.sum_mem _ fun u hu ↦ ?_
    have hu_irr : u ∈ IrreducibleWords hlt S := (MonoidAlgebra.mem_supported.mp hh) hu
    have hsmul : single u (h.coeff u) = h.coeff u • single u (1 : k) := by
      rw [smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_smul]
    exact Submodule.smul_mem _ (h.coeff u) (Submodule.subset_span ⟨⟨u, hu_irr⟩, rfl⟩)

/-- Linear independence of `Irr(S)` in the quotient forces any element supported on `Irr(S)` and
lying in `TwoSidedIdeal.span S` to be `0`. -/
lemma eq_zero_of_mem_supported_of_mem_twoSidedIdeal {lt : M → M → Prop}
    (hlt : IsMonomialOrder lt) {S : Set (MonoidAlgebra k M)}
    (hli : LinearIndependent k (fun u : IrreducibleWords hlt S ↦
      (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k))))
    {r : MonoidAlgebra k M}
    (hr_supp : r ∈ MonoidAlgebra.supported k k (IrreducibleWords hlt S))
    (hrI : r ∈ TwoSidedIdeal.span S) : r = 0 := by
  classical
  set π := (TwoSidedIdeal.span S).ringCon.mkₐ k
  let fsub : {u // u ∈ r.coeff.support} → IrreducibleWords hlt S :=
    fun u ↦ ⟨u.1, (MonoidAlgebra.mem_supported.mp hr_supp) u.2⟩
  let t : Finset (IrreducibleWords hlt S) := r.coeff.support.attach.image fsub
  have hsum_r : ∑ u ∈ t, r.coeff u.1 • single u.1 (1 : k) = r := by
    conv_rhs => rw [← sum_single_coeff r]
    rw [Finset.sum_image (by
      intro a _ b _ hab
      exact Subtype.ext (congrArg (fun x : IrreducibleWords hlt S ↦ x.1) hab))]
    rw [← Finset.sum_attach r.coeff.support fun u ↦ single u (r.coeff u)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    change r.coeff u.1 • single u.1 (1 : k) = single u.1 (r.coeff u.1)
    rw [smul_single, smul_eq_mul, mul_one]
  have hπ0 : ∑ u ∈ t, r.coeff u.1 • π (single u.1 (1 : k)) = 0 := by
    have : ∑ u ∈ t, r.coeff u.1 • π (single u.1 (1 : k)) = π r := by
      conv_rhs => rw [← hsum_r, map_sum]
      exact Finset.sum_congr rfl fun u _ ↦ (map_smul π (r.coeff u.1) _).symm
    rw [this]
    exact (ringCon_mkₐ_eq_zero_iff _ r).mpr hrI
  have hall0 := (linearIndependent_iff'.mp hli) t (fun u ↦ r.coeff u.1) hπ0
  apply coeff_inj.mp
  ext u
  by_cases hu : u ∈ r.coeff.support
  · exact hall0 ⟨u, (MonoidAlgebra.mem_supported.mp hr_supp) hu⟩
      (Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩)
  · exact Finsupp.notMem_support_iff.mp hu

end GeneralReduction

section WordPosition

variable {X : Type*}

/-- Complete six-way classification of the relative position of two factorizations
`a₁ * u₁ * b₁ = a₂ * u₂ * b₂` in `FreeMonoid X`. -/
inductive WordRelativePos (a₁ u₁ b₁ a₂ u₂ b₂ : FreeMonoid X) : Prop
  | disjointLeft (c : FreeMonoid X)
      (ha : a₂ = a₁ * u₁ * c) (hb : b₁ = c * u₂ * b₂) :
      WordRelativePos a₁ u₁ b₁ a₂ u₂ b₂
  | disjointRight (c : FreeMonoid X)
      (ha : a₁ = a₂ * u₂ * c) (hb : b₂ = c * u₁ * b₁) :
      WordRelativePos a₁ u₁ b₁ a₂ u₂ b₂
  | inclLeft (p q : FreeMonoid X)
      (hu : u₁ = p * u₂ * q) (ha : a₂ = a₁ * p) (hb : b₂ = q * b₁) :
      WordRelativePos a₁ u₁ b₁ a₂ u₂ b₂
  | inclRight (p q : FreeMonoid X)
      (hu : u₂ = p * u₁ * q) (ha : a₁ = a₂ * p) (hb : b₁ = q * b₂) :
      WordRelativePos a₁ u₁ b₁ a₂ u₂ b₂
  | overlapLeft (p q : FreeMonoid X)
      (heq : u₁ * q = p * u₂)
      (hstrict : u₁.toList.length + u₂.toList.length > (u₁ * q).toList.length)
      (ha : a₂ = a₁ * p) (hb : b₁ = q * b₂) :
      WordRelativePos a₁ u₁ b₁ a₂ u₂ b₂
  | overlapRight (p q : FreeMonoid X)
      (heq : u₂ * q = p * u₁)
      (hstrict : u₂.toList.length + u₁.toList.length > (u₂ * q).toList.length)
      (ha : a₁ = a₂ * p) (hb : b₂ = q * b₁) :
      WordRelativePos a₁ u₁ b₁ a₂ u₂ b₂

private lemma wordRelativePos_one_sided {a₁ u₁ b₁ a₂ u₂ b₂ : FreeMonoid X} {P : List X}
    (hA : a₂.toList = a₁.toList ++ P)
    (hUB : u₁.toList ++ b₁.toList = P ++ (u₂.toList ++ b₂.toList)) :
    (∃ c : FreeMonoid X, a₂ = a₁ * u₁ * c ∧ b₁ = c * u₂ * b₂) ∨
    (∃ p q : FreeMonoid X, u₁ = p * u₂ * q ∧ a₂ = a₁ * p ∧ b₂ = q * b₁) ∨
    (∃ p q : FreeMonoid X, u₁ * q = p * u₂ ∧
      u₁.toList.length + u₂.toList.length > (u₁ * q).toList.length ∧
      a₂ = a₁ * p ∧ b₁ = q * b₂) := by
  have toEq : ∀ {x y : FreeMonoid X}, x.toList = y.toList → x = y := fun h ↦ by
    simpa using congrArg FreeMonoid.ofList h
  rcases List.append_eq_append_iff.mp hUB with ⟨C, hP, hB⟩ | ⟨R, hU₁, hRB⟩
  · left
    refine ⟨FreeMonoid.ofList C, toEq ?_, toEq ?_⟩
    · simp [FreeMonoid.toList_mul, hA, hP, List.append_assoc]
    · simp [FreeMonoid.toList_mul, hB, List.append_assoc]
  · cases R with
    | nil =>
      left
      refine ⟨1, toEq ?_, toEq ?_⟩
      · simp [FreeMonoid.toList_mul, hA, hU₁]
      · simp only [List.nil_append] at hRB
        simp [FreeMonoid.toList_mul, hRB]
    | cons r rs =>
      rcases List.append_eq_append_iff.mp hRB.symm with ⟨Q, hU₂, hB₁⟩ | ⟨Q, hR, hB₂⟩
      · right; right
        refine ⟨FreeMonoid.ofList P, FreeMonoid.ofList Q, toEq ?_, ?_, toEq ?_, toEq ?_⟩
        · simp [FreeMonoid.toList_mul, hU₁, hU₂, List.append_assoc]
        · simp only [FreeMonoid.toList_mul, List.length_append]
          rw [hU₂, List.length_append, List.length_cons]
          omega
        · simp [FreeMonoid.toList_mul, hA]
        · simp [FreeMonoid.toList_mul, hB₁]
      · right; left
        refine ⟨FreeMonoid.ofList P, FreeMonoid.ofList Q, toEq ?_, toEq ?_, toEq ?_⟩
        · simp [FreeMonoid.toList_mul, hU₁, hR, List.append_assoc]
        · simp [FreeMonoid.toList_mul, hA]
        · simp [FreeMonoid.toList_mul, hB₂]

/-- Every equality `a₁ * u₁ * b₁ = a₂ * u₂ * b₂` in `FreeMonoid X` falls into one of the six
mutual positions of `WordRelativePos`. -/
theorem wordRelativePos_of_eq {a₁ u₁ b₁ a₂ u₂ b₂ : FreeMonoid X}
    (h : a₁ * u₁ * b₁ = a₂ * u₂ * b₂) :
    WordRelativePos a₁ u₁ b₁ a₂ u₂ b₂ := by
  have hl : a₁.toList ++ (u₁.toList ++ b₁.toList) = a₂.toList ++ (u₂.toList ++ b₂.toList) := by
    have := congrArg FreeMonoid.toList h
    simpa [FreeMonoid.toList_mul, List.append_assoc] using this
  rcases List.append_eq_append_iff.mp hl with ⟨P, hA, hUB⟩ | ⟨P, hA, hUB⟩
  · rcases wordRelativePos_one_sided hA hUB with
      ⟨c, ha, hb⟩ | ⟨p, q, hu, ha, hb⟩ | ⟨p, q, heq, hstrict, ha, hb⟩
    · exact .disjointLeft c ha hb
    · exact .inclLeft p q hu ha hb
    · exact .overlapLeft p q heq hstrict ha hb
  · rcases wordRelativePos_one_sided hA hUB with
      ⟨c, ha, hb⟩ | ⟨p, q, hu, ha, hb⟩ | ⟨p, q, heq, hstrict, ha, hb⟩
    · exact .disjointRight c ha hb
    · exact .inclRight p q hu ha hb
    · exact .overlapRight p q heq hstrict ha hb

end WordPosition

end Papers.arxiv_0804_2115

end
