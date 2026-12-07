module

public import PaperLib.RingTheory.Ideal.SemistarOperation.ZeroDivisor
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Counterexample to the $v$-Operation Claim for Rings with Zero Divisors

This module provides a counterexample to Remark 2.12(1) of Parviz Sahandi,
*Minimal prime ideals and semistar operations* (`arXiv:0809.1307v2`, submitted `2008-09-08`,
revised `2008-12-08`, `main.tex`, `lines 462–490`; public domain
under `https://creativecommons.org/publicdomain/`).

Remark 2.12(1) observes that the divisorial $v$-operation $E^v = (E^{-1})^{-1}$ satisfies axioms
$*_1, *_2, *_3$ on a commutative ring $R$ with zero divisors and asserts that Theorem 2.3
holds for rings with zero divisors via $v$ without passing to finite type. We show that the
finite-type hypothesis cannot be dropped for $v$:

1. **Eventually constant integer sequences**: `EventConstInt : Subring (ℕ → ℤ)` is a non-domain
   (`not_isDomain_eventConstInt`), with basis idempotents `eventConstIntBasis` and eventual limit
   `eventConstIntLimit`.
2. **Quasi-$v$-ideal with infinitely many minimal primes**: Since `2` is regular in
   `EventConstInt`, `eventConstIntTwoIdeal = Ideal.span {(2 : EventConstInt)}` is a
   quasi-$v$-ideal whose minimal primes are `coordTwoPrime i = {a | 2 ∣ a i}` (principal via
   `1 + eventConstIntBasis i`) and `limitTwoPrime = {a | ∃ N, ∀ n ≥ N, 2 ∣ a n}`.
3. **$v$-finiteness and failure of finite type**: Every `coordTwoPrime i` is principal, and
   `limitTwoPrime` contains every `eventConstIntBasis i`, forcing
   `(coeSubmodule K limitTwoPrime)⁻¹ = 1` and
   `vRingStarOperation R K (coeSubmodule K limitTwoPrime) = 1 = vRingStarOperation R K 1`. Thus
   every minimal prime of `(2)` is the radical of a $v$-finite ideal while `(2).minimalPrimes` is
   infinite (`exists_vRingStarOperation_infinite_minimalPrimes`), and `vRingStarOperation R K` is
   not finitary (`not_isFinitary_vRingStarOperation_eventConstInt`).

## Main declarations

All declarations live in `namespace Papers.arxiv_0809_1307`:

- `EventConstInt`, `eventConstInt_def`, `mem_eventConstInt_iff`, `not_isDomain_eventConstInt`
- `eventConstIntBasis`, `eventConstIntBasis_def`, `eventConstIntBasis_apply`
- `eventConstIntLimit`, `eventConstIntLimit_def`, `eventConstIntLimit_spec`,
  `eq_eventConstIntLimit_of_forall_ge`, `eventConstIntLimit_eq_iff`
- `eventConstIntTwoIdeal`, `eventConstIntTwoIdeal_def`, `mem_eventConstIntTwoIdeal_iff`,
  `two_mem_nonZeroDivisors_eventConstInt`,
  `isQuasiIdeal_eventConstIntTwoIdeal_vRingStarOperation`
- `coordTwoPrime`, `coordTwoPrime_def`, `mem_coordTwoPrime_iff`, `coordTwoPrime_eq_span`,
  `isPrincipal_coordTwoPrime`, `isPrime_coordTwoPrime`
- `limitTwoPrime`, `limitTwoPrime_def`, `mem_limitTwoPrime_iff`,
  `mem_limitTwoPrime_iff_two_dvd_limit`, `isPrime_limitTwoPrime`, `not_fg_limitTwoPrime`
- `mem_minimalPrimes_coordTwoPrime`, `mem_minimalPrimes_limitTwoPrime`,
  `minimalPrimes_eventConstIntTwoIdeal_eq`, `coordTwoPrime_injective`,
  `limitTwoPrime_ne_coordTwoPrime`, `infinite_minimalPrimes_eventConstIntTwoIdeal`
- `ringColon_coeSubmodule_limitTwoPrime`, `vRingStarOperation_coeSubmodule_limitTwoPrime`,
  `isStarFinite_coeSubmodule_limitTwoPrime`, `isStarFinite_coeSubmodule_coordTwoPrime`,
  `not_isFinitary_vRingStarOperation_eventConstInt`,
  `exists_vRingStarOperation_infinite_minimalPrimes`

## Source correspondence

- `main.tex`: Remark 2.12(1) (`lines 484–490`), refuted without
  finite type by `exists_vRingStarOperation_infinite_minimalPrimes`.

## Formalization notes

Remark 2.12(1) (`lines 484–490`) states that the $v$-operation $E^v = (E^{-1})^{-1}$ satisfies
axioms $*_1, *_2, *_3$ on a commutative ring $R$ with zero divisors and concludes that the
minimal-prime finiteness theorem holds for rings with zero divisors via $v$. That step omits the
finite-type hypothesis `IsFinitary`: over `EventConstInt`, `(2)` is a quasi-$v$-ideal whose
minimal primes are all radicals of $v$-finite ideals (with `(P_∞)⁻¹ = R`, hence `P_∞^v = R = 1^v`),
yet `(2)` has infinitely many minimal primes. Passing to the finitary companion
`tRingStarOperation = (vRingStarOperation R K).finitary` (or requiring `IsFinitary`) restores the
conclusion.
-/

public section

open scoped nonZeroDivisors Pointwise

namespace Papers.arxiv_0809_1307

open PaperLib.RingTheory

section EventConstIntRing

/-- The subring of `ℕ → ℤ` consisting of all eventually constant integer sequences. -/
@[expose] def EventConstInt : Subring (ℕ → ℤ) where
  carrier := { a : ℕ → ℤ | ∃ N : ℕ, ∀ n ≥ N, a n = a N }
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  one_mem' := ⟨0, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro a b ⟨N₁, ha⟩ ⟨N₂, hb⟩
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    simp only [Pi.add_apply]
    rw [ha n (le_trans (le_max_left _ _) hn), ha (max N₁ N₂) (le_max_left _ _),
      hb n (le_trans (le_max_right _ _) hn), hb (max N₁ N₂) (le_max_right _ _)]
  neg_mem' := by
    rintro a ⟨N, ha⟩
    exact ⟨N, fun n hn ↦ by simp only [Pi.neg_apply]; rw [ha n hn]⟩
  mul_mem' := by
    rintro a b ⟨N₁, ha⟩ ⟨N₂, hb⟩
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    simp only [Pi.mul_apply]
    rw [ha n (le_trans (le_max_left _ _) hn), ha (max N₁ N₂) (le_max_left _ _),
      hb n (le_trans (le_max_right _ _) hn), hb (max N₁ N₂) (le_max_right _ _)]

/-- Definitional unfolding of `EventConstInt`. -/
theorem eventConstInt_def :
    (EventConstInt : Set (ℕ → ℤ)) = { a : ℕ → ℤ | ∃ N : ℕ, ∀ n ≥ N, a n = a N } := rfl

/-- Membership characterization for `EventConstInt`: a sequence lies in `EventConstInt` if
and only if it is eventually constant. -/
@[grind =] theorem mem_eventConstInt_iff {a : ℕ → ℤ} :
    a ∈ EventConstInt ↔ ∃ N : ℕ, ∀ n ≥ N, a n = a N := Iff.rfl

private lemma eventConstInt_two_apply (n : ℕ) : ((2 : EventConstInt) : ℕ → ℤ) n = 2 := rfl

/-- The `i`-th standard basis sequence in `EventConstInt`, equal to `1` at `i` and `0`
elsewhere. -/
@[expose] def eventConstIntBasis (i : ℕ) : EventConstInt :=
  ⟨fun n ↦ if n = i then 1 else 0, ⟨i + 1, fun n hn ↦ by simp [show n ≠ i by omega]⟩⟩

/-- Definitional unfolding of `eventConstIntBasis`. -/
theorem eventConstIntBasis_def (i : ℕ) :
    (eventConstIntBasis i : ℕ → ℤ) = fun n ↦ if n = i then 1 else 0 := rfl

/-- Evaluation of `eventConstIntBasis i` at index `n`. -/
@[simp, grind =] theorem eventConstIntBasis_apply (i n : ℕ) :
    (eventConstIntBasis i : ℕ → ℤ) n = if n = i then 1 else 0 := rfl

/-- `EventConstInt` is not an integral domain (`e₀ * e₁ = 0` with `e₀ ≠ 0`, `e₁ ≠ 0`). -/
theorem not_isDomain_eventConstInt : ¬ IsDomain EventConstInt := fun _ ↦ by
  have hmul : eventConstIntBasis 0 * eventConstIntBasis 1 = 0 := by
    ext n; simp only [Subring.coe_mul, Pi.mul_apply, eventConstIntBasis_apply,
      ZeroMemClass.coe_zero, Pi.zero_apply]; split_ifs <;> simp_all
  have h0 : eventConstIntBasis 0 ≠ 0 := fun h ↦ by
    have hval := congrArg (fun x : EventConstInt ↦ (x : ℕ → ℤ) 0) h; simp at hval
  have h1 : eventConstIntBasis 1 ≠ 0 := fun h ↦ by
    have hval := congrArg (fun x : EventConstInt ↦ (x : ℕ → ℤ) 1) h; simp at hval
  exact (mul_eq_zero.mp hmul).elim h0 h1

/-- The eventual limit value of a sequence `a : EventConstInt` in `ℤ`. -/
@[expose] noncomputable def eventConstIntLimit (a : EventConstInt) : ℤ :=
  (a : ℕ → ℤ) (Classical.choose ((mem_eventConstInt_iff).mp a.2))

/-- Definitional unfolding of `eventConstIntLimit`. -/
theorem eventConstIntLimit_def (a : EventConstInt) :
    eventConstIntLimit a = (a : ℕ → ℤ) (Classical.choose ((mem_eventConstInt_iff).mp a.2)) := rfl

/-- Every sequence `a : EventConstInt` eventually equals `eventConstIntLimit a`. -/
theorem eventConstIntLimit_spec (a : EventConstInt) :
    ∃ N : ℕ, ∀ n ≥ N, (a : ℕ → ℤ) n = eventConstIntLimit a :=
  ⟨_, Classical.choose_spec ((mem_eventConstInt_iff).mp a.2)⟩

/-- If `a : EventConstInt` is eventually equal to `c : ℤ`, then
`eventConstIntLimit a = c`. -/
theorem eq_eventConstIntLimit_of_forall_ge {a : EventConstInt} {N : ℕ} {c : ℤ}
    (h : ∀ n ≥ N, (a : ℕ → ℤ) n = c) : eventConstIntLimit a = c := by
  obtain ⟨M, hM⟩ := eventConstIntLimit_spec a
  exact (hM (max N M) (le_max_right N M)).symm.trans (h (max N M) (le_max_left N M))

/-- Characterization of `eventConstIntLimit a = c` in terms of eventual equality. -/
theorem eventConstIntLimit_eq_iff {a : EventConstInt} {c : ℤ} :
    eventConstIntLimit a = c ↔ ∃ N : ℕ, ∀ n ≥ N, (a : ℕ → ℤ) n = c :=
  ⟨fun h ↦ let ⟨N, hN⟩ := eventConstIntLimit_spec a; ⟨N, fun n hn ↦ (hN n hn).trans h⟩,
    fun ⟨_, h⟩ ↦ eq_eventConstIntLimit_of_forall_ge h⟩

/-- The eventual limit of `0 : EventConstInt` is `0`. -/
@[simp, grind =] theorem eventConstIntLimit_zero : eventConstIntLimit 0 = 0 :=
  eq_eventConstIntLimit_of_forall_ge (N := 0) fun _ _ ↦ rfl

/-- The eventual limit of `1 : EventConstInt` is `1`. -/
@[simp, grind =] theorem eventConstIntLimit_one : eventConstIntLimit 1 = 1 :=
  eq_eventConstIntLimit_of_forall_ge (N := 0) fun _ _ ↦ rfl

/-- The eventual limit preserves addition on `EventConstInt`. -/
@[simp, grind =] theorem eventConstIntLimit_add (a b : EventConstInt) :
    eventConstIntLimit (a + b) = eventConstIntLimit a + eventConstIntLimit b := by
  obtain ⟨N₁, ha⟩ := eventConstIntLimit_spec a
  obtain ⟨N₂, hb⟩ := eventConstIntLimit_spec b
  refine eq_eventConstIntLimit_of_forall_ge (N := max N₁ N₂) fun n hn ↦ ?_
  simp only [Subring.coe_add, Pi.add_apply]
  rw [ha n (le_trans (le_max_left _ _) hn), hb n (le_trans (le_max_right _ _) hn)]

/-- The eventual limit preserves multiplication on `EventConstInt`. -/
@[simp, grind =] theorem eventConstIntLimit_mul (a b : EventConstInt) :
    eventConstIntLimit (a * b) = eventConstIntLimit a * eventConstIntLimit b := by
  obtain ⟨N₁, ha⟩ := eventConstIntLimit_spec a
  obtain ⟨N₂, hb⟩ := eventConstIntLimit_spec b
  refine eq_eventConstIntLimit_of_forall_ge (N := max N₁ N₂) fun n hn ↦ ?_
  simp only [Subring.coe_mul, Pi.mul_apply]
  rw [ha n (le_trans (le_max_left _ _) hn), hb n (le_trans (le_max_right _ _) hn)]

/-- The eventual limit preserves negation on `EventConstInt`. -/
@[simp, grind =] theorem eventConstIntLimit_neg (a : EventConstInt) :
    eventConstIntLimit (-a) = -eventConstIntLimit a := by
  obtain ⟨N, ha⟩ := eventConstIntLimit_spec a
  refine eq_eventConstIntLimit_of_forall_ge (N := N) fun n hn ↦ ?_
  simp only [Subring.coe_neg, Pi.neg_apply]; rw [ha n hn]

/-- The eventual limit preserves subtraction on `EventConstInt`. -/
@[simp, grind =] theorem eventConstIntLimit_sub (a b : EventConstInt) :
    eventConstIntLimit (a - b) = eventConstIntLimit a - eventConstIntLimit b := by
  rw [sub_eq_add_neg, eventConstIntLimit_add, eventConstIntLimit_neg, ← sub_eq_add_neg]

/-- The eventual limit of every standard basis element `eventConstIntBasis i` is `0`. -/
@[simp, grind =] theorem eventConstIntLimit_eventConstIntBasis (i : ℕ) :
    eventConstIntLimit (eventConstIntBasis i) = 0 :=
  eq_eventConstIntLimit_of_forall_ge (N := i + 1) fun n hn ↦ by simp [show n ≠ i by omega]

private lemma mul_eventConstIntBasis_eq (a : EventConstInt) (i : ℕ) :
    a * eventConstIntBasis i = ((a : ℕ → ℤ) i : EventConstInt) * eventConstIntBasis i := by
  ext n; simp only [Subring.coe_mul, Pi.mul_apply, eventConstIntBasis_apply]
  by_cases hni : n = i
  · subst hni; simp
  · simp [hni]

private lemma eq_finset_sum_intBasis_of_forall_ge_zero {b : EventConstInt} {N : ℕ}
    (hb : ∀ n ≥ N, (b : ℕ → ℤ) n = 0) :
    b = ∑ i ∈ Finset.range N, ((b : ℕ → ℤ) i : EventConstInt) * eventConstIntBasis i := by
  ext n
  have hsum : ((∑ i ∈ Finset.range N, ((b : ℕ → ℤ) i : EventConstInt) * eventConstIntBasis i :
      EventConstInt) : ℕ → ℤ) n =
      ∑ i ∈ Finset.range N, (((b : ℕ → ℤ) i : EventConstInt) * eventConstIntBasis i : ℕ → ℤ) n := by
    change EventConstInt.subtype
      (∑ i ∈ Finset.range N, ((b : ℕ → ℤ) i : EventConstInt) * eventConstIntBasis i) n = _
    rw [map_sum, Finset.sum_apply]; rfl
  rw [hsum]
  by_cases hn : n < N
  · rw [Finset.sum_eq_single n]
    · simp
    · intro i _ hni; simp [eventConstIntBasis_apply, Ne.symm hni]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr hn) hmem
  · rw [hb n (Nat.le_of_not_lt hn), Finset.sum_eq_zero]
    intro i hi; have hiN : i < N := Finset.mem_range.mp hi
    simp [eventConstIntBasis_apply, show n ≠ i by omega]

end EventConstIntRing

section TwoIdealAndQuasiIdeal

/-- The principal ideal `(2)` in `EventConstInt`. -/
@[expose] def eventConstIntTwoIdeal : Ideal EventConstInt := Ideal.span {(2 : EventConstInt)}

/-- Definitional unfolding of `eventConstIntTwoIdeal`. -/
theorem eventConstIntTwoIdeal_def :
    eventConstIntTwoIdeal = Ideal.span {(2 : EventConstInt)} := rfl

/-- Membership characterization for `eventConstIntTwoIdeal`: `a ∈ (2)` iff `2 ∣ a n` for
all `n : ℕ`. -/
@[grind =] theorem mem_eventConstIntTwoIdeal_iff {a : EventConstInt} :
    a ∈ eventConstIntTwoIdeal ↔ ∀ n : ℕ, 2 ∣ (a : ℕ → ℤ) n := by
  rw [eventConstIntTwoIdeal_def, Ideal.mem_span_singleton']
  refine ⟨fun ⟨b, hb⟩ n ↦ ⟨(b : ℕ → ℤ) n, ?_⟩, fun hdvd ↦ ?_⟩
  · have hn := congrArg (fun x : EventConstInt ↦ (x : ℕ → ℤ) n) hb
    rw [Subring.coe_mul, Pi.mul_apply, eventConstInt_two_apply] at hn; rw [← hn, mul_comm]
  · obtain ⟨N, hN⟩ := mem_eventConstInt_iff.mp a.2
    refine ⟨⟨fun n ↦ (a : ℕ → ℤ) n / 2, ⟨N, fun n hn ↦ by dsimp only; rw [hN n hn]⟩⟩, ?_⟩
    ext n; rw [Subring.coe_mul, Pi.mul_apply, eventConstInt_two_apply]
    exact Int.ediv_mul_cancel (hdvd n)

/-- The element `2` is regular in `EventConstInt`. -/
theorem two_mem_nonZeroDivisors_eventConstInt : (2 : EventConstInt) ∈ (EventConstInt)⁰ := by
  rw [mem_nonZeroDivisors_iff_left]; intro a ha; ext n
  have hn := congrArg (fun x : EventConstInt ↦ (x : ℕ → ℤ) n) ha
  change 2 * (a : ℕ → ℤ) n = 0 at hn; simp only [ZeroMemClass.coe_zero, Pi.zero_apply]; omega

private lemma ringColon_one {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] :
    ringColon (1 : Submodule R K) = 1 := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx y hy ↦ ?_)
  · have hx1 := (mem_ringColon_iff.mp hx) 1 (Submodule.mem_one.mpr ⟨1, map_one _⟩)
    rwa [mul_one] at hx1
  · obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hx; obtain ⟨t, rfl⟩ := Submodule.mem_one.mp hy
    rw [← map_mul]; exact Submodule.mem_one.mpr ⟨r * t, rfl⟩

private lemma vRingStarOperation_one {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [IsFractionRing R K] :
    vRingStarOperation R K 1 = 1 := by
  rw [vRingStarOperation_apply, ringColon_one, ringColon_one]

/-- The principal ideal `(2)` is a quasi-$v$-ideal in `EventConstInt`. -/
theorem isQuasiIdeal_eventConstIntTwoIdeal_vRingStarOperation :
    (vRingStarOperation EventConstInt (FractionRing EventConstInt)).IsQuasiIdeal
      eventConstIntTwoIdeal := by
  let R := EventConstInt; let K := FractionRing EventConstInt
  let v := vRingStarOperation R K
  have hcoe : IsLocalization.coeSubmodule K eventConstIntTwoIdeal =
      (algebraMap R K (2 : R)) • (1 : Submodule R K) := by
    rw [eventConstIntTwoIdeal_def, IsLocalization.coeSubmodule_span_singleton,
      Submodule.smul_one_eq_span]
  have hu : IsUnit (algebraMap R K (2 : R)) :=
    IsLocalization.map_units K ⟨2, two_mem_nonZeroDivisors_eventConstInt⟩
  have hv_eq : v (IsLocalization.coeSubmodule K eventConstIntTwoIdeal) =
      IsLocalization.coeSubmodule K eventConstIntTwoIdeal := by
    rw [hcoe, ← IsUnit.unit_spec hu, v.map_smul_of_isUnit, IsUnit.unit_spec, vRingStarOperation_one]
  rw [RingStarOperation.isQuasiIdeal_iff]
  refine le_antisymm (fun r hr ↦ ?_) (v.le_idealClosure eventConstIntTwoIdeal)
  rw [RingStarOperation.mem_idealClosure_iff, hv_eq,
    IsLocalization.mem_coeSubmodule] at hr
  obtain ⟨a, ha, har⟩ := hr; exact IsFractionRing.injective R K har ▸ ha

end TwoIdealAndQuasiIdeal

section MinimalPrimesClassification

private lemma two_dvd_mul_int {x y : ℤ} (h : (2 : ℤ) ∣ x * y) : 2 ∣ x ∨ 2 ∣ y := by
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx | hx
  · exact Or.inl ⟨x / 2, by omega⟩
  · rcases hy with hy | hy
    · exact Or.inr ⟨y / 2, by omega⟩
    · exfalso; have hxy : (x * y) % 2 = 0 := Int.emod_eq_zero_of_dvd h
      have hmod : (x * y) % 2 = 1 := by rw [Int.mul_emod, hx, hy]; norm_num
      omega

/-- The coordinate prime ideal `{a ∈ EventConstInt | 2 ∣ a i}` over `(2)`. -/
@[expose] def coordTwoPrime (i : ℕ) : Ideal EventConstInt where
  carrier := { a : EventConstInt | 2 ∣ (a : ℕ → ℤ) i }
  zero_mem' := ⟨0, rfl⟩
  add_mem' := fun {_ _} ha hb ↦ dvd_add ha hb
  smul_mem' := fun c {_} ha ↦ dvd_mul_of_dvd_right ha ((c : ℕ → ℤ) i)

/-- Definitional unfolding of `coordTwoPrime`. -/
theorem coordTwoPrime_def (i : ℕ) :
    (coordTwoPrime i : Set EventConstInt) = { a : EventConstInt | 2 ∣ (a : ℕ → ℤ) i } := rfl

/-- Membership characterization for `coordTwoPrime`. -/
@[simp, grind =] theorem mem_coordTwoPrime_iff {i : ℕ} {a : EventConstInt} :
    a ∈ coordTwoPrime i ↔ 2 ∣ (a : ℕ → ℤ) i := Iff.rfl

/-- Explicit principal generator for `coordTwoPrime i`:
`coordTwoPrime i = Ideal.span {1 + eventConstIntBasis i}`. -/
theorem coordTwoPrime_eq_span (i : ℕ) :
    coordTwoPrime i = Ideal.span {1 + eventConstIntBasis i} := by
  refine le_antisymm ?_ (by rw [Ideal.span_singleton_le_iff_mem, mem_coordTwoPrime_iff]; simp)
  intro a ha; obtain ⟨k, hk⟩ := mem_coordTwoPrime_iff.mp ha
  obtain ⟨N, hN⟩ := mem_eventConstInt_iff.mp a.2
  let b : EventConstInt :=
    ⟨fun n ↦ if n = i then k else (a : ℕ → ℤ) n,
      ⟨max N (i + 1), fun n hn ↦ by
        dsimp only
        simp only [show n ≠ i by omega, ↓reduceIte, show max N (i + 1) ≠ i by omega]
        exact (hN n (le_trans (le_max_left _ _) hn)).trans
          (hN (max N (i + 1)) (le_max_left _ _)).symm⟩⟩
  refine Ideal.mem_span_singleton'.mpr ⟨b, ?_⟩
  ext n; simp only [Subring.coe_mul, Subring.coe_add, OneMemClass.coe_one, Pi.mul_apply,
    Pi.add_apply, Pi.one_apply, eventConstIntBasis_apply]
  by_cases hni : n = i
  · subst hni; simp [b, hk, mul_comm]
  · simp [b, hni]

/-- Every coordinate prime `coordTwoPrime i` is principal. -/
theorem isPrincipal_coordTwoPrime (i : ℕ) : (coordTwoPrime i).IsPrincipal := by
  rw [coordTwoPrime_eq_span i]; infer_instance

/-- Every coordinate ideal `coordTwoPrime i` is prime. -/
theorem isPrime_coordTwoPrime (i : ℕ) : (coordTwoPrime i).IsPrime where
  ne_top' := fun h ↦ by
    have h1 := mem_coordTwoPrime_iff.mp (h ▸ (Submodule.mem_top : (1 : EventConstInt) ∈ ⊤))
    simp only [OneMemClass.coe_one, Pi.one_apply] at h1; exact absurd h1 (by decide)
  mem_or_mem' {_ _} hab := two_dvd_mul_int (mem_coordTwoPrime_iff.mp hab)

/-- The limit prime ideal `{a ∈ EventConstInt | ∃ N, ∀ n ≥ N, 2 ∣ a n}` over `(2)`. -/
@[expose] def limitTwoPrime : Ideal EventConstInt where
  carrier := { a : EventConstInt | ∃ N : ℕ, ∀ n ≥ N, 2 ∣ (a : ℕ → ℤ) n }
  zero_mem' := ⟨0, fun _ _ ↦ ⟨0, rfl⟩⟩
  add_mem' := fun {_ _} ⟨N₁, ha⟩ ⟨N₂, hb⟩ ↦
    ⟨max N₁ N₂, fun n hn ↦ dvd_add (ha n (le_trans (le_max_left _ _) hn))
      (hb n (le_trans (le_max_right _ _) hn))⟩
  smul_mem' := fun c {_} ⟨N, ha⟩ ↦
    ⟨N, fun n hn ↦ dvd_mul_of_dvd_right (ha n hn) ((c : ℕ → ℤ) n)⟩

/-- Definitional unfolding of `limitTwoPrime`. -/
theorem limitTwoPrime_def :
    (limitTwoPrime : Set EventConstInt) =
      { a : EventConstInt | ∃ N : ℕ, ∀ n ≥ N, 2 ∣ (a : ℕ → ℤ) n } := rfl

/-- Membership characterization for `limitTwoPrime`. -/
@[grind =] theorem mem_limitTwoPrime_iff {a : EventConstInt} :
    a ∈ limitTwoPrime ↔ ∃ N : ℕ, ∀ n ≥ N, 2 ∣ (a : ℕ → ℤ) n := Iff.rfl

/-- Membership in `limitTwoPrime` is equivalent to `2 ∣ eventConstIntLimit a`. -/
theorem mem_limitTwoPrime_iff_two_dvd_limit {a : EventConstInt} :
    a ∈ limitTwoPrime ↔ 2 ∣ eventConstIntLimit a := by
  refine ⟨fun ⟨N, hN⟩ ↦ ?_, fun hdvd ↦ ?_⟩
  · obtain ⟨M, hM⟩ := eventConstIntLimit_spec a
    exact (hM (max N M) (le_max_right _ _)) ▸ hN (max N M) (le_max_left _ _)
  · obtain ⟨M, hM⟩ := eventConstIntLimit_spec a
    exact ⟨M, fun n hn ↦ (hM n hn).symm ▸ hdvd⟩

/-- The limit ideal `limitTwoPrime` is prime. -/
theorem isPrime_limitTwoPrime : limitTwoPrime.IsPrime where
  ne_top' := fun h ↦ by
    have h1 := mem_limitTwoPrime_iff_two_dvd_limit.mp
      (h ▸ (Submodule.mem_top : (1 : EventConstInt) ∈ ⊤))
    rw [eventConstIntLimit_one] at h1; exact absurd h1 (by decide)
  mem_or_mem' {_ _} hab := by
    simp only [mem_limitTwoPrime_iff_two_dvd_limit, eventConstIntLimit_mul] at hab ⊢
    exact two_dvd_mul_int hab

/-- The limit prime `limitTwoPrime` is not finitely generated. -/
theorem not_fg_limitTwoPrime : ¬ limitTwoPrime.FG := by
  rintro ⟨S, hS⟩
  have hmem : ∀ s : S, ∃ N : ℕ, ∀ n ≥ N, 2 ∣ ((s : EventConstInt) : ℕ → ℤ) n :=
    fun s ↦ mem_limitTwoPrime_iff.mp (hS ▸ Ideal.subset_span s.2)
  choose N hN using hmem
  let M : ℕ := S.attach.sup N
  have hspan_le : limitTwoPrime ≤
      { carrier := { a : EventConstInt | ∀ n ≥ M, 2 ∣ (a : ℕ → ℤ) n }
        zero_mem' := fun _ _ ↦ ⟨0, rfl⟩
        add_mem' := fun ha hb n hn ↦ dvd_add (ha n hn) (hb n hn)
        smul_mem' := fun c _ ha n hn ↦ dvd_mul_of_dvd_right (ha n hn) ((c : ℕ → ℤ) n) :
        Ideal EventConstInt } := by
    rw [← hS, Ideal.span_le]
    exact fun s hs n hn ↦ hN ⟨s, hs⟩ n ((Finset.le_sup (Finset.mem_attach S ⟨s, hs⟩)).trans hn)
  have hbM : eventConstIntBasis M ∈ limitTwoPrime :=
    mem_limitTwoPrime_iff.mpr ⟨M + 1, fun n hn ↦ by
      rw [eventConstIntBasis_apply]; simp [show n ≠ M by omega]⟩
  have hdvd := hspan_le hbM M le_rfl
  rw [eventConstIntBasis_apply] at hdvd; simp only [↓reduceIte] at hdvd
  exact absurd hdvd (by decide)

private lemma eventConstIntTwoIdeal_le_coordTwoPrime (i : ℕ) :
    eventConstIntTwoIdeal ≤ coordTwoPrime i := fun _ ha ↦
  mem_coordTwoPrime_iff.mpr (mem_eventConstIntTwoIdeal_iff.mp ha i)

private lemma eventConstIntTwoIdeal_le_limitTwoPrime :
    eventConstIntTwoIdeal ≤ limitTwoPrime := fun _ ha ↦
  mem_limitTwoPrime_iff.mpr ⟨0, fun n _ ↦ mem_eventConstIntTwoIdeal_iff.mp ha n⟩

private lemma eq_coordTwoPrime_or_limitTwoPrime_of_le_isPrime {P : Ideal EventConstInt}
    (hPp : P.IsPrime) (hIP : eventConstIntTwoIdeal ≤ P) :
    (∃ i : ℕ, P = coordTwoPrime i) ∨ P = limitTwoPrime := by
  have h2P : (2 : EventConstInt) ∈ P := hIP (Ideal.subset_span (Set.mem_singleton _))
  by_cases hex : ∃ i : ℕ, eventConstIntBasis i ∉ P
  · obtain ⟨i, hi⟩ := hex
    left
    refine ⟨i, le_antisymm ?_ ?_⟩
    · intro a ha; rw [mem_coordTwoPrime_iff]; by_contra hnot
      have hmod : (a : ℕ → ℤ) i % 2 = 1 := by omega
      let k : ℤ := (a : ℕ → ℤ) i / 2
      have haki : (a : ℕ → ℤ) i = 2 * k + 1 := by omega
      have hcast : ((a : ℕ → ℤ) i : EventConstInt) = 2 * (k : EventConstInt) + 1 := by
        push_cast [haki]; rfl
      have heq : eventConstIntBasis i = a * eventConstIntBasis i -
          (2 : EventConstInt) * ((k : EventConstInt) * eventConstIntBasis i) := by
        rw [mul_eventConstIntBasis_eq, hcast]; ring
      exact hi (heq ▸ P.sub_mem (P.mul_mem_right _ ha) (P.mul_mem_right _ h2P))
    · have hmul0 : (1 - eventConstIntBasis i) * eventConstIntBasis i = 0 := by
        ext n; simp only [Subring.coe_mul, AddSubgroupClass.coe_sub, OneMemClass.coe_one,
          Pi.mul_apply, Pi.sub_apply, Pi.one_apply, eventConstIntBasis_apply, ZeroMemClass.coe_zero,
          Pi.zero_apply]
        by_cases hni : n = i <;> simp [hni]
      have h1e : 1 - eventConstIntBasis i ∈ P :=
        (hPp.mem_or_mem (hmul0 ▸ P.zero_mem)).resolve_right hi
      intro a ha; obtain ⟨k, hk⟩ := mem_coordTwoPrime_iff.mp ha
      have hcast : ((a : ℕ → ℤ) i : EventConstInt) = 2 * (k : EventConstInt) := by
        push_cast [hk]; rfl
      have heq : a = a * (1 - eventConstIntBasis i) +
          (2 : EventConstInt) * ((k : EventConstInt) * eventConstIntBasis i) := by
        calc a = a * (1 - eventConstIntBasis i) + a * eventConstIntBasis i := by ring
          _ = a * (1 - eventConstIntBasis i) +
              (2 : EventConstInt) * ((k : EventConstInt) * eventConstIntBasis i) := by
            rw [mul_eventConstIntBasis_eq, hcast]; ring
      exact heq ▸ P.add_mem (P.mul_mem_left a h1e) (P.mul_mem_right _ h2P)
  · push Not at hex
    have hlim_le : limitTwoPrime ≤ P := by
      intro b hb; obtain ⟨N, hN⟩ := mem_limitTwoPrime_iff.mp hb
      obtain ⟨M, hM⟩ := mem_eventConstInt_iff.mp b.2
      let c : EventConstInt :=
        ⟨fun n ↦ if n < N then 0 else (b : ℕ → ℤ) n / 2,
          ⟨max N M, fun n hn ↦ by
            dsimp only
            simp only [show ¬ n < N by omega, ↓reduceIte, show ¬ max N M < N by omega]
            rw [hM n (le_trans (le_max_right _ _) hn),
              hM (max N M) (le_trans (le_max_right _ _) le_rfl)]⟩⟩
      have hzero : ∀ n ≥ N, ((b - (2 : EventConstInt) * c : EventConstInt) : ℕ → ℤ) n = 0 := by
        intro n hn; have hnN : ¬ n < N := by omega
        simp only [AddSubgroupClass.coe_sub, Subring.coe_mul, Pi.sub_apply, Pi.mul_apply,
          eventConstInt_two_apply, c, hnN, ↓reduceIte]
        rw [Int.mul_ediv_cancel' (hN n hn), sub_self]
      have hsumP : b - (2 : EventConstInt) * c ∈ P := by
        rw [eq_finset_sum_intBasis_of_forall_ge_zero hzero]
        exact P.sum_mem fun i _ ↦ P.mul_mem_left _ (hex i)
      simpa only [sub_add_cancel] using P.add_mem hsumP (P.mul_mem_right c h2P)
    right
    refine le_antisymm (fun a ha ↦ ?_) hlim_le
    rw [mem_limitTwoPrime_iff_two_dvd_limit]; by_contra hnot
    have hmod : eventConstIntLimit a % 2 = 1 := by omega
    have h1a_lim : 2 ∣ eventConstIntLimit (1 - a) := by
      rw [eventConstIntLimit_sub, eventConstIntLimit_one]
      exact ⟨-(eventConstIntLimit a / 2), by omega⟩
    have h1a : 1 - a ∈ P := hlim_le (mem_limitTwoPrime_iff_two_dvd_limit.mpr h1a_lim)
    exact hPp.ne_top ((Ideal.eq_top_iff_one P).mpr
      (by simpa only [sub_add_cancel] using P.add_mem h1a ha))

private lemma basis_mem_limitTwoPrime (i : ℕ) : eventConstIntBasis i ∈ limitTwoPrime :=
  mem_limitTwoPrime_iff.mpr ⟨i + 1, fun n hn ↦ by
    rw [eventConstIntBasis_apply]; simp [show n ≠ i by omega]⟩

private lemma basis_notMem_coordTwoPrime_self (i : ℕ) :
    eventConstIntBasis i ∉ coordTwoPrime i := by
  rw [mem_coordTwoPrime_iff, eventConstIntBasis_apply]; simp only [↓reduceIte]; decide

private lemma not_limitTwoPrime_le_coordTwoPrime (i : ℕ) :
    ¬ limitTwoPrime ≤ coordTwoPrime i := fun hle ↦
  basis_notMem_coordTwoPrime_self i (hle (basis_mem_limitTwoPrime i))

private lemma not_coordTwoPrime_le_limitTwoPrime (i : ℕ) :
    ¬ coordTwoPrime i ≤ limitTwoPrime := fun hle ↦ by
  have h1e : 1 - eventConstIntBasis i ∈ coordTwoPrime i := by rw [mem_coordTwoPrime_iff]; simp
  obtain ⟨N, hN⟩ := mem_limitTwoPrime_iff.mp (hle h1e)
  have h1 := hN (max N (i + 1)) (le_max_left _ _); have hne : max N (i + 1) ≠ i := by omega
  simp only [AddSubgroupClass.coe_sub, OneMemClass.coe_one, Pi.sub_apply, Pi.one_apply,
    eventConstIntBasis_apply, hne, ↓reduceIte, sub_zero] at h1
  exact absurd h1 (by decide)

private lemma not_coordTwoPrime_le_of_ne {i j : ℕ} (hne : i ≠ j) :
    ¬ coordTwoPrime i ≤ coordTwoPrime j := fun hle ↦ by
  have hmem : eventConstIntBasis j ∈ coordTwoPrime i := by
    rw [mem_coordTwoPrime_iff, eventConstIntBasis_apply]; simp [hne]
  exact basis_notMem_coordTwoPrime_self j (hle hmem)

/-- Every coordinate ideal `coordTwoPrime i` is a minimal prime over
`eventConstIntTwoIdeal`. -/
theorem mem_minimalPrimes_coordTwoPrime (i : ℕ) :
    coordTwoPrime i ∈ eventConstIntTwoIdeal.minimalPrimes := by
  refine ⟨⟨isPrime_coordTwoPrime i, eventConstIntTwoIdeal_le_coordTwoPrime i⟩,
    fun Q ⟨hQp, hIQ⟩ hQP ↦ ?_⟩
  rcases eq_coordTwoPrime_or_limitTwoPrime_of_le_isPrime hQp hIQ with ⟨j, rfl⟩ | rfl
  · by_cases hij : j = i
    · subst hij; rfl
    · exact absurd hQP (not_coordTwoPrime_le_of_ne hij)
  · exact absurd hQP (not_limitTwoPrime_le_coordTwoPrime i)

/-- The limit ideal `limitTwoPrime` is a minimal prime over `eventConstIntTwoIdeal`. -/
theorem mem_minimalPrimes_limitTwoPrime :
    limitTwoPrime ∈ eventConstIntTwoIdeal.minimalPrimes := by
  refine ⟨⟨isPrime_limitTwoPrime, eventConstIntTwoIdeal_le_limitTwoPrime⟩,
    fun Q ⟨hQp, hIQ⟩ hQP ↦ ?_⟩
  rcases eq_coordTwoPrime_or_limitTwoPrime_of_le_isPrime hQp hIQ with ⟨i, rfl⟩ | rfl
  · exact absurd hQP (not_coordTwoPrime_le_limitTwoPrime i)
  · rfl

/-- Complete classification of minimal primes over `eventConstIntTwoIdeal`:
`eventConstIntTwoIdeal.minimalPrimes = Set.range coordTwoPrime ∪ {limitTwoPrime}`. -/
theorem minimalPrimes_eventConstIntTwoIdeal_eq :
    eventConstIntTwoIdeal.minimalPrimes = Set.range coordTwoPrime ∪ {limitTwoPrime} := by
  ext P
  refine ⟨fun hP ↦ ?_, ?_⟩
  · simpa only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff] using
      (eq_coordTwoPrime_or_limitTwoPrime_of_le_isPrime hP.isPrime hP.le).imp
        (fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩) id
  · rintro (⟨i, rfl⟩ | rfl)
    · exact mem_minimalPrimes_coordTwoPrime i
    · exact mem_minimalPrimes_limitTwoPrime

/-- Distinct indices `i ≠ j` yield distinct coordinate primes `coordTwoPrime i ≠
coordTwoPrime j`. -/
theorem coordTwoPrime_injective : Function.Injective coordTwoPrime := fun i j hij ↦ by
  by_contra hne; exact not_coordTwoPrime_le_of_ne hne (hij ▸ le_rfl)

/-- The limit prime `limitTwoPrime` is distinct from every coordinate prime
`coordTwoPrime i`. -/
theorem limitTwoPrime_ne_coordTwoPrime (i : ℕ) : limitTwoPrime ≠ coordTwoPrime i := fun h ↦
  not_limitTwoPrime_le_coordTwoPrime i (h ▸ le_rfl)

/-- `eventConstIntTwoIdeal` has infinitely many minimal prime ideals. -/
theorem infinite_minimalPrimes_eventConstIntTwoIdeal :
    eventConstIntTwoIdeal.minimalPrimes.Infinite := by
  rw [minimalPrimes_eventConstIntTwoIdeal_eq]
  exact (Set.infinite_range_of_injective coordTwoPrime_injective).mono Set.subset_union_left

end MinimalPrimesClassification

section StarFiniteAndCounterexample

/-- In `K = FractionRing EventConstInt`, the residual dual `(1 :_K limitTwoPrime)` equals `1`. -/
theorem ringColon_coeSubmodule_limitTwoPrime :
    ringColon (IsLocalization.coeSubmodule (FractionRing EventConstInt) limitTwoPrime) =
      1 := by
  let R := EventConstInt; let K := FractionRing EventConstInt
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx y hy ↦ ?_)
  · obtain ⟨⟨a, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective R⁰ x
    have hdvd : ∀ i : ℕ, (s : ℕ → ℤ) i ∣ (a : ℕ → ℤ) i := fun i ↦ by
      have hy : algebraMap R K (eventConstIntBasis i) ∈
          IsLocalization.coeSubmodule K limitTwoPrime :=
        (IsLocalization.mem_coeSubmodule K limitTwoPrime).mpr
          ⟨eventConstIntBasis i, basis_mem_limitTwoPrime i, rfl⟩
      obtain ⟨r, hr⟩ := Submodule.mem_one.mp ((mem_ringColon_iff.mp hx) _ hy)
      rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul,
        IsLocalization.eq_mk'_iff_mul_eq, ← map_mul] at hr
      have hseq := congrArg (fun z : R ↦ (z : ℕ → ℤ) i) (IsFractionRing.injective R K hr)
      simp only [Subring.coe_mul, Pi.mul_apply, eventConstIntBasis_apply, ↓reduceIte,
        one_mul] at hseq
      exact ⟨(r : ℕ → ℤ) i, by simpa [mul_comm] using hseq.symm⟩
    obtain ⟨Na, hNa⟩ := mem_eventConstInt_iff.mp a.2
    obtain ⟨Ns, hNs⟩ := mem_eventConstInt_iff.mp s.2
    let q : R :=
      ⟨fun n ↦ (a : ℕ → ℤ) n / (s : ℕ → ℤ) n,
        ⟨max Na Ns, fun n hn ↦ by
          dsimp only
          rw [hNa n (le_trans (le_max_left _ _) hn),
            hNa (max Na Ns) (le_trans (le_max_left _ _) le_rfl),
            hNs n (le_trans (le_max_right _ _) hn),
            hNs (max Na Ns) (le_trans (le_max_right _ _) le_rfl)]⟩⟩
    have hqs : q * s = a := by ext n; simpa [Subring.coe_mul, q] using Int.ediv_mul_cancel (hdvd n)
    refine Submodule.mem_one.mpr ⟨q, ?_⟩
    rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, hqs]
  · obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hx
    obtain ⟨p, _, rfl⟩ := (IsLocalization.mem_coeSubmodule K limitTwoPrime).mp hy
    rw [← map_mul]; exact Submodule.mem_one.mpr ⟨r * p, rfl⟩

/-- The divisorial $v$-closure of `coeSubmodule K limitTwoPrime` equals `1`. -/
theorem vRingStarOperation_coeSubmodule_limitTwoPrime :
    vRingStarOperation EventConstInt (FractionRing EventConstInt)
        (IsLocalization.coeSubmodule (FractionRing EventConstInt) limitTwoPrime) = 1 := by
  rw [vRingStarOperation_apply, ringColon_coeSubmodule_limitTwoPrime, ringColon_one]

/-- The limit prime `limitTwoPrime` is $v$-finite (its $v$-closure agrees with `1`, which is
finitely generated). -/
theorem isStarFinite_coeSubmodule_limitTwoPrime :
    (vRingStarOperation EventConstInt (FractionRing EventConstInt)).IsStarFinite
      (IsLocalization.coeSubmodule (FractionRing EventConstInt) limitTwoPrime) := by
  refine ⟨1, ?_, ?_⟩
  · rw [Submodule.one_eq_span]; exact Submodule.fg_span_singleton 1
  · rw [vRingStarOperation_coeSubmodule_limitTwoPrime, vRingStarOperation_one]

/-- Every coordinate prime `coordTwoPrime i` is $v$-finite (it is principal, hence finitely
generated). -/
theorem isStarFinite_coeSubmodule_coordTwoPrime (i : ℕ) :
    (vRingStarOperation EventConstInt (FractionRing EventConstInt)).IsStarFinite
      (IsLocalization.coeSubmodule (FractionRing EventConstInt) (coordTwoPrime i)) := by
  rw [coordTwoPrime_eq_span i, IsLocalization.coeSubmodule_span_singleton]
  exact ⟨_, Submodule.fg_span_singleton _, rfl⟩

/-- The divisorial operation `vRingStarOperation` over `EventConstInt` is not
finitary. -/
theorem not_isFinitary_vRingStarOperation_eventConstInt :
    ¬ (vRingStarOperation EventConstInt (FractionRing EventConstInt)).IsFinitary := by
  classical
  let R := EventConstInt; let K := FractionRing EventConstInt
  let v := vRingStarOperation R K
  intro hv
  have h1 : (1 : K) ∈ v.finitary (IsLocalization.coeSubmodule K limitTwoPrime) := by
    rw [RingStarOperation.isFinitary_iff.mp hv,
      vRingStarOperation_coeSubmodule_limitTwoPrime]
    exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  obtain ⟨F, hF_le, ⟨T, hT⟩, h1F⟩ := RingStarOperation.mem_finitary_iff.mp h1
  have hmem : ∀ t : T, ∃ p : R, ∃ N : ℕ,
      (∀ n ≥ N, 2 ∣ (p : ℕ → ℤ) n) ∧ algebraMap R K p = (t : K) := fun t ↦ by
    obtain ⟨p, hp, htp⟩ :=
      (IsLocalization.mem_coeSubmodule K limitTwoPrime).mp (hF_le (hT ▸ Submodule.subset_span t.2))
    obtain ⟨N, hN⟩ := mem_limitTwoPrime_iff.mp hp
    exact ⟨p, N, hN, htp⟩
  choose p N hpN hpt using hmem
  let M : ℕ := T.attach.sup N
  let y : K := IsLocalization.mk' K (eventConstIntBasis M)
    ⟨2, two_mem_nonZeroDivisors_eventConstInt⟩
  have hy : y ∈ ringColon F := by
    rw [mem_ringColon_iff]; intro z hz; rw [← hT] at hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · intro t ht
      have hpt' : algebraMap R K (p ⟨t, ht⟩) = t := hpt ⟨t, ht⟩; rw [← hpt']
      obtain ⟨k, hk⟩ := hpN ⟨t, ht⟩ M (Finset.le_sup (Finset.mem_attach T ⟨t, ht⟩))
      have hcast : ((p ⟨t, ht⟩ : ℕ → ℤ) M : R) = 2 * (k : R) := by push_cast [hk]; rfl
      have hmul_eq : p ⟨t, ht⟩ * eventConstIntBasis M =
          (2 : R) * ((k : R) * eventConstIntBasis M) := by
        rw [mul_eventConstIntBasis_eq, hcast]; ring
      refine Submodule.mem_one.mpr ⟨(k : R) * eventConstIntBasis M, ?_⟩
      change algebraMap R K ((k : R) * eventConstIntBasis M) = y * algebraMap R K (p ⟨t, ht⟩)
      dsimp only [y]
      rw [mul_comm (IsLocalization.mk' _ _ _), IsLocalization.mul_mk'_eq_mk'_of_mul,
        IsLocalization.eq_mk'_iff_mul_eq, ← map_mul]
      congr 1
      change ((k : R) * eventConstIntBasis M) * (2 : R) = p ⟨t, ht⟩ * eventConstIntBasis M
      rw [hmul_eq, mul_comm]
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
    · intro r a _ ha
      rw [Algebra.smul_def, mul_left_comm, ← Algebra.smul_def]
      exact (1 : Submodule R K).smul_mem r ha
  rw [vRingStarOperation_apply, mem_ringColon_iff] at h1F
  have hy1 : y ∈ (1 : Submodule R K) := by simpa only [one_mul] using h1F y hy
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp hy1
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul] at hr
  have hM := congrArg (fun z : R ↦ (z : ℕ → ℤ) M) (IsFractionRing.injective R K hr)
  simp only [Subring.coe_mul, Pi.mul_apply, eventConstInt_two_apply, eventConstIntBasis_apply,
    ↓reduceIte] at hM
  omega

end StarFiniteAndCounterexample


/-- **Remark 2.12(1)** (`main.tex:484–490`): Counterexample showing that without the finite-type
hypothesis `RingStarOperation.IsFinitary`, the minimal-prime finiteness theorem fails for the
divisorial operation `vRingStarOperation` on commutative rings with zero divisors: there exist a
non-domain commutative ring `R` and a quasi-$v$-ideal `I` such that every minimal prime over `I` is
the radical of a $v$-finite ideal, yet `I.minimalPrimes` is infinite. -/
theorem exists_vRingStarOperation_infinite_minimalPrimes :
    ∃ (R : Type) (_ : CommRing R) (I : Ideal R),
      ¬ IsDomain R ∧
        (vRingStarOperation R (FractionRing R)).IsQuasiIdeal I ∧
        (∀ P ∈ I.minimalPrimes, ∃ L : Ideal R,
          (vRingStarOperation R (FractionRing R)).IsStarFinite
            (IsLocalization.coeSubmodule (FractionRing R) L) ∧ P = L.radical) ∧
        ¬ I.minimalPrimes.Finite := by
  refine ⟨EventConstInt, inferInstance, eventConstIntTwoIdeal,
    not_isDomain_eventConstInt,
    isQuasiIdeal_eventConstIntTwoIdeal_vRingStarOperation, ?_,
    infinite_minimalPrimes_eventConstIntTwoIdeal⟩
  intro P hP
  rw [minimalPrimes_eventConstIntTwoIdeal_eq] at hP
  rcases hP with ⟨i, rfl⟩ | rfl
  · exact ⟨coordTwoPrime i, isStarFinite_coeSubmodule_coordTwoPrime i,
      (isPrime_coordTwoPrime i).radical.symm⟩
  · exact ⟨limitTwoPrime, isStarFinite_coeSubmodule_limitTwoPrime,
      isPrime_limitTwoPrime.radical.symm⟩

end Papers.arxiv_0809_1307
