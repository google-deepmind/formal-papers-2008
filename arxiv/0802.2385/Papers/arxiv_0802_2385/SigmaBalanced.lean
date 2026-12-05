module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavcho Shtrakov, "Essential variables and
   positions in terms", arXiv:0802.2385 (v1), https://arxiv.org/abs/0802.2385. Original paper
   copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0802_2385.LeftAbsorption

/-!
# $\Sigma$-Balanced Identities and Simplification of Deductions

This module formalizes Section 4 of Slavcho Shtrakov, *Essential variables and positions in terms*
(`arXiv:0802.2385v1`), on canonical first-order terms `FirstOrder.Language.Term`:

- The finite set `EP^t_r = PEss(t, S) ∩ P^t_r` (`epFinset`, `main.tex:1377-1380`) of `S`-essential
  prefix-minimal positions of `t` whose subterm is `S`-equivalent to `r`.
- $\Sigma$-balanced identities `IsSigmaBalanced` (Definition 4.1,
  `main.tex:1383-1387`): `t ≈ s` is `S`-balanced iff `|EP^t_q| = |EP^s_q|` for all terms `q`.
- Example 4.1 (`\label{e-balanced}`, `main.tex:1388-1408`): explicit computation in rectangular
  bands `RB` showing that `t = f(f(x₁, x₂), f(x₁, x₃))` and
  `r = f(f(f(x₁, f(x₃, x₂)), x₃), f(x₁, x₃))` form an `RB`-balanced identity `t ≈ r`, whereas
  `s = f(x₁, f(f(x₁, x₂), x₃))` satisfies `RB ⊨ t ≈ s` without `t ≈ s` being `RB`-balanced.
- Theorem 4.1 (`\label{t-sigbalanced1}`, `main.tex:1409-1511`): equivalence-relation closure of
  `IsSigmaBalanced` (`D_1`, `D_2`, `D_3`), formal counterexamples showing that neither unrestricted
  `D_4` (`theorem4_1_d4_counterexample`) nor unrestricted `ΣR_1`
  (`theorem4_1_case_iib_counterexample`, `theorem4_1_sigmaR1_counterexample`) preserves
  $\Sigma$-balancedness, and guarded preservation theorems (`IsSigmaBalanced.relabel`,
  `IsSigmaBalanced.indComp_var_of_notMem`, `IsSigmaBalanced.sigmaComp_of_semModels_root`,
  `IsSigmaBalanced.sigmaComp_of_sigmaSubterms_empty`, `IsSigmaBalanced.sigmaComp_var_of_fresh`,
  `GuardedSigmaBalancedDerives`, `GuardedSigmaBalancedDerives.isSigmaBalanced`).

## Main declarations

- `epFinset`, `mem_epFinset_iff`, `epFinset_congr_of_semModels`: the set `EP^t_r`.
- `IsSigmaBalanced`, `IsSigmaBalanced.refl`, `IsSigmaBalanced.symm`, `IsSigmaBalanced.trans`:
  Definition 4.1.
- `ex4TermT`, `ex4TermS`, `ex4TermR`, `example4_1_semModels`, `example4_1_isSigmaBalanced_t_r`,
  `example4_1_not_isSigmaBalanced_t_s`: Example 4.1.
- `idemAxioms`, `isSigmaBalanced_idemAxioms`, `theorem4_1_d4_counterexample`: `D_4` counterexample
  to Theorem 4.1.
- `theorem4_1_case_iib_counterexample`, `unaryStabLang`, `unaryStabAxioms`,
  `theorem4_1_sigmaR1_counterexample`: `ΣR_1` counterexamples to Theorem 4.1 (`main.tex:1482-1485`).
- `IsSigmaBalanced.relabel`, `IsSigmaBalanced.indComp_var_of_notMem`,
  `IsSigmaBalanced.sigmaComp_of_semModels_root`, `IsSigmaBalanced.sigmaComp_of_sigmaSubterms_empty`,
  `IsSigmaBalanced.sigmaComp_var_of_fresh`, `GuardedSigmaBalancedDerives`,
  `GuardedSigmaBalancedDerives.to_sigmaRDerives`, `GuardedSigmaBalancedDerives.isSigmaBalanced`,
  `guardedSigmaBalancedDerives_nonvacuous`: guarded preservation of `IsSigmaBalanced`.

## Source correspondence

- `\label{d-sigbalanced}` (`main.tex:1377-1387`): `epFinset`, `IsSigmaBalanced`.
- `\label{e-balanced}` (`main.tex:1388-1408`): `ex4TermT`, `ex4TermS`, `ex4TermR`,
  `example4_1_semModels`, `example4_1_isSigmaBalanced_t_r`, `example4_1_not_isSigmaBalanced_t_s`.
- `\label{t-sigbalanced1}` (`main.tex:1409-1511`): `IsSigmaBalanced.refl`, `IsSigmaBalanced.symm`,
  `IsSigmaBalanced.trans`, `theorem4_1_d4_counterexample`,
  `theorem4_1_case_iib_counterexample`, `theorem4_1_sigmaR1_counterexample`,
  `GuardedSigmaBalancedDerives.isSigmaBalanced`.

## Formalization notes

- **Theorem 4.1 (`\label{t-sigbalanced1}`, `main.tex:1409-1511`)**:
  1. Variable substitution `D_4` does not preserve `S`-balancedness when the substituted term
     introduces multiple essential occurrences of a variable: for `idemAxioms = {f(x₁, x₁) ≈ x₁}`,
     every axiom is `idemAxioms`-balanced (`isSigmaBalanced_idemAxioms`), yet substituting
     `x₁ ↦ f(x₁, x₂)` produces `f(f(x₁, x₂), f(x₁, x₂)) ≈ f(x₁, x₂)`, where `|EP_{x₁}|` is `2` on
     the left and `1` on the right (`theorem4_1_d4_counterexample`).
  2. Case `(iib)` of `ΣR_1` (`main.tex:1482-1485`) also fails: in rectangular bands `RB`,
     `t = f(f(x₁, x₂), f(x₁, x₃))` and `s = f(f(x₁, x₂), x₃)` form an `RB`-balanced identity with
     `r = v = f(x₁, x₂)` essential in both, yet replacing `r` by `u = w = f(x₄, x₅)` breaks
     `RB`-balancedness at `q = f(x₁, x₃)` (`theorem4_1_case_iib_counterexample`). Moreover, on the
     one-axiom `S`-balanced unary theory `S = {g(g(g(x₁))) ≈ g(g(x₁))}`, a single `ΣR_1` step with
     `r = v = g(x₁)` and `u = w = x₂` (and zero `D_4` steps) derives the unbalanced identity
     `g(g(x₂)) ≈ g(x₂)` (`theorem4_1_sigmaR1_counterexample`).
  3. Guarded deductions using `D_1`–`D_3`, fresh-variable `D_4`, and guarded `ΣR_1` steps do
     preserve `IsSigmaBalanced S` (`GuardedSigmaBalancedDerives.isSigmaBalanced`).
-/

@[expose] public section

universe u v u'

open FirstOrder FirstOrder.Language

namespace Papers.arxiv_0802_2385

/-! ### $\Sigma$-Balanced Identities (Definition 4.1) -/

section SigmaBalancedDefs

variable {L : Language.{u, v}} {α : Type u'}

/-- The finite set `EP^t_r = PEss(t, S) ∩ P^t_r` of `S`-essential positions of `t` that are
prefix-minimal among positions of `t` whose subterm is `S`-equivalent to `r`
(`main.tex:1377-1380`). -/
noncomputable def epFinset (S : Set (L.Equation α)) (t r : L.Term α) : Finset (List ℕ) := by
  classical
  exact (positionsFinset t).filter fun p ↦
    p ∈ sigmaEssPositions S t ∧ p ∈ minSigmaPositions S t r

/-- Membership in `epFinset S t r` characterizes `PEss(t, S) ∩ P^t_r`. -/
@[simp] theorem mem_epFinset_iff {S : Set (L.Equation α)} {t r : L.Term α} {p : List ℕ} :
    p ∈ epFinset S t r ↔ p ∈ sigmaEssPositions S t ∧ p ∈ minSigmaPositions S t r := by
  classical
  simp only [epFinset, Finset.mem_filter, mem_positionsFinset_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.1, h⟩⟩

/-- Congruence of `epFinset S t r` in the pattern term `r` under `S`-equivalence. -/
theorem epFinset_congr_of_semModels {S : Set (L.Equation α)} {r v : L.Term α}
    (hrv : SemModels S r v) (t : L.Term α) :
    epFinset S t r = epFinset S t v := by
  ext p
  simp [minSigmaPositions_congr_of_semModels hrv t]

/-- **Definition 4.1** (`\label{d-sigbalanced}`, `main.tex:1383-1387`): an identity `t ≈ s` of type
`L` is *`S`-balanced* (`IsSigmaBalanced S t s`) if `|EP^t_q| = |EP^s_q|` for every term `q`. -/
def IsSigmaBalanced (S : Set (L.Equation α)) (t s : L.Term α) : Prop :=
  ∀ q : L.Term α, (epFinset S t q).card = (epFinset S s q).card

/-- Reflexivity (`D_1`) of `IsSigmaBalanced S`. -/
theorem IsSigmaBalanced.refl (S : Set (L.Equation α)) (t : L.Term α) :
    IsSigmaBalanced S t t :=
  fun _ ↦ rfl

/-- Symmetry (`D_2`) of `IsSigmaBalanced S`. -/
theorem IsSigmaBalanced.symm {S : Set (L.Equation α)} {t s : L.Term α}
    (h : IsSigmaBalanced S t s) : IsSigmaBalanced S s t :=
  fun q ↦ (h q).symm

/-- Transitivity (`D_3`) of `IsSigmaBalanced S` (`main.tex:1415-1419`). -/
theorem IsSigmaBalanced.trans {S : Set (L.Equation α)} {t s r : L.Term α}
    (h₁ : IsSigmaBalanced S t s) (h₂ : IsSigmaBalanced S s r) :
    IsSigmaBalanced S t r :=
  fun q ↦ (h₁ q).trans (h₂ q)

end SigmaBalancedDefs

/-! ### Example 4.1 (`\label{e-balanced}`, `main.tex:1388-1408`) -/

section Example4_1

/-- Term `t = f(f(x₁, x₂), f(x₁, x₃))` from Example 4.1 (`main.tex:1393`). -/
def ex4TermT : magmaLang.Term ℕ :=
  binApp (binApp (.var 1) (.var 2)) (binApp (.var 1) (.var 3))

/-- Term `s = f(x₁, f(f(x₁, x₂), x₃))` from Example 4.1 (`main.tex:1393`). -/
def ex4TermS : magmaLang.Term ℕ :=
  binApp (.var 1) (binApp (binApp (.var 1) (.var 2)) (.var 3))

/-- Term `r = f(f(f(x₁, f(x₃, x₂)), x₃), f(x₁, x₃))` from Example 4.1 (`main.tex:1394`). -/
def ex4TermR : magmaLang.Term ℕ :=
  binApp (binApp (binApp (.var 1) (binApp (.var 3) (.var 2))) (.var 3))
    (binApp (.var 1) (.var 3))

/-- In rectangular bands `RB`, `RB ⊨ t ≈ s` and `RB ⊨ t ≈ r` (`main.tex:1394-1395`). -/
theorem example4_1_semModels :
    SemModels rbAxioms ex4TermT ex4TermS ∧ SemModels rbAxioms ex4TermT ex4TermR := by
  refine ⟨?_, ?_⟩ <;> rw [rb_semModels_iff] <;> simp [ex4TermT, ex4TermS, ex4TermR]

private lemma ex4TermT_positions_cases {p : List ℕ} (hp : p ∈ positions ex4TermT) :
    p = [] ∨ p = [1] ∨ p = [1, 1] ∨ p = [1, 2] ∨ p = [2] ∨ p = [2, 1] ∨ p = [2, 2] := by
  have hmem : p ∈ positionsFinset ex4TermT := mem_positionsFinset_iff.mpr hp
  have hall : ∀ q ∈ positionsFinset ex4TermT,
      q = [] ∨ q = [1] ∨ q = [1, 1] ∨ q = [1, 2] ∨ q = [2] ∨ q = [2, 1] ∨ q = [2, 2] := by
    decide
  exact hall p hmem

private lemma ex4TermS_positions_cases {p : List ℕ} (hp : p ∈ positions ex4TermS) :
    p = [] ∨ p = [1] ∨ p = [2] ∨ p = [2, 1] ∨ p = [2, 1, 1] ∨ p = [2, 1, 2] ∨ p = [2, 2] := by
  have hmem : p ∈ positionsFinset ex4TermS := mem_positionsFinset_iff.mpr hp
  have hall : ∀ q ∈ positionsFinset ex4TermS,
      q = [] ∨ q = [1] ∨ q = [2] ∨ q = [2, 1] ∨ q = [2, 1, 1] ∨ q = [2, 1, 2] ∨ q = [2, 2] := by
    decide
  exact hall p hmem

private lemma ex4TermR_positions_cases {p : List ℕ} (hp : p ∈ positions ex4TermR) :
    p = [] ∨ p = [1] ∨ p = [1, 1] ∨ p = [1, 1, 1] ∨ p = [1, 1, 2] ∨
      p = [1, 1, 2, 1] ∨ p = [1, 1, 2, 2] ∨ p = [1, 2] ∨ p = [2] ∨ p = [2, 1] ∨ p = [2, 2] := by
  have hmem : p ∈ positionsFinset ex4TermR := mem_positionsFinset_iff.mpr hp
  have hall : ∀ q ∈ positionsFinset ex4TermR,
      q = [] ∨ q = [1] ∨ q = [1, 1] ∨ q = [1, 1, 1] ∨ q = [1, 1, 2] ∨
        q = [1, 1, 2, 1] ∨ q = [1, 1, 2, 2] ∨ q = [1, 2] ∨ q = [2] ∨ q = [2, 1] ∨ q = [2, 2] := by
    decide
  exact hall p hmem

private lemma ex4TermT_sigmaEssPositions :
    sigmaEssPositions rbAxioms ex4TermT = {[], [1], [1, 1], [2], [2, 2]} := by
  ext p
  constructor
  · intro hp
    obtain ⟨_, v, hnotsem⟩ := mem_sigmaEssPositions_iff.mp hp
    rcases ex4TermT_positions_cases hp.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · exfalso; apply hnotsem; rw [rb_semModels_iff]; simp [ex4TermT]
    · simp
    · exfalso; apply hnotsem; rw [rb_semModels_iff]; simp [ex4TermT]
    · simp
  · intro hp
    have hp_pos : p ∈ positions ex4TermT := by
      rw [← mem_positionsFinset_iff]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
    refine mem_sigmaEssPositions_iff.mpr ⟨hp_pos, .var 4, fun hsem ↦ ?_⟩
    rw [rb_semModels_iff] at hsem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [ex4TermT] at hsem

private lemma ex4TermS_sigmaEssPositions :
    sigmaEssPositions rbAxioms ex4TermS = {[], [1], [2], [2, 2]} := by
  ext p
  constructor
  · intro hp
    obtain ⟨_, v, hnotsem⟩ := mem_sigmaEssPositions_iff.mp hp
    rcases ex4TermS_positions_cases hp.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · exfalso; apply hnotsem; rw [rb_semModels_iff]; simp [ex4TermS]
    · exfalso; apply hnotsem; rw [rb_semModels_iff]; simp [ex4TermS]
    · exfalso; apply hnotsem; rw [rb_semModels_iff]; simp [ex4TermS]
    · simp
  · intro hp
    have hp_pos : p ∈ positions ex4TermS := by
      rw [← mem_positionsFinset_iff]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> decide
    refine mem_sigmaEssPositions_iff.mpr ⟨hp_pos, .var 4, fun hsem ↦ ?_⟩
    rw [rb_semModels_iff] at hsem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [ex4TermS] at hsem

private lemma ex4TermR_sigmaEssPositions :
    sigmaEssPositions rbAxioms ex4TermR = {[], [1], [1, 1], [1, 1, 1], [2], [2, 2]} := by
  ext p
  constructor
  · intro hp
    obtain ⟨_, v, hnotsem⟩ := mem_sigmaEssPositions_iff.mp hp
    rcases ex4TermR_positions_cases hp.1 with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · simp
    · exfalso; apply hnotsem; rw [rb_semModels_iff]; simp [ex4TermR]
    · exfalso; apply hnotsem; rw [rb_semModels_iff]; simp [ex4TermR]
    · exfalso; apply hnotsem; rw [rb_semModels_iff]; simp [ex4TermR]
    · exfalso; apply hnotsem; rw [rb_semModels_iff]; simp [ex4TermR]
    · simp
    · exfalso; apply hnotsem; rw [rb_semModels_iff]; simp [ex4TermR]
    · simp
  · intro hp
    have hp_pos : p ∈ positions ex4TermR := by
      rw [← mem_positionsFinset_iff]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine mem_sigmaEssPositions_iff.mpr ⟨hp_pos, .var 4, fun hsem ↦ ?_⟩
    rw [rb_semModels_iff] at hsem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ex4TermR] at hsem

private lemma ex4TermT_epFinset_eq (q : magmaLang.Term ℕ) :
    epFinset rbAxioms ex4TermT q =
      if leftmostVar q = 1 ∧ rightmostVar q = 1 then {[1, 1]}
      else if leftmostVar q = 3 ∧ rightmostVar q = 3 then {[2, 2]}
      else if leftmostVar q = 1 ∧ rightmostVar q = 2 then {[1]}
      else if leftmostVar q = 1 ∧ rightmostVar q = 3 then {[]}
      else ∅ := by
  ext p
  simp only [mem_epFinset_iff, ex4TermT_sigmaEssPositions, minSigmaPositions_def,
    sigmaPositions_def, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp_ess, ⟨_, v, hsub, hqv⟩, hmin⟩
    rw [rb_semModels_iff] at hqv
    rcases hp_ess with rfl | rfl | rfl | rfl | rfl
    · simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub
      simp only [ex4TermT, leftmostVar_binApp, leftmostVar_var, rightmostVar_binApp,
        rightmostVar_var] at hqv
      simp [hqv.1, hqv.2]
    · simp only [ex4TermT, subtermAt_binApp_one, subtermAt_nil, Option.some.injEq] at hsub
      subst hsub
      simp only [leftmostVar_binApp, leftmostVar_var, rightmostVar_binApp, rightmostVar_var] at hqv
      simp [hqv.1, hqv.2]
    · simp only [ex4TermT, subtermAt_binApp_one, subtermAt_nil, Option.some.injEq] at hsub
      subst hsub
      simp only [leftmostVar_var, rightmostVar_var] at hqv
      simp [hqv.1, hqv.2]
    · exfalso
      apply hmin [] ⟨nil_mem_positions ex4TermT, ex4TermT, rfl, ?_⟩ ⟨List.nil_prefix, by decide⟩
      simp only [ex4TermT, subtermAt_binApp_two, subtermAt_nil, Option.some.injEq] at hsub
      subst hsub
      rw [rb_semModels_iff]
      simp [ex4TermT, hqv.1, hqv.2]
    · simp only [ex4TermT, subtermAt_binApp_two, subtermAt_nil, Option.some.injEq] at hsub
      subst hsub
      simp only [leftmostVar_var, rightmostVar_var] at hqv
      simp [hqv.1, hqv.2]
  · intro hp
    split_ifs at hp with h11 h33 h12 h13
    · simp only [Finset.mem_singleton] at hp; subst hp
      refine ⟨Or.inr (Or.inr (Or.inl rfl)),
        ⟨⟨by rw [← mem_positionsFinset_iff]; decide, .var 1, rfl, ?_⟩, ?_⟩⟩
      · rw [rb_semModels_iff]; simp [h11.1, h11.2]
      · rintro q' ⟨hq'_pos, w, hsubq, hqw⟩ ⟨hpref, hne⟩
        rcases ex4TermT_positions_cases hq'_pos with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [ex4TermT, subtermAt_binApp_one, subtermAt_binApp_two, subtermAt_nil,
            Option.some.injEq] at hsubq <;> subst hsubq <;>
          rw [rb_semModels_iff] at hqw <;> simp_all
    · simp only [Finset.mem_singleton] at hp; subst hp
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))),
        ⟨⟨by rw [← mem_positionsFinset_iff]; decide, .var 3, rfl, ?_⟩, ?_⟩⟩
      · rw [rb_semModels_iff]; simp [h33.1, h33.2]
      · rintro q' ⟨hq'_pos, w, hsubq, hqw⟩ ⟨hpref, hne⟩
        rcases ex4TermT_positions_cases hq'_pos with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [ex4TermT, subtermAt_binApp_one, subtermAt_binApp_two, subtermAt_nil,
            Option.some.injEq] at hsubq <;> subst hsubq <;>
          rw [rb_semModels_iff] at hqw <;> simp_all
    · simp only [Finset.mem_singleton] at hp; subst hp
      refine ⟨Or.inr (Or.inl rfl),
        ⟨⟨by rw [← mem_positionsFinset_iff]; decide, binApp (.var 1) (.var 2), rfl, ?_⟩, ?_⟩⟩
      · rw [rb_semModels_iff]; simp [h12.1, h12.2]
      · rintro q' ⟨hq'_pos, w, hsubq, hqw⟩ ⟨hpref, hne⟩
        rcases ex4TermT_positions_cases hq'_pos with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [ex4TermT, subtermAt_binApp_one, subtermAt_binApp_two, subtermAt_nil,
            Option.some.injEq] at hsubq <;> subst hsubq <;>
          rw [rb_semModels_iff] at hqw <;> simp_all
    · simp only [Finset.mem_singleton] at hp; subst hp
      refine ⟨Or.inl rfl, ⟨⟨nil_mem_positions ex4TermT, ex4TermT, rfl, ?_⟩, ?_⟩⟩
      · rw [rb_semModels_iff]; simp [ex4TermT, h13.1, h13.2]
      · rintro q' _ ⟨hpref, hne⟩
        exact hne (List.prefix_nil.mp hpref)
    · simp at hp

private lemma ex4TermR_epFinset_eq (q : magmaLang.Term ℕ) :
    epFinset rbAxioms ex4TermR q =
      if leftmostVar q = 1 ∧ rightmostVar q = 1 then {[1, 1, 1]}
      else if leftmostVar q = 3 ∧ rightmostVar q = 3 then {[2, 2]}
      else if leftmostVar q = 1 ∧ rightmostVar q = 2 then {[1, 1]}
      else if leftmostVar q = 1 ∧ rightmostVar q = 3 then {[]}
      else ∅ := by
  ext p
  simp only [mem_epFinset_iff, ex4TermR_sigmaEssPositions, minSigmaPositions_def,
    sigmaPositions_def, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp_ess, ⟨_, v, hsub, hqv⟩, hmin⟩
    rw [rb_semModels_iff] at hqv
    rcases hp_ess with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub
      simp only [ex4TermR, leftmostVar_binApp, leftmostVar_var, rightmostVar_binApp,
        rightmostVar_var] at hqv
      simp [hqv.1, hqv.2]
    · exfalso
      apply hmin [] ⟨nil_mem_positions ex4TermR, ex4TermR, rfl, ?_⟩ ⟨List.nil_prefix, by decide⟩
      simp only [ex4TermR, subtermAt_binApp_one, subtermAt_nil, Option.some.injEq] at hsub
      subst hsub
      rw [rb_semModels_iff]
      simp [ex4TermR, hqv.1, hqv.2]
    · simp only [ex4TermR, subtermAt_binApp_one, subtermAt_nil, Option.some.injEq] at hsub
      subst hsub
      simp only [leftmostVar_binApp, leftmostVar_var, rightmostVar_binApp, rightmostVar_var] at hqv
      simp [hqv.1, hqv.2]
    · simp only [ex4TermR, subtermAt_binApp_one, subtermAt_nil, Option.some.injEq] at hsub
      subst hsub
      simp only [leftmostVar_var, rightmostVar_var] at hqv
      simp [hqv.1, hqv.2]
    · exfalso
      apply hmin [] ⟨nil_mem_positions ex4TermR, ex4TermR, rfl, ?_⟩ ⟨List.nil_prefix, by decide⟩
      simp only [ex4TermR, subtermAt_binApp_two, subtermAt_nil, Option.some.injEq] at hsub
      subst hsub
      rw [rb_semModels_iff]
      simp [ex4TermR, hqv.1, hqv.2]
    · simp only [ex4TermR, subtermAt_binApp_two, subtermAt_nil, Option.some.injEq] at hsub
      subst hsub
      simp only [leftmostVar_var, rightmostVar_var] at hqv
      simp [hqv.1, hqv.2]
  · intro hp
    split_ifs at hp with h11 h33 h12 h13
    · simp only [Finset.mem_singleton] at hp; subst hp
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))),
        ⟨⟨by rw [← mem_positionsFinset_iff]; decide, .var 1, rfl, ?_⟩, ?_⟩⟩
      · rw [rb_semModels_iff]; simp [h11.1, h11.2]
      · rintro q' ⟨hq'_pos, w, hsubq, hqw⟩ ⟨hpref, hne⟩
        rcases ex4TermR_positions_cases hq'_pos with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [ex4TermR, subtermAt_binApp_one, subtermAt_binApp_two, subtermAt_nil,
            Option.some.injEq] at hsubq <;> subst hsubq <;>
          rw [rb_semModels_iff] at hqw <;> simp_all
    · simp only [Finset.mem_singleton] at hp; subst hp
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
        ⟨⟨by rw [← mem_positionsFinset_iff]; decide, .var 3, rfl, ?_⟩, ?_⟩⟩
      · rw [rb_semModels_iff]; simp [h33.1, h33.2]
      · rintro q' ⟨hq'_pos, w, hsubq, hqw⟩ ⟨hpref, hne⟩
        rcases ex4TermR_positions_cases hq'_pos with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [ex4TermR, subtermAt_binApp_one, subtermAt_binApp_two, subtermAt_nil,
            Option.some.injEq] at hsubq <;> subst hsubq <;>
          rw [rb_semModels_iff] at hqw <;> simp_all
    · simp only [Finset.mem_singleton] at hp; subst hp
      refine ⟨Or.inr (Or.inr (Or.inl rfl)),
        ⟨⟨by rw [← mem_positionsFinset_iff]; decide,
          binApp (.var 1) (binApp (.var 3) (.var 2)), rfl, ?_⟩, ?_⟩⟩
      · rw [rb_semModels_iff]; simp [h12.1, h12.2]
      · rintro q' ⟨hq'_pos, w, hsubq, hqw⟩ ⟨hpref, hne⟩
        rcases ex4TermR_positions_cases hq'_pos with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [ex4TermR, subtermAt_binApp_one, subtermAt_binApp_two, subtermAt_nil,
            Option.some.injEq] at hsubq <;> subst hsubq <;>
          rw [rb_semModels_iff] at hqw <;> simp_all
    · simp only [Finset.mem_singleton] at hp; subst hp
      refine ⟨Or.inl rfl, ⟨⟨nil_mem_positions ex4TermR, ex4TermR, rfl, ?_⟩, ?_⟩⟩
      · rw [rb_semModels_iff]; simp [ex4TermR, h13.1, h13.2]
      · rintro q' _ ⟨hpref, hne⟩
        exact hne (List.prefix_nil.mp hpref)
    · simp at hp

/-- **Example 4.1 (`t ≈ r` is `RB`-balanced)** (`\label{e-balanced}`, `main.tex:1399-1407`):
in rectangular bands `RB`, `|EP^t_q| = |EP^r_q|` for every term `q`. -/
theorem example4_1_isSigmaBalanced_t_r :
    IsSigmaBalanced rbAxioms ex4TermT ex4TermR := by
  intro q
  rw [ex4TermT_epFinset_eq, ex4TermR_epFinset_eq]
  split_ifs <;> simp

/-- **Example 4.1 (`t ≈ s` is not `RB`-balanced)** (`\label{e-balanced}`, `main.tex:1401-1407`):
for `q = f(x₁, x₂)`, `EP^t_q = {[1]}` has cardinality `1` whereas `EP^s_q = ∅` has cardinality `0`.
-/
theorem example4_1_not_isSigmaBalanced_t_s :
    ¬ IsSigmaBalanced rbAxioms ex4TermT ex4TermS := by
  intro hbal
  have hq := hbal (binApp (.var 1) (.var 2))
  have hq1 : (epFinset rbAxioms ex4TermT (binApp (.var 1) (.var 2))).card = 1 := by
    rw [ex4TermT_epFinset_eq]
    decide
  rw [hq1] at hq
  have hemp : epFinset rbAxioms ex4TermS (binApp (.var 1) (.var 2)) = ∅ := by
    ext p
    simp only [mem_epFinset_iff, ex4TermS_sigmaEssPositions, minSigmaPositions_def,
      sigmaPositions_def, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.notMem_empty, iff_false]
    rintro ⟨hp_ess, ⟨_, v, hsub, hqv⟩, _⟩
    rw [rb_semModels_iff] at hqv
    rcases hp_ess with rfl | rfl | rfl | rfl <;>
      simp only [ex4TermS, subtermAt_binApp_one, subtermAt_binApp_two, subtermAt_nil,
        Option.some.injEq] at hsub <;> subst hsub <;> simp at hqv
  rw [hemp, Finset.card_empty] at hq
  omega

end Example4_1

/-! ### Theorem 4.1 Counterexamples and Guarded Preservation -/

section Theorem4_1Counterexamples

/-- Single-axiom idempotent magma theory `S = {f(x₁, x₁) ≈ x₁}`. -/
def idemAxioms : Set (magmaLang.Equation ℕ) :=
  { (binApp (.var 1) (.var 1), .var 1) }

/-- Boolean join semilattice (`a || b`) as an idempotent magma structure on `Bool`. -/
@[instance_reducible]
private def orMagmaBoolStructure : magmaLang.Structure Bool where
  funMap {n} f xs := match n, f with
    | 2, () => xs 0 || xs 1
    | 0, f => f.elim
    | 1, f => f.elim
    | _ + 3, f => f.elim
  RelMap r _ := Empty.elim r

private lemma sb_binApp_two_eq (ts : Fin 2 → magmaLang.Term ℕ) :
    Term.func (L := magmaLang) (l := 2) (() : magmaLang.Functions 2) ts =
      binApp (ts 0) (ts 1) := by
  rw [binApp_def]
  congr 1; funext i; fin_cases i <;> rfl

private lemma orMagmaBool_binApp_realize (a b : magmaLang.Term ℕ) (v : ℕ → Bool) :
    @Term.realize magmaLang Bool orMagmaBoolStructure ℕ v (binApp a b) =
      (@Term.realize magmaLang Bool orMagmaBoolStructure ℕ v a ||
        @Term.realize magmaLang Bool orMagmaBoolStructure ℕ v b) := by
  simp only [binApp_def, Term.realize_func]
  rfl

private lemma orMagmaBoolStructure_satisfies_idemAxioms :
    let _ : magmaLang.Structure Bool := orMagmaBoolStructure
    ∀ e ∈ idemAxioms, SatisfiesEquation Bool e.1 e.2 := by
  intro _ e he
  simp only [idemAxioms, Set.mem_singleton_iff] at he; subst he
  intro v
  change @Term.realize magmaLang Bool orMagmaBoolStructure ℕ v (binApp (.var 1) (.var 1)) = v 1
  rw [orMagmaBool_binApp_realize]
  simp [Term.realize_var]

private lemma idem_semModels_self (a : magmaLang.Term ℕ) :
    SemModels idemAxioms (binApp a a) a := by
  intro M _ hM v
  let σ : ℕ → M := fun _ ↦ a.realize v
  have h1 := hM (binApp (.var 1) (.var 1), .var 1) (Set.mem_singleton _) σ
  have hl : (binApp (.var 1) (.var 1)).realize σ = (binApp a a).realize v := by
    simp only [binApp_def, Term.realize_func]
    congr 1; funext i; fin_cases i <;> rfl
  exact hl.symm.trans h1

/-- Every axiom in `idemAxioms = {f(x₁, x₁) ≈ x₁}` is `idemAxioms`-balanced. -/
theorem isSigmaBalanced_idemAxioms :
    ∀ e ∈ idemAxioms, IsSigmaBalanced idemAxioms e.1 e.2 := by
  intro e he
  simp only [idemAxioms, Set.mem_singleton_iff] at he; subst he
  intro q
  have hnil_ess_lhs : ([] : List ℕ) ∈ sigmaEssPositions idemAxioms (binApp (.var 1) (.var 1)) := by
    rw [mem_sigmaEssPositions_iff]
    refine ⟨nil_mem_positions _, .var 2, fun hsem ↦ ?_⟩
    have hsat := @hsem Bool orMagmaBoolStructure orMagmaBoolStructure_satisfies_idemAxioms
      (fun k ↦ decide (k = 1))
    change @Term.realize magmaLang Bool orMagmaBoolStructure ℕ _ (binApp (.var 1) (.var 1)) =
      @Term.realize magmaLang Bool orMagmaBoolStructure ℕ _
        (replaceAt (binApp (.var 1) (.var 1)) [] (.var 2)) at hsat
    simp only [replaceAt_nil, orMagmaBool_binApp_realize, Term.realize_var] at hsat
    exact absurd hsat (by decide)
  have hnil_ess_rhs : ([] : List ℕ) ∈ sigmaEssPositions idemAxioms (.var 1) := by
    rw [mem_sigmaEssPositions_iff]
    refine ⟨nil_mem_positions _, .var 2, fun hsem ↦ ?_⟩
    have hsat := @hsem Bool orMagmaBoolStructure orMagmaBoolStructure_satisfies_idemAxioms
      (fun k ↦ decide (k = 1))
    simp [replaceAt_nil, Term.realize_var] at hsat
  by_cases hq1 : SemModels idemAxioms q (.var 1)
  · have hlhs : epFinset idemAxioms (binApp (.var 1) (.var 1)) q = {[]} := by
      ext p
      simp only [mem_epFinset_iff, Finset.mem_singleton]
      have hnil_sig : ([] : List ℕ) ∈ sigmaPositions idemAxioms (binApp (.var 1) (.var 1)) q :=
        ⟨nil_mem_positions _, binApp (.var 1) (.var 1), rfl,
          hq1.trans (idem_semModels_self (.var 1)).symm⟩
      refine ⟨fun ⟨_, _, hmin⟩ ↦ ?_, fun hp ↦ ?_⟩
      · by_contra hne
        exact hmin [] hnil_sig ⟨List.nil_prefix, Ne.symm hne⟩
      · subst hp
        exact ⟨hnil_ess_lhs, hnil_sig, fun _ _ ⟨hpref, hne⟩ ↦ hne (List.prefix_nil.mp hpref)⟩
    have hrhs : epFinset idemAxioms (.var 1) q = {[]} := by
      ext p
      simp only [mem_epFinset_iff, Finset.mem_singleton]
      have hnil_sig : ([] : List ℕ) ∈ sigmaPositions idemAxioms (.var 1) q :=
        ⟨nil_mem_positions _, .var 1, rfl, hq1⟩
      refine ⟨fun hp ↦ mem_positions_var.mp hp.1.1, fun hp ↦ ?_⟩
      subst hp
      exact ⟨hnil_ess_rhs, hnil_sig, fun _ _ ⟨hpref, hne⟩ ↦ hne (List.prefix_nil.mp hpref)⟩
    rw [hlhs, hrhs]
  · have hlhs : epFinset idemAxioms (binApp (.var 1) (.var 1)) q = ∅ := by
      ext p
      simp only [mem_epFinset_iff, Finset.notMem_empty, iff_false]
      rintro ⟨_, ⟨hp_pos, w, hsub, hqw⟩, _⟩
      have hall : ∀ q0 ∈ positionsFinset (binApp (.var 1 : magmaLang.Term ℕ) (.var 1)),
          q0 = [] ∨ q0 = [1] ∨ q0 = [2] := by decide
      rcases hall p (mem_positionsFinset_iff.mpr hp_pos) with rfl | rfl | rfl
      · simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub
        exact hq1 (hqw.trans (idem_semModels_self (.var 1)))
      · simp only [subtermAt_binApp_one, subtermAt_nil, Option.some.injEq] at hsub; subst hsub
        exact hq1 hqw
      · simp only [subtermAt_binApp_two, subtermAt_nil, Option.some.injEq] at hsub; subst hsub
        exact hq1 hqw
    have hrhs : epFinset idemAxioms (.var 1) q = ∅ := by
      ext p
      simp only [mem_epFinset_iff, Finset.notMem_empty, iff_false]
      rintro ⟨_, ⟨hp_pos, w, hsub, hqw⟩, _⟩
      rw [mem_positions_var] at hp_pos; subst hp_pos
      simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub
      exact hq1 hqw
    rw [hlhs, hrhs]

/-- **`D_4` counterexample to Theorem 4.1** (`\label{t-sigbalanced1}`, `main.tex:1409-1414`):
every axiom in `idemAxioms = {f(x₁, x₁) ≈ x₁}` is `idemAxioms`-balanced, yet one application of
rule `D_4` (`x₁ ↦ f(x₁, x₂)`) derives `f(f(x₁, x₂), f(x₁, x₂)) ≈ f(x₁, x₂)`, which fails
`IsSigmaBalanced idemAxioms` at `q = x₁` (`|EP_{x₁}| = 2 ≠ 1`). -/
theorem theorem4_1_d4_counterexample :
    (∀ e ∈ idemAxioms, IsSigmaBalanced idemAxioms e.1 e.2) ∧
      SigmaRDerives idemAxioms
        (indComp (binApp (.var 1) (.var 1)) (.var 1) (binApp (.var 1) (.var 2)))
        (indComp (.var 1) (.var 1) (binApp (.var 1) (.var 2))) ∧
      ¬ IsSigmaBalanced idemAxioms
        (indComp (binApp (.var 1) (.var 1)) (.var 1) (binApp (.var 1) (.var 2)))
        (indComp (.var 1) (.var 1) (binApp (.var 1) (.var 2))) := by
  refine ⟨isSigmaBalanced_idemAxioms,
    (SigmaRDerives.mem (Set.mem_singleton _)).d4 1 (binApp (.var 1) (.var 2)), ?_⟩
  let r12 := binApp (.var 1) (.var 2)
  let lhs := binApp r12 r12
  have hlhs_eq : indComp (binApp (.var 1) (.var 1)) (.var 1) r12 = lhs := by
    have hne : binApp (.var 1 : magmaLang.Term ℕ) (.var 1) ≠ .var 1 := by simp [binApp_def]
    rw [binApp_def, indComp_func_of_ne _ _ hne, sb_binApp_two_eq]
    congr 1 <;> simp [indComp_self, r12]
  have hrhs_eq : indComp (.var 1 : magmaLang.Term ℕ) (.var 1) r12 = r12 := indComp_self _ _
  rw [hlhs_eq, hrhs_eq]
  intro hbal
  have hq := hbal (.var 1)
  have hnot_12_1 : ¬ SemModels idemAxioms (.var 1) r12 := by
    intro hsem
    have hsat := @hsem Bool orMagmaBoolStructure orMagmaBoolStructure_satisfies_idemAxioms
      (fun k ↦ decide (k = 2))
    change @Term.realize magmaLang Bool orMagmaBoolStructure ℕ _ (.var 1) =
      @Term.realize magmaLang Bool orMagmaBoolStructure ℕ _ r12 at hsat
    simp only [r12, orMagmaBool_binApp_realize, Term.realize_var] at hsat
    exact absurd hsat (by decide)
  have hnot_lhs_1 : ¬ SemModels idemAxioms (.var 1) lhs :=
    fun hsem ↦ hnot_12_1 (hsem.trans (idem_semModels_self r12))
  have hnot_2_1 : ¬ SemModels idemAxioms (.var 1) (.var 2) := by
    intro hsem
    have hsat := @hsem Bool orMagmaBoolStructure orMagmaBoolStructure_satisfies_idemAxioms
      (fun k ↦ decide (k = 1))
    simp [Term.realize_var] at hsat
  have h11_mem : ([1, 1] : List ℕ) ∈ epFinset idemAxioms lhs (.var 1) := by
    rw [mem_epFinset_iff]
    refine ⟨?_, ⟨⟨by rw [← mem_positionsFinset_iff]; decide, .var 1, rfl, SemModels.refl _ _⟩,
      ?_⟩⟩
    · rw [mem_sigmaEssPositions_iff]
      refine ⟨by rw [← mem_positionsFinset_iff]; decide, .var 3, fun hsem ↦ ?_⟩
      have hsat := @hsem Bool orMagmaBoolStructure orMagmaBoolStructure_satisfies_idemAxioms
        (fun k ↦ decide (k = 3))
      change @Term.realize magmaLang Bool orMagmaBoolStructure ℕ _ lhs =
        @Term.realize magmaLang Bool orMagmaBoolStructure ℕ _
          (replaceAt lhs [1, 1] (.var 3)) at hsat
      have hrep : replaceAt lhs [1, 1] (.var 3) = binApp (binApp (.var 3) (.var 2)) r12 := by
        simp [lhs, r12, replaceAt_binApp_one, replaceAt_nil]
      rw [hrep] at hsat
      simp only [lhs, r12, orMagmaBool_binApp_realize, Term.realize_var] at hsat
      exact absurd hsat (by decide)
    · rintro p' ⟨_, w, hsub, h1w⟩ ⟨hpref, hne⟩
      have hp'_cases : p' = [] ∨ p' = [1] := by
        rcases p' with _ | ⟨_, _ | ⟨_, cs⟩⟩
        · exact Or.inl rfl
        · exact Or.inr (congrArg (· :: []) (List.cons_prefix_cons.mp hpref).1)
        · obtain ⟨rfl, hbs⟩ := List.cons_prefix_cons.mp hpref
          obtain ⟨rfl, hcs⟩ := List.cons_prefix_cons.mp hbs
          exact absurd (by rw [List.prefix_nil.mp hcs]) hne
      rcases hp'_cases with rfl | rfl
      · simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub; exact hnot_lhs_1 h1w
      · simp only [lhs, subtermAt_binApp_one, subtermAt_nil, Option.some.injEq] at hsub
        subst hsub; exact hnot_12_1 h1w
  have h21_mem : ([2, 1] : List ℕ) ∈ epFinset idemAxioms lhs (.var 1) := by
    rw [mem_epFinset_iff]
    refine ⟨?_, ⟨⟨by rw [← mem_positionsFinset_iff]; decide, .var 1, rfl, SemModels.refl _ _⟩,
      ?_⟩⟩
    · rw [mem_sigmaEssPositions_iff]
      refine ⟨by rw [← mem_positionsFinset_iff]; decide, .var 3, fun hsem ↦ ?_⟩
      have hsat := @hsem Bool orMagmaBoolStructure orMagmaBoolStructure_satisfies_idemAxioms
        (fun k ↦ decide (k = 3))
      change @Term.realize magmaLang Bool orMagmaBoolStructure ℕ _ lhs =
        @Term.realize magmaLang Bool orMagmaBoolStructure ℕ _
          (replaceAt lhs [2, 1] (.var 3)) at hsat
      have hrep : replaceAt lhs [2, 1] (.var 3) = binApp r12 (binApp (.var 3) (.var 2)) := by
        simp [lhs, r12, replaceAt_binApp_two, replaceAt_binApp_one, replaceAt_nil]
      rw [hrep] at hsat
      simp only [lhs, r12, orMagmaBool_binApp_realize, Term.realize_var] at hsat
      exact absurd hsat (by decide)
    · rintro p' ⟨_, w, hsub, h1w⟩ ⟨hpref, hne⟩
      have hp'_cases : p' = [] ∨ p' = [2] := by
        rcases p' with _ | ⟨_, _ | ⟨_, cs⟩⟩
        · exact Or.inl rfl
        · exact Or.inr (congrArg (· :: []) (List.cons_prefix_cons.mp hpref).1)
        · obtain ⟨rfl, hbs⟩ := List.cons_prefix_cons.mp hpref
          obtain ⟨rfl, hcs⟩ := List.cons_prefix_cons.mp hbs
          exact absurd (by rw [List.prefix_nil.mp hcs]) hne
      rcases hp'_cases with rfl | rfl
      · simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub; exact hnot_lhs_1 h1w
      · simp only [lhs, subtermAt_binApp_two, subtermAt_nil, Option.some.injEq] at hsub
        subst hsub; exact hnot_12_1 h1w
  have hcard_ge : 2 ≤ (epFinset idemAxioms lhs (.var 1)).card := by
    have hsub_pair : ({[1, 1], [2, 1]} : Finset (List ℕ)) ⊆ epFinset idemAxioms lhs (.var 1) := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> assumption
    exact (by decide : 2 ≤ ({[1, 1], [2, 1]} : Finset (List ℕ)).card).trans
      (Finset.card_le_card hsub_pair)
  have hrhs_sub : epFinset idemAxioms r12 (.var 1) ⊆ {[1]} := by
    intro p hp
    rw [mem_epFinset_iff] at hp
    obtain ⟨_, ⟨hp_pos, w, hsub, h1w⟩, _⟩ := hp
    have hall : ∀ q0 ∈ positionsFinset r12, q0 = [] ∨ q0 = [1] ∨ q0 = [2] := by decide
    rcases hall p (mem_positionsFinset_iff.mpr hp_pos) with rfl | rfl | rfl
    · simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub
      exact absurd h1w hnot_12_1
    · exact Finset.mem_singleton_self _
    · simp only [r12, subtermAt_binApp_two, subtermAt_nil, Option.some.injEq] at hsub; subst hsub
      exact absurd h1w hnot_2_1
  have hcard_le : (epFinset idemAxioms r12 (.var 1)).card ≤ 1 :=
    (Finset.card_le_card hrhs_sub).trans (by decide)
  omega

/-- Term `s₀ = f(f(x₁, x₂), x₃)` refuting Case `(iib)` of Theorem 4.1 (`main.tex:1482-1485`). -/
def ex4CaseIIbS : magmaLang.Term ℕ :=
  binApp (binApp (.var 1) (.var 2)) (.var 3)

private lemma ex4CaseIIbS_positions_cases {p : List ℕ} (hp : p ∈ positions ex4CaseIIbS) :
    p = [] ∨ p = [1] ∨ p = [1, 1] ∨ p = [1, 2] ∨ p = [2] := by
  have hmem : p ∈ positionsFinset ex4CaseIIbS := mem_positionsFinset_iff.mpr hp
  have hall : ∀ q ∈ positionsFinset ex4CaseIIbS,
      q = [] ∨ q = [1] ∨ q = [1, 1] ∨ q = [1, 2] ∨ q = [2] := by decide
  exact hall p hmem

private lemma ex4CaseIIbS_sigmaEssPositions :
    sigmaEssPositions rbAxioms ex4CaseIIbS = {[], [1], [1, 1], [2]} := by
  ext p; constructor
  · intro hp
    obtain ⟨_, v, hnotsem⟩ := mem_sigmaEssPositions_iff.mp hp
    rcases ex4CaseIIbS_positions_cases hp.1 with rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · exfalso; apply hnotsem; rw [rb_semModels_iff]; simp [ex4CaseIIbS]
    · simp
  · intro hp
    have hp_pos : p ∈ positions ex4CaseIIbS := by
      rw [← mem_positionsFinset_iff]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> decide
    refine mem_sigmaEssPositions_iff.mpr ⟨hp_pos, .var 4, fun hsem ↦ ?_⟩
    rw [rb_semModels_iff] at hsem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [ex4CaseIIbS] at hsem

private lemma ex4CaseIIbS_epFinset_eq (q : magmaLang.Term ℕ) :
    epFinset rbAxioms ex4CaseIIbS q =
      if leftmostVar q = 1 ∧ rightmostVar q = 1 then {[1, 1]}
      else if leftmostVar q = 3 ∧ rightmostVar q = 3 then {[2]}
      else if leftmostVar q = 1 ∧ rightmostVar q = 2 then {[1]}
      else if leftmostVar q = 1 ∧ rightmostVar q = 3 then {[]}
      else ∅ := by
  ext p
  simp only [mem_epFinset_iff, ex4CaseIIbS_sigmaEssPositions, minSigmaPositions_def,
    sigmaPositions_def, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp_ess, ⟨_, v, hsub, hqv⟩, _⟩
    rw [rb_semModels_iff] at hqv
    rcases hp_ess with rfl | rfl | rfl | rfl
    · simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub
      simp [ex4CaseIIbS] at hqv; simp [hqv.1, hqv.2]
    · simp only [ex4CaseIIbS, subtermAt_binApp_one, subtermAt_nil, Option.some.injEq] at hsub
      subst hsub; simp at hqv; simp [hqv.1, hqv.2]
    · simp only [ex4CaseIIbS, subtermAt_binApp_one, subtermAt_nil, Option.some.injEq] at hsub
      subst hsub; simp at hqv; simp [hqv.1, hqv.2]
    · simp only [ex4CaseIIbS, subtermAt_binApp_two, subtermAt_nil, Option.some.injEq] at hsub
      subst hsub; simp at hqv; simp [hqv.1, hqv.2]
  · intro hp
    split_ifs at hp with h11 h33 h12 h13
    · simp only [Finset.mem_singleton] at hp; subst hp
      refine ⟨Or.inr (Or.inr (Or.inl rfl)),
        ⟨⟨by rw [← mem_positionsFinset_iff]; decide, .var 1, rfl, ?_⟩, ?_⟩⟩
      · rw [rb_semModels_iff]; simp [h11.1, h11.2]
      · rintro q' ⟨hq'_pos, w, hsubq, hqw⟩ ⟨hpref, hne⟩
        rcases ex4CaseIIbS_positions_cases hq'_pos with rfl | rfl | rfl | rfl | rfl <;>
          simp only [ex4CaseIIbS, subtermAt_binApp_one, subtermAt_binApp_two, subtermAt_nil,
            Option.some.injEq] at hsubq <;> subst hsubq <;>
          rw [rb_semModels_iff] at hqw <;> simp_all
    · simp only [Finset.mem_singleton] at hp; subst hp
      refine ⟨Or.inr (Or.inr (Or.inr rfl)),
        ⟨⟨by rw [← mem_positionsFinset_iff]; decide, .var 3, rfl, ?_⟩, ?_⟩⟩
      · rw [rb_semModels_iff]; simp [h33.1, h33.2]
      · rintro q' ⟨hq'_pos, w, hsubq, hqw⟩ ⟨hpref, hne⟩
        rcases ex4CaseIIbS_positions_cases hq'_pos with rfl | rfl | rfl | rfl | rfl <;>
          simp only [ex4CaseIIbS, subtermAt_binApp_one, subtermAt_binApp_two, subtermAt_nil,
            Option.some.injEq] at hsubq <;> subst hsubq <;>
          rw [rb_semModels_iff] at hqw <;> simp_all
    · simp only [Finset.mem_singleton] at hp; subst hp
      refine ⟨Or.inr (Or.inl rfl),
        ⟨⟨by rw [← mem_positionsFinset_iff]; decide, binApp (.var 1) (.var 2), rfl, ?_⟩, ?_⟩⟩
      · rw [rb_semModels_iff]; simp [h12.1, h12.2]
      · rintro q' ⟨hq'_pos, w, hsubq, hqw⟩ ⟨hpref, hne⟩
        rcases ex4CaseIIbS_positions_cases hq'_pos with rfl | rfl | rfl | rfl | rfl <;>
          simp only [ex4CaseIIbS, subtermAt_binApp_one, subtermAt_binApp_two, subtermAt_nil,
            Option.some.injEq] at hsubq <;> subst hsubq <;>
          rw [rb_semModels_iff] at hqw <;> simp_all
    · simp only [Finset.mem_singleton] at hp; subst hp
      refine ⟨Or.inl rfl, ⟨⟨nil_mem_positions ex4CaseIIbS, ex4CaseIIbS, rfl, ?_⟩, ?_⟩⟩
      · rw [rb_semModels_iff]; simp [ex4CaseIIbS, h13.1, h13.2]
      · rintro q' _ ⟨hpref, hne⟩
        exact hne (List.prefix_nil.mp hpref)
    · simp at hp

/-- **Refutation of Case `(iib)` in Theorem 4.1** (`\label{t-sigbalanced1}`, `main.tex:1482-1485`):
in rectangular bands `RB`, `ex4TermT = f(f(x₁, x₂), f(x₁, x₃))` and
`ex4CaseIIbS = f(f(x₁, x₂), x₃)` satisfy `RB ⊨ ex4TermT ≈ ex4CaseIIbS` and are `RB`-balanced,
with `r = f(x₁, x₂)` `RB`-essential in both; yet replacing `r` by `u = f(x₄, x₅)` breaks
`IsSigmaBalanced rbAxioms` at `q = f(x₁, x₃)`. -/
theorem theorem4_1_case_iib_counterexample :
    let r := binApp (.var 1) (.var 2)
    let u := binApp (.var 4) (.var 5)
    SemModels rbAxioms ex4TermT ex4CaseIIbS ∧
      IsSigmaBalanced rbAxioms ex4TermT ex4CaseIIbS ∧
      r ∈ sigmaEssSubterms rbAxioms ex4TermT ∧
      r ∈ sigmaEssSubterms rbAxioms ex4CaseIIbS ∧
      ¬ IsSigmaBalanced rbAxioms
        (sigmaComp rbAxioms ex4TermT r u) (sigmaComp rbAxioms ex4CaseIIbS r u) := by
  intro r u
  refine ⟨by rw [rb_semModels_iff]; simp [ex4TermT, ex4CaseIIbS], ?_, ?_, ?_, ?_⟩
  · intro q
    rw [ex4TermT_epFinset_eq, ex4CaseIIbS_epFinset_eq]
    split_ifs <;> simp
  · exact ⟨[1], by rw [ex4TermT_sigmaEssPositions]; simp, rfl⟩
  · exact ⟨[1], by rw [ex4CaseIIbS_sigmaEssPositions]; simp, rfl⟩
  · have hnot_tr : ¬ SemModels rbAxioms ex4TermT r := by
      rw [rb_semModels_iff]; simp [ex4TermT, r]
    have hnot_13_r : ¬ SemModels rbAxioms (binApp (.var 1) (.var 3)) r := by
      rw [rb_semModels_iff]; simp [r]
    have hnot_x1_r : ¬ SemModels rbAxioms (.var 1) r := by
      rw [rb_semModels_iff]; simp [r]
    have hnot_x3_r : ¬ SemModels rbAxioms (.var 3) r := by
      rw [rb_semModels_iff]; simp [r]
    have hnot_sr : ¬ SemModels rbAxioms ex4CaseIIbS r := by
      rw [rb_semModels_iff]; simp [ex4CaseIIbS, r]
    have ht_comp : sigmaComp rbAxioms ex4TermT r u = binApp u (binApp (.var 1) (.var 3)) := by
      dsimp only [ex4TermT]
      rw [binApp_def, sigmaComp_func_of_not_semModels _ _ hnot_tr, sb_binApp_two_eq]
      change binApp (sigmaComp rbAxioms r r u)
        (sigmaComp rbAxioms (binApp (.var 1) (.var 3)) r u) =
        binApp u (binApp (.var 1) (.var 3))
      rw [sigmaComp_of_semModels (SemModels.refl _ r)]
      congr 1
      rw [binApp_def, sigmaComp_func_of_not_semModels _ _ hnot_13_r, sb_binApp_two_eq]
      change binApp (sigmaComp rbAxioms (.var 1) r u)
        (sigmaComp rbAxioms (.var 3) r u) = binApp (.var 1) (.var 3)
      rw [sigmaComp_var_of_not_semModels 1 hnot_x1_r,
        sigmaComp_var_of_not_semModels 3 hnot_x3_r]
    have hs_comp : sigmaComp rbAxioms ex4CaseIIbS r u = binApp u (.var 3) := by
      dsimp only [ex4CaseIIbS]
      rw [binApp_def, sigmaComp_func_of_not_semModels _ _ hnot_sr, sb_binApp_two_eq]
      change binApp (sigmaComp rbAxioms r r u) (sigmaComp rbAxioms (.var 3) r u) =
        binApp u (.var 3)
      rw [sigmaComp_of_semModels (SemModels.refl _ r),
        sigmaComp_var_of_not_semModels 3 hnot_x3_r]
    rw [ht_comp, hs_comp]
    intro hbal
    let q₀ := binApp (.var 1) (.var 3)
    have hq := hbal q₀
    have hmem_lhs : ([2] : List ℕ) ∈ epFinset rbAxioms (binApp u q₀) q₀ := by
      rw [mem_epFinset_iff]
      refine ⟨?_, ⟨⟨by rw [← mem_positionsFinset_iff]; decide, q₀, rfl, SemModels.refl _ _⟩, ?_⟩⟩
      · rw [mem_sigmaEssPositions_iff]
        refine ⟨by rw [← mem_positionsFinset_iff]; decide, .var 6, fun hsem ↦ ?_⟩
        rw [rb_semModels_iff] at hsem
        simp [u, q₀, replaceAt_binApp_two, replaceAt_nil] at hsem
      · rintro p' ⟨_, w, hsub, hqw⟩ ⟨hpref, hne⟩
        have hp'_nil : p' = [] := by
          cases p' with
          | nil => rfl
          | cons _ bs =>
            obtain ⟨rfl, hbs⟩ := List.cons_prefix_cons.mp hpref
            rw [List.prefix_nil.mp hbs] at hne
            exact absurd rfl hne
        subst hp'_nil
        simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub
        rw [rb_semModels_iff] at hqw
        simp [u, q₀] at hqw
    have heq_empty : epFinset rbAxioms (binApp u (.var 3)) q₀ = ∅ := by
      ext p
      simp only [mem_epFinset_iff, Finset.notMem_empty, iff_false]
      rintro ⟨_, ⟨hp_pos, w, hsub, hqw⟩, _⟩
      have hall : ∀ p0 ∈ positionsFinset (binApp u (.var 3)),
          p0 = [] ∨ p0 = [1] ∨ p0 = [1, 1] ∨ p0 = [1, 2] ∨ p0 = [2] := by decide
      rw [rb_semModels_iff] at hqw
      rcases hall p (mem_positionsFinset_iff.mpr hp_pos) with rfl | rfl | rfl | rfl | rfl <;>
        simp only [u, subtermAt_nil, subtermAt_binApp_one, subtermAt_binApp_two,
          Option.some.injEq] at hsub <;> subst hsub <;> simp [q₀] at hqw
    rw [heq_empty, Finset.card_empty] at hq
    exact Finset.card_ne_zero.mpr ⟨[2], hmem_lhs⟩ hq

/-- Unary signature `τ = (1)` with one unary function symbol `g`. -/
abbrev unaryStabLang : Language.{0, 0} where
  Functions
    | 1 => Unit
    | _ => Empty
  Relations _ := Empty

/-- Unary operation `g(a)` in `unaryStabLang`. -/
def unApp {β : Type*} (a : unaryStabLang.Term β) : unaryStabLang.Term β :=
  Term.func (L := unaryStabLang) (l := 1) () ![a]

/-- One-axiom `S`-balanced unary theory `S = {g(g(g(x₁))) ≈ g(g(x₁))}`. -/
def unaryStabAxioms : Set (unaryStabLang.Equation ℕ) :=
  { (unApp (unApp (unApp (.var 1))), unApp (unApp (.var 1))) }

private def unaryUniqueVar : unaryStabLang.Term ℕ → ℕ
  | .var x => x
  | @Term.func _ _ 1 _ ts => unaryUniqueVar (ts 0)
  | @Term.func _ _ 0 f _ => Empty.elim f
  | @Term.func _ _ (_ + 2) f _ => Empty.elim f

private def unaryDepth : unaryStabLang.Term ℕ → ℕ
  | .var _ => 0
  | @Term.func _ _ 1 _ ts => unaryDepth (ts 0) + 1
  | @Term.func _ _ 0 f _ => Empty.elim f
  | @Term.func _ _ (_ + 2) f _ => Empty.elim f

private lemma unary_func_one_eq (ts : Fin 1 → unaryStabLang.Term ℕ) :
    Term.func (L := unaryStabLang) (l := 1) (() : unaryStabLang.Functions 1) ts =
      unApp (ts 0) := by
  dsimp only [unApp]
  congr 1; funext i; fin_cases i; rfl

@[simp] private lemma unaryUniqueVar_var (x : ℕ) : unaryUniqueVar (.var x) = x := rfl
@[simp] private lemma unaryUniqueVar_unApp (a : unaryStabLang.Term ℕ) :
    unaryUniqueVar (unApp a) = unaryUniqueVar a := rfl
@[simp] private lemma unaryDepth_var (x : ℕ) : unaryDepth (.var x) = 0 := rfl
@[simp] private lemma unaryDepth_unApp (a : unaryStabLang.Term ℕ) :
    unaryDepth (unApp a) = unaryDepth a + 1 := rfl

@[simp] private lemma subtermAt_unApp_one {β : Type*} (a : unaryStabLang.Term β) (p : List ℕ) :
    subtermAt (unApp a) (1 :: p) = subtermAt a p := by
  change subtermAt (Term.func (L := unaryStabLang) (l := 1) () ![a])
    (((0 : Fin 1).val + 1) :: p) = _
  rw [subtermAt_func_cons]; rfl

@[simp] private lemma replaceAt_unApp_one {β : Type*} (a r : unaryStabLang.Term β) (p : List ℕ) :
    replaceAt (unApp a) (1 :: p) r = unApp (replaceAt a p r) := by
  change replaceAt (Term.func (L := unaryStabLang) (l := 1) () ![a])
    (((0 : Fin 1).val + 1) :: p) r = _
  rw [replaceAt_func_cons]; dsimp only [unApp]; congr 1; funext i; fin_cases i; rfl

/-- Free `unaryStabAxioms`-model on `ℕ × Fin 3` tracking `(variable, min depth 2)`. -/
@[instance_reducible]
private def unaryFreeStructure : unaryStabLang.Structure (ℕ × Fin 3) where
  funMap {n} f xs := match n, f with
    | 1, () => ((xs 0).1, ⟨min ((xs 0).2.val + 1) 2, by omega⟩)
    | 0, f => f.elim
    | _ + 2, f => f.elim
  RelMap r _ := Empty.elim r

private lemma unaryFree_unApp_realize (a : unaryStabLang.Term ℕ) (v : ℕ → ℕ × Fin 3) :
    @Term.realize unaryStabLang (ℕ × Fin 3) unaryFreeStructure ℕ v (unApp a) =
      let r := @Term.realize unaryStabLang (ℕ × Fin 3) unaryFreeStructure ℕ v a
      (r.1, ⟨min (r.2.val + 1) 2, by omega⟩) := by
  simp only [unApp, Term.realize_func]
  rfl

private lemma unaryFreeStructure_satisfies :
    let _ : unaryStabLang.Structure (ℕ × Fin 3) := unaryFreeStructure
    ∀ e ∈ unaryStabAxioms, SatisfiesEquation (ℕ × Fin 3) e.1 e.2 := by
  intro _ e he
  simp only [unaryStabAxioms, Set.mem_singleton_iff] at he; subst he
  intro v
  change @Term.realize unaryStabLang (ℕ × Fin 3) unaryFreeStructure ℕ v
      (unApp (unApp (unApp (.var 1)))) =
    @Term.realize unaryStabLang (ℕ × Fin 3) unaryFreeStructure ℕ v (unApp (unApp (.var 1)))
  simp only [unaryFree_unApp_realize, Term.realize_var]
  ext
  · rfl
  · dsimp; omega

private lemma unaryFree_realize (t : unaryStabLang.Term ℕ) :
    let _ : unaryStabLang.Structure (ℕ × Fin 3) := unaryFreeStructure
    Term.realize (fun x : ℕ ↦ (x, (0 : Fin 3))) t =
      (unaryUniqueVar t, ⟨min (unaryDepth t) 2, by omega⟩) := by
  induction t with
  | var _ => rfl
  | @func n f ts ih =>
    match n, f with
    | 1, () =>
      rw [unary_func_one_eq]
      change @Term.realize unaryStabLang (ℕ × Fin 3) unaryFreeStructure ℕ
          (fun x ↦ (x, 0)) (unApp (ts 0)) =
        (unaryUniqueVar (unApp (ts 0)), ⟨min (unaryDepth (unApp (ts 0))) 2, by omega⟩)
      rw [unaryFree_unApp_realize]
      have h1 := congrArg Prod.fst (ih 0)
      have h2 := congrArg (fun p : ℕ × Fin 3 ↦ p.2.val) (ih 0)
      ext
      · simpa only [unaryUniqueVar_unApp] using h1
      · dsimp at h2 ⊢; omega
    | 0, f => exact Empty.elim f
    | _ + 2, f => exact Empty.elim f

private lemma unary_axiom_inst (a : unaryStabLang.Term ℕ) :
    SemModels unaryStabAxioms (unApp (unApp (unApp a))) (unApp (unApp a)) := by
  intro M _ hM v
  have h1 := hM _ (Set.mem_singleton _) (fun _ : ℕ ↦ a.realize v)
  have hreal : ∀ u : unaryStabLang.Term ℕ,
      (u.subst (fun _ ↦ a)).realize v = u.realize (fun _ ↦ a.realize v) := by
    intro u; induction u <;> simp only [Term.subst, Term.realize_func, Term.realize_var]
    congr 1; funext i; rename_i ih; exact ih i
  have hsub1 : ∀ b : unaryStabLang.Term ℕ,
      (unApp b).subst (fun _ : ℕ ↦ a) = unApp (b.subst (fun _ ↦ a)) := fun b ↦ by
    simp only [unApp, Term.subst, Term.func.injEq, heq_eq_eq, true_and]; funext i; fin_cases i; rfl
  have hl := hreal (unApp (unApp (unApp (.var 1))))
  have hr := hreal (unApp (unApp (.var 1)))
  simp only [hsub1, Term.subst] at hl hr; exact hl.trans (h1.trans hr.symm)

private lemma unary_unApp_congr {a b : unaryStabLang.Term ℕ}
    (h : SemModels unaryStabAxioms a b) :
    SemModels unaryStabAxioms (unApp a) (unApp b) := by
  intro M _ hM v
  have hv := h M hM v
  simp only [unApp, Term.realize_func]
  congr 1; funext i; fin_cases i; exact hv

private def unaryIter (n : ℕ) (x : ℕ) : unaryStabLang.Term ℕ :=
  Nat.iterate unApp n (.var x)

private lemma unary_semModels_iter (t : unaryStabLang.Term ℕ) :
    SemModels unaryStabAxioms t (unaryIter (min (unaryDepth t) 2) (unaryUniqueVar t)) := by
  induction t with
  | var x => exact SemModels.refl _ _
  | @func n f ts ih =>
    match n, f with
    | 1, () =>
      rw [unary_func_one_eq, unaryUniqueVar_unApp, unaryDepth_unApp]
      have hstep := unary_unApp_congr (ih 0)
      rcases hd : unaryDepth (ts 0) with _ | _ | k
      · simpa [unaryIter, hd] using hstep
      · simpa [unaryIter, hd] using hstep
      · rw [hd] at hstep
        have hmin1 : min (k + 1 + 1) 2 = 2 := by omega
        have hmin2 : min (k + 1 + 1 + 1) 2 = 2 := by omega
        rw [hmin1] at hstep
        rw [hmin2]
        exact hstep.trans (unary_axiom_inst (.var (unaryUniqueVar (ts 0))))
    | 0, f => exact Empty.elim f
    | _ + 2, f => exact Empty.elim f

private lemma unary_semModels_iff (a b : unaryStabLang.Term ℕ) :
    SemModels unaryStabAxioms a b ↔
      unaryUniqueVar a = unaryUniqueVar b ∧ min (unaryDepth a) 2 = min (unaryDepth b) 2 := by
  constructor
  · intro hsem
    have hsat := @hsem (ℕ × Fin 3) unaryFreeStructure unaryFreeStructure_satisfies
      (fun x ↦ (x, 0))
    rw [unaryFree_realize, unaryFree_realize, Prod.mk.injEq, Fin.ext_iff] at hsat
    exact hsat
  · rintro ⟨hvar, hdep⟩
    have ha := unary_semModels_iter a
    have heq : unaryIter (min (unaryDepth a) 2) (unaryUniqueVar a) =
        unaryIter (min (unaryDepth b) 2) (unaryUniqueVar b) := by
      rw [hvar, hdep]
    rw [heq] at ha
    exact ha.trans (unary_semModels_iter b).symm

private lemma unaryUniqueVar_replaceAt {t : unaryStabLang.Term ℕ} {p : List ℕ}
    (hp : p ∈ positions t) (w : unaryStabLang.Term ℕ) :
    unaryUniqueVar (replaceAt t p w) = unaryUniqueVar w := by
  induction t generalizing p with
  | var x =>
    rw [mem_positions_var] at hp; subst hp; simp [replaceAt_nil]
  | @func n f ts ih =>
    match n, f with
    | 1, () =>
      rw [mem_positions_func] at hp
      rcases hp with rfl | ⟨i, q, hq, rfl⟩
      · simp [replaceAt_nil]
      · fin_cases i
        rw [unary_func_one_eq]
        change unaryUniqueVar (replaceAt (unApp (ts 0)) (1 :: q) w) = unaryUniqueVar w
        rw [replaceAt_unApp_one, unaryUniqueVar_unApp]
        exact ih 0 hq
    | 0, f => exact Empty.elim f
    | _ + 2, f => exact Empty.elim f

private lemma unary_sigmaEssPositions_eq_positions (t : unaryStabLang.Term ℕ) :
    sigmaEssPositions unaryStabAxioms t = positions t := by
  ext p
  refine ⟨fun hp ↦ hp.1, fun hp ↦ ?_⟩
  rw [mem_sigmaEssPositions_iff]
  refine ⟨hp, .var (unaryUniqueVar t + 1), fun hsem ↦ ?_⟩
  have hvar := ((unary_semModels_iff _ _).mp hsem).1
  rw [unaryUniqueVar_replaceAt hp, unaryUniqueVar_var] at hvar
  omega

/-- **End-to-end `ΣR_1`-only counterexample to Theorem 4.1** (`\label{t-sigbalanced1}`,
`main.tex:1409-1414`): for `unaryStabAxioms = {g(g(g(x₁))) ≈ g(g(x₁))}`, every axiom in
`unaryStabAxioms` is `unaryStabAxioms`-balanced, yet a single `ΣR_1` step using `r = v = g(x₁)`
(`D_1`, balanced) and `u = w = x₂` (`D_1`, balanced) with zero `D_4` steps derives
`g(g(x₂)) ≈ g(x₂)`, which is not `unaryStabAxioms`-balanced. -/
theorem theorem4_1_sigmaR1_counterexample :
    let g3 := unApp (unApp (unApp (.var 1)))
    let g2 := unApp (unApp (.var 1))
    let r := unApp (.var 1)
    (∀ e ∈ unaryStabAxioms, IsSigmaBalanced unaryStabAxioms e.1 e.2) ∧
      SigmaRDerives unaryStabAxioms
        (sigmaComp unaryStabAxioms g3 r (.var 2))
        (sigmaComp unaryStabAxioms g2 r (.var 2)) ∧
      ¬ IsSigmaBalanced unaryStabAxioms
        (sigmaComp unaryStabAxioms g3 r (.var 2))
        (sigmaComp unaryStabAxioms g2 r (.var 2)) := by
  intro g3 g2 r
  have hg3_pos : ∀ p ∈ positions g3, p = [] ∨ p = [1] ∨ p = [1, 1] ∨ p = [1, 1, 1] := by
    have hall : ∀ q0 ∈ positionsFinset g3,
        q0 = [] ∨ q0 = [1] ∨ q0 = [1, 1] ∨ q0 = [1, 1, 1] := by decide
    exact fun p hp ↦ hall p (mem_positionsFinset_iff.mpr hp)
  have hg2_pos : ∀ p ∈ positions g2, p = [] ∨ p = [1] ∨ p = [1, 1] := by
    have hall : ∀ q0 ∈ positionsFinset g2, q0 = [] ∨ q0 = [1] ∨ q0 = [1, 1] := by decide
    exact fun p hp ↦ hall p (mem_positionsFinset_iff.mpr hp)
  have hbal_ax : ∀ e ∈ unaryStabAxioms, IsSigmaBalanced unaryStabAxioms e.1 e.2 := by
    intro e he
    simp only [unaryStabAxioms, Set.mem_singleton_iff] at he; subst he
    intro q
    change (epFinset unaryStabAxioms g3 q).card = (epFinset unaryStabAxioms g2 q).card
    have hg3_ep : epFinset unaryStabAxioms g3 q =
        if unaryUniqueVar q = 1 ∧ min (unaryDepth q) 2 = 2 then {[]}
        else if unaryUniqueVar q = 1 ∧ min (unaryDepth q) 2 = 1 then {[1, 1]}
        else if unaryUniqueVar q = 1 ∧ min (unaryDepth q) 2 = 0 then {[1, 1, 1]}
        else ∅ := by
      ext p
      simp only [mem_epFinset_iff, unary_sigmaEssPositions_eq_positions, minSigmaPositions_def,
        sigmaPositions_def, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hp, ⟨_, v, hsub, hqv⟩, hmin⟩
        rw [unary_semModels_iff] at hqv
        rcases hg3_pos p hp with rfl | rfl | rfl | rfl
        · simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub
          simp [g3] at hqv; simp [hqv.1, hqv.2]
        · exfalso
          simp only [g3, subtermAt_unApp_one, subtermAt_nil, Option.some.injEq] at hsub; subst hsub
          simp at hqv
          refine hmin [] ⟨nil_mem_positions g3, g3, rfl, ?_⟩ ⟨List.nil_prefix, by decide⟩
          rw [unary_semModels_iff]; simp [g3, hqv.1, hqv.2]
        · simp only [g3, subtermAt_unApp_one, subtermAt_nil, Option.some.injEq] at hsub; subst hsub
          simp at hqv; simp [hqv.1, hqv.2]
        · simp only [g3, subtermAt_unApp_one, subtermAt_nil, Option.some.injEq] at hsub; subst hsub
          simp at hqv; simp [hqv.1, hqv.2]
      · intro hp
        split_ifs at hp with hd2 hd1 hd0
        · simp only [Finset.mem_singleton] at hp; subst hp
          refine ⟨nil_mem_positions g3, ⟨⟨nil_mem_positions g3, g3, rfl, ?_⟩,
            fun _ _ ⟨hpref, hne⟩ ↦ hne (List.prefix_nil.mp hpref)⟩⟩
          rw [unary_semModels_iff]; simp [g3, hd2.1, hd2.2]
        · simp only [Finset.mem_singleton] at hp; subst hp
          have hp_pos : ([1, 1] : List ℕ) ∈ positions g3 := by
            rw [← mem_positionsFinset_iff]; decide
          refine ⟨hp_pos, ⟨⟨hp_pos, r, rfl, by rw [unary_semModels_iff]; simp [r, hd1.1, hd1.2]⟩,
            fun q' ⟨hq'_pos, w, hsubq, hqw⟩ ⟨hpref, hne⟩ ↦ ?_⟩⟩
          rcases hg3_pos q' hq'_pos with rfl | rfl | rfl | rfl <;>
            simp only [g3, subtermAt_unApp_one, subtermAt_nil, Option.some.injEq] at hsubq <;>
            subst hsubq <;> rw [unary_semModels_iff] at hqw <;> simp_all [g3]
        · simp only [Finset.mem_singleton] at hp; subst hp
          have hp_pos : ([1, 1, 1] : List ℕ) ∈ positions g3 := by
            rw [← mem_positionsFinset_iff]; decide
          refine ⟨hp_pos, ⟨⟨hp_pos, .var 1, rfl,
            by rw [unary_semModels_iff]; simp [hd0.1, hd0.2]⟩,
            fun q' ⟨hq'_pos, w, hsubq, hqw⟩ ⟨hpref, hne⟩ ↦ ?_⟩⟩
          rcases hg3_pos q' hq'_pos with rfl | rfl | rfl | rfl <;>
            simp only [g3, subtermAt_unApp_one, subtermAt_nil, Option.some.injEq] at hsubq <;>
            subst hsubq <;> rw [unary_semModels_iff] at hqw <;> simp_all [g3]
        · simp at hp
    have hg2_ep : epFinset unaryStabAxioms g2 q =
        if unaryUniqueVar q = 1 ∧ min (unaryDepth q) 2 = 2 then {[]}
        else if unaryUniqueVar q = 1 ∧ min (unaryDepth q) 2 = 1 then {[1]}
        else if unaryUniqueVar q = 1 ∧ min (unaryDepth q) 2 = 0 then {[1, 1]}
        else ∅ := by
      ext p
      simp only [mem_epFinset_iff, unary_sigmaEssPositions_eq_positions, minSigmaPositions_def,
        sigmaPositions_def, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hp, ⟨_, v, hsub, hqv⟩, _⟩
        rw [unary_semModels_iff] at hqv
        rcases hg2_pos p hp with rfl | rfl | rfl <;>
          simp only [g2, subtermAt_unApp_one, subtermAt_nil, Option.some.injEq] at hsub <;>
          subst hsub <;>
          simp only [unaryUniqueVar_unApp, unaryUniqueVar_var, unaryDepth_unApp,
            unaryDepth_var] at hqv <;> simp [hqv.1, hqv.2]
      · intro hp
        split_ifs at hp with hd2 hd1 hd0
        · simp only [Finset.mem_singleton] at hp; subst hp
          refine ⟨nil_mem_positions g2, ⟨⟨nil_mem_positions g2, g2, rfl, ?_⟩,
            fun _ _ ⟨hpref, hne⟩ ↦ hne (List.prefix_nil.mp hpref)⟩⟩
          rw [unary_semModels_iff]; simp [g2, hd2.1, hd2.2]
        · simp only [Finset.mem_singleton] at hp; subst hp
          have hp_pos : ([1] : List ℕ) ∈ positions g2 := by
            rw [← mem_positionsFinset_iff]; decide
          refine ⟨hp_pos, ⟨⟨hp_pos, r, rfl, by rw [unary_semModels_iff]; simp [r, hd1.1, hd1.2]⟩,
            fun q' ⟨hq'_pos, w, hsubq, hqw⟩ ⟨hpref, hne⟩ ↦ ?_⟩⟩
          rcases hg2_pos q' hq'_pos with rfl | rfl | rfl <;>
            simp only [g2, subtermAt_unApp_one, subtermAt_nil, Option.some.injEq] at hsubq <;>
            subst hsubq <;> rw [unary_semModels_iff] at hqw <;> simp_all [g2]
        · simp only [Finset.mem_singleton] at hp; subst hp
          have hp_pos : ([1, 1] : List ℕ) ∈ positions g2 := by
            rw [← mem_positionsFinset_iff]; decide
          refine ⟨hp_pos, ⟨⟨hp_pos, .var 1, rfl,
            by rw [unary_semModels_iff]; simp [hd0.1, hd0.2]⟩,
            fun q' ⟨hq'_pos, w, hsubq, hqw⟩ ⟨hpref, hne⟩ ↦ ?_⟩⟩
          rcases hg2_pos q' hq'_pos with rfl | rfl | rfl <;>
            simp only [g2, subtermAt_unApp_one, subtermAt_nil, Option.some.injEq] at hsubq <;>
            subst hsubq <;> rw [unary_semModels_iff] at hqw <;> simp_all [g2]
        · simp at hp
    rw [hg3_ep, hg2_ep]
    split_ifs <;> simp
  have hr_g3 : r ∈ sigmaEssSubterms unaryStabAxioms g3 :=
    ⟨[1, 1], (unary_sigmaEssPositions_eq_positions g3).symm ▸
      by rw [← mem_positionsFinset_iff]; decide, rfl⟩
  have hr_g2 : r ∈ sigmaEssSubterms unaryStabAxioms g2 :=
    ⟨[1], (unary_sigmaEssPositions_eq_positions g2).symm ▸
      by rw [← mem_positionsFinset_iff]; decide, rfl⟩
  have hder : SigmaRDerives unaryStabAxioms
      (sigmaComp unaryStabAxioms g3 r (.var 2))
      (sigmaComp unaryStabAxioms g2 r (.var 2)) :=
    SigmaRDerives.sigmaR1 (SigmaRDerives.mem (Set.mem_singleton _))
      (SigmaRDerives.d1 r) (SigmaRDerives.d1 (.var 2)) hr_g3 hr_g2
  refine ⟨hbal_ax, hder, ?_⟩
  have hnot_g3_r : ¬ SemModels unaryStabAxioms g3 r := by rw [unary_semModels_iff]; simp [g3, r]
  have hnot_g2_r : ¬ SemModels unaryStabAxioms g2 r := by rw [unary_semModels_iff]; simp [g2, r]
  have hc2 : sigmaComp unaryStabAxioms g2 r (.var 2) = unApp (.var 2) := by
    dsimp only [g2]; rw [unApp, sigmaComp_func_of_not_semModels _ _ hnot_g2_r, unary_func_one_eq]
    change unApp (sigmaComp unaryStabAxioms r r (.var 2)) = unApp (.var 2)
    rw [sigmaComp_of_semModels (SemModels.refl _ r)]
  have hc3 : sigmaComp unaryStabAxioms g3 r (.var 2) = unApp (unApp (.var 2)) := by
    dsimp only [g3]; rw [unApp, sigmaComp_func_of_not_semModels _ _ hnot_g3_r, unary_func_one_eq]
    change unApp (sigmaComp unaryStabAxioms g2 r (.var 2)) = unApp (unApp (.var 2))
    rw [hc2]
  rw [hc3, hc2]; intro hbal
  let q₂ := unApp (unApp (.var 2))
  have hq := hbal q₂
  have hmem_lhs : ([] : List ℕ) ∈ epFinset unaryStabAxioms q₂ q₂ := by
    rw [mem_epFinset_iff, unary_sigmaEssPositions_eq_positions]
    exact ⟨nil_mem_positions q₂, ⟨nil_mem_positions q₂, q₂, rfl, SemModels.refl _ _⟩,
      fun _ _ ⟨hpref, hne⟩ ↦ hne (List.prefix_nil.mp hpref)⟩
  have hemp_rhs : epFinset unaryStabAxioms (unApp (.var 2)) q₂ = ∅ := by
    ext p; simp only [mem_epFinset_iff, Finset.notMem_empty, iff_false]
    rintro ⟨_, ⟨hp_pos, w, hsub, hqw⟩, _⟩
    have hall : ∀ p0 ∈ positionsFinset (unApp (.var 2 : unaryStabLang.Term ℕ)),
        p0 = [] ∨ p0 = [1] := by decide
    rw [unary_semModels_iff] at hqw
    rcases hall p (mem_positionsFinset_iff.mpr hp_pos) with rfl | rfl <;>
      simp only [subtermAt_nil, subtermAt_unApp_one, Option.some.injEq] at hsub <;>
      subst hsub <;> simp [q₂] at hqw
  rw [hemp_rhs, Finset.card_empty] at hq
  exact Finset.card_ne_zero.mpr ⟨[], hmem_lhs⟩ hq

end Theorem4_1Counterexamples

/-! ### Guarded Preservation of $\Sigma$-Balanced Identities -/

section GuardedPreservation

variable {L : Language.{u, v}} {α : Type u'}

private lemma positions_relabel (π : Equiv.Perm α) (t : L.Term α) :
    positions (t.relabel π) = positions t := by
  induction t with
  | var _ => ext p; simp [Term.relabel, mem_positions_var]
  | func f ts ih => ext p; simp [Term.relabel, mem_positions_func, ih]

private lemma subtermAt_relabel (π : Equiv.Perm α) (t : L.Term α) (p : List ℕ) :
    subtermAt (t.relabel π) p = (subtermAt t p).map (Term.relabel π) := by
  induction t generalizing p with
  | var _ => cases p <;> simp [Term.relabel]
  | func f ts ih =>
    cases p with
    | nil => simp
    | cons k q =>
      rw [Term.relabel, subtermAt_func_cons_def, subtermAt_func_cons_def]
      split_ifs with hk
      · exact ih (childIndex k hk) q
      · rfl

private lemma replaceAt_relabel (π : Equiv.Perm α) (t v : L.Term α) (p : List ℕ) :
    replaceAt (t.relabel π) p (v.relabel π) = (replaceAt t p v).relabel π := by
  induction t generalizing p with
  | var _ => cases p <;> simp [Term.relabel, replaceAt_nil, replaceAt_var_cons]
  | func f ts ih =>
    cases p with
    | nil => simp [replaceAt_nil]
    | cons k q =>
      rw [Term.relabel, replaceAt_func_cons_def, replaceAt_func_cons_def]
      split_ifs with hk
      · simp only [Term.relabel, Term.func.injEq, heq_eq_eq, true_and]; funext j
        by_cases hj : j = childIndex k hk
        · subst hj; simp [ih]
        · simp [hj]
      · rfl

private lemma relabel_symm_relabel (π : Equiv.Perm α) (u : L.Term α) :
    (u.relabel π.symm).relabel π = u := by
  induction u <;> simp [Term.relabel, *]

private lemma semModels_relabel_iff (S : Set (L.Equation α)) (π : Equiv.Perm α)
    (a b : L.Term α) :
    SemModels S (a.relabel π) (b.relabel π) ↔ SemModels S a b := by
  refine ⟨fun h M _ hM val ↦ ?_, fun h M _ hM val ↦ ?_⟩
  · have hsat := h M hM (val ∘ π.symm)
    simp only [Term.realize_relabel] at hsat
    have hcomp : (val ∘ π.symm) ∘ π = val := funext fun x ↦ by simp
    rwa [hcomp] at hsat
  · simpa only [Term.realize_relabel] using h M hM (val ∘ π)

private lemma sigmaEssPositions_relabel [Infinite α] (S : Set (L.Equation α)) (π : Equiv.Perm α)
    (t : L.Term α) :
    sigmaEssPositions S (t.relabel π) = sigmaEssPositions S t := by
  ext p
  rw [mem_sigmaEssPositions_iff, mem_sigmaEssPositions_iff, positions_relabel]
  refine ⟨fun ⟨hp, w, hnot⟩ ↦ ⟨hp, w.relabel π.symm, fun hsem ↦ hnot ?_⟩,
    fun ⟨hp, w, hnot⟩ ↦ ⟨hp, w.relabel π, fun hsem ↦ hnot ?_⟩⟩
  · have h1 := (semModels_relabel_iff S π _ _).mpr hsem
    rwa [← replaceAt_relabel, relabel_symm_relabel] at h1
  · rw [replaceAt_relabel] at hsem
    exact (semModels_relabel_iff S π _ _).mp hsem

private lemma minSigmaPositions_relabel (S : Set (L.Equation α)) (π : Equiv.Perm α)
    (t q : L.Term α) :
    minSigmaPositions S (t.relabel π) (q.relabel π) = minSigmaPositions S t q := by
  have hsig : sigmaPositions S (t.relabel π) (q.relabel π) = sigmaPositions S t q := by
    ext p
    simp only [sigmaPositions_def, Set.mem_ofPred_eq, positions_relabel, subtermAt_relabel]
    constructor
    · rintro ⟨hp, v', hmap, hsem⟩
      cases hsub : subtermAt t p with
      | none => simp [hsub] at hmap
      | some v =>
        simp only [hsub, Option.map_some, Option.some.injEq] at hmap
        subst hmap
        exact ⟨hp, v, rfl, (semModels_relabel_iff S π q v).mp hsem⟩
    · rintro ⟨hp, v, hsub, hsem⟩
      exact ⟨hp, v.relabel π, by simp [hsub], (semModels_relabel_iff S π q v).mpr hsem⟩
  simp [minSigmaPositions_def, hsig]

private lemma epFinset_relabel [Infinite α] (S : Set (L.Equation α)) (π : Equiv.Perm α)
    (t q : L.Term α) :
    epFinset S (t.relabel π) (q.relabel π) = epFinset S t q := by
  ext p
  simp [mem_epFinset_iff, sigmaEssPositions_relabel, minSigmaPositions_relabel]

/-- Variable permutations (`Equiv.Perm α`) preserve `IsSigmaBalanced S`. -/
theorem IsSigmaBalanced.relabel [Infinite α] {S : Set (L.Equation α)} {t s : L.Term α}
    (h : IsSigmaBalanced S t s) (π : Equiv.Perm α) :
    IsSigmaBalanced S (t.relabel π) (s.relabel π) := by
  intro q
  rw [← relabel_symm_relabel π q, epFinset_relabel, epFinset_relabel]
  exact h (q.relabel π.symm)

private lemma relabel_swap_eq_indComp [DecidableEq α] {u : L.Term α} {x y : α}
    (hyu : y ∉ varSet u) :
    u.relabel (Equiv.swap x y) = indComp u (.var x) (.var y) := by
  induction u with
  | var z =>
    by_cases hzx : z = x
    · subst hzx
      simp [Term.relabel, Equiv.swap_apply_left, indComp_self]
    · have hzy : z ≠ y := fun h ↦ hyu (by subst h; exact mem_varSet_var.mpr rfl)
      have hne : (Term.var z : L.Term α) ≠ .var x := fun heq ↦ hzx (Term.var.inj heq)
      simp [Term.relabel, Equiv.swap_apply_of_ne_of_ne hzx hzy, indComp_var_of_ne z hne]
  | func f ts ih =>
    have hne : (.func f ts : L.Term α) ≠ .var x := by simp
    rw [Term.relabel, indComp_func_of_ne f ts hne]
    congr 1; funext i
    exact ih i fun h ↦ hyu ((mem_varSet_func f ts).mpr ⟨i, h⟩)

/-- **Fresh-variable `D_4` preservation of `IsSigmaBalanced S`**: substituting a fresh variable `y`
for `x` (`y ∉ varSet t`, `y ∉ varSet s`) preserves `IsSigmaBalanced S`. -/
theorem IsSigmaBalanced.indComp_var_of_notMem [Infinite α] {S : Set (L.Equation α)}
    {t s : L.Term α} (h : IsSigmaBalanced S t s) (x y : α)
    (hyt : y ∉ varSet t) (hys : y ∉ varSet s) :
    IsSigmaBalanced S (indComp t (.var x) (.var y)) (indComp s (.var x) (.var y)) := by
  classical
  rw [← relabel_swap_eq_indComp hyt, ← relabel_swap_eq_indComp hys]
  exact h.relabel (Equiv.swap x y)

/-- **Guarded `ΣR_1` preservation (Cases `(ia)` & `(iia)`, `main.tex:1445-1448, 1476-1479`)**:
when `S ⊨ t ≈ r` and `S ⊨ s ≈ v`, `IsSigmaBalanced S u w` implies
`IsSigmaBalanced S (sigmaComp S t r u) (sigmaComp S s v w)`. -/
theorem IsSigmaBalanced.sigmaComp_of_semModels_root {S : Set (L.Equation α)}
    {t s r v u w : L.Term α} (htr : SemModels S t r) (hsv : SemModels S s v)
    (huw : IsSigmaBalanced S u w) :
    IsSigmaBalanced S (sigmaComp S t r u) (sigmaComp S s v w) := by
  rwa [sigmaComp_of_semModels htr u, sigmaComp_of_semModels hsv w]

/-- **Guarded `ΣR_1` preservation (Case `(ib)`, `main.tex:1451-1455`)**: when `Σ S^t_r = ∅` and
`Σ S^s_v = ∅`, `IsSigmaBalanced S t s` implies
`IsSigmaBalanced S (sigmaComp S t r u) (sigmaComp S s v w)`. -/
theorem IsSigmaBalanced.sigmaComp_of_sigmaSubterms_empty {S : Set (L.Equation α)}
    {t s r v u w : L.Term α} (ht : sigmaSubterms S t r = ∅) (hs : sigmaSubterms S s v = ∅)
    (hts : IsSigmaBalanced S t s) :
    IsSigmaBalanced S (sigmaComp S t r u) (sigmaComp S s v w) := by
  rwa [sigmaComp_of_sigmaSubterms_eq_empty ht u, sigmaComp_of_sigmaSubterms_eq_empty hs w]

private lemma sigmaComp_var_eq_indComp_of_var_isolated {S : Set (L.Equation α)} {a : L.Term α}
    {x : α} (hreg : ∀ z ∈ subterms a, SemModels S (.var x) z → z = .var x) (u : L.Term α) :
    sigmaComp S a (.var x) u = indComp a (.var x) u := by
  induction a with
  | var z =>
    by_cases hzx : z = x
    · subst hzx
      rw [sigmaComp_of_semModels (SemModels.refl S _), indComp_self]
    · have hnot : ¬ SemModels S (.var z) (.var x) :=
        fun hsem ↦ hzx (Term.var.inj (hreg (.var z) (self_mem_subterms _) hsem.symm))
      rw [sigmaComp_var_of_not_semModels z hnot,
        indComp_var_of_ne z (fun heq ↦ hzx (Term.var.inj heq))]
  | func f ts ih =>
    have hnot : ¬ SemModels S (.func f ts) (.var x) := by
      intro hsem
      have heq := hreg (.func f ts) (self_mem_subterms _) hsem.symm
      simp at heq
    have hne : (.func f ts : L.Term α) ≠ .var x := by simp
    rw [sigmaComp_func_of_not_semModels f ts hnot, indComp_func_of_ne f ts hne]
    congr 1; funext i
    exact ih i fun z hz hsem ↦ hreg z ((mem_subterms_func f ts).mpr (Or.inr ⟨i, hz⟩)) hsem

/-- **Guarded `ΣR_1` preservation at isolated variable subterms (Case `(ic)`)**: when `.var x` is
the sole subterm of `t` and `s` `S`-equivalent to `.var x` and `y` is fresh, `sigmaComp` with
`(.var x) ← (.var y)` preserves `IsSigmaBalanced S`. -/
theorem IsSigmaBalanced.sigmaComp_var_of_fresh [Infinite α] {S : Set (L.Equation α)}
    {t s : L.Term α} (hts : IsSigmaBalanced S t s) (x y : α)
    (hyt : y ∉ varSet t) (hys : y ∉ varSet s)
    (hreg_t : ∀ z ∈ subterms t, SemModels S (.var x) z → z = .var x)
    (hreg_s : ∀ z ∈ subterms s, SemModels S (.var x) z → z = .var x) :
    IsSigmaBalanced S
      (sigmaComp S t (.var x) (.var y)) (sigmaComp S s (.var x) (.var y)) := by
  rw [sigmaComp_var_eq_indComp_of_var_isolated hreg_t,
    sigmaComp_var_eq_indComp_of_var_isolated hreg_s]
  exact hts.indComp_var_of_notMem x y hyt hys

/-- Guarded $\Sigma R$-derivability from `S` whose inference rules genuinely preserve
`IsSigmaBalanced S` without assuming `IsSigmaBalanced` on conclusions (`main.tex:1409-1465`). -/
inductive GuardedSigmaBalancedDerives (S : Set (L.Equation α)) : L.Term α → L.Term α → Prop
  | mem {t s : L.Term α} (h : (t, s) ∈ S) : GuardedSigmaBalancedDerives S t s
  | d1 (t : L.Term α) : GuardedSigmaBalancedDerives S t t
  | d2 {t s : L.Term α} (h : GuardedSigmaBalancedDerives S t s) :
      GuardedSigmaBalancedDerives S s t
  | d3 {t s r : L.Term α}
      (h₁ : GuardedSigmaBalancedDerives S t s) (h₂ : GuardedSigmaBalancedDerives S s r) :
      GuardedSigmaBalancedDerives S t r
  | d4_fresh {t s : L.Term α} (h : GuardedSigmaBalancedDerives S t s) (x y : α)
      (hyt : y ∉ varSet t) (hys : y ∉ varSet s) :
      GuardedSigmaBalancedDerives S (indComp t (.var x) (.var y)) (indComp s (.var x) (.var y))
  | sigmaR1_root {t s r v u w : L.Term α}
      (hts : GuardedSigmaBalancedDerives S t s)
      (hrv : GuardedSigmaBalancedDerives S r v)
      (huw : GuardedSigmaBalancedDerives S u w)
      (hr : r ∈ sigmaEssSubterms S t) (hv : v ∈ sigmaEssSubterms S s)
      (htr : SemModels S t r) (hsv : SemModels S s v) :
      GuardedSigmaBalancedDerives S (sigmaComp S t r u) (sigmaComp S s v w)
  | sigmaR1_var_fresh {t s : L.Term α}
      (hts : GuardedSigmaBalancedDerives S t s) (x y : α)
      (hx_t : (.var x) ∈ sigmaEssSubterms S t) (hx_s : (.var x) ∈ sigmaEssSubterms S s)
      (hyt : y ∉ varSet t) (hys : y ∉ varSet s)
      (hreg_t : ∀ z ∈ subterms t, SemModels S (.var x) z → z = .var x)
      (hreg_s : ∀ z ∈ subterms s, SemModels S (.var x) z → z = .var x) :
      GuardedSigmaBalancedDerives S
        (sigmaComp S t (.var x) (.var y)) (sigmaComp S s (.var x) (.var y))

/-- Every `GuardedSigmaBalancedDerives S` derivation is a valid `SigmaRDerives S` derivation. -/
theorem GuardedSigmaBalancedDerives.to_sigmaRDerives {S : Set (L.Equation α)} {t s : L.Term α}
    (h : GuardedSigmaBalancedDerives S t s) :
    SigmaRDerives S t s := by
  induction h with
  | mem he => exact SigmaRDerives.mem he
  | d1 t => exact SigmaRDerives.d1 t
  | d2 _ ih => exact SigmaRDerives.d2 ih
  | d3 _ _ ih₁ ih₂ => exact SigmaRDerives.d3 ih₁ ih₂
  | d4_fresh _ x y _ _ ih => exact SigmaRDerives.d4 ih x (.var y)
  | sigmaR1_root _ _ _ hr hv _ _ ihts ihrv ihuw =>
    exact SigmaRDerives.sigmaR1 ihts ihrv ihuw hr hv
  | sigmaR1_var_fresh _ x y hx_t hx_s _ _ _ _ ihts =>
    exact SigmaRDerives.sigmaR1 ihts (SigmaRDerives.d1 (.var x)) (SigmaRDerives.d1 (.var y))
      hx_t hx_s

/-- **Repaired Theorem 4.1 (`GuardedSigmaBalancedDerives` preserves `IsSigmaBalanced`)**
(`\label{t-sigbalanced1}`, `main.tex:1409-1465`): over an infinite variable type `α`, if every
axiom in `S` is `S`-balanced, then every identity derivable via `GuardedSigmaBalancedDerives S` is
`S`-balanced. -/
theorem GuardedSigmaBalancedDerives.isSigmaBalanced [Infinite α] {S : Set (L.Equation α)}
    (hS : ∀ e ∈ S, IsSigmaBalanced S e.1 e.2) {t s : L.Term α}
    (h : GuardedSigmaBalancedDerives S t s) :
    IsSigmaBalanced S t s := by
  induction h with
  | mem he => exact hS _ he
  | d1 t => exact IsSigmaBalanced.refl S t
  | d2 _ ih => exact ih.symm
  | d3 _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | d4_fresh _ x y hyt hys ih => exact ih.indComp_var_of_notMem x y hyt hys
  | sigmaR1_root _ _ _ _ _ htr hsv _ _ ihuw =>
    exact IsSigmaBalanced.sigmaComp_of_semModels_root htr hsv ihuw
  | sigmaR1_var_fresh _ x y _ _ hyt hys hreg_t hreg_s ihts =>
    exact ihts.sigmaComp_var_of_fresh x y hyt hys hreg_t hreg_s

/-- Non-vacuity witness for `GuardedSigmaBalancedDerives.isSigmaBalanced`: from `idemAxioms`,
`GuardedSigmaBalancedDerives` derives the distinct non-axiom identity `x₂ ≈ f(x₂, x₂)` and certifies
that it is `idemAxioms`-balanced. -/
theorem guardedSigmaBalancedDerives_nonvacuous :
    (∀ e ∈ idemAxioms, IsSigmaBalanced idemAxioms e.1 e.2) ∧
      GuardedSigmaBalancedDerives idemAxioms (.var 2) (binApp (.var 2) (.var 2)) ∧
      SigmaRDerives idemAxioms (.var 2) (binApp (.var 2) (.var 2)) ∧
      IsSigmaBalanced idemAxioms (.var 2) (binApp (.var 2) (.var 2)) ∧
      (Term.var 2 : magmaLang.Term ℕ) ≠ binApp (.var 2) (.var 2) ∧
      (Term.var 2, binApp (.var 2) (.var 2)) ∉ idemAxioms := by
  have h2t : (2 : ℕ) ∉ varSet (binApp (.var 1 : magmaLang.Term ℕ) (.var 1)) := by
    intro h; have hf := mem_varSet_iff_mem_varFinset.mp h; revert hf; decide
  have h2s : (2 : ℕ) ∉ varSet (.var 1 : magmaLang.Term ℕ) := by
    intro h; have hf := mem_varSet_iff_mem_varFinset.mp h; revert hf; decide
  have hstep := (GuardedSigmaBalancedDerives.mem (Set.mem_singleton _)).d4_fresh 1 2 h2t h2s
  have hl : indComp (binApp (.var 1 : magmaLang.Term ℕ) (.var 1)) (.var 1) (.var 2) =
      binApp (.var 2) (.var 2) := by
    have hne : binApp (.var 1 : magmaLang.Term ℕ) (.var 1) ≠ .var 1 := by simp [binApp_def]
    rw [binApp_def, indComp_func_of_ne _ _ hne, sb_binApp_two_eq]
    congr 1 <;> simp [indComp_self]
  have hr : indComp (.var 1 : magmaLang.Term ℕ) (.var 1) (.var 2) = .var 2 := indComp_self _ _
  rw [hl, hr] at hstep
  have hder := hstep.d2
  refine ⟨isSigmaBalanced_idemAxioms, hder, hder.to_sigmaRDerives,
    hder.isSigmaBalanced isSigmaBalanced_idemAxioms, by simp [binApp_def], ?_⟩
  simp [idemAxioms, binApp_def]

end GuardedPreservation

end Papers.arxiv_0802_2385
