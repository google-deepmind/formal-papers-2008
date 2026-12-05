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

public import PaperLib.ModelTheory.UniversalAlgebra.EquationalBasis
public import Mathlib.Data.List.Infix

import TauCeti.ModelTheory.Term.Substitution

/-!
# Term Compositions and Positions

This module formalizes the foundational syntactic definitions from Sections 1 and 2 of Slavcho
Shtrakov, *Essential variables and positions in terms* (`arXiv:0802.2385v1`), on canonical
first-order terms `FirstOrder.Language.Term`:

- Variable occurrences `varSet`, subterm sets `subterms`, and term depth `depth`.
- Inductive composition $t(r \leftarrow s)$ (`indComp`, Definition 2.1)
  and simultaneous inductive composition (`indCompList`).
- Term positions `positions` ($Pos(t)$) and `positionsFinset`, subterm extraction `subtermAt`
  ($sub_t(p)$), positional replacement `replaceAt` ($t(p; r)$, Definition 2.2),
  and simultaneous positional replacement (`replaceAtList`, `replaceAtPairs`).
- The four properties of positional composition in Remark 2.1, including
  commutativity at prefix-incomparable positions, permutation invariance, nested positional
  composition, and equivalence between inductive composition and simultaneous replacement at all
  positions of a subterm, together with Example 2.1.

## Main declarations

- `varSet`, `subterms`, `depth`: syntactic invariants of `L.Term α`.
- `indComp`, `indComp_of_not_mem_subterms`, `indComp_self`, `indComp_func_of_ne`: inductive
  composition $t(r \leftarrow s)$.
- `positions`, `positionsFinset`, `subtermAt`, `replaceAt`, `replaceAtList`, `replaceAtPairs`:
  positions, subterm lookup, and positional composition $t(p; r)$.
- `replaceAt_comm`, `replaceAtPairs_perm`, `replaceAt_replaceAt_append`,
  `indComp_eq_replaceAtList`: the four algebraic laws of Remark 2.1.

## Source correspondence

- `\label{d-indkompGeneral}`: `indComp`, `indComp_of_not_mem_subterms`, `indComp_self`,
  `indComp_func_of_ne`, `indCompList`.
- `\label{d-kompos3}`: `positions`, `subtermAt`, `replaceAt`.
- `\label{ex1}`: `example2_1_subtermAt`, `example2_1_replaceAt`.
- `\label{rem-assoc}`: `replaceAt_comm`, `replaceAtPairs_perm`, `replaceAt_replaceAt_append`,
  `indComp_eq_replaceAtList`.
-/

@[expose] public section

universe u v u' w

open FirstOrder FirstOrder.Language

namespace Papers.arxiv_0802_2385

/-! ### Variables, Subterms, and Depth -/

section SyntaxInvariants

variable {L : Language.{u, v}} {α : Type u'}

/-- The set `var(t)` of variables occurring in a term `t : L.Term α`. -/
def varSet : L.Term α → Set α
  | .var x => {x}
  | .func _ ts => ⋃ i, varSet (ts i)

/-- Definitional unfolding of `varSet` on a variable term. -/
theorem varSet_var_eq (x : α) : varSet (L := L) (.var x) = {x} := rfl

/-- Definitional unfolding of `varSet` on a compound term. -/
theorem varSet_func_eq {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) :
    varSet (.func f ts) = ⋃ i, varSet (ts i) := rfl

/-- Evaluational characterization of `varSet`: `x ∈ varSet t` iff `x ∈ {x}` or `x` occurs in
some immediate subterm. -/
@[simp] theorem mem_varSet_var {x y : α} : y ∈ varSet (L := L) (.var x) ↔ y = x :=
  Set.mem_singleton_iff

/-- Evaluational characterization of `varSet` on a compound term `Term.func f ts`. -/
@[simp] theorem mem_varSet_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) {y : α} :
    y ∈ varSet (.func f ts) ↔ ∃ i, y ∈ varSet (ts i) :=
  Set.mem_iUnion

/-- Under decidable equality on variables, `varSet t` coincides with `Term.varFinset t`. -/
theorem mem_varSet_iff_mem_varFinset [DecidableEq α] {t : L.Term α} {x : α} :
    x ∈ varSet t ↔ x ∈ t.varFinset := by
  induction t with
  | var y => simp [varSet]
  | func f ts ih => simp [varSet, ih]

/-- Two valuations agreeing on `varSet t` realize `t` to the same element in any `L`-structure. -/
theorem realize_congr_of_eq_on_varSet {M : Type w} [L.Structure M] (t : L.Term α)
    {v₁ v₂ : α → M} (h : ∀ x ∈ varSet t, v₁ x = v₂ x) :
    t.realize v₁ = t.realize v₂ := by
  induction t with
  | var x => exact h x (Set.mem_singleton x)
  | func f ts ih =>
    simp only [Term.realize_func]
    exact congrArg (Structure.funMap f)
      (funext fun i ↦ ih i fun x hx ↦ h x (Set.mem_iUnion.mpr ⟨i, hx⟩))

/-- Two substitutions agreeing on `varSet t` produce identical substituted terms. -/
theorem subst_congr_of_eq_on_varSet {β : Type*} (t : L.Term α) {σ₁ σ₂ : α → L.Term β}
    (h : ∀ x ∈ varSet t, σ₁ x = σ₂ x) :
    t.subst σ₁ = t.subst σ₂ := by
  rw [← Term.realize_term_eq_subst, ← Term.realize_term_eq_subst]
  exact realize_congr_of_eq_on_varSet t h

/-- The set `Sub(t)` of all subterms of `t : L.Term α`. -/
def subterms : L.Term α → Set (L.Term α)
  | .var x => {.var x}
  | .func f ts => insert (.func f ts) (⋃ i, subterms (ts i))

/-- Every term is a subterm of itself. -/
@[simp] theorem self_mem_subterms (t : L.Term α) : t ∈ subterms t := by
  cases t <;> simp [subterms]

/-- Subterm membership in a variable term `.var x`. -/
@[simp] theorem mem_subterms_var {x : α} {r : L.Term α} :
    r ∈ subterms (L := L) (.var x) ↔ r = .var x :=
  Set.mem_singleton_iff

/-- Subterm membership in a compound term `.func f ts`. -/
@[simp] theorem mem_subterms_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α)
    {r : L.Term α} :
    r ∈ subterms (.func f ts) ↔ r = .func f ts ∨ ∃ i, r ∈ subterms (ts i) := by
  simp [subterms]

/-- Transitivity of subterm inclusion: if `s ∈ subterms t` and `r ∈ subterms s`, then
`r ∈ subterms t`. -/
theorem mem_subterms_trans {r s t : L.Term α} (hrs : r ∈ subterms s) (hst : s ∈ subterms t) :
    r ∈ subterms t := by
  induction t with
  | var x =>
    rw [mem_subterms_var] at hst
    subst hst; exact hrs
  | func f ts ih =>
    rw [mem_subterms_func] at hst
    rcases hst with rfl | ⟨i, hsi⟩
    · exact hrs
    · exact mem_subterms_func f ts |>.mpr (Or.inr ⟨i, ih i hsi⟩)

/-- The depth `Depth(t)` of a term `t : L.Term α` (`0` for variables and nullary constants, and
`max_i Depth(t_i) + 1` for compound terms of positive arity). -/
def depth : L.Term α → ℕ
  | .var _ => 0
  | .func _ ts => Finset.univ.sup fun i ↦ depth (ts i) + 1

/-- Variables have depth `0`. -/
@[simp] theorem depth_var (x : α) : depth (L := L) (.var x) = 0 := rfl

/-- Nullary constants have depth `0`. -/
@[simp] theorem depth_const (α : Type u') (c : L.Constants) :
    depth (L := L) (c.term : L.Term α) = 0 := by
  simp [Constants.term, depth]

/-- Every immediate subterm `ts i` has strictly smaller depth than `.func f ts`. -/
theorem depth_lt_depth_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n) :
    depth (ts i) < depth (.func f ts) := by
  have hle : depth (ts i) + 1 ≤ Finset.univ.sup fun j ↦ depth (ts j) + 1 :=
    Finset.le_sup (f := fun j ↦ depth (ts j) + 1) (Finset.mem_univ i)
  exact Nat.lt_of_succ_le hle

/-- Every subterm `r ∈ subterms t` has `depth r ≤ depth t`. -/
theorem depth_le_of_mem_subterms {r t : L.Term α} (h : r ∈ subterms t) : depth r ≤ depth t := by
  induction t with
  | var x =>
    rw [mem_subterms_var] at h
    subst h; exact le_rfl
  | func f ts ih =>
    rw [mem_subterms_func] at h
    rcases h with rfl | ⟨i, hi⟩
    · exact le_rfl
    · exact (ih i hi).trans (le_of_lt (depth_lt_depth_func f ts i))

/-- A term cannot be a proper subterm of an immediate subterm. -/
theorem not_mem_subterms_of_depth_lt {r t : L.Term α} (h : depth t < depth r) :
    r ∉ subterms t :=
  fun hmem ↦ Nat.not_lt_of_ge (depth_le_of_mem_subterms hmem) h

end SyntaxInvariants

/-! ### Inductive Composition (Definition 2.1) -/

section InductiveComposition

variable {L : Language.{u, v}} {α : Type u'}

/-- Inductive composition `indComp t r s` (`t(r ← s)` in Definition 2.1): simultaneously
replaces every occurrence of `r` as a subterm of `t`
by `s`. -/
noncomputable def indComp : L.Term α → L.Term α → L.Term α → L.Term α
  | .var x, r, s => by
    classical exact if .var x = r then s else .var x
  | .func f ts, r, s => by
    classical exact if .func f ts = r then s else .func f fun i ↦ indComp (ts i) r s

/-- Clause `(ii)` of Definition 2.1: `r(r ← s) = s`. -/
@[simp] theorem indComp_self (r s : L.Term α) : indComp r r s = s := by
  cases r <;> simp [indComp]

/-- Clause `(i)` of Definition 2.1: `t(r ← s) = t` when `r ∉ subterms t`. -/
theorem indComp_of_not_mem_subterms {t r : L.Term α} (h : r ∉ subterms t) (s : L.Term α) :
    indComp t r s = t := by
  induction t with
  | var x =>
    have hne : (.var x : L.Term α) ≠ r := fun heq ↦ h (heq ▸ self_mem_subterms _)
    simp [indComp, hne]
  | func f ts ih =>
    have hne : (.func f ts : L.Term α) ≠ r := fun heq ↦ h (heq ▸ self_mem_subterms _)
    have hsub : ∀ i, r ∉ subterms (ts i) := fun i hi ↦
      h ((mem_subterms_func f ts).mpr (Or.inr ⟨i, hi⟩))
    simp only [indComp, hne, ↓reduceIte, Term.func.injEq, heq_eq_eq, true_and]
    exact funext fun i ↦ ih i (hsub i)

/-- Clause `(iii)` of Definition 2.1: for `t = f(t₁, ..., tₙ)` with `t ≠ r`, inductive composition
descends recursively into each immediate argument. -/
theorem indComp_func_of_ne {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α)
    {r : L.Term α} (hne : .func f ts ≠ r) (s : L.Term α) :
    indComp (.func f ts) r s = .func f fun i ↦ indComp (ts i) r s := by
  simp [indComp, hne]

/-- Clause `(i)` specialized to a variable `.var x ≠ r`. -/
theorem indComp_var_of_ne (x : α) {r : L.Term α} (hne : (.var x : L.Term α) ≠ r) (s : L.Term α) :
    indComp (.var x) r s = .var x := by
  simp [indComp, hne]

/-- Single-variable substitution map `x ↦ s`, `y ↦ .var y` (`y ≠ x`). -/
noncomputable def singleSubst (x : α) (s : L.Term α) (y : α) : L.Term α := by
  classical exact if y = x then s else .var y

/-- Evaluating `singleSubst x s` at `x` gives `s`. -/
@[simp] theorem singleSubst_self (x : α) (s : L.Term α) : singleSubst x s x = s := by
  classical simp [singleSubst]

/-- Evaluating `singleSubst x s` at `y ≠ x` gives `.var y`. -/
@[simp] theorem singleSubst_of_ne {x y : α} (hy : y ≠ x) (s : L.Term α) :
    singleSubst x s y = .var y := by
  classical simp [singleSubst, hy]

/-- Replacing a single variable `.var x` by `s` via inductive composition coincides with syntactic
substitution `t.subst (singleSubst x s)`. -/
theorem indComp_var_eq_subst (t : L.Term α) (x : α) (s : L.Term α) :
    indComp t (.var x) s = t.subst (singleSubst x s) := by
  classical
  induction t with
  | var y =>
    by_cases hy : y = x
    · subst hy; simp [indComp]
    · simp [indComp, hy]
  | func f ts ih =>
    simp [indComp, ih]

/-- Simultaneous inductive composition `t(r₁ ← s₁, ..., rₘ ← sₘ)` for a list of replacement pairs
`(rᵢ, sᵢ)`. -/
noncomputable def indCompList : L.Term α → List (L.Term α × L.Term α) → L.Term α
  | t, [] => t
  | .var x, ps =>
    match ps.find? (fun p ↦ by classical exact decide (.var x = p.1)) with
    | some p => p.2
    | none => .var x
  | .func f ts, ps =>
    match ps.find? (fun p ↦ by classical exact decide (.func f ts = p.1)) with
    | some p => p.2
    | none => .func f fun i ↦ indCompList (ts i) ps

/-- Simultaneous inductive composition along a singleton list `[(r, s)]` agrees with
`indComp t r s`. -/
theorem indCompList_singleton (t r s : L.Term α) :
    indCompList t [(r, s)] = indComp t r s := by
  classical
  induction t with
  | var x =>
    by_cases h : (.var x : L.Term α) = r
    · subst h; simp [indCompList, indComp]
    · simp [indCompList, indComp, h]
  | func f ts ih =>
    by_cases h : (.func f ts : L.Term α) = r
    · subst h; simp [indCompList, indComp]
    · simp [indCompList, indComp, h, ih]

end InductiveComposition

/-! ### Term Positions, Subterm Lookup, and Positional Composition (Definition 2.2) -/

section PositionalComposition

variable {L : Language.{u, v}} {α : Type u'}

/-- The set `Pos(t)` of tree positions of a term `t : L.Term α`, using 1-based child indices
`1 ≤ k ≤ n` at each `n`-ary function node and `[]` (`ε`) at the root (`main.tex:213-226`). -/
def positions : L.Term α → Set (List ℕ)
  | .var _ => {[]}
  | .func _ ts =>
    insert [] {p | ∃ (i : Fin _) (q : List ℕ), q ∈ positions (ts i) ∧ p = (i.val + 1) :: q}

/-- Definitional unfolding of `positions` on a variable term. -/
theorem positions_var_eq (x : α) : positions (L := L) (.var x) = {[]} := rfl

/-- Definitional unfolding of `positions` on a compound term. -/
theorem positions_func_eq {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) :
    positions (.func f ts) =
      insert [] {p | ∃ (i : Fin n) (q : List ℕ), q ∈ positions (ts i) ∧ p = (i.val + 1) :: q} :=
  rfl

/-- The root position `[]` belongs to `positions t` for every term `t`. -/
@[simp] theorem nil_mem_positions (t : L.Term α) : [] ∈ positions t := by
  cases t <;> simp [positions]

/-- Positions of a variable term `.var x`. -/
@[simp] theorem mem_positions_var {x : α} {p : List ℕ} :
    p ∈ positions (L := L) (.var x) ↔ p = [] :=
  Set.mem_singleton_iff

/-- Positions of a compound term `.func f ts`. -/
@[simp] theorem mem_positions_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α)
    {p : List ℕ} :
    p ∈ positions (.func f ts) ↔
      p = [] ∨ ∃ (i : Fin n) (q : List ℕ), q ∈ positions (ts i) ∧ p = (i.val + 1) :: q := by
  simp [positions]

/-- Finite set of positions of `t : L.Term α`, coinciding with `positions t`. -/
def positionsFinset : L.Term α → Finset (List ℕ)
  | .var _ => {[]}
  | @Term.func _ _ n _ ts =>
    insert [] (Finset.univ.biUnion fun i : Fin n ↦
      (positionsFinset (ts i)).image fun q ↦ (i.val + 1) :: q)

/-- `positionsFinset t` contains the exact same positions as `positions t`. -/
@[simp] theorem mem_positionsFinset_iff {t : L.Term α} {p : List ℕ} :
    p ∈ positionsFinset t ↔ p ∈ positions t := by
  induction t generalizing p with
  | var x => simp [positionsFinset]
  | func f ts ih =>
    simp only [positionsFinset, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_image, true_and, ih, mem_positions_func]
    constructor
    · rintro (rfl | ⟨i, q, hq, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨i, q, hq, rfl⟩
    · rintro (rfl | ⟨i, q, hq, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨i, q, hq, rfl⟩

/-- `positions t` is finite for every term `t`. -/
theorem positions_finite (t : L.Term α) : (positions t).Finite := by
  have heq : positions t = (positionsFinset t : Set (List ℕ)) :=
    Set.ext fun _ ↦ mem_positionsFinset_iff.symm
  rw [heq]
  exact Finset.finite_toSet _

/-- Helper converting a 1-based child index `k` with `1 ≤ k ∧ k ≤ n` into `Fin n`. -/
def childIndex {n : ℕ} (k : ℕ) (hk : 1 ≤ k ∧ k ≤ n) : Fin n :=
  ⟨k - 1, by omega⟩

/-- Definitional unfolding of `childIndex`. -/
theorem childIndex_def {n : ℕ} (k : ℕ) (hk : 1 ≤ k ∧ k ≤ n) :
    childIndex k hk = ⟨k - 1, by omega⟩ := rfl

theorem childIndex_val_add_one {n : ℕ} (i : Fin n) :
    childIndex (i.val + 1) ⟨Nat.le_add_left 1 i.val, i.isLt⟩ = i := by
  ext; simp [childIndex]

/-- Subterm lookup `subtermAt t p` (`sub_t(p)` in `main.tex:228-230`): returns `some r` when
`p ∈ positions t` and `r` is the subterm rooted at `p`, and `none` otherwise. -/
def subtermAt : L.Term α → List ℕ → Option (L.Term α)
  | .var x, [] => some (.var x)
  | .func f ts, [] => some (.func f ts)
  | .var _, _ :: _ => none
  | @Term.func _ _ n _ ts, k :: p =>
    if hk : 1 ≤ k ∧ k ≤ n then subtermAt (ts (childIndex k hk)) p else none

/-- Subterm lookup at the root `[]` returns `some t`. -/
@[simp] theorem subtermAt_nil (t : L.Term α) : subtermAt t [] = some t := by
  cases t <;> rfl

/-- Subterm lookup at any nonempty path in a variable returns `none`. -/
@[simp] theorem subtermAt_var_cons (x : α) (k : ℕ) (p : List ℕ) :
    subtermAt (L := L) (.var x) (k :: p) = none := rfl

/-- Definitional unfolding of `subtermAt` at `k :: p` on a compound term. -/
theorem subtermAt_func_cons_def {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α)
    (k : ℕ) (p : List ℕ) :
    subtermAt (.func f ts) (k :: p) =
      if hk : 1 ≤ k ∧ k ≤ n then subtermAt (ts (childIndex k hk)) p else none := rfl

/-- Subterm lookup at child `(i.val + 1) :: p` of `.func f ts` descends to `ts i`. -/
@[simp] theorem subtermAt_func_cons {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α)
    (i : Fin n) (p : List ℕ) :
    subtermAt (.func f ts) ((i.val + 1) :: p) = subtermAt (ts i) p := by
  have hk : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ n := ⟨Nat.le_add_left 1 i.val, i.isLt⟩
  simp [subtermAt, hk, childIndex_val_add_one]

/-- Concatenating positions composes `subtermAt` via `Option.bind`. -/
theorem subtermAt_append (u : L.Term α) (a b : List ℕ) :
    subtermAt u (a ++ b) = (subtermAt u a).bind (fun v ↦ subtermAt v b) := by
  induction u generalizing a b with
  | var x => cases a <;> simp [subtermAt]
  | func f ts ih =>
    cases a with
    | nil => simp [subtermAt]
    | cons k a' =>
      simp only [List.cons_append, subtermAt]
      split_ifs with hk
      · exact ih (childIndex k hk) a' b
      · rfl

/-- `subtermAt t p` is `some _` if and only if `p ∈ positions t`. -/
theorem isSome_subtermAt_iff_mem_positions {t : L.Term α} {p : List ℕ} :
    (subtermAt t p).isSome ↔ p ∈ positions t := by
  induction t generalizing p with
  | var x =>
    cases p <;> simp [subtermAt]
  | func f ts ih =>
    cases p with
    | nil => simp [subtermAt]
    | cons k q =>
      simp only [subtermAt, mem_positions_func, reduceCtorEq, false_or]
      split_ifs with hk
      · rw [ih (childIndex k hk)]
        refine ⟨fun hq ↦ ⟨childIndex k hk, q, hq, ?_⟩, ?_⟩
        · simp [childIndex, Nat.sub_add_cancel hk.1]
        · rintro ⟨i, q', hq', heq⟩
          cases heq
          rwa [childIndex_val_add_one]
      · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
        intro i q' _ heq
        cases heq
        exact hk ⟨Nat.le_add_left 1 i.val, i.isLt⟩

/-- Every term returned by `subtermAt t p = some r` belongs to `subterms t`. -/
theorem mem_subterms_of_subtermAt_eq_some {t r : L.Term α} {p : List ℕ}
    (h : subtermAt t p = some r) : r ∈ subterms t := by
  induction t generalizing p with
  | var x =>
    cases p with
    | nil => simp only [subtermAt, Option.some.injEq] at h; subst h; exact self_mem_subterms _
    | cons _ _ => simp [subtermAt] at h
  | func f ts ih =>
    cases p with
    | nil => simp only [subtermAt, Option.some.injEq] at h; subst h; exact self_mem_subterms _
    | cons k q =>
      simp only [subtermAt] at h
      split_ifs at h with hk
      exact (mem_subterms_func f ts).mpr (Or.inr ⟨childIndex k hk, ih (childIndex k hk) h⟩)

/-- Every subterm `r ∈ subterms t` occurs at some position `p ∈ positions t`. -/
theorem exists_position_subtermAt_eq_some {t r : L.Term α} (h : r ∈ subterms t) :
    ∃ p ∈ positions t, subtermAt t p = some r := by
  induction t with
  | var x =>
    rw [mem_subterms_var] at h; subst h
    exact ⟨[], nil_mem_positions _, rfl⟩
  | func f ts ih =>
    rw [mem_subterms_func] at h
    rcases h with rfl | ⟨i, hi⟩
    · exact ⟨[], nil_mem_positions _, rfl⟩
    · obtain ⟨q, hq, hsub⟩ := ih i hi
      refine ⟨(i.val + 1) :: q, ?_, ?_⟩
      · exact (mem_positions_func f ts).mpr (Or.inr ⟨i, q, hq, rfl⟩)
      · rw [subtermAt_func_cons, hsub]

/-- Two distinct positions of `t` with the same subterm `r` are prefix-incomparable, because a
term cannot be a proper subterm of itself. -/
theorem not_prefix_of_subtermAt_eq_some {t r : L.Term α} {p₁ p₂ : List ℕ}
    (h₁ : subtermAt t p₁ = some r) (h₂ : subtermAt t p₂ = some r) (hne : p₁ ≠ p₂) :
    ¬ p₁ <+: p₂ := by
  rintro ⟨q, rfl⟩
  have hq : q ≠ [] := fun hnil ↦ hne (by simp [hnil])
  rw [subtermAt_append, h₁, Option.bind_some] at h₂
  have hdepth_lt : ∀ (v w : L.Term α) (c : List ℕ), c ≠ [] → subtermAt v c = some w →
      depth w < depth v := by
    intro v
    induction v with
    | var x => intro w c hc hsub; cases c <;> simp [subtermAt] at hsub; exact absurd rfl hc
    | func f ts ih =>
      intro w c hc hsub
      cases c with
      | nil => exact absurd rfl hc
      | cons k c' =>
        simp only [subtermAt] at hsub
        split_ifs at hsub with hk
        cases c' with
        | nil =>
          rw [subtermAt_nil, Option.some.injEq] at hsub; subst hsub
          exact depth_lt_depth_func f ts (childIndex k hk)
        | cons k₂ c'' =>
          exact (ih (childIndex k hk) w (k₂ :: c'') (List.cons_ne_nil _ _) hsub).trans
            (depth_lt_depth_func f ts (childIndex k hk))
  exact Nat.lt_irrefl _ (hdepth_lt r r q hq h₂)

/-- Positional composition `replaceAt t p r` (`t(p; r)` in Definition 2.2):
replaces the subterm of `t` at position `p` by `r` (leaving `t` unchanged when `p ∉ positions t`).
-/
def replaceAt : L.Term α → List ℕ → L.Term α → L.Term α
  | .var _, [], r => r
  | .func _ _, [], r => r
  | .var x, _ :: _, _ => .var x
  | @Term.func _ _ n f ts, k :: p, r =>
    if hk : 1 ≤ k ∧ k ≤ n then
      .func f (Function.update ts (childIndex k hk) (replaceAt (ts (childIndex k hk)) p r))
    else
      .func f ts

/-- Positional replacement at the root `[]` produces `r`. -/
@[simp] theorem replaceAt_nil (t r : L.Term α) : replaceAt t [] r = r := by
  cases t <;> rfl

/-- Positional replacement on a variable at a non-empty position leaves the variable unchanged. -/
@[simp] theorem replaceAt_var_cons (x : α) (k : ℕ) (p : List ℕ) (r : L.Term α) :
    replaceAt (L := L) (.var x) (k :: p) r = .var x := rfl

/-- Positional replacement on `.func f ts` at `k :: p` updates branch `k - 1` when `1 ≤ k ≤ n`. -/
theorem replaceAt_func_cons_def {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α)
    (k : ℕ) (p : List ℕ) (r : L.Term α) :
    replaceAt (.func f ts) (k :: p) r =
      if hk : 1 ≤ k ∧ k ≤ n then
        .func f (Function.update ts (childIndex k hk) (replaceAt (ts (childIndex k hk)) p r))
      else
        .func f ts := rfl

/-- Positional replacement at child `(i.val + 1) :: p` of `.func f ts` updates branch `i`. -/
@[simp] theorem replaceAt_func_cons {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α)
    (i : Fin n) (p : List ℕ) (r : L.Term α) :
    replaceAt (.func f ts) ((i.val + 1) :: p) r =
      .func f (Function.update ts i (replaceAt (ts i) p r)) := by
  have hk : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ n := ⟨Nat.le_add_left 1 i.val, i.isLt⟩
  simp [replaceAt, hk, childIndex_val_add_one]

/-- Replacing `t` at `p` by its own subterm `sub_t(p)` leaves `t` unchanged. -/
theorem replaceAt_subtermAt_self {t r : L.Term α} {p : List ℕ} (h : subtermAt t p = some r) :
    replaceAt t p r = t := by
  induction t generalizing p with
  | var x =>
    cases p with
    | nil => simp only [subtermAt, Option.some.injEq] at h; subst h; rfl
    | cons _ _ => simp [subtermAt] at h
  | func f ts ih =>
    cases p with
    | nil => simp only [subtermAt, Option.some.injEq] at h; subst h; rfl
    | cons k q =>
      simp only [subtermAt] at h
      split_ifs at h with hk
      have hupd := ih (childIndex k hk) h
      simp [replaceAt, hk, hupd]

/-- Reading back position `p` after `replaceAt t p r` yields `some r` whenever `p ∈ positions t`.
-/
theorem subtermAt_replaceAt_self {t r : L.Term α} {p : List ℕ} (hp : p ∈ positions t) :
    subtermAt (replaceAt t p r) p = some r := by
  induction t generalizing p with
  | var x =>
    rw [mem_positions_var] at hp; subst hp
    rw [replaceAt_nil, subtermAt_nil]
  | func f ts ih =>
    rw [mem_positions_func] at hp
    rcases hp with rfl | ⟨i, q, hq, rfl⟩
    · rw [replaceAt_nil, subtermAt_nil]
    · rw [replaceAt_func_cons, subtermAt_func_cons, Function.update_self]
      exact ih i hq

/-- Reading back a position `q` prefix-incomparable with `p` is unaffected by `replaceAt t p r`.
-/
theorem subtermAt_replaceAt_of_not_prefix {t r : L.Term α} {p q : List ℕ}
    (hpq : ¬ p <+: q) (hqp : ¬ q <+: p) :
    subtermAt (replaceAt t p r) q = subtermAt t q := by
  induction t generalizing p q with
  | var x =>
    cases p with
    | nil => exact absurd List.nil_prefix hpq
    | cons _ _ =>
      cases q <;> rfl
  | func f ts ih =>
    cases p with
    | nil => exact absurd List.nil_prefix hpq
    | cons kp p' =>
      cases q with
      | nil => exact absurd List.nil_prefix hqp
      | cons kq q' =>
        simp only [replaceAt]
        split_ifs with hkp
        · simp only [subtermAt]
          split_ifs with hkq
          · by_cases hidx : childIndex kp hkp = childIndex kq hkq
            · rw [hidx, Function.update_self]
              have hkeq : kp = kq := by
                have := congrArg Fin.val hidx
                simp only [childIndex] at this
                omega
              subst hkeq
              refine ih (childIndex kp hkq)
                (fun hpref ↦ hpq (List.cons_prefix_cons.mpr ⟨rfl, hpref⟩))
                (fun hpref ↦ hqp (List.cons_prefix_cons.mpr ⟨rfl, hpref⟩))
            · rw [Function.update_of_ne (Ne.symm hidx)]
          · rfl
        · rfl

/-- Simultaneous positional replacement of a list of positions by a single term `s`. -/
def replaceAtList : L.Term α → List (List ℕ) → L.Term α → L.Term α
  | t, [], _ => t
  | t, p :: ps, s => replaceAtList (replaceAt t p s) ps s

/-- Simultaneous positional replacement along the empty list leaves `t` unchanged. -/
@[simp] theorem replaceAtList_nil (t s : L.Term α) : replaceAtList t [] s = t := rfl

/-- Simultaneous positional replacement along `p :: ps` replaces at `p` first and recurses
on `ps`. -/
@[simp] theorem replaceAtList_cons (t : L.Term α) (p : List ℕ) (ps : List (List ℕ))
    (s : L.Term α) : replaceAtList t (p :: ps) s = replaceAtList (replaceAt t p s) ps s := rfl

/-- Simultaneous positional replacement of a list of `(position, replacement)` pairs. -/
def replaceAtPairs : L.Term α → List (List ℕ × L.Term α) → L.Term α
  | t, [] => t
  | t, (p, u) :: ps => replaceAtPairs (replaceAt t p u) ps

/-- Pairwise prefix-incomparability of a list of positions (`Remark 2.1`, item 2). -/
def PairwiseIncomparable (ps : List (List ℕ)) : Prop :=
  ps.Pairwise fun p₁ p₂ ↦ ¬ p₁ <+: p₂ ∧ ¬ p₂ <+: p₁

private theorem PairwiseIncomparable.perm {ps qs : List (List ℕ)}
    (hinc : PairwiseIncomparable ps) (hperm : ps.Perm qs) : PairwiseIncomparable qs := by
  induction hperm with
  | nil => exact .nil
  | cons x hperm ih =>
    simp only [PairwiseIncomparable, List.pairwise_cons] at hinc ⊢
    exact ⟨fun a ha ↦ hinc.1 a (hperm.mem_iff.mpr ha), ih hinc.2⟩
  | swap x y l =>
    simp only [PairwiseIncomparable, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hinc ⊢
    exact ⟨⟨⟨hinc.1.1.2, hinc.1.1.1⟩, hinc.2.1⟩, hinc.1.2, hinc.2.2⟩
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hinc)

/-- **Remark 2.1 (1)** (`\label{rem-assoc}`, `main.tex:338-341`): positional replacements at two
prefix-incomparable positions commute. -/
theorem replaceAt_comm (t t₁ t₂ : L.Term α) {p₁ p₂ : List ℕ}
    (h₁₂ : ¬ p₁ <+: p₂) (h₂₁ : ¬ p₂ <+: p₁) :
    replaceAt (replaceAt t p₁ t₁) p₂ t₂ = replaceAt (replaceAt t p₂ t₂) p₁ t₁ := by
  induction t generalizing p₁ p₂ with
  | var x =>
    cases p₁ with
    | nil => exact absurd List.nil_prefix h₁₂
    | cons _ _ =>
      cases p₂ with
      | nil => exact absurd List.nil_prefix h₂₁
      | cons _ _ => rfl
  | func f ts ih =>
    rename_i n
    cases p₁ with
    | nil => exact absurd List.nil_prefix h₁₂
    | cons k₁ q₁ =>
      cases p₂ with
      | nil => exact absurd List.nil_prefix h₂₁
      | cons k₂ q₂ =>
        by_cases hk₁ : 1 ≤ k₁ ∧ k₁ ≤ n
        · by_cases hk₂ : 1 ≤ k₂ ∧ k₂ ≤ n
          · simp only [replaceAt, hk₁, hk₂, ↓reduceDIte, Term.func.injEq, heq_eq_eq, true_and]
            by_cases hidx : childIndex k₁ hk₁ = childIndex k₂ hk₂
            · have hkeq : k₁ = k₂ := by
                have := congrArg Fin.val hidx
                simp only [childIndex] at this
                omega
              subst hkeq
              have hq₁₂ : ¬ q₁ <+: q₂ := fun hp ↦ h₁₂ (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
              have hq₂₁ : ¬ q₂ <+: q₁ := fun hp ↦ h₂₁ (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
              rw [hidx, Function.update_self, Function.update_self, Function.update_idem,
                Function.update_idem, ih (childIndex k₁ hk₂) hq₁₂ hq₂₁]
            · rw [Function.update_of_ne (Ne.symm hidx), Function.update_of_ne hidx,
                Function.update_comm hidx]
          · simp [replaceAt, hk₁, hk₂]
        · by_cases hk₂ : 1 ≤ k₂ ∧ k₂ ≤ n
          · simp [replaceAt, hk₁, hk₂]
          · simp [replaceAt, hk₁, hk₂]

/-- **Remark 2.1 (2)** (`\label{rem-assoc}`, `main.tex:343-348`): simultaneous positional
replacement on pairwise prefix-incomparable positions is invariant under permutation. -/
theorem replaceAtPairs_perm (t : L.Term α) {ps qs : List (List ℕ × L.Term α)}
    (hinc : PairwiseIncomparable (ps.map Prod.fst)) (hperm : ps.Perm qs) :
    replaceAtPairs t ps = replaceAtPairs t qs := by
  induction hperm generalizing t with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.map_cons, PairwiseIncomparable, List.pairwise_cons] at hinc
    exact ih (replaceAt t x.1 x.2) hinc.2
  | swap x y l =>
    simp only [List.map_cons, PairwiseIncomparable, List.pairwise_cons, List.mem_cons,
      forall_eq_or_imp] at hinc
    simp only [replaceAtPairs]
    rw [replaceAt_comm t x.2 y.2 hinc.1.1.2 hinc.1.1.1]
  | trans h₁ _ ih₁ ih₂ =>
    exact (ih₁ t hinc).trans (ih₂ t (hinc.perm (h₁.map Prod.fst)))

/-- **Remark 2.1 (3)** (`\label{rem-assoc}`, `main.tex:350-351`): nested positional composition
`t(p; s(q; r)) = t(p; s)(p ++ q; r)` for every position `p ∈ positions t`. -/
theorem replaceAt_replaceAt_append {t s r : L.Term α} {p q : List ℕ} (hp : p ∈ positions t) :
    replaceAt t p (replaceAt s q r) = replaceAt (replaceAt t p s) (p ++ q) r := by
  induction t generalizing p with
  | var x =>
    rw [mem_positions_var] at hp; subst hp; rfl
  | func f ts ih =>
    rw [mem_positions_func] at hp
    rcases hp with rfl | ⟨i, p', hp', rfl⟩
    · rfl
    · simp only [List.cons_append, replaceAt_func_cons, Function.update_self,
        Function.update_idem, Term.func.injEq, heq_eq_eq, true_and]
      rw [ih i hp']

private def projPos {n : ℕ} (i : Fin n) : List ℕ → Option (List ℕ)
  | k :: q => if k = i.val + 1 then some q else none
  | [] => none

/-- Helper relating `indComp` on a compound term to replacing at all positions of `r`. -/
private theorem indComp_eq_replaceAtList_aux :
    ∀ (t r s : L.Term α) (ps : List (List ℕ)),
      ps.Nodup →
      (∀ p, p ∈ ps ↔ p ∈ positions t ∧ subtermAt t p = some r) →
      indComp t r s = replaceAtList t ps s
  | .var x, r, s, ps, hnodup, hmem => by
    by_cases hxr : (.var x : L.Term α) = r
    · subst hxr
      have hnil : [] ∈ ps := (hmem []).mpr ⟨nil_mem_positions _, rfl⟩
      have heq_ps : ps = [ [] ] := by
        cases ps with
        | nil => simp at hnil
        | cons p qs =>
          have hp0 : p = [] := ((hmem p).mp List.mem_cons_self).1
          subst hp0
          cases qs with
          | nil => rfl
          | cons q qs' =>
            have hq0 : q = [] := ((hmem q).mp (by simp)).1
            subst hq0
            simp at hnodup
      subst heq_ps
      simp [indComp_self, replaceAtList]
    · have hemp : ps = [] := by
        cases ps with
        | nil => rfl
        | cons p qs =>
          obtain ⟨hp, hsub⟩ := (hmem p).mp List.mem_cons_self
          rw [mem_positions_var] at hp; subst hp
          simp only [subtermAt, Option.some.injEq] at hsub
          exact absurd hsub hxr
      subst hemp
      have hnot : r ∉ subterms (L := L) (.var x) := fun hm ↦ hxr (mem_subterms_var.mp hm).symm
      rw [indComp_of_not_mem_subterms hnot, replaceAtList]
  | @Term.func _ _ n f ts, r, s, ps, hnodup, hmem => by
    by_cases hfr : (.func f ts : L.Term α) = r
    · subst hfr
      have hnil : [] ∈ ps := (hmem []).mpr ⟨nil_mem_positions _, rfl⟩
      have heq_ps : ps = [ [] ] := by
        cases ps with
        | nil => simp at hnil
        | cons p qs =>
          have hp0 : p = [] := by
            by_contra hpne
            exact not_prefix_of_subtermAt_eq_some (subtermAt_nil _)
              ((hmem p).mp List.mem_cons_self).2 (Ne.symm hpne) List.nil_prefix
          subst hp0
          cases qs with
          | nil => rfl
          | cons q qs' =>
            have hq0 : q = [] := by
              by_contra hqne
              exact not_prefix_of_subtermAt_eq_some (subtermAt_nil _)
                ((hmem q).mp (by simp)).2 (Ne.symm hqne) List.nil_prefix
            subst hq0
            simp at hnodup
      subst heq_ps
      simp [indComp_self, replaceAtList]
    · have hno_nil : [] ∉ ps := by
        intro hnil
        have hsub := ((hmem []).mp hnil).2
        simp only [subtermAt, Option.some.injEq] at hsub
        exact hfr hsub
      have hchild : ∀ p ∈ ps, ∃ (i : Fin n) (q : List ℕ),
          p = (i.val + 1) :: q ∧ q ∈ positions (ts i) ∧ subtermAt (ts i) q = some r := by
        intro p hp
        obtain ⟨hpos, hsub⟩ := (hmem p).mp hp
        rw [mem_positions_func] at hpos
        rcases hpos with rfl | ⟨i, q, hq, rfl⟩
        · exact absurd hp hno_nil
        · rw [subtermAt_func_cons] at hsub
          exact ⟨i, q, rfl, hq, hsub⟩
      have hfold : ∀ (qs : List (List ℕ)) (us : Fin n → L.Term α),
          (∀ p ∈ qs, ∃ (i : Fin n) (q : List ℕ), p = (i.val + 1) :: q) →
          replaceAtList (.func f us) qs s =
            .func f fun i ↦ replaceAtList (us i) (qs.filterMap (projPos i)) s := by
        intro qs
        induction qs with
        | nil => intro us _; rfl
        | cons p qs ih =>
          intro us hqs
          obtain ⟨i₀, q₀, rfl⟩ := hqs p List.mem_cons_self
          simp only [replaceAtList, replaceAt_func_cons, List.filterMap_cons]
          rw [ih (Function.update us i₀ (replaceAt (us i₀) q₀ s))
            (fun p' hp' ↦ hqs p' (List.mem_cons_of_mem _ hp'))]
          congr 1; funext i
          by_cases hi : i = i₀
          · subst hi; simp [Function.update_self, projPos]
          · simp [Function.update_of_ne hi, projPos, Fin.val_inj, Ne.symm hi]
      rw [indComp_func_of_ne f ts hfr, hfold ps ts (fun p hp ↦
        let ⟨i, q, heq, _, _⟩ := hchild p hp; ⟨i, q, heq⟩)]
      congr 1; funext i
      have hnodup_i : (ps.filterMap (projPos i)).Nodup := by
        refine hnodup.filterMap fun a b ha hb hsome ↦ ?_
        cases a with
        | nil => simp [projPos] at hb
        | cons ka qa =>
          cases b with
          | nil => simp [projPos] at hsome
          | cons kb qb =>
            simp only [projPos] at hb hsome
            split_ifs at hb hsome with hka hkb <;>
              simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at hb hsome
            subst hka; subst hkb; subst hb; subst hsome; rfl
      have hmem_i : ∀ q, q ∈ ps.filterMap (projPos i) ↔
          q ∈ positions (ts i) ∧ subtermAt (ts i) q = some r := by
        intro q
        simp only [List.mem_filterMap]
        constructor
        · rintro ⟨p, hp, hsome⟩
          cases p with
          | nil => simp [projPos] at hsome
          | cons k q' =>
            simp only [projPos] at hsome
            split_ifs at hsome with hk
            cases hsome
            obtain ⟨hpos, hsub⟩ := (hmem (k :: q)).mp hp
            subst hk
            rw [subtermAt_func_cons] at hsub
            rw [mem_positions_func] at hpos
            rcases hpos with hnil | ⟨j, q'', hq'', heq⟩
            · simp at hnil
            · obtain ⟨hk_eq, hq_eq⟩ := List.cons.inj heq
              have hji : j = i := Fin.ext (Nat.add_right_cancel hk_eq.symm)
              subst hji; subst hq_eq
              exact ⟨hq'', hsub⟩
        · rintro ⟨hq, hsub⟩
          refine ⟨(i.val + 1) :: q, (hmem _).mpr ⟨?_, ?_⟩, by simp [projPos]⟩
          · exact (mem_positions_func f ts).mpr (Or.inr ⟨i, q, hq, rfl⟩)
          · rwa [subtermAt_func_cons]
      exact indComp_eq_replaceAtList_aux (ts i) r s (ps.filterMap (projPos i)) hnodup_i hmem_i

/-- **Remark 2.1 (4)** (`\label{rem-assoc}`, `main.tex:353-357`): inductive composition `t(r ← s)`
coincides with simultaneous positional replacement at all positions of `t` whose subterm is `r`.
-/
theorem indComp_eq_replaceAtList (t r s : L.Term α) (ps : List (List ℕ))
    (hnodup : ps.Nodup) (hmem : ∀ p, p ∈ ps ↔ p ∈ positions t ∧ subtermAt t p = some r) :
    indComp t r s = replaceAtList t ps s :=
  indComp_eq_replaceAtList_aux t r s ps hnodup hmem

/-! #### Example 2.1 (`\label{ex1}`, `main.tex:240-330`) -/

section Example2_1

/-- Binary magma signature `τ = (2)` (`\mathcal{F}_2 = \{f\}`, no relation symbols). -/
abbrev magmaLang : Language.{0, 0} where
  Functions
    | 2 => Unit
    | _ => Empty
  Relations _ := Empty

/-- Binary operation application `f(a, b)` in `magmaLang`. -/
def binApp {β : Type*} (a b : magmaLang.Term β) : magmaLang.Term β :=
  Term.func (L := magmaLang) () ![a, b]

/-- Definitional unfolding of `binApp`. -/
theorem binApp_def {β : Type*} (a b : magmaLang.Term β) :
    binApp a b = Term.func (L := magmaLang) () ![a, b] := rfl

/-- Realization of `binApp a b` in any `magmaLang`-structure. -/
@[simp] theorem realize_binApp {M β : Type*} [magmaLang.Structure M] (a b : magmaLang.Term β)
    (v : β → M) :
    (binApp a b).realize v =
      Structure.funMap (L := magmaLang) (M := M) (n := 2) (() : magmaLang.Functions 2)
        ![a.realize v, b.realize v] := by
  simp only [binApp, Term.realize_func]
  congr 1; funext i; fin_cases i <;> rfl

/-- Sample term `t` from Example 2.1. -/
def ex1TermT : magmaLang.Term ℕ :=
  binApp
    (binApp (.var 1)
      (binApp (binApp (binApp (.var 1) (.var 2)) (.var 2)) (.var 3)))
    (.var 4)

/-- Definitional unfolding of `ex1TermT`. -/
theorem ex1TermT_def :
    ex1TermT =
      binApp
        (binApp (.var 1)
          (binApp (binApp (binApp (.var 1) (.var 2)) (.var 2)) (.var 3)))
        (.var 4) := rfl

/-- Replacement term `u` from Example 2.1. -/
def ex1TermU : magmaLang.Term ℕ :=
  binApp (.var 4) (.var 1)

/-- **Example 2.1** (`\label{ex1}`, `main.tex:245-247`): `sub_t(121) = f(f(x₁, x₂), x₂)`. -/
theorem example2_1_subtermAt :
    subtermAt ex1TermT [1, 2, 1] = some (binApp (binApp (.var 1) (.var 2)) (.var 2)) := rfl

/-- **Example 2.1** (`\label{ex1}`, `main.tex:245-247`):
`t(121; u) = f(f(x₁, f(f(x₄, x₁), x₃)), x₄)`. -/
theorem example2_1_replaceAt :
    replaceAt ex1TermT [1, 2, 1] ex1TermU =
      binApp (binApp (.var 1) (binApp (binApp (.var 4) (.var 1)) (.var 3))) (.var 4) := by
  have h1 : replaceAt (binApp (binApp (binApp (.var 1) (.var 2)) (.var 2)) (.var 3)) [1]
      ex1TermU = binApp ex1TermU (.var 3) := by
    change replaceAt (Term.func () ![_, _]) (((0 : Fin 2).val + 1) :: []) ex1TermU = _
    rw [replaceAt_func_cons, replaceAt_nil]
    congr 1; funext i; fin_cases i <;> rfl
  have h2 : replaceAt (binApp (.var 1)
      (binApp (binApp (binApp (.var 1) (.var 2)) (.var 2)) (.var 3))) [2, 1] ex1TermU =
      binApp (.var 1) (binApp ex1TermU (.var 3)) := by
    change replaceAt (Term.func () ![_, _]) (((1 : Fin 2).val + 1) :: [1]) ex1TermU = _
    rw [replaceAt_func_cons]; erw [h1]
    congr 1; funext i; fin_cases i <;> rfl
  change replaceAt (Term.func () ![_, _]) (((0 : Fin 2).val + 1) :: [2, 1]) ex1TermU = _
  rw [replaceAt_func_cons]; erw [h2]
  congr 1; funext i; fin_cases i <;> rfl

end Example2_1

end PositionalComposition

end Papers.arxiv_0802_2385
