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

public import Papers.arxiv_0802_2385.Basic

/-!
# Semantic Equational Consequence and $D$-Deductive Closure

This module formalizes semantic equational consequence and $D$-deductive closure from Sections 1
and 3 of Slavcho Shtrakov, *Essential variables and positions in terms* (`arXiv:0802.2385v1`), on
canonical first-order terms `FirstOrder.Language.Term` and
`FirstOrder.Language.Structure`:

- Semantic equational consequence `SemModels` ($\Sigma \models t \approx s$).
- $D$-deductive closure `IsDDeductivelyClosed` (`D_1`–`D_5`, Definition 3.1).
- Inductive $D$-derivability `DDerives` ($\Sigma \vdash t \approx s$) and $D$-closure `dClosure`.
- Soundness (`DDerives.sound`), Birkhoff completeness (`dDerives_iff_semModels`), and equivalence
  with fully invariant congruences on `L.Term α` (`isDDeductivelyClosed_iff_isFullyInvariant`).

## Main declarations

- `SemModels`: semantic equational consequence $\Sigma \models t \approx s$.
- `IsDDeductivelyClosed`: $D$-deductive closure (`D_1`–`D_5`, Definition 3.1).
- `DDerives`, `dClosure`: inductive $D$-derivability and $D$-closure $D(\Sigma)$.
- `dDerives_iff_semModels`, `isDDeductivelyClosed_iff_isFullyInvariant`: completeness and
  characterization via fully invariant congruences.

## Source correspondence

- `\label{d-closDeduct}`: `IsDDeductivelyClosed`, `DDerives`, `dClosure`, `dDerives_iff_semModels`,
  `isDDeductivelyClosed_iff_isFullyInvariant`.

## Formalization Notes

None in the results formalized in this module.
-/

@[expose] public section

universe u v u' w

open FirstOrder FirstOrder.Language

namespace Papers.arxiv_0802_2385

/-! ### Semantic Consequence and $D$-Deductive Closure (Definition 3.1) -/

section DClosure

variable {L : Language.{u, v}} {α : Type u'}

/-- Semantic equational consequence `S ⊨ t ≈ s` (`main.tex:100-103`): every `L`-structure `M`
(in universe `max u u'`) satisfying all identities in `S` also satisfies `t ≈ s`. -/
def SemModels (S : Set (L.Equation α)) (t s : L.Term α) : Prop :=
  ∀ (M : Type (max u u')) [L.Structure M],
    (∀ e ∈ S, SatisfiesEquation M e.1 e.2) → SatisfiesEquation M t s

/-- Reflexivity of `SemModels`. -/
theorem SemModels.refl (S : Set (L.Equation α)) (t : L.Term α) : SemModels S t t :=
  fun _ _ _ ↦ SatisfiesEquation.refl _ t

/-- Symmetry of `SemModels`. -/
theorem SemModels.symm {S : Set (L.Equation α)} {t s : L.Term α} (h : SemModels S t s) :
    SemModels S s t :=
  fun M _ hM ↦ (h M hM).symm

/-- Transitivity of `SemModels`. -/
theorem SemModels.trans {S : Set (L.Equation α)} {t s r : L.Term α}
    (h₁ : SemModels S t s) (h₂ : SemModels S s r) : SemModels S t r :=
  fun M _ hM ↦ (h₁ M hM).trans (h₂ M hM)

/-- Monotonicity (antitonicity in the theory) of `SemModels`. -/
theorem SemModels.mono {S₁ S₂ : Set (L.Equation α)} (hsub : S₁ ⊆ S₂) {t s : L.Term α}
    (h : SemModels S₁ t s) : SemModels S₂ t s :=
  fun M _ hM ↦ h M fun e he ↦ hM e (hsub he)

/-- Closure of `SemModels` under arbitrary syntactic substitutions. -/
theorem SemModels.subst {S : Set (L.Equation α)} {t s : L.Term α} (h : SemModels S t s)
    (σ : α → L.Term α) : SemModels S (t.subst σ) (s.subst σ) :=
  fun M _ hM ↦ (h M hM).subst σ

/-- Closure of `SemModels` under positional replacement. -/
theorem SemModels.replaceAt {S : Set (L.Equation α)} {t s : L.Term α} (h : SemModels S t s)
    (r : L.Term α) (p : List ℕ) : SemModels S (replaceAt r p t) (replaceAt r p s) := by
  intro M _ hM v
  induction r generalizing p with
  | var x =>
    cases p with
    | nil => exact h M hM v
    | cons _ _ => rfl
  | func f ts ih =>
    cases p with
    | nil => exact h M hM v
    | cons k q =>
      rw [replaceAt_func_cons_def, replaceAt_func_cons_def]
      split_ifs with hk
      · simp only [Term.realize_func]
        congr 1; funext i
        by_cases hi : i = childIndex k hk
        · subst hi
          rw [Function.update_self, Function.update_self]
          exact ih (childIndex k hk) q
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      · rfl

/-- Definition 3.1 (`\label{d-closDeduct}`, `main.tex:798-840`): a set `S` of identities of type
`L` is *$D$-deductively closed* if it satisfies the five rules `D_1`–`D_5`. -/
structure IsDDeductivelyClosed (S : Set (L.Equation α)) : Prop where
  /-- `D_1` (reflexivity): `t ≈ t ∈ S` for every `t`. -/
  d1 : ∀ t : L.Term α, (t, t) ∈ S
  /-- `D_2` (symmetry): `t ≈ s ∈ S → s ≈ t ∈ S`. -/
  d2 : ∀ ⦃t s : L.Term α⦄, (t, s) ∈ S → (s, t) ∈ S
  /-- `D_3` (transitivity): `t ≈ s ∈ S → s ≈ r ∈ S → t ≈ r ∈ S`. -/
  d3 : ∀ ⦃t s r : L.Term α⦄, (t, s) ∈ S → (s, r) ∈ S → (t, r) ∈ S
  /-- `D_4` (variable inductive substitution): `t ≈ s ∈ S → t(x ← r) ≈ s(x ← r) ∈ S`. -/
  d4 : ∀ ⦃t s : L.Term α⦄ (x : α) (r : L.Term α),
    (t, s) ∈ S → (indComp t (.var x) r, indComp s (.var x) r) ∈ S
  /-- `D_5` (term positional replacement): `t ≈ s ∈ S → sub_r(p) = t → r(p; s) ≈ r ∈ S`. -/
  d5 : ∀ ⦃t s r : L.Term α⦄ {p : List ℕ},
    (t, s) ∈ S → subtermAt r p = some t → (replaceAt r p s, r) ∈ S

/-- Inductive $D$-derivability `S ⊢ t ≈ s` (`DDerives S t s`, `main.tex:845-852`), generated
from `S` by the five derivation rules `D_1`–`D_5`. -/
inductive DDerives (S : Set (L.Equation α)) : L.Term α → L.Term α → Prop
  | of_mem {t s : L.Term α} : (t, s) ∈ S → DDerives S t s
  | d1 (t : L.Term α) : DDerives S t t
  | d2 {t s : L.Term α} : DDerives S t s → DDerives S s t
  | d3 {t s r : L.Term α} : DDerives S t s → DDerives S s r → DDerives S t r
  | d4 {t s : L.Term α} (x : α) (r : L.Term α) :
      DDerives S t s → DDerives S (indComp t (.var x) r) (indComp s (.var x) r)
  | d5 {t s r : L.Term α} {p : List ℕ} :
      DDerives S t s → subtermAt r p = some t → DDerives S (replaceAt r p s) r

/-- The $D$-closure `D(S)` (`dClosure S`, `main.tex:841-843`) of a set of identities `S`. -/
def dClosure (S : Set (L.Equation α)) : Set (L.Equation α) :=
  {e : L.Equation α | DDerives S e.1 e.2}

/-- `dClosure S` is $D$-deductively closed. -/
theorem isDDeductivelyClosed_dClosure (S : Set (L.Equation α)) :
    IsDDeductivelyClosed (dClosure S) where
  d1 := DDerives.d1
  d2 _ _ h := DDerives.d2 h
  d3 _ _ _ h₁ h₂ := DDerives.d3 h₁ h₂
  d4 _ _ x r h := DDerives.d4 x r h
  d5 _ _ _ _ h hsub := DDerives.d5 h hsub

/-- Soundness of $D$-derivability: `DDerives S t s → SemModels S t s`. -/
theorem DDerives.sound {S : Set (L.Equation α)} {t s : L.Term α} (h : DDerives S t s) :
    SemModels S t s := by
  induction h with
  | of_mem he => exact fun M _ hM ↦ hM _ he
  | d1 t => exact SemModels.refl S t
  | d2 _ ih => exact ih.symm
  | d3 _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | d4 x r _ ih =>
    rw [indComp_var_eq_subst, indComp_var_eq_subst]
    exact ih.subst _
  | @d5 t₀ s₀ r₀ p₀ _ hsub ih =>
    intro M _ hM
    have h1 := ih.symm.replaceAt r₀ p₀ M hM
    rwa [replaceAt_subtermAt_self hsub] at h1

/-- Compatibility of `DDerives S` with every `n`-ary function symbol of `L`. -/
theorem DDerives.func {S : Set (L.Equation α)} {n : ℕ} (f : L.Functions n)
    {ts₁ ts₂ : Fin n → L.Term α} (h : ∀ i, DDerives S (ts₁ i) (ts₂ i)) :
    DDerives S (.func f ts₁) (.func f ts₂) := by
  suffices hprefix : ∀ (m : ℕ) (hm : m ≤ n),
      DDerives S (.func f ts₁) (.func f fun i ↦ if i.val < m then ts₂ i else ts₁ i) by
    have hfull := hprefix n le_rfl
    have hfin : (fun i : Fin n ↦ if i.val < n then ts₂ i else ts₁ i) = ts₂ :=
      funext fun i ↦ by simp
    rwa [hfin] at hfull
  intro m
  induction m with
  | zero =>
    intro _
    have hzero : (fun i : Fin n ↦ if i.val < 0 then ts₂ i else ts₁ i) = ts₁ :=
      funext fun i ↦ by simp
    rw [hzero]
    exact DDerives.d1 _
  | succ m ih =>
    intro hm
    let idx : Fin n := ⟨m, hm⟩
    let mid : Fin n → L.Term α := fun i ↦ if i.val < m then ts₂ i else ts₁ i
    have hsub : subtermAt (.func f mid) [(idx.val + 1)] = some (ts₁ idx) := by
      rw [subtermAt_func_cons, subtermAt_nil]
      simp [mid, idx]
    have hstep :
        DDerives S (replaceAt (.func f mid) [(idx.val + 1)] (ts₂ idx)) (.func f mid) :=
      DDerives.d5 (h idx) hsub
    rw [replaceAt_func_cons, replaceAt_nil] at hstep
    have hupd : Function.update mid idx (ts₂ idx) =
        fun i : Fin n ↦ if i.val < m + 1 then ts₂ i else ts₁ i := by
      funext i
      by_cases hi : i = idx
      · subst hi; simp [Function.update_self, idx]
      · have hne : i.val ≠ m := fun h ↦ hi (Fin.ext h)
        simp only [Function.update_of_ne hi, mid]
        by_cases hlt : i.val < m
        · have hlt' : i.val < m + 1 := Nat.lt_succ_of_lt hlt
          simp [hlt, hlt']
        · have hlt' : ¬ i.val < m + 1 := by omega
          simp [hlt, hlt']
    rw [hupd] at hstep
    exact DDerives.d3 (ih (Nat.le_of_succ_le hm)) hstep.d2

/-- The syntactic $L$-congruence on `L.Term α` induced by `DDerives S`. -/
def dClosureCongruence (S : Set (L.Equation α)) : L.Congruence (L.Term α) where
  toSetoid := ⟨DDerives S, ⟨DDerives.d1, DDerives.d2, DDerives.d3⟩⟩
  fun_equiv' := fun f _ _ h ↦ DDerives.func f h

private lemma term_subst_var (t : L.Term α) : t.subst Term.var = t := by
  induction t <;> simp [Term.subst, *]

private lemma term_subst_subst {β γ : Type*} (t : L.Term α) (σ : α → L.Term β)
    (τ : β → L.Term γ) :
    (t.subst σ).subst τ = t.subst fun x ↦ (σ x).subst τ := by
  induction t <;> simp [Term.subst, *]

private lemma notMem_varSet_subst_singleSubst_var (u : L.Term α) {a z x : α}
    (hu : x ∉ varSet u) (hxz : x ≠ z) :
    x ∉ varSet (u.subst (singleSubst a (Term.var z))) := by
  induction u with
  | var y =>
    by_cases hya : y = a
    · subst hya; simp [singleSubst_self, hxz]
    · simp [singleSubst_of_ne hya, hu]
  | func f ts ih =>
    simp only [Term.subst, mem_varSet_func, not_exists] at hu ⊢
    intro i
    exact ih i (hu i)

/-- Simultaneous substitution lemma for `DDerives S` over an infinite variable type `α` (using
fresh variables via `Infinite.exists_notMem_finset` to avoid variable capture). -/
theorem DDerives.subst [Infinite α] {S : Set (L.Equation α)} {t s : L.Term α}
    (h : DDerives S t s) (σ : α → L.Term α) :
    DDerives S (t.subst σ) (s.subst σ) := by
  classical
  suffices hfin : ∀ (F : Finset α) (t s : L.Term α),
      DDerives S t s → ∀ (σ : α → L.Term α),
      (∀ x ∈ varSet t ∪ varSet s, x ∉ F → σ x = Term.var x) →
      DDerives S (t.subst σ) (s.subst σ) by
    exact hfin (t.varFinset ∪ s.varFinset) t s h σ fun x hx hnot ↦ by
      rcases hx with hxt | hxs
      · exact absurd (Finset.mem_union_left _ (mem_varSet_iff_mem_varFinset.mp hxt)) hnot
      · exact absurd (Finset.mem_union_right _ (mem_varSet_iff_mem_varFinset.mp hxs)) hnot
  intro F
  induction F using Finset.induction with
  | empty =>
    intro t s hts σ hsupp
    have ht : t.subst σ = t.subst Term.var :=
      subst_congr_of_eq_on_varSet t fun x hx ↦ hsupp x (Or.inl hx) (Finset.notMem_empty x)
    have hs : s.subst σ = s.subst Term.var :=
      subst_congr_of_eq_on_varSet s fun x hx ↦ hsupp x (Or.inr hx) (Finset.notMem_empty x)
    rw [ht, hs, term_subst_var, term_subst_var]
    exact hts
  | @insert a F ha ih =>
    intro t s hts σ hsupp
    let used : Finset α :=
      insert a (F ∪ t.varFinset ∪ s.varFinset ∪ F.biUnion fun b ↦ (σ b).varFinset)
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset used
    have hza : z ≠ a := fun h ↦ hz (h ▸ Finset.mem_insert_self a _)
    have hzt : z ∉ varSet t := fun h ↦
      hz (Finset.mem_insert_of_mem (by simp [mem_varSet_iff_mem_varFinset.mp h]))
    have hzs : z ∉ varSet s := fun h ↦
      hz (Finset.mem_insert_of_mem (by simp [mem_varSet_iff_mem_varFinset.mp h]))
    have hstep1 : DDerives S (t.subst (singleSubst a (Term.var z)))
        (s.subst (singleSubst a (Term.var z))) := by
      simp only [← indComp_var_eq_subst]
      exact hts.d4 a (Term.var z)
    let τ : α → L.Term α :=
      fun y ↦ if y = z then Term.var z else if y = a then Term.var a else σ y
    have hstep2 : DDerives S
        ((t.subst (singleSubst a (Term.var z))).subst τ)
        ((s.subst (singleSubst a (Term.var z))).subst τ) := by
      refine ih _ _ hstep1 τ fun x hx hxF ↦ ?_
      by_cases hxz : x = z
      · subst hxz; simp [τ]
      · by_cases hxa : x = a
        · subst hxa; simp [τ, hza.symm]
        · simp only [τ, hxz, hxa, ↓reduceIte]
          have hxnot : x ∉ insert a F := by
            simp only [Finset.mem_insert, not_or]; exact ⟨hxa, hxF⟩
          by_cases hmem : x ∈ varSet t ∪ varSet s
          · exact hsupp x hmem hxnot
          · rcases hx with hxt | hxs
            · exact absurd hxt (notMem_varSet_subst_singleSubst_var t
                (fun h ↦ hmem (Or.inl h)) hxz)
            · exact absurd hxs (notMem_varSet_subst_singleSubst_var s
                (fun h ↦ hmem (Or.inr h)) hxz)
    have hstep3 : DDerives S
        (((t.subst (singleSubst a (Term.var z))).subst τ).subst (singleSubst z (σ a)))
        (((s.subst (singleSubst a (Term.var z))).subst τ).subst (singleSubst z (σ a))) := by
      rw [← indComp_var_eq_subst ((t.subst (singleSubst a (Term.var z))).subst τ),
        ← indComp_var_eq_subst ((s.subst (singleSubst a (Term.var z))).subst τ)]
      exact hstep2.d4 z (σ a)
    have hcomp_t :
        ((t.subst (singleSubst a (Term.var z))).subst τ).subst (singleSubst z (σ a)) =
          t.subst σ := by
      rw [term_subst_subst, term_subst_subst]
      refine subst_congr_of_eq_on_varSet t fun x hx ↦ ?_
      by_cases hxa : x = a
      · subst hxa; simp [τ]
      · have hxz : x ≠ z := fun h ↦ hzt (h ▸ hx)
        simp only [singleSubst_of_ne hxa, Term.subst, τ, hxz, hxa, ↓reduceIte]
        by_cases hxF : x ∈ F
        · have hz_sigma : z ∉ varSet (σ x) := fun h ↦ hz (Finset.mem_insert_of_mem
            (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨x, hxF, mem_varSet_iff_mem_varFinset.mp h⟩)))
          conv_rhs => rw [← term_subst_var (σ x)]
          refine subst_congr_of_eq_on_varSet (σ x) fun w hw ↦ ?_
          have hwz : w ≠ z := fun h ↦ hz_sigma (h ▸ hw)
          simp [hwz]
        · have hxnot : x ∉ insert a F := by
            simp only [Finset.mem_insert, not_or]; exact ⟨hxa, hxF⟩
          rw [hsupp x (Or.inl hx) hxnot]
          simp [hxz]
    have hcomp_s :
        ((s.subst (singleSubst a (Term.var z))).subst τ).subst (singleSubst z (σ a)) =
          s.subst σ := by
      rw [term_subst_subst, term_subst_subst]
      refine subst_congr_of_eq_on_varSet s fun x hx ↦ ?_
      by_cases hxa : x = a
      · subst hxa; simp [τ]
      · have hxz : x ≠ z := fun h ↦ hzs (h ▸ hx)
        simp only [singleSubst_of_ne hxa, Term.subst, τ, hxz, hxa, ↓reduceIte]
        by_cases hxF : x ∈ F
        · have hz_sigma : z ∉ varSet (σ x) := fun h ↦ hz (Finset.mem_insert_of_mem
            (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨x, hxF, mem_varSet_iff_mem_varFinset.mp h⟩)))
          conv_rhs => rw [← term_subst_var (σ x)]
          refine subst_congr_of_eq_on_varSet (σ x) fun w hw ↦ ?_
          have hwz : w ≠ z := fun h ↦ hz_sigma (h ▸ hw)
          simp [hwz]
        · have hxnot : x ∉ insert a F := by
            simp only [Finset.mem_insert, not_or]; exact ⟨hxa, hxF⟩
          rw [hsupp x (Or.inr hx) hxnot]
          simp [hxz]
    rwa [hcomp_t, hcomp_s] at hstep3

/-- Over an infinite variable type `α`, `dClosureCongruence S` is a fully invariant congruence on
`L.Term α`. -/
theorem isFullyInvariant_dClosureCongruence [Infinite α] (S : Set (L.Equation α)) :
    (dClosureCongruence S).IsFullyInvariant :=
  Congruence.isFullyInvariant_iff_subst.mpr fun σ _ _ h ↦ h.subst σ

/-- **Birkhoff Completeness for $D$-derivability** (`main.tex:853-856`): over an infinite variable
type `α`, `S ⊢ t ≈ s` (`DDerives S t s`) if and only if `S ⊨ t ≈ s` (`SemModels S t s`). -/
theorem dDerives_iff_semModels [Infinite α] {S : Set (L.Equation α)} {t s : L.Term α} :
    DDerives S t s ↔ SemModels S t s := by
  refine ⟨DDerives.sound, fun hsem ↦ ?_⟩
  let c := dClosureCongruence S
  have hfi : c.IsFullyInvariant := isFullyInvariant_dClosureCongruence S
  have hq_sat : ∀ e ∈ S, SatisfiesEquation c.Quotient e.1 e.2 := by
    intro e he
    exact (Congruence.isFullyInvariant_iff_quotient.mp hfi e.1 e.2).mp (DDerives.of_mem he)
  have hq_ts : SatisfiesEquation c.Quotient t s := hsem c.Quotient hq_sat
  exact (Congruence.isFullyInvariant_iff_quotient.mp hfi t s).mpr hq_ts

/-- Characterization of $D$-deductive closure (`main.tex:854-860`): over an infinite variable
type `α`, a set `S` of identities is $D$-deductively closed iff its relation is a fully invariant
congruence on `L.Term α`. -/
theorem isDDeductivelyClosed_iff_isFullyInvariant [Infinite α] (S : Set (L.Equation α)) :
    IsDDeductivelyClosed S ↔
      ∃ c : L.Congruence (L.Term α), c.IsFullyInvariant ∧ ∀ t s, (t, s) ∈ S ↔ c t s := by
  refine ⟨fun hcl ↦ ⟨dClosureCongruence S, isFullyInvariant_dClosureCongruence S, fun t s ↦ ?_⟩,
    ?_⟩
  · refine ⟨DDerives.of_mem, fun hd ↦ ?_⟩
    induction hd with
    | of_mem he => exact he
    | d1 t => exact hcl.d1 t
    | d2 _ ih => exact hcl.d2 ih
    | d3 _ _ ih₁ ih₂ => exact hcl.d3 ih₁ ih₂
    | d4 x r _ ih => exact hcl.d4 x r ih
    | d5 _ hsub ih => exact hcl.d5 ih hsub
  · rintro ⟨c, hfi, hrel⟩
    refine ⟨fun t ↦ (hrel t t).mpr (c.refl t),
      fun {t s} h ↦ (hrel s t).mpr (c.symm ((hrel t s).mp h)),
      fun {t s r} h₁ h₂ ↦ (hrel t r).mpr (c.trans ((hrel t s).mp h₁) ((hrel s r).mp h₂)),
      fun {t s} x r h ↦ (hrel _ _).mpr ?_,
      fun {t s r p} h hsub ↦ (hrel _ _).mpr ?_⟩
    · rw [indComp_var_eq_subst, indComp_var_eq_subst]
      exact hfi.subst _ ((hrel t s).mp h)
    · have h1 := c.symm ((hrel t s).mp h)
      have hrep : ∀ (u : L.Term α) (q : List ℕ) {a b : L.Term α},
          c a b → c (replaceAt u q a) (replaceAt u q b) := by
        intro u
        induction u with
        | var y =>
          intro q a b hab
          cases q with
          | nil => exact hab
          | cons _ _ => exact c.refl _
        | func f ts ih =>
          intro q a b hab
          cases q with
          | nil => exact hab
          | cons k q' =>
            rw [replaceAt_func_cons_def, replaceAt_func_cons_def]
            split_ifs with hk
            · refine c.fun_equiv f fun i ↦ ?_
              by_cases hi : i = childIndex k hk
              · subst hi
                rw [Function.update_self, Function.update_self]
                exact ih (childIndex k hk) q' hab
              · rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact c.refl _
            · exact c.refl _
      have h2 := hrep r p h1
      rwa [replaceAt_subtermAt_self hsub] at h2

end DClosure

end Papers.arxiv_0802_2385
