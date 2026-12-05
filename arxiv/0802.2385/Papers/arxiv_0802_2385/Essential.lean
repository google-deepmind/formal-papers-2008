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

public import Papers.arxiv_0802_2385.DClosure

/-!
# Essential Variables, Essential Positions, and Essential Subterms

This module formalizes the theory of $\Sigma$-essential and $\Sigma$-fictive variables,
positions, and subterms from Section 2 and Section 3 of Slavcho Shtrakov, *Essential variables and
positions in terms* (`arXiv:0802.2385v1`), on canonical first-order terms
`FirstOrder.Language.Term` and structures `FirstOrder.Language.Structure`:

- Essential and fictive variables of a term with respect to an algebra (`essVars`, `ficVars`) and
  with respect to an equational theory $\Sigma$ (`sigmaEssVars`, `sigmaFicVars`, Definition 2.3).
- Antitonicity of $\Sigma$-essential variables (Proposition 2.1), the
  replacement characterization of $\Sigma$-essential variables (Theorem 2.1),
  and Corollaries 2.1–2.3.
- Essential and fictive positions (`essPositions`, `ficPositions`, `sigmaEssPositions`,
  `sigmaFicPositions`) and $\Sigma$-essential/fictive subterms (`sigmaEssSubterms`,
  `sigmaFicSubterms`, Definition 2.4).
- Prefix-downward closure of $\Sigma$-essential positions (Theorem 2.2) and
  upward closure of $\Sigma$-fictive positions (Corollary 2.4).
- Invariance under replacement at $\Sigma$-fictive positions (Theorem 2.3)
  and Corollaries 2.5–2.6.
- Decomposition of $D$-deductive closure into `D_1, D_2, D_3, D_4', D_4'', D_5', D_5''`
  (Proposition 3.1) and the characterization of complete theories.

## Main declarations

- `essVars`, `ficVars`, `sigmaEssVars`, `sigmaFicVars`: Definition 2.3.
- `sigmaEssVars_anti`: Proposition 2.1.
- `mem_sigmaEssVars_iff`: Theorem 2.1.
- `semModels_indComp_of_mem_sigmaFicVars`, `mem_sigmaEssVars_iff_freeAlgebra`,
  `mem_ficVars_of_mem_sigmaFicVars`: Corollaries 2.1–2.3.
- `punctureAt`, `essPositions`, `ficPositions`, `sigmaEssPositions`, `sigmaFicPositions`,
  `sigmaEssSubterms`, `sigmaFicSubterms`: Definition 2.4.
- `mem_sigmaEssPositions_of_prefix`, `mem_sigmaFicPositions_of_prefix`: Theorem 2.2 & Corollary 2.4.
- `semModels_replaceAt_of_mem_sigmaFicPositions`, `mem_ficPositions_of_mem_sigmaFicPositions`,
  `mem_sigmaEssPositions_iff_freeAlgebra`: Theorem 2.3 & Corollaries 2.5–2.6.
- `isDDeductivelyClosed_iff_essDeriv`: Proposition 3.1.

## Source correspondence

- `\label{d-closReplac}`, `\label{d-EssSig}`: `essVars`, `ficVars`, `sigmaEssVars`, `sigmaFicVars`.
- `\label{p-SigmaEss}`: `sigmaEssVars_anti`.
- `\label{t-EssSig}`: `mem_sigmaEssVars_iff`.
- `\label{c-ess1}`, `\label{c-EssId2}`: `semModels_indComp_of_mem_sigmaFicVars`,
  `mem_sigmaEssVars_iff_freeAlgebra`, `mem_ficVars_of_mem_sigmaFicVars`.
- `\label{d-EssPos1}`: `essPositions`, `ficPositions`, `sigmaEssPositions`, `sigmaFicPositions`,
  `sigmaEssSubterms`, `sigmaFicSubterms`.
- `\label{t-EssPos2}`, `\label{c-EssPos2}`: `mem_sigmaEssPositions_of_prefix`,
  `mem_sigmaFicPositions_of_prefix`.
- `\label{t-EssPos1}`, `\label{c-EssPos3}`:
  `semModels_replaceAt_of_mem_sigmaFicPositions`, `mem_ficPositions_of_mem_sigmaFicPositions`,
  `mem_sigmaEssPositions_iff_freeAlgebra`.
- `\label{p-EssDeriv}`: `isDDeductivelyClosed_iff_essDeriv`.

## Formalization Notes

None in the results formalized in this module.
-/

@[expose] public section

universe u v u' w

open FirstOrder FirstOrder.Language

namespace Papers.arxiv_0802_2385

/-! ### Essential and Fictive Variables (Definition 2.3, Proposition 2.1, Theorem 2.1) -/

section EssentialVariables

variable {L : Language.{u, v}} {α : Type u'}

/-- **Definition 2.3 (i)** (`\label{d-closReplac}`, `main.tex:371-380`): the set `Ess(t, M)` of
essential variables of `t : L.Term α` with respect to an `L`-structure `M`. -/
def essVars (M : Type w) [L.Structure M] (t : L.Term α) : Set α :=
  {x ∈ varSet t | ∃ (v : α → M) (b : M),
    t.realize v ≠ t.realize (by classical exact Function.update v x b)}

/-- **Definition 2.3 (i)** (`\label{d-closReplac}`, `main.tex:378-380`): the set `Fic(t, M)` of
fictive variables occurring in `t` with respect to `M`. -/
def ficVars (M : Type w) [L.Structure M] (t : L.Term α) : Set α :=
  varSet t \ essVars M t

/-- **Definition 2.3 (ii)** (`\label{d-EssSig}`, `main.tex:384-391`): the set `Ess(t, S)` of
`S`-essential variables of `t` with respect to a set of identities `S`. -/
def sigmaEssVars (S : Set (L.Equation α)) (t : L.Term α) : Set α :=
  {x ∈ varSet t | ∃ (M : Type (max u u')) (_ : L.Structure M),
    (∀ e ∈ S, SatisfiesEquation M e.1 e.2) ∧ x ∈ essVars M t}

/-- **Definition 2.3 (ii)** (`\label{d-EssSig}`, `main.tex:389-391`): the set `Fic(t, S)` of
`S`-fictive variables occurring in `t`. -/
def sigmaFicVars (S : Set (L.Equation α)) (t : L.Term α) : Set α :=
  varSet t \ sigmaEssVars S t

theorem essVars_subset_varSet (M : Type w) [L.Structure M] (t : L.Term α) :
    essVars M t ⊆ varSet t :=
  fun _ hx ↦ hx.1

theorem sigmaEssVars_subset_varSet (S : Set (L.Equation α)) (t : L.Term α) :
    sigmaEssVars S t ⊆ varSet t :=
  fun _ hx ↦ hx.1

/-- **Proposition 2.1** (`\label{p-SigmaEss}`, `main.tex:393-396`): enlarging the identity set `S`
shrinks the set of `S`-essential variables (`S₁ ⊆ S₂ → Ess(t, S₂) ⊆ Ess(t, S₁)`). -/
theorem sigmaEssVars_anti {S₁ S₂ : Set (L.Equation α)} (hsub : S₁ ⊆ S₂) (t : L.Term α) :
    sigmaEssVars S₂ t ⊆ sigmaEssVars S₁ t := by
  rintro x ⟨hxvar, M, hStr, hM, hxess⟩
  exact ⟨hxvar, M, hStr, fun e he ↦ hM e (hsub he), hxess⟩

/-- Helper: realizing `indComp t (.var x) r` along `v` equals realizing `t` along
`Function.update v x (r.realize v)`. -/
theorem realize_indComp_var {M : Type w} [L.Structure M] [DecidableEq α] (t : L.Term α) (x : α)
    (r : L.Term α) (v : α → M) :
    (indComp t (.var x) r).realize v = t.realize (Function.update v x (r.realize v)) := by
  rw [indComp_var_eq_subst]
  induction t with
  | var y =>
    by_cases hy : y = x
    · subst hy; simp [Term.subst, singleSubst_self]
    · simp [Term.subst, hy]
  | func f ts ih =>
    simp [Term.subst, ih]

/-- **Theorem 2.1** (`\label{t-EssSig}`, `main.tex:398-433`): over an infinite variable type `α`, a
variable `x` is `S`-essential for `t` if and only if there exists a term `r ≠ .var x` such that
`S ⊭ t ≈ t(x ← r)`. -/
theorem mem_sigmaEssVars_iff [Infinite α] {S : Set (L.Equation α)} {t : L.Term α} {x : α} :
    x ∈ sigmaEssVars S t ↔
      ∃ r : L.Term α, r ≠ .var x ∧ ¬ SemModels S t (indComp t (.var x) r) := by
  classical
  constructor
  · rintro ⟨_, M, hStr, hM, _, v, b, hne⟩
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (insert x t.varFinset)
    have hyx : y ≠ x := fun h ↦ hy (Finset.mem_insert.mpr (Or.inl h))
    have hyt : y ∉ varSet t := fun h ↦
      hy (Finset.mem_insert_of_mem (mem_varSet_iff_mem_varFinset.mp h))
    refine ⟨.var y, fun h ↦ hyx (Term.var.inj h), fun hsem ↦ ?_⟩
    let v' : α → M := Function.update v y b
    have h1 : t.realize v' = t.realize v :=
      realize_congr_of_eq_on_varSet t fun z hz ↦
        Function.update_of_ne (fun hzy ↦ hyt (by subst hzy; exact hz)) b v
    have h2 : (indComp t (.var x) (.var y)).realize v' =
        t.realize (Function.update v x b) := by
      rw [realize_indComp_var]
      simp only [Term.realize_var, v', Function.update_self]
      refine realize_congr_of_eq_on_varSet t fun z hz ↦ ?_
      by_cases hzx : z = x
      · subst hzx; simp
      · have hzy : z ≠ y := fun h ↦ hyt (by subst h; exact hz)
        simp [hzx, hzy]
    have hsat := hsem M hM v'
    rw [h1, h2] at hsat
    exact hne hsat
  · rintro ⟨r, _, hnotsem⟩
    have hex : ∃ (M : Type (max u u')) (_ : L.Structure M),
        (∀ e ∈ S, SatisfiesEquation M e.1 e.2) ∧
          ¬ SatisfiesEquation M t (indComp t (.var x) r) := by
      by_contra hall
      push Not at hall
      exact hnotsem fun M _ hM ↦ hall M _ hM
    obtain ⟨M, hStr, hM, hnsat⟩ := hex
    have hexv : ∃ v : α → M, t.realize v ≠ (indComp t (.var x) r).realize v := by
      by_contra hall
      push Not at hall
      exact hnsat hall
    obtain ⟨v, hv⟩ := hexv
    rw [realize_indComp_var] at hv
    have hxvar : x ∈ varSet t := by
      by_contra hxnot
      exact hv (realize_congr_of_eq_on_varSet t fun z hz ↦
        (Function.update_of_ne (fun hzx ↦ hxnot (by subst hzx; exact hz)) _ v).symm)
    exact ⟨hxvar, M, hStr, hM, hxvar, v, r.realize v, hv⟩

/-- **Corollary 2.1** (`\label{c-ess1}`, `main.tex:434-438`): if `S ⊨ t ≈ s` and `x ∈ Fic(t, S)`,
then `S ⊨ t(x ← r) ≈ s` for every term `r`. -/
theorem semModels_indComp_of_mem_sigmaFicVars {S : Set (L.Equation α)} {t s : L.Term α}
    (hts : SemModels S t s) {x : α} (hxfic : x ∈ sigmaFicVars S t) (r : L.Term α) :
    SemModels S (indComp t (.var x) r) s := by
  classical
  intro M _ hM v
  rw [realize_indComp_var]
  have heq : t.realize (Function.update v x (r.realize v)) = t.realize v := by
    by_contra hne
    exact hxfic.2 ⟨hxfic.1, M, ‹_›, hM, hxfic.1, v, r.realize v, Ne.symm hne⟩
  rw [heq]
  exact hts M hM v

/-- The class of all `L`-structures (in universe `max u u'`) satisfying every equation in `S`. -/
def modelsClass (S : Set (L.Equation α)) :
    Set (CategoryTheory.Bundled.{max u u'} L.Structure) :=
  {A | ∀ e ∈ S, SatisfiesEquation A e.1 e.2}

/-- **Corollary 2.2** (`\label{c-ess2}`, `main.tex:439-444`): a variable `x` is `S`-essential for
`t` if and only if `x` is essential for `t` in the `Mod(S)`-free algebra on `Option α` (providing
at least `|var(t)| + 1` free generators). -/
theorem mem_sigmaEssVars_iff_freeAlgebra {S : Set (L.Equation α)} {t : L.Term α} {x : α} :
    x ∈ sigmaEssVars S t ↔ x ∈ essVars (L.FreeAlgebra (modelsClass S) (Option α)) t := by
  classical
  constructor
  · rintro ⟨hxvar, M, hStr, hM, _, v, b, hne⟩
    refine ⟨hxvar, FreeAlgebra.iot (modelsClass S) (Option α) ∘ Option.some,
      FreeAlgebra.iot (modelsClass S) (Option α) none, fun heq ↦ ?_⟩
    let v' : Option α → M := fun z ↦ match z with | none => b | some a => v a
    have hMK : CategoryTheory.Bundled.of (c := L.Structure) M ∈ modelsClass S := hM
    let φ := FreeAlgebra.liftOfMem (K := modelsClass S) (α := Option α) hMK v'
    have hφ := congrArg φ heq
    rw [← HomClass.realize_term φ, ← HomClass.realize_term φ] at hφ
    have h1 : (φ ∘ FreeAlgebra.iot (modelsClass S) (Option α) ∘ Option.some) = v := by
      funext z; simp [φ, v']
    have h2 : (φ ∘ Function.update (FreeAlgebra.iot (modelsClass S) (Option α) ∘ Option.some) x
        (FreeAlgebra.iot (modelsClass S) (Option α) none)) = Function.update v x b := by
      funext z
      by_cases hz : z = x
      · subst hz; simp [φ, v']
      · simp [hz, φ, v']
    rw [h1, h2] at hφ
    exact hne hφ
  · rintro ⟨hxvar, v, b, hne⟩
    refine ⟨hxvar, L.FreeAlgebra (modelsClass S) (Option α),
      inferInstance, fun e he ↦ ?_, hxvar, v, b, hne⟩
    exact FreeAlgebra.satisfiesEquation_of_equationalCongruence (Option α) fun A hA ↦ hA e he

/-- **Corollary 2.3** (`\label{c-EssId2}`, `main.tex:446-451`): if `S ⊨ t ≈ s` and `x ∈ Fic(t, S)`,
then `x` is fictive for `s` in every `L`-structure `M` satisfying `S` (whenever `x ∈ varSet s`). -/
theorem mem_ficVars_of_mem_sigmaFicVars {S : Set (L.Equation α)} {t s : L.Term α}
    (hts : SemModels S t s) {x : α} (hxfic : x ∈ sigmaFicVars S t) (hxs : x ∈ varSet s)
    (M : Type (max u u')) [L.Structure M] (hM : ∀ e ∈ S, SatisfiesEquation M e.1 e.2) :
    x ∈ ficVars M s := by
  classical
  refine ⟨hxs, fun ⟨_, v, b, hne⟩ ↦ ?_⟩
  have h1 : t.realize v = s.realize v := hts M hM v
  have h2 : t.realize (Function.update v x b) = s.realize (Function.update v x b) :=
    hts M hM (Function.update v x b)
  have h3 : t.realize v = t.realize (Function.update v x b) := by
    by_contra hnet
    exact hxfic.2 ⟨hxfic.1, M, ‹_›, hM, hxfic.1, v, b, hnet⟩
  exact hne (h1.symm.trans (h3.trans h2))

end EssentialVariables

/-! ### Essential and Fictive Positions and Subterms (Definition 2.4, Theorems 2.2–2.3) -/

section EssentialPositions

variable {L : Language.{u, v}} {α : Type u'}

/-- The term `t(p; x_{n+1})` obtained by relabeling variables of `t : L.Term α` into `Option α`
via `Option.some` and placing the fresh variable `Term.var none` at position `p`. -/
def punctureAt (t : L.Term α) (p : List ℕ) : L.Term (Option α) :=
  replaceAt (t.relabel Option.some) p (.var none)

/-- Definitional unfolding of `punctureAt`. -/
theorem punctureAt_def (t : L.Term α) (p : List ℕ) :
    punctureAt t p = replaceAt (t.relabel Option.some) p (.var none) := rfl

/-- Puncturing a term at the root `[]` yields `.var none`. -/
@[simp] theorem punctureAt_nil (t : L.Term α) : punctureAt t [] = .var none := by
  cases t <;> rfl

/-- Variable elimination substitution mapping `none ↦ v` and `some a ↦ .var a`. -/
def elimTerm (v : L.Term α) : Option α → L.Term α
  | none => v
  | some a => .var a

private theorem relabel_some_subst_elim (t : L.Term α) (v : L.Term α) :
    (t.relabel Option.some).subst (elimTerm v) = t := by
  induction t with
  | var x => rfl
  | func f ts ih => simp [Term.relabel, Term.subst, ih]

theorem punctureAt_subst_elim (t : L.Term α) (p : List ℕ) (v : L.Term α) :
    (punctureAt t p).subst (elimTerm v) = replaceAt t p v := by
  induction t generalizing p with
  | var x =>
    cases p <;> rfl
  | func f ts ih =>
    cases p with
    | nil => rfl
    | cons k q =>
      dsimp only [punctureAt, Term.relabel, replaceAt]
      split_ifs with hk
      · simp only [Term.subst, Term.func.injEq, heq_eq_eq, true_and]
        funext i
        by_cases hi : i = childIndex k hk
        · subst hi
          rw [Function.update_self, Function.update_self]
          exact ih (childIndex k hk) q
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
          exact relabel_some_subst_elim (ts i) v
      · simp only [Term.subst, Term.func.injEq, heq_eq_eq, true_and]
        funext i
        exact relabel_some_subst_elim (ts i) v

/-- Valuation extension mapping `none ↦ b` and `some a ↦ w a`. -/
def elimVal {M : Type w} (b : M) (w : α → M) : Option α → M
  | none => b
  | some a => w a

theorem realize_punctureAt_eq_realize_replaceAt {M : Type w} [L.Structure M] (t : L.Term α)
    (p : List ℕ) (r : L.Term α) (w : α → M) :
    (punctureAt t p).realize (elimVal (r.realize w) w) = (replaceAt t p r).realize w := by
  conv_rhs => rw [← punctureAt_subst_elim t p r, ← Term.realize_term_eq_subst]
  induction punctureAt t p with
  | var z => cases z <;> rfl
  | func f ts ih => simp [Term.realize_func, ih]

/-- **Definition 2.4 (i)** (`\label{d-EssPos1}`, `main.tex:463-472`): the set `PEss(t, M)` of
essential positions of `t` with respect to an `L`-structure `M`. -/
def essPositions (M : Type w) [L.Structure M] (t : L.Term α) : Set (List ℕ) :=
  {p ∈ positions t | none ∈ essVars M (punctureAt t p)}

/-- **Definition 2.4 (i)** (`\label{d-EssPos1}`, `main.tex:469-472`): the set `PFic(t, M)` of
fictive positions of `t` with respect to `M`. -/
def ficPositions (M : Type w) [L.Structure M] (t : L.Term α) : Set (List ℕ) :=
  positions t \ essPositions M t

/-- **Definition 2.4 (ii)** (`\label{d-EssPos1}`, `main.tex:475-481`): the set `PEss(t, S)` of
`S`-essential positions of `t`. -/
def sigmaEssPositions (S : Set (L.Equation α)) (t : L.Term α) : Set (List ℕ) :=
  {p ∈ positions t | ∃ (M : Type (max u u')) (_ : L.Structure M),
    (∀ e ∈ S, SatisfiesEquation M e.1 e.2) ∧ p ∈ essPositions M t}

/-- **Definition 2.4 (ii)** (`\label{d-EssPos1}`, `main.tex:479-481`): the set `PFic(t, S)` of
`S`-fictive positions of `t`. -/
def sigmaFicPositions (S : Set (L.Equation α)) (t : L.Term α) : Set (List ℕ) :=
  positions t \ sigmaEssPositions S t

/-- Definitional unfolding of `sigmaFicPositions`. -/
theorem sigmaFicPositions_def (S : Set (L.Equation α)) (t : L.Term α) :
    sigmaFicPositions S t = positions t \ sigmaEssPositions S t := rfl

/-- **Definition 2.4** (`\label{d-EssPos1}`, `main.tex:483-486`): the set `SEss(t, S)` of
`S`-essential subterms of `t`. -/
def sigmaEssSubterms (S : Set (L.Equation α)) (t : L.Term α) : Set (L.Term α) :=
  {r | ∃ p ∈ sigmaEssPositions S t, subtermAt t p = some r}

/-- Definitional unfolding of `sigmaEssSubterms`. -/
theorem sigmaEssSubterms_def (S : Set (L.Equation α)) (t : L.Term α) :
    sigmaEssSubterms S t = {r | ∃ p ∈ sigmaEssPositions S t, subtermAt t p = some r} := rfl

/-- **Definition 2.4** (`\label{d-EssPos1}`, `main.tex:485-486`): the set `SFic(t, S)` of
`S`-fictive subterms of `t`. -/
def sigmaFicSubterms (S : Set (L.Equation α)) (t : L.Term α) : Set (L.Term α) :=
  subterms t \ sigmaEssSubterms S t

/-- Definitional unfolding of `sigmaFicSubterms`. -/
theorem sigmaFicSubterms_def (S : Set (L.Equation α)) (t : L.Term α) :
    sigmaFicSubterms S t = subterms t \ sigmaEssSubterms S t := rfl

theorem none_mem_varSet_punctureAt {t : L.Term α} {p : List ℕ} (hp : p ∈ positions t) :
    none ∈ varSet (punctureAt t p) := by
  induction t generalizing p with
  | var x =>
    rw [mem_positions_var] at hp; subst hp; simp [punctureAt]
  | func f ts ih =>
    rw [mem_positions_func] at hp
    rcases hp with rfl | ⟨i, q, hq, rfl⟩
    · simp [punctureAt]
    · simp only [punctureAt, Term.relabel, replaceAt_func_cons, mem_varSet_func]
      exact ⟨i, by rw [Function.update_self]; exact ih i hq⟩

private lemma notMem_varSet_relabel_some {u : L.Term α} {y : α} (hy : y ∉ varSet u) :
    some y ∉ varSet (u.relabel Option.some) := by
  induction u with
  | var x =>
    simp only [Term.relabel, mem_varSet_var, Option.some.injEq] at hy ⊢
    exact hy
  | func f ts ih =>
    simp only [Term.relabel, mem_varSet_func, not_exists] at hy ⊢
    intro i
    exact ih i (hy i)

private lemma some_notMem_varSet_punctureAt {t : L.Term α} {y : α} (hy : y ∉ varSet t)
    (p : List ℕ) : some y ∉ varSet (punctureAt t p) := by
  induction t generalizing p with
  | var x =>
    cases p with
    | nil => simp [punctureAt]
    | cons _ _ =>
      simp only [punctureAt, Term.relabel, replaceAt]
      exact notMem_varSet_relabel_some hy
  | func f ts ih =>
    cases p with
    | nil => simp [punctureAt]
    | cons k q =>
      simp only [punctureAt, Term.relabel, replaceAt]
      split_ifs with hk
      · simp only [mem_varSet_func, not_exists]
        intro i
        by_cases hi : i = childIndex k hk
        · subst hi; rw [Function.update_self]
          exact ih (childIndex k hk) (fun h ↦ hy ((mem_varSet_func f ts).mpr ⟨_, h⟩)) q
        · rw [Function.update_of_ne hi]
          exact notMem_varSet_relabel_some fun h ↦ hy ((mem_varSet_func f ts).mpr ⟨i, h⟩)
      · exact notMem_varSet_relabel_some hy

/-- Replacement characterization of `S`-essential positions: over an infinite variable type `α`,
`p ∈ PEss(t, S)` iff `p ∈ Pos(t)` and there exists a term `v : L.Term α` such that
`S ⊭ t ≈ t(p; v)`. -/
theorem mem_sigmaEssPositions_iff [Infinite α] {S : Set (L.Equation α)} {t : L.Term α}
    {p : List ℕ} :
    p ∈ sigmaEssPositions S t ↔
      p ∈ positions t ∧ ∃ v : L.Term α, ¬ SemModels S t (replaceAt t p v) := by
  classical
  constructor
  · rintro ⟨hp, M, hStr, hM, _, _, u, b, hne⟩
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset t.varFinset
    have hyt : y ∉ varSet t := fun h ↦ hy (mem_varSet_iff_mem_varFinset.mp h)
    refine ⟨hp, .var y, fun hsem ↦ ?_⟩
    have h_eq_imp : ∀ (inst : DecidableEq (Option α)) (c : M),
        (punctureAt t p).realize (@Function.update _ _ inst u none c) =
          t.realize (u ∘ Option.some) := by
      intro inst c
      let w : α → M := Function.update (u ∘ Option.some) y c
      have htw : t.realize w = t.realize (u ∘ Option.some) :=
        realize_congr_of_eq_on_varSet t fun z hz ↦ by
          have hzy : z ≠ y := fun h ↦ hyt (h ▸ hz)
          simp [w, hzy]
      have hrw : (replaceAt t p (.var y)).realize w =
          (punctureAt t p).realize (@Function.update _ _ inst u none c) := by
        rw [← realize_punctureAt_eq_realize_replaceAt t p (.var y) w]
        refine realize_congr_of_eq_on_varSet _ fun z hz ↦ ?_
        cases z with
        | none =>
          simp [elimVal, w, Function.update]
        | some a =>
          by_cases hay : a = y
          · subst hay; exact absurd hz (some_notMem_varSet_punctureAt hyt p)
          · simp [elimVal, w, hay, Function.update]
      calc
        (punctureAt t p).realize (@Function.update _ _ inst u none c) =
            (replaceAt t p (.var y)).realize w := hrw.symm
        _ = t.realize w := (hsem M hM w).symm
        _ = t.realize (u ∘ Option.some) := htw
    have h1 : (punctureAt t p).realize u = t.realize (u ∘ Option.some) := by
      have hu_eq : Function.update u none (u none) = u := Function.update_eq_self none u
      rw [← hu_eq]
      exact h_eq_imp _ (u none)
    exact hne (h1.trans (h_eq_imp _ b).symm)
  · rintro ⟨hp, v, hnotsem⟩
    have hex : ∃ (M : Type (max u u')) (_ : L.Structure M),
        (∀ e ∈ S, SatisfiesEquation M e.1 e.2) ∧ ¬ SatisfiesEquation M t (replaceAt t p v) := by
      by_contra hall
      push Not at hall
      exact hnotsem fun M _ hM ↦ hall M _ hM
    obtain ⟨M, hStr, hM, hnsat⟩ := hex
    have hexw : ∃ w : α → M, t.realize w ≠ (replaceAt t p v).realize w := by
      by_contra hall
      push Not at hall
      exact hnsat hall
    obtain ⟨w, hw⟩ := hexw
    let r₀ := (subtermAt t p).get (isSome_subtermAt_iff_mem_positions.mpr hp)
    have hr₀_sub : subtermAt t p = some r₀ := Option.get_mem _
    let u : Option α → M := elimVal (r₀.realize w) w
    have hu_orig : (punctureAt t p).realize u = t.realize w := by
      rw [realize_punctureAt_eq_realize_replaceAt t p r₀ w, replaceAt_subtermAt_self hr₀_sub]
    refine ⟨hp, M, hStr, hM, hp, none_mem_varSet_punctureAt hp, u, v.realize w, ?_⟩
    have hu_new : ∀ (inst : DecidableEq (Option α)),
        (punctureAt t p).realize (@Function.update _ _ inst u none (v.realize w)) =
          (replaceAt t p v).realize w := by
      intro inst
      have hupd : @Function.update _ _ inst u none (v.realize w) = elimVal (v.realize w) w := by
        funext z
        cases z <;> simp [u, elimVal, Function.update]
      rw [hupd, realize_punctureAt_eq_realize_replaceAt t p v w]
    rw [hu_orig, hu_new _]
    exact hw

/-- **Theorem 2.2** (`\label{t-EssPos2}`, `main.tex:565-596`): over an infinite variable type `α`,
if `p ∈ PEss(t, S)` and `q` is a prefix of `p`, then `q ∈ PEss(t, S)`. -/
theorem mem_sigmaEssPositions_of_prefix [Infinite α] {S : Set (L.Equation α)} {t : L.Term α}
    {p q : List ℕ} (hp : p ∈ sigmaEssPositions S t) (hqp : q <+: p) :
    q ∈ sigmaEssPositions S t := by
  obtain ⟨_, v, hnotsem⟩ := mem_sigmaEssPositions_iff.mp hp
  obtain ⟨q', rfl⟩ := hqp
  have hq_pos : q ∈ positions t := by
    have hsome := isSome_subtermAt_iff_mem_positions.mpr hp.1
    rw [← isSome_subtermAt_iff_mem_positions]
    cases hsub : subtermAt t q with
    | none =>
      exfalso
      rw [subtermAt_append, hsub, Option.bind_none] at hsome
      simp at hsome
    | some _ => rfl
  let s := (subtermAt t q).get (isSome_subtermAt_iff_mem_positions.mpr hq_pos)
  have hs_sub : subtermAt t q = some s := Option.get_mem _
  refine mem_sigmaEssPositions_iff.mpr ⟨hq_pos, replaceAt s q' v, fun hsem ↦ hnotsem ?_⟩
  have hrep : replaceAt t q (replaceAt s q' v) = replaceAt t (q ++ q') v := by
    rw [replaceAt_replaceAt_append hq_pos, replaceAt_subtermAt_self hs_sub]
  rwa [← hrep]

/-- **Corollary 2.4** (`\label{c-EssPos2}`, `main.tex:598-602`): if `q ∈ PFic(t, S)` and
`p ∈ Pos(t)` has `q` as a prefix, then `p ∈ PFic(t, S)`. -/
theorem mem_sigmaFicPositions_of_prefix [Infinite α] {S : Set (L.Equation α)} {t : L.Term α}
    {p q : List ℕ} (hq : q ∈ sigmaFicPositions S t) (hp : p ∈ positions t) (hqp : q <+: p) :
    p ∈ sigmaFicPositions S t :=
  ⟨hp, fun hp_ess ↦ hq.2 (mem_sigmaEssPositions_of_prefix hp_ess hqp)⟩

/-- **Theorem 2.3** (`\label{t-EssPos1}`, `main.tex:605-632`): if `p ∈ PFic(t, S)`, then
`S ⊨ t ≈ t(p; v)` for every term `v : L.Term α`. -/
theorem semModels_replaceAt_of_mem_sigmaFicPositions {S : Set (L.Equation α)} {t : L.Term α}
    {p : List ℕ} (hp : p ∈ sigmaFicPositions S t) (v : L.Term α) :
    SemModels S t (replaceAt t p v) := by
  classical
  intro M _ hM w
  let r₀ := (subtermAt t p).get (isSome_subtermAt_iff_mem_positions.mpr hp.1)
  have hr₀_sub : subtermAt t p = some r₀ := Option.get_mem _
  let u : Option α → M := elimVal (r₀.realize w) w
  have h1 : (punctureAt t p).realize u = t.realize w := by
    rw [realize_punctureAt_eq_realize_replaceAt t p r₀ w, replaceAt_subtermAt_self hr₀_sub]
  have heq : ∀ (inst : DecidableEq (Option α)),
      (punctureAt t p).realize u =
        (punctureAt t p).realize (@Function.update _ _ inst u none (v.realize w)) := by
    intro inst
    by_contra hne
    have hupd_eq : @Function.update _ _ (fun a b ↦ Classical.propDecidable (a = b)) u none
        (v.realize w) = @Function.update _ _ inst u none (v.realize w) := by
      funext z; cases z <;> simp [u, Function.update]
    refine hp.2 ⟨hp.1, M, ‹_›, hM, hp.1, none_mem_varSet_punctureAt hp.1, u, v.realize w,
      fun heq' ↦ hne (heq'.trans (congrArg (fun f ↦ (punctureAt t p).realize f) hupd_eq))⟩
  have h2 : ∀ (inst : DecidableEq (Option α)),
      (punctureAt t p).realize (@Function.update _ _ inst u none (v.realize w)) =
        (replaceAt t p v).realize w := by
    intro inst
    have hupd : @Function.update _ _ inst u none (v.realize w) = elimVal (v.realize w) w := by
      funext z
      cases z <;> simp [u, elimVal, Function.update]
    rw [hupd, realize_punctureAt_eq_realize_replaceAt t p v w]
  exact h1.symm.trans ((heq inferInstance).trans (h2 inferInstance))

/-- **Corollary 2.5** (`\label{c-EssPos1}`, `main.tex:633-637`): if `p ∈ PFic(t, S)`, then `p` is
fictive for `t` in every `L`-structure `M` satisfying `S`. -/
theorem mem_ficPositions_of_mem_sigmaFicPositions {S : Set (L.Equation α)} {t : L.Term α}
    {p : List ℕ} (hp : p ∈ sigmaFicPositions S t) (M : Type (max u u')) [L.Structure M]
    (hM : ∀ e ∈ S, SatisfiesEquation M e.1 e.2) :
    p ∈ ficPositions M t :=
  ⟨hp.1, fun hp_ess ↦ hp.2 ⟨hp.1, M, ‹_›, hM, hp_ess⟩⟩

/-- **Corollary 2.6** (`\label{c-EssPos3}`, `main.tex:639-643`): a position `p` is `S`-essential
for `t` if and only if `p` is essential for `t` in the `Mod(S)`-free algebra on
`Option (Option α)` (providing at least `|var(t)| + 2` free generators). -/
theorem mem_sigmaEssPositions_iff_freeAlgebra {S : Set (L.Equation α)} {t : L.Term α}
    {p : List ℕ} :
    p ∈ sigmaEssPositions S t ↔
      p ∈ essPositions (L.FreeAlgebra (modelsClass S) (Option (Option α))) t := by
  classical
  constructor
  · rintro ⟨hp, M, hStr, hM, _, _, u, b, hne⟩
    let v₀ : Option α → L.FreeAlgebra (modelsClass S) (Option (Option α)) :=
      fun z ↦ FreeAlgebra.iot (modelsClass S) (Option (Option α)) (some z)
    let b₀ : L.FreeAlgebra (modelsClass S) (Option (Option α)) :=
      FreeAlgebra.iot (modelsClass S) (Option (Option α)) none
    refine ⟨hp, none_mem_varSet_punctureAt hp, v₀, b₀, fun heq ↦ ?_⟩
    let u' : Option (Option α) → M := fun z ↦ match z with | none => b | some w => u w
    have hMK : CategoryTheory.Bundled.of (c := L.Structure) M ∈ modelsClass S := hM
    let φ := FreeAlgebra.liftOfMem (K := modelsClass S) (α := Option (Option α)) hMK u'
    have hφ := congrArg φ heq
    rw [← HomClass.realize_term φ, ← HomClass.realize_term φ] at hφ
    have h1 : (φ ∘ v₀) = u := by
      funext z; simp [φ, v₀, u']
    have h2 : ∀ (inst : DecidableEq (Option α)),
        (φ ∘ @Function.update _ _ inst v₀ none b₀) = @Function.update _ _ inst u none b := by
      intro inst
      funext z
      cases z <;> simp [φ, v₀, b₀, u', Function.update]
    rw [h1, h2 _] at hφ
    exact hne hφ
  · rintro ⟨hp, hnone_ess⟩
    refine ⟨hp, L.FreeAlgebra (modelsClass S) (Option (Option α)),
      inferInstance, fun e he ↦ ?_, hp, hnone_ess⟩
    exact FreeAlgebra.satisfiesEquation_of_equationalCongruence
      (Option (Option α)) fun A hA ↦ hA e he

end EssentialPositions

/-! ### Decomposition of $D$-Deductive Closure (Proposition 3.1) -/

section EssDeriv

variable {L : Language.{u, v}} {α : Type u'}

private lemma var_mem_varSet_of_mem_subterms {u : L.Term α} {x : α}
    (h : (.var x : L.Term α) ∈ subterms u) : x ∈ varSet u := by
  induction u with
  | var y => rw [mem_subterms_var] at h; cases h; exact mem_varSet_var.mpr rfl
  | func f ts ih =>
    rw [mem_subterms_func] at h
    rcases h with h | ⟨i, hi⟩
    · cases h
    · exact (mem_varSet_func f ts).mpr ⟨i, ih i hi⟩

/-- **Proposition 3.1** (`\label{p-EssDeriv}`, `main.tex:867-907`): over an infinite variable type
`α`, a set `S` of identities is $D$-deductively closed (`D_1`–`D_5`) if and only if it satisfies
`D_1`, `D_2`, `D_3` together with the essential/fictive rules `D_4'`, `D_4''`, `D_5'`, `D_5''`. -/
theorem isDDeductivelyClosed_iff_essDeriv [Infinite α] (S : Set (L.Equation α)) :
    IsDDeductivelyClosed S ↔
      (∀ t : L.Term α, (t, t) ∈ S) ∧
      (∀ ⦃t s : L.Term α⦄, (t, s) ∈ S → (s, t) ∈ S) ∧
      (∀ ⦃t s r : L.Term α⦄, (t, s) ∈ S → (s, r) ∈ S → (t, r) ∈ S) ∧
      (∀ ⦃t s : L.Term α⦄ (x : α) (r : L.Term α),
        (t, s) ∈ S → x ∈ sigmaEssVars S t → (indComp t (.var x) r, indComp s (.var x) r) ∈ S) ∧
      (∀ ⦃t s : L.Term α⦄ (x : α) (r : L.Term α),
        (t, s) ∈ S → x ∈ sigmaFicVars S t → (indComp t (.var x) r, s) ∈ S) ∧
      (∀ ⦃t s r : L.Term α⦄ {p : List ℕ},
        (t, s) ∈ S → subtermAt r p = some t → p ∈ sigmaEssPositions S r →
          (replaceAt r p s, r) ∈ S) ∧
      (∀ (t s r : L.Term α) {p : List ℕ},
        subtermAt r p = some t → p ∈ sigmaFicPositions S r → (replaceAt r p s, r) ∈ S) := by
  classical
  constructor
  · intro hcl
    have hcl_eq : ∀ {a b : L.Term α}, SemModels S a b → (a, b) ∈ S := by
      intro a b hsem
      have hd : DDerives S a b := dDerives_iff_semModels.mpr hsem
      clear hsem
      induction hd with
      | of_mem he => exact he
      | d1 t => exact hcl.d1 t
      | d2 _ ih => exact hcl.d2 ih
      | d3 _ _ ih₁ ih₂ => exact hcl.d3 ih₁ ih₂
      | d4 x r _ ih => exact hcl.d4 x r ih
      | d5 _ hsub ih => exact hcl.d5 ih hsub
    refine ⟨hcl.d1, hcl.d2, hcl.d3, fun {t s} x r hts _ ↦ hcl.d4 x r hts,
      fun {t s} x r hts hxfic ↦ hcl_eq (semModels_indComp_of_mem_sigmaFicVars
        (DDerives.of_mem hts).sound hxfic r),
      fun {t s r p} hts hsub _ ↦ hcl.d5 hts hsub,
      fun t s r {p} _ hpfic ↦ hcl_eq ((semModels_replaceAt_of_mem_sigmaFicPositions hpfic s).symm)⟩
  · rintro ⟨hd1, hd2, hd3, hd4', hd4'', hd5', hd5''⟩
    refine ⟨hd1, hd2, hd3, ?_, ?_⟩
    · intro t s x r hts
      by_cases hxt : x ∈ varSet t
      · by_cases hxess : x ∈ sigmaEssVars S t
        · exact hd4' x r hts hxess
        · have ht_fic : (indComp t (.var x) r, s) ∈ S := hd4'' x r hts ⟨hxt, hxess⟩
          have hst : (s, t) ∈ S := hd2 hts
          by_cases hxs : x ∈ varSet s
          · by_cases hxs_ess : x ∈ sigmaEssVars S s
            · exfalso
              have h_fic_s := mem_ficVars_of_mem_sigmaFicVars
                (DDerives.of_mem hts).sound ⟨hxt, hxess⟩ hxs
              obtain ⟨_, M, hStr, hM, hx_ess_M⟩ := hxs_ess
              exact (h_fic_s M hM).2 hx_ess_M
            · have hs_fic : (indComp s (.var x) r, t) ∈ S := hd4'' x r hst ⟨hxs, hxs_ess⟩
              exact hd3 ht_fic (hd3 hst (hd2 hs_fic))
          · have hnot_sub : (.var x : L.Term α) ∉ subterms s :=
              fun hsub ↦ hxs (var_mem_varSet_of_mem_subterms hsub)
            rw [indComp_of_not_mem_subterms hnot_sub]
            exact ht_fic
      · have hnot_subt : (.var x : L.Term α) ∉ subterms t :=
          fun hsub ↦ hxt (var_mem_varSet_of_mem_subterms hsub)
        rw [indComp_of_not_mem_subterms hnot_subt]
        by_cases hxs : x ∈ varSet s
        · have hst : (s, t) ∈ S := hd2 hts
          by_cases hxs_ess : x ∈ sigmaEssVars S s
          · exfalso
            obtain ⟨_, M, hStr, hM, _, v, b, hne⟩ := hxs_ess
            have h1 : t.realize v = s.realize v := (DDerives.of_mem hts).sound M hM v
            have h2 : t.realize (Function.update v x b) = s.realize (Function.update v x b) :=
              (DDerives.of_mem hts).sound M hM (Function.update v x b)
            have h3 : t.realize v = t.realize (Function.update v x b) :=
              realize_congr_of_eq_on_varSet t fun z hz ↦
                (Function.update_of_ne (fun hzx ↦ hxt (by subst hzx; exact hz)) b v).symm
            exact hne (h1.symm.trans (h3.trans h2))
          · exact hd2 (hd4'' x r hst ⟨hxs, hxs_ess⟩)
        · have hnot_subs : (.var x : L.Term α) ∉ subterms s :=
            fun hsub ↦ hxs (var_mem_varSet_of_mem_subterms hsub)
          rw [indComp_of_not_mem_subterms hnot_subs]
          exact hts
    · intro t s r p hts hsub
      have hp_pos : p ∈ positions r :=
        isSome_subtermAt_iff_mem_positions.mp (by rw [hsub]; rfl)
      by_cases hp_ess : p ∈ sigmaEssPositions S r
      · exact hd5' hts hsub hp_ess
      · exact hd5'' t s r hsub ⟨hp_pos, hp_ess⟩

/-- **Completeness criterion** (`main.tex:908-915`): over an infinite variable type `α`, a theory
`S` derives every identity (`∀ t s, S ⊨ t ≈ s`) if and only if every position of every term is
`S`-fictive. -/
theorem isCompleteTheory_iff_forall_sigmaFicPositions [Infinite α] (S : Set (L.Equation α)) :
    (∀ t s : L.Term α, SemModels S t s) ↔ ∀ t : L.Term α, positions t = sigmaFicPositions S t := by
  constructor
  · intro hcomp t
    ext p
    simp only [sigmaFicPositions, Set.mem_sdiff]
    exact ⟨fun hp ↦ ⟨hp, fun hp_ess ↦ by
      obtain ⟨_, v, hnotsem⟩ := mem_sigmaEssPositions_iff.mp hp_ess
      exact hnotsem (hcomp t (replaceAt t p v))⟩, fun hp ↦ hp.1⟩
  · intro hall t s
    have hnil : [] ∈ sigmaFicPositions S t := by
      rw [← hall t]; exact nil_mem_positions t
    have hrep := semModels_replaceAt_of_mem_sigmaFicPositions hnil s
    rwa [replaceAt_nil] at hrep

end EssDeriv

end Papers.arxiv_0802_2385
