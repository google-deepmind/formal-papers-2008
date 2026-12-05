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

public import Papers.arxiv_0802_2385.SigmaComposition

/-!
# $\Sigma R$-Closure, Globally Invariant Congruences, and Stable Varieties

This module formalizes Section 3 of Slavcho Shtrakov, *Essential variables and positions in terms*
(`arXiv:0802.2385v1`), on canonical first-order terms `FirstOrder.Language.Term`:

- $\Sigma R$-deductively closed sets of identities, $\Sigma R$-derivability
  $\Sigma \vdash_{\Sigma R} t \approx s$, and the $\Sigma R$-closure $\Sigma R(\Sigma)$
  (`IsSigmaRClosed`, `SigmaRDerives`, `sigmaRClosure`, Definition 3.2).
- Closure properties of $\Sigma R$ (Theorem 3.1, `\label{p-TCclosure}`: extensivity `(i)`,
  idempotence `(iii)` `ΣR(ΣR(S)) = ΣR(S)` under $D_5$-closure or stability without assuming
  `IsSigmaRClosed S`, and a counterexample `theorem3_1_ii_counterexample` to monotonicity `(ii)`
  using semigroups `SG ⊆ RB`).
- Theorem 3.3: $\Sigma R$-closed equational theories containing $D(\Sigma)$
  are $D$-deductively closed and induce fully invariant congruences
  (`isDDeductivelyClosed_of_isSigmaRClosed`, `isFullyInvariant_of_isSigmaRClosed`), whereas in
  general $\Sigma R(\Sigma)$ and $\Sigma R$-closed sets need not satisfy $D_5$ at $\Sigma$-fictive
  positions (`theorem3_3_d5_counterexample`) and $D(SG) \subsetneq \Sigma R(SG)$ for semigroups
  `SG` (`dClosure_sgAxioms_ssubset_sigmaRClosure`).
- Lemma 3.1 (`\label{l-4.1.}`, `sigmaRDerives_iff_dDerives_sigmaRClosure`), semantic
  $\Sigma R$-models and consequence (`IsSigmaRModel`, `SemModelsSigmaR`, together with the
  counterexample `theorem3_2_verbatim_counterexample` to `SemModelsSigmaRVerbatim`), Completeness
  of $\Sigma R$-equational logic via the quotient term algebra (Theorem 3.2,
  `semModelsSigmaR_iff_sigmaRDerives`), and Lemma 3.2 (`\label{l-4.2.}`,
  `semModelsSigmaR_iff_semModels_sigmaRClosure`).

## Main declarations

- `IsSigmaRClosed`, `SigmaRDerives`, `sigmaRClosure`: Definition 3.2.
- `subset_sigmaRClosure`, `sigmaRClosure_eq_self_of_isSigmaRClosed`,
  `isSigmaRClosed_sigmaRClosure`, `sigmaRClosure_sigmaRClosure`,
  `sigmaRClosure_sigmaRClosure_of_semModels`:
  Theorem 3.1 `(i)`, `(iii)`.
- `isDDeductivelyClosed_of_isSigmaRClosed`, `isFullyInvariant_of_isSigmaRClosed`,
  `theorem3_3_d5_counterexample`: Theorem 3.3.
- `sigmaRDerives_iff_dDerives_sigmaRClosure`: Lemma 3.1.
- `AlgModelsSigmaRVerbatim`, `SemModelsSigmaRVerbatim`, `IsSigmaRModel`, `SemModelsSigmaR`,
  `SigmaRDerives.sound`, `sigmaRClosureCongruence`, `semModelsSigmaR_iff_sigmaRDerives`,
  `semModelsSigmaR_d5Counter_not_sigmaRDerives`: Theorem 3.2.
- `semModelsSigmaR_iff_semModels_sigmaRClosure`: Lemma 3.2.

## Formalization notes

- Theorem 3.1 `(ii)` (`\label{p-TCclosure}`, `main.tex:1004-1005`): monotonicity
  $\Sigma_1 \subseteq \Sigma_2 \Rightarrow \Sigma_1 R(\Sigma_1) \subseteq \Sigma_2 R(\Sigma_2)$
  fails because enlarging $\Sigma$ shrinks $SEss(t, \Sigma)$ (`theorem3_1_ii_counterexample`,
  with $\Sigma_1 = SG \subseteq \Sigma_2 = RB$).
- Theorem 3.2 & Lemma 3.2 (`\label{t-TCcompleteness}`,
  `main.tex:978-981, 1018-1085, 1144-1150`): the literal formula for
  $\mathcal{A} \models_{\Sigma R} t \approx s$ quantifies only over
  $r \in SEss(t, \Sigma) \cap SEss(s, \Sigma)$ without requiring $\mathcal{A} \models t \approx s$,
  so for $\Sigma = \{f(x_1, x_1) \approx f(x_2, x_2)\}$ the intersection is empty and every algebra
  satisfies $\mathcal{A} \models_{\Sigma R} \Sigma$ vacuously, falsifying soundness on the
  two-element left-zero band (`theorem3_2_verbatim_counterexample`). Defining $\Sigma R$-models
  `IsSigmaRModel S M` directly via `SatisfiesEquation M` (`M ⊨ S` with `Id(M)` closed under
  $\Sigma R_1$ relative to `S`) restores unconditional soundness (`SigmaRDerives.sound`) and
  quotient-term-algebra completeness (`semModelsSigmaR_iff_sigmaRDerives`), from which Lemma 3.2
  (`semModelsSigmaR_iff_semModels_sigmaRClosure`) follows via Lemma 3.1.
- Theorem 3.1 `(iii)`, Theorem 3.3, Lemma 3.1, and Theorem 3.2 (`\label{p-TCclosure}`,
  `main.tex:1007-1112`):
  deriving $D_5$ at $\Sigma$-fictive positions $p \notin PEss(r, \Sigma)$ requires $D_5$-closure
  at fictive positions (`isDDeductivelyClosed_of_isSigmaRClosed`, `theorem3_3_d5_counterexample`,
  `semModelsSigmaR_d5Counter_not_sigmaRDerives`). Under $D_5$-closure of $\Sigma R(\Sigma)$ (or
  whenever $\Sigma R(\Sigma) \subseteq D(\Sigma)$), $\Sigma R(\Sigma R(\Sigma)) = \Sigma R(\Sigma)$
  holds without assuming `IsSigmaRClosed` (`sigmaRClosure_sigmaRClosure`,
  `sigmaRClosure_sigmaRClosure_of_semModels`).
-/

@[expose] public section

universe u v u' w

open FirstOrder FirstOrder.Language

namespace Papers.arxiv_0802_2385

/-! ### $\Sigma R$-Closure, Completeness, and Theorem 3.3 (Definition 3.2, Theorems 3.1–3.3) -/

section SigmaRClosure

variable {L : Language.{u, v}} {α : Type u'}

/-- **Definition 3.2** (`\label{d-TSR}`, `main.tex:932-957`): a set `S` of identities is
*$\Sigma R$-deductively closed* if it satisfies rules `D_1`–`D_4` and `ΣR_1`. -/
structure IsSigmaRClosed (S : Set (L.Equation α)) : Prop where
  /-- `D_1` (reflexivity). -/
  d1 : ∀ t : L.Term α, (t, t) ∈ S
  /-- `D_2` (symmetry). -/
  d2 : ∀ {t s : L.Term α}, (t, s) ∈ S → (s, t) ∈ S
  /-- `D_3` (transitivity). -/
  d3 : ∀ {t s r : L.Term α}, (t, s) ∈ S → (s, r) ∈ S → (t, r) ∈ S
  /-- `D_4` (variable inductive substitution). -/
  d4 : ∀ {t s : L.Term α}, (t, s) ∈ S → ∀ (x : α) (r : L.Term α),
    (indComp t (.var x) r, indComp s (.var x) r) ∈ S
  /-- `ΣR_1` ($\Sigma$-replacement at $\Sigma$-essential subterms). -/
  sigmaR1 : ∀ {t s r v u w : L.Term α},
    (t, s) ∈ S → (r, v) ∈ S → (u, w) ∈ S →
    r ∈ sigmaEssSubterms S t → v ∈ sigmaEssSubterms S s →
    (sigmaComp S t r u, sigmaComp S s v w) ∈ S

/-- Syntactic $\Sigma R$-derivability `S ⊢_{ΣR} t ≈ s` (`main.tex:964-973`): `t ≈ s` is derivable
from `S` using rules `D_1`, `D_2`, `D_3`, `D_4`, and `ΣR_1`. -/
inductive SigmaRDerives (S : Set (L.Equation α)) : L.Term α → L.Term α → Prop
  | mem {t s : L.Term α} (h : (t, s) ∈ S) : SigmaRDerives S t s
  | d1 (t : L.Term α) : SigmaRDerives S t t
  | d2 {t s : L.Term α} (h : SigmaRDerives S t s) : SigmaRDerives S s t
  | d3 {t s r : L.Term α} (h₁ : SigmaRDerives S t s) (h₂ : SigmaRDerives S s r) :
      SigmaRDerives S t r
  | d4 {t s : L.Term α} (h : SigmaRDerives S t s) (x : α) (r : L.Term α) :
      SigmaRDerives S (indComp t (.var x) r) (indComp s (.var x) r)
  | sigmaR1 {t s r v u w : L.Term α}
      (hts : SigmaRDerives S t s) (hrv : SigmaRDerives S r v) (huw : SigmaRDerives S u w)
      (hr : r ∈ sigmaEssSubterms S t) (hv : v ∈ sigmaEssSubterms S s) :
      SigmaRDerives S (sigmaComp S t r u) (sigmaComp S s v w)

/-- The $\Sigma R$-closure `ΣR(S)` of a set of identities `S` (`main.tex:959-961`). -/
def sigmaRClosure (S : Set (L.Equation α)) : Set (L.Equation α) :=
  {e | SigmaRDerives S e.1 e.2}

/-- **Theorem 3.1 (i)** (`\label{p-TCclosure}`, `main.tex:1002`): `S ⊆ ΣR(S)`. -/
theorem subset_sigmaRClosure (S : Set (L.Equation α)) : S ⊆ sigmaRClosure S :=
  fun _ he ↦ SigmaRDerives.mem he

/-- **Theorem 3.1 (iii)** (`\label{p-TCclosure}`, `main.tex:1007`): every $\Sigma R$-deductively
closed set `S` satisfies `ΣR(S) = S`. -/
theorem sigmaRClosure_eq_self_of_isSigmaRClosed {S : Set (L.Equation α)}
    (hS : IsSigmaRClosed S) : sigmaRClosure S = S := by
  ext ⟨t, s⟩
  change SigmaRDerives S t s ↔ (t, s) ∈ S
  refine ⟨fun h ↦ ?_, fun h ↦ SigmaRDerives.mem h⟩
  induction h with
  | mem h => exact h
  | d1 t => exact hS.d1 t
  | d2 _ ih => exact hS.d2 ih
  | d3 _ _ ih₁ ih₂ => exact hS.d3 ih₁ ih₂
  | d4 _ x r ih => exact hS.d4 ih x r
  | sigmaR1 _ _ _ hr hv ihts ihrv ihuw => exact hS.sigmaR1 ihts ihrv ihuw hr hv

private lemma punctureAt_replaceAt_self (r z : L.Term α) (p : List ℕ) :
    punctureAt (replaceAt r p z) p = punctureAt r p := by
  induction r generalizing p with
  | var x =>
    cases p with
    | nil => simp [punctureAt_def, replaceAt_nil]
    | cons _ _ => rfl
  | func f ts ih =>
    cases p with
    | nil => simp [punctureAt_def, replaceAt_nil]
    | cons k q =>
      rw [replaceAt_func_cons_def]
      split_ifs with hk
      · simp only [punctureAt_def, Term.relabel]
        rw [replaceAt_func_cons_def, replaceAt_func_cons_def,
          dite_eq_left hk, dite_eq_left hk]
        simp only [Term.func.injEq, heq_eq_eq, true_and]
        funext i
        by_cases hi : i = childIndex k hk
        · subst hi
          simp only [Function.update_self]
          exact ih (childIndex k hk) q
        · simp [Function.update_of_ne hi]
      · rfl

private lemma positions_replaceAt_self {r z : L.Term α} {p : List ℕ} (hp : p ∈ positions r) :
    p ∈ positions (replaceAt r p z) := by
  induction r generalizing p with
  | var x =>
    rw [mem_positions_var] at hp; subst hp; exact nil_mem_positions _
  | func f ts ih =>
    rw [mem_positions_func] at hp
    rcases hp with rfl | ⟨i, q, hq, rfl⟩
    · exact nil_mem_positions _
    · rw [replaceAt_func_cons, mem_positions_func]
      exact Or.inr ⟨i, q, by rw [Function.update_self]; exact ih i hq, rfl⟩

private lemma notMem_varSet_subtermAt {u w : L.Term α} {y : α} (hy : y ∉ varSet u)
    {p : List ℕ} (hsub : subtermAt u p = some w) : y ∉ varSet w := by
  induction u generalizing p with
  | var x =>
    cases p with
    | nil => simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub; exact hy
    | cons _ _ => simp at hsub
  | func f ts ih =>
    cases p with
    | nil => simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub; exact hy
    | cons k q =>
      rw [subtermAt_func_cons_def] at hsub
      split_ifs at hsub with hk
      exact ih (childIndex k hk) (fun h ↦ hy ((mem_varSet_func f ts).mpr ⟨_, h⟩)) hsub

private lemma notMem_varSet_subtermAt_replaceAt_var_of_not_prefix {r : L.Term α} {y : α}
    (hyr : y ∉ varSet r) {p q : List ℕ} (hnp : ¬ q <+: p) {w : L.Term α}
    (hsub : subtermAt (replaceAt r p (.var y)) q = some w) : y ∉ varSet w := by
  induction r generalizing p q with
  | var x =>
    cases p with
    | nil =>
      cases q with
      | nil => exact absurd List.nil_prefix hnp
      | cons _ _ => simp [replaceAt_nil] at hsub
    | cons _ _ =>
      rw [replaceAt_var_cons] at hsub
      exact notMem_varSet_subtermAt hyr hsub
  | func f ts ih =>
    cases p with
    | nil =>
      cases q with
      | nil => exact absurd List.nil_prefix hnp
      | cons _ _ => simp [replaceAt_nil] at hsub
    | cons kp p' =>
      cases q with
      | nil => exact absurd List.nil_prefix hnp
      | cons kq q' =>
        rw [replaceAt_func_cons_def] at hsub
        split_ifs at hsub with hk
        · rw [subtermAt_func_cons_def] at hsub
          split_ifs at hsub with hkq
          · by_cases hi : childIndex kq hkq = childIndex kp hk
            · rw [hi, Function.update_self] at hsub
              have hnp' : ¬ q' <+: p' := by
                intro hpref
                apply hnp
                have hkeq : kq = kp := by
                  have hval := congrArg Fin.val hi
                  simp only [childIndex_def] at hval
                  omega
                subst hkeq
                exact List.cons_prefix_cons.mpr ⟨rfl, hpref⟩
              exact ih (childIndex kp hk)
                (fun h ↦ hyr ((mem_varSet_func f ts).mpr ⟨_, h⟩)) hnp' hsub
            · rw [Function.update_of_ne hi] at hsub
              exact notMem_varSet_subtermAt
                (fun h ↦ hyr ((mem_varSet_func f ts).mpr ⟨_, h⟩)) hsub
        · exact notMem_varSet_subtermAt hyr hsub

private lemma replaceAt_replaceAt_self (r z w : L.Term α) (p : List ℕ) :
    replaceAt (replaceAt r p z) p w = replaceAt r p w := by
  induction r generalizing p with
  | var x =>
    cases p <;> simp [replaceAt_nil, replaceAt_var_cons]
  | func f ts ih =>
    cases p with
    | nil => simp [replaceAt_nil]
    | cons k q =>
      rw [replaceAt_func_cons_def]
      split_ifs with hk
      · rw [replaceAt_func_cons_def, replaceAt_func_cons_def, dite_eq_left hk, dite_eq_left hk]
        simp only [Function.update_self, Function.update_idem, ih]
      · rw [replaceAt_func_cons_def, dite_eq_right (fun h ↦ absurd h hk)]

private lemma replaceAt_replaceAt_prefix_eq (r z w : L.Term α) (q c : List ℕ) :
    replaceAt (replaceAt r (q ++ c) z) q w = replaceAt r q w := by
  induction r generalizing q with
  | var x =>
    cases q <;> simp [replaceAt_nil, replaceAt_var_cons]
  | func f ts ih =>
    cases q with
    | nil => simp [replaceAt_nil]
    | cons k q' =>
      rw [List.cons_append, replaceAt_func_cons_def, replaceAt_func_cons_def]
      split_ifs with hk
      · rw [replaceAt_func_cons_def, dite_eq_left hk]
        simp only [Function.update_self, Function.update_idem, ih]
      · rw [replaceAt_func_cons_def, dite_eq_right (fun h ↦ absurd h hk)]

private lemma replaceAt_prefix_subst_singleSubst {r : L.Term α} {y : α} (hyr : y ∉ varSet r)
    {q : List ℕ} (hq : q ∈ positions r) (w : L.Term α) :
    (replaceAt r q (.var y)).subst (singleSubst y w) = replaceAt r q w := by
  have hclean : ∀ z : L.Term α, y ∉ varSet z → z.subst (singleSubst y w) = z := by
    intro z hyz
    have hvar : ∀ u : L.Term α, u.subst Term.var = u := fun u ↦ by
      induction u <;> simp [Term.subst, *]
    conv_rhs => rw [← hvar z]
    exact subst_congr_of_eq_on_varSet z fun x hx ↦
      singleSubst_of_ne (fun hxy ↦ hyz (by subst hxy; exact hx)) w
  induction r generalizing q with
  | var x =>
    rw [mem_positions_var] at hq; subst hq
    simp [replaceAt_nil, Term.subst, singleSubst_self]
  | func f ts ih =>
    rw [mem_positions_func] at hq
    rcases hq with rfl | ⟨i, q', hq', rfl⟩
    · simp [replaceAt_nil, Term.subst, singleSubst_self]
    · simp only [replaceAt_func_cons, Term.subst, Term.func.injEq, heq_eq_eq, true_and]
      funext j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self, Function.update_self]
        exact ih j (fun h ↦ hyr ((mem_varSet_func f ts).mpr ⟨j, h⟩)) hq'
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact hclean (ts j) (fun h ↦ hyr ((mem_varSet_func f ts).mpr ⟨j, h⟩))

private lemma replaceAt_subtermAt_eq_self {u v : L.Term α} {q : List ℕ}
    (hsub : subtermAt u q = some v) : replaceAt u q v = u := by
  induction u generalizing q with
  | var x =>
    cases q with
    | nil => simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub; rfl
    | cons _ _ => simp at hsub
  | func f ts ih =>
    cases q with
    | nil => simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub; rfl
    | cons k q' =>
      rw [subtermAt_func_cons_def] at hsub
      split_ifs at hsub with hk
      rw [replaceAt_func_cons_def, dite_eq_left hk]
      simp only [Term.func.injEq, heq_eq_eq, true_and]
      funext i
      by_cases hi : i = childIndex k hk
      · subst hi; rw [Function.update_self]; exact ih (childIndex k hk) hsub
      · rw [Function.update_of_ne hi]

/-- **Theorem 3.3 (`D_5` closure of $\Sigma R$-closed theories)** (`\label{t-TCclosure}`,
`main.tex:1087-1112`): over an infinite variable type `α`, every $\Sigma R$-deductively closed
set `S` containing `dClosure S` is $D$-deductively closed (`IsDDeductivelyClosed S`). -/
theorem isDDeductivelyClosed_of_isSigmaRClosed [Infinite α] {S : Set (L.Equation α)}
    (hS : IsSigmaRClosed S) (hD : dClosure S ⊆ S) : IsDDeductivelyClosed S where
  d1 := hS.d1
  d2 _ _ h := hS.d2 h
  d3 _ _ _ h₁ h₂ := hS.d3 h₁ h₂
  d4 _ _ x r h := hS.d4 h x r
  d5 {t s r p} hts hsub := by
    have hp : p ∈ positions r :=
      isSome_subtermAt_iff_mem_positions.mp (by rw [hsub]; rfl)
    suffices hstep_ts : (replaceAt r p t, replaceAt r p s) ∈ S by
      rw [replaceAt_subtermAt_eq_self hsub] at hstep_ts
      exact hS.d2 hstep_ts
    by_cases hp_ess : p ∈ sigmaEssPositions S r
    · classical
      obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset r.varFinset
      have hyr : y ∉ varSet r := fun h ↦ hy (mem_varSet_iff_mem_varFinset.mp h)
      let u := replaceAt r p (.var y)
      have hp_pos_u : p ∈ positions u := positions_replaceAt_self hp
      have hp_ess_u : p ∈ sigmaEssPositions S u := by
        obtain ⟨_, M, hStr, hM, hess⟩ := hp_ess
        refine ⟨hp_pos_u, M, hStr, hM, hp_pos_u, ?_⟩
        rw [punctureAt_replaceAt_self]
        exact hess.2
      have hy_sub_u : (.var y : L.Term α) ∈ sigmaEssSubterms S u :=
        ⟨p, hp_ess_u, subtermAt_replaceAt_self hp⟩
      obtain ⟨_, v_wit, hnotsem_u⟩ := mem_sigmaEssPositions_iff.mp hp_ess_u
      have hex_sep : ∃ (M₀ : Type (max u u')) (_ : L.Structure M₀),
          (∀ e ∈ S, SatisfiesEquation M₀ e.1 e.2) ∧ ∃ (val₀ : α → M₀) (b₀ : M₀),
            b₀ ≠ val₀ y := by
        by_contra hall
        push Not at hall
        apply hnotsem_u
        intro M _ hM val
        have hb_eq : v_wit.realize val = val y := hall M _ hM val (v_wit.realize val)
        have h1 : (replaceAt u p v_wit).realize val =
            (punctureAt u p).realize (elimVal (v_wit.realize val) val) :=
          (realize_punctureAt_eq_realize_replaceAt u p v_wit val).symm
        have h2 : u.realize val = (punctureAt u p).realize (elimVal (val y) val) := by
          have hu_eq : u = replaceAt u p (.var y) := by
            dsimp only [u]; exact (replaceAt_replaceAt_self r (.var y) (.var y) p).symm
          conv_lhs => rw [hu_eq]
          rw [← realize_punctureAt_eq_realize_replaceAt u p (.var y) val, Term.realize_var]
        rw [h1, h2, hb_eq]
      obtain ⟨M₀, _, hM₀, val₀, b₀, h_ne_two⟩ := hex_sep
      have h_pref_of_sig : ∀ q ∈ sigmaPositions S u (.var y), q <+: p := by
        rintro q ⟨_, w, hsub_q, hyw⟩
        by_contra hnp
        have hyw_not : y ∉ varSet w :=
          notMem_varSet_subtermAt_replaceAt_var_of_not_prefix hyr hnp hsub_q
        have h1 := hyw M₀ hM₀ (Function.update val₀ y b₀)
        have h2 := hyw M₀ hM₀ val₀
        have hw_eq : w.realize (Function.update val₀ y b₀) = w.realize val₀ :=
          realize_congr_of_eq_on_varSet w fun x hx ↦
            Function.update_of_ne (fun hxy ↦ hyw_not (by subst hxy; exact hx)) _ _
        simp only [Term.realize_var, Function.update_self] at h1 h2
        exact h_ne_two (h1.trans (hw_eq.trans h2.symm))
      have hp_sig_u : p ∈ sigmaPositions S u (.var y) :=
        ⟨hp_pos_u, .var y, subtermAt_replaceAt_self hp, SemModels.refl S _⟩
      have hex : ∃ n, ∃ q ∈ sigmaPositions S u (.var y), q.length = n :=
        ⟨p.length, p, hp_sig_u, rfl⟩
      let n₀ := Nat.find hex
      obtain ⟨q₀, hq₀_sig, hq₀_len⟩ := Nat.find_spec hex
      have hq₀_min : q₀ ∈ minSigmaPositions S u (.var y) := by
        refine ⟨hq₀_sig, fun q' hq' ⟨hpref, hne⟩ ↦ ?_⟩
        have hlt : q'.length < n₀ := by
          dsimp only [n₀]
          rw [← hq₀_len]
          exact Nat.lt_of_le_of_ne (List.IsPrefix.length_le hpref)
            fun hlen ↦ hne (List.IsPrefix.eq_of_length hpref hlen)
        exact Nat.find_min hex hlt ⟨q', hq', rfl⟩
      have hsub_single : (minSigmaPositions S u (.var y)).Subsingleton := by
        intro q₁ hq₁ q₂ hq₂
        have hp₁ : q₁ <+: p := h_pref_of_sig q₁ hq₁.1
        have hp₂ : q₂ <+: p := h_pref_of_sig q₂ hq₂.1
        rcases List.prefix_or_prefix_of_prefix hp₁ hp₂ with h12 | h21
        · by_contra hne
          exact hq₂.2 q₁ hq₁.1 ⟨h12, hne⟩
        · by_contra hne
          exact hq₁.2 q₂ hq₂.1 ⟨h21, Ne.symm hne⟩
      have heq_q0 : ∀ q, q ∈ ([q₀] : List (List ℕ)) ↔ q ∈ minSigmaPositions S u (.var y) := by
        intro q
        simp only [List.mem_singleton]
        exact ⟨fun hq ↦ hq ▸ hq₀_min, fun hq ↦ hsub_single hq hq₀_min⟩
      have hcomp_eq : ∀ w : L.Term α, sigmaComp S u (.var y) w = replaceAt u q₀ w := by
        intro w
        rw [sigmaComp_eq_replaceAtList S u (.var y) w [q₀] (List.nodup_singleton q₀) heq_q0,
          replaceAtList_cons, replaceAtList_nil]
      have hstep := hS.sigmaR1 (hS.d1 u) (hS.d1 (.var y)) hts hy_sub_u hy_sub_u
      rw [hcomp_eq t, hcomp_eq s] at hstep
      have hq0_pref : q₀ <+: p := h_pref_of_sig q₀ hq₀_sig
      obtain ⟨c, rfl⟩ := hq0_pref
      have hq0_pos_r : q₀ ∈ positions r := by
        rw [← isSome_subtermAt_iff_mem_positions] at hp ⊢
        rw [subtermAt_append] at hp
        cases hq : subtermAt r q₀ with
        | none => rw [hq] at hp; simp at hp
        | some _ => rfl
      have hself_u : SemModels S (replaceAt u q₀ (.var y)) u := by
        rw [← hcomp_eq (.var y)]
        exact sigmaComp_self_semModels S u (.var y)
      have hbridge : ∀ w : L.Term α,
          (replaceAt u q₀ w, replaceAt r (q₀ ++ c) w) ∈ S := by
        intro w
        have hsem_w : SemModels S (replaceAt u q₀ w) (replaceAt r (q₀ ++ c) w) := by
          have hsub_w := hself_u.subst (singleSubst y w)
          have h1 : replaceAt u q₀ (.var y) = replaceAt r q₀ (.var y) :=
            replaceAt_replaceAt_prefix_eq r (.var y) (.var y) q₀ c
          rw [h1, replaceAt_prefix_subst_singleSubst hyr hq0_pos_r w] at hsub_w
          have h2 : u.subst (singleSubst y w) = replaceAt r (q₀ ++ c) w :=
            replaceAt_prefix_subst_singleSubst hyr hp w
          rw [h2] at hsub_w
          have h3 : replaceAt u q₀ w = replaceAt r q₀ w :=
            replaceAt_replaceAt_prefix_eq r (.var y) w q₀ c
          rwa [← h3] at hsub_w
        exact hD ((dDerives_iff_semModels).mpr hsem_w)
      exact hS.d3 (hS.d2 (hbridge t)) (hS.d3 hstep (hbridge s))
    · exact hD ((dDerives_iff_semModels).mpr
        ((semModels_replaceAt_of_mem_sigmaFicPositions ⟨hp, hp_ess⟩ t).symm.trans
          (semModels_replaceAt_of_mem_sigmaFicPositions ⟨hp, hp_ess⟩ s)))

/-- **Theorem 3.3 (congruence part)** (`\label{t-TCclosure}`, `main.tex:1087-1090`): over an
infinite variable type `α`, any $\Sigma R$-deductively closed set `S` containing `dClosure S`
induces a fully invariant congruence on `L.Term α`. -/
theorem isFullyInvariant_of_isSigmaRClosed [Infinite α] {S : Set (L.Equation α)}
    (hS : IsSigmaRClosed S) (hD : dClosure S ⊆ S) :
    ∃ c : L.Congruence (L.Term α), c.IsFullyInvariant ∧ ∀ t s, (t, s) ∈ S ↔ c t s :=
  (isDDeductivelyClosed_iff_isFullyInvariant S).mp (isDDeductivelyClosed_of_isSigmaRClosed hS hD)

section D5Counterexample

/-- Signature with one unary symbol (`n = 1`) and one binary symbol (`n = 2`). -/
abbrev d5CounterLang : Language.{0, 0} where
  Functions
    | 1 => Unit
    | 2 => Unit
    | _ => Empty
  Relations _ := Empty

/-- Unary function application `g(a)` in `d5CounterLang`. -/
def d5G (a : d5CounterLang.Term ℕ) : d5CounterLang.Term ℕ :=
  .func (l := 1) () ![a]

/-- Binary function application `f(a, b)` in `d5CounterLang`. -/
def d5F (a b : d5CounterLang.Term ℕ) : d5CounterLang.Term ℕ :=
  .func (l := 2) () ![a, b]

/-- Two-axiom system `{f(x₁, x₂) ≈ x₁, g(f(x₁, x₂)) ≈ g(x₂)}` in `d5CounterLang`. -/
abbrev d5CounterAxioms : Set (d5CounterLang.Equation ℕ) :=
  {(d5F (.var 1) (.var 2), .var 1),
   (d5G (d5F (.var 1) (.var 2)), d5G (.var 2))}

private def d5StripPair : d5CounterLang.Term ℕ → d5CounterLang.Term ℕ × d5CounterLang.Term ℕ
  | .var x => (.var x, .var x)
  | @Term.func _ _ 1 _ ts =>
    let p := d5StripPair (ts 0)
    (d5G p.2, d5G p.2)
  | @Term.func _ _ 2 _ ts =>
    ((d5StripPair (ts 0)).1, (d5StripPair (ts 1)).2)
  | @Term.func _ _ (_ + 3) f _ => Empty.elim f

private def d5StripAll (t : d5CounterLang.Term ℕ) : d5CounterLang.Term ℕ :=
  (d5StripPair t).1

private def d5StripRight (t : d5CounterLang.Term ℕ) : d5CounterLang.Term ℕ :=
  (d5StripPair t).2

private lemma d5StripRight_var (x : ℕ) : d5StripRight (.var x) = .var x := rfl

private lemma d5StripAll_d5G (a : d5CounterLang.Term ℕ) :
    d5StripAll (d5G a) = d5G (d5StripRight a) := by
  simp [d5StripAll, d5StripRight, d5StripPair, d5G]

private lemma d5StripRight_d5G (a : d5CounterLang.Term ℕ) :
    d5StripRight (d5G a) = d5G (d5StripRight a) := by
  simp [d5StripRight, d5StripPair, d5G]

private lemma d5StripAll_d5F (a b : d5CounterLang.Term ℕ) :
    d5StripAll (d5F a b) = d5StripAll a := by
  simp [d5StripAll, d5StripPair, d5F]

private lemma d5StripRight_d5F (a b : d5CounterLang.Term ℕ) :
    d5StripRight (d5F a b) = d5StripRight b := by
  simp [d5StripRight, d5StripPair, d5F]

private lemma fin1_eq_vec {β : Type*} (g : Fin 1 → β) : g = ![g 0] := by
  ext i; fin_cases i; rfl

private lemma fin2_eq_vec {β : Type*} (g : Fin 2 → β) : g = ![g 0, g 1] := by
  ext i; fin_cases i <;> rfl

private lemma d5G_subst (a : d5CounterLang.Term ℕ) (σ : ℕ → d5CounterLang.Term ℕ) :
    (d5G a).subst σ = d5G (a.subst σ) := by
  simp only [d5G, Term.subst, Term.func.injEq, heq_eq_eq, true_and]
  ext i; fin_cases i; rfl

private lemma d5F_subst (a b : d5CounterLang.Term ℕ) (σ : ℕ → d5CounterLang.Term ℕ) :
    (d5F a b).subst σ = d5F (a.subst σ) (b.subst σ) := by
  simp only [d5F, Term.subst, Term.func.injEq, heq_eq_eq, true_and]
  ext i; fin_cases i <;> rfl

private lemma d5Func1_eq (f : d5CounterLang.Functions 1) (ts : Fin 1 → d5CounterLang.Term ℕ) :
    Term.func f ts = d5G (ts 0) := by
  have hf : f = () := rfl
  subst hf
  simp only [d5G, Term.func.injEq, heq_eq_eq, true_and]
  ext i; fin_cases i; rfl

private lemma d5Func2_eq (f : d5CounterLang.Functions 2) (ts : Fin 2 → d5CounterLang.Term ℕ) :
    Term.func f ts = d5F (ts 0) (ts 1) := by
  have hf : f = () := rfl
  subst hf
  simp only [d5F, Term.func.injEq, heq_eq_eq, true_and]
  ext i; fin_cases i <;> rfl

private lemma d5StripPair_subst (t : d5CounterLang.Term ℕ) (σ : ℕ → d5CounterLang.Term ℕ) :
    d5StripAll (t.subst σ) = d5StripAll ((d5StripAll t).subst σ) ∧
    d5StripRight (t.subst σ) = d5StripRight ((d5StripRight t).subst σ) := by
  induction t with
  | var x => exact ⟨rfl, rfl⟩
  | @func n f ts ih =>
    match n with
    | 0 => exact Empty.elim f
    | 1 =>
      rw [d5Func1_eq f ts, d5G_subst, d5StripAll_d5G, d5StripRight_d5G,
        d5StripAll_d5G, d5StripRight_d5G, (ih 0).2]
      exact ⟨rfl, rfl⟩
    | 2 =>
      rw [d5Func2_eq f ts, d5F_subst, d5StripAll_d5F, d5StripRight_d5F,
        d5StripAll_d5F, d5StripRight_d5F]
      exact ⟨(ih 0).1, (ih 1).2⟩
    | _ + 3 => exact Empty.elim f

private lemma d5G_realize {M : Type} [hStr : d5CounterLang.Structure M]
    (a : d5CounterLang.Term ℕ) (val : ℕ → M) :
    (d5G a).realize val = hStr.funMap (n := 1) () ![a.realize val] := by
  simp only [d5G, Term.realize_func]
  exact congrArg (hStr.funMap (n := 1) ()) (by ext i; fin_cases i; rfl)

private lemma d5F_realize {M : Type} [hStr : d5CounterLang.Structure M]
    (a b : d5CounterLang.Term ℕ) (val : ℕ → M) :
    (d5F a b).realize val = hStr.funMap (n := 2) () ![a.realize val, b.realize val] := by
  simp only [d5F, Term.realize_func]
  exact congrArg (hStr.funMap (n := 2) ()) (by ext i; fin_cases i <;> rfl)

private lemma d5G_inj {a b : d5CounterLang.Term ℕ} (h : d5G a = d5G b) : a = b := by
  have h1 : (match d5G a with | @Term.func _ _ 1 _ ts => ts 0 | _ => a) =
      (match d5G b with | @Term.func _ _ 1 _ ts => ts 0 | _ => a) :=
    congrArg (fun t : d5CounterLang.Term ℕ ↦
      match t with
      | @Term.func _ _ 1 _ ts => ts 0
      | _ => a) h
  exact h1

private lemma d5Counter_hf_left {M : Type} [hStr : d5CounterLang.Structure M]
    (hM : ∀ e ∈ d5CounterAxioms, SatisfiesEquation M e.1 e.2) (x₁ x₂ : M) :
    hStr.funMap (n := 2) () ![x₁, x₂] = x₁ := by
  have hax1 : SatisfiesEquation M (d5F (.var 1) (.var 2)) (.var 1) :=
    hM _ (Set.mem_insert _ _)
  let v : ℕ → M := fun k ↦ if k = 1 then x₁ else x₂
  have h1v := hax1 v
  rw [d5F_realize] at h1v
  simpa [v] using h1v

private lemma d5Counter_hg_const {M : Type} [hStr : d5CounterLang.Structure M]
    (hM : ∀ e ∈ d5CounterAxioms, SatisfiesEquation M e.1 e.2) (x₁ x₂ : M) :
    hStr.funMap (n := 1) () ![x₁] = hStr.funMap (n := 1) () ![x₂] := by
  have hax2 : SatisfiesEquation M (d5G (d5F (.var 1) (.var 2))) (d5G (.var 2)) :=
    hM _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let v : ℕ → M := fun k ↦ if k = 1 then x₁ else x₂
  have h2v := hax2 v
  rw [d5G_realize, d5F_realize, d5G_realize, d5Counter_hf_left hM] at h2v
  simpa [v] using h2v

private lemma d5Counter_hg_fun {M : Type} [hStr : d5CounterLang.Structure M]
    (hM : ∀ e ∈ d5CounterAxioms, SatisfiesEquation M e.1 e.2) (g₁ g₂ : Fin 1 → M) :
    hStr.funMap (n := 1) () g₁ = hStr.funMap (n := 1) () g₂ := by
  rw [fin1_eq_vec g₁, fin1_eq_vec g₂]
  exact d5Counter_hg_const hM (g₁ 0) (g₂ 0)

private lemma d5Counter_hf_fun {M : Type} [hStr : d5CounterLang.Structure M]
    (hM : ∀ e ∈ d5CounterAxioms, SatisfiesEquation M e.1 e.2) (g : Fin 2 → M) :
    hStr.funMap (n := 2) () g = g 0 := by
  rw [fin2_eq_vec g]
  exact d5Counter_hf_left hM (g 0) (g 1)

private lemma notMem_varSet_relabel_some (t : d5CounterLang.Term ℕ) :
    none ∉ varSet (t.relabel Option.some) := by
  induction t with
  | var x => simp [Term.relabel]
  | func f ts ih =>
    simp only [Term.relabel, mem_varSet_func, not_exists]
    exact ih

private lemma d5Counter_sigmaEssPositions_spec (t : d5CounterLang.Term ℕ) :
    ∀ p ∈ sigmaEssPositions d5CounterAxioms t,
      (∀ k ∈ p, k = 1) ∧ ∀ q, q <+: p → q ≠ p → ∃ a b, subtermAt t q = some (d5F a b) := by
  induction t with
  | var x =>
    intro p hp
    have hp_pos : p = [] := Set.mem_singleton_iff.mp hp.1
    subst hp_pos
    exact ⟨by simp, fun q hq hne' ↦ absurd (List.IsPrefix.eq_of_length hq
      (Nat.le_antisymm (List.IsPrefix.length_le hq) (by simp))) hne'⟩
  | @func n f ts ih =>
    intro p hp
    cases p with
    | nil =>
      exact ⟨by simp, fun q hq hne' ↦ absurd (List.IsPrefix.eq_of_length hq
        (Nat.le_antisymm (List.IsPrefix.length_le hq) (by simp))) hne'⟩
    | cons k p' =>
      obtain ⟨hp_pos, M, hStr, hM, _, hnone, val, b, hne⟩ := hp
      rw [punctureAt_def, Term.relabel, replaceAt_func_cons_def] at hne
      split_ifs at hne with hk
      · match n with
        | 0 => exact Empty.elim f
        | 1 =>
          exfalso; apply hne
          have hf : f = () := rfl
          subst hf
          simp only [Term.realize_func]
          exact d5Counter_hg_fun hM _ _
        | 2 =>
          have hf : f = () := rfl
          subst hf
          by_cases h0 : childIndex k hk = 0
          · have hk1 : k = 1 := by
              have hval : (childIndex k hk).1 = k - 1 := rfl
              rw [h0] at hval
              have hkpos : 1 ≤ k := hk.1
              omega
            subst hk1
            have hp'_pos : p' ∈ positions (ts 0) := by
              simpa using hp_pos
            have hidx0 : childIndex 1 hk = 0 := h0
            have hp'_none : none ∈ varSet (punctureAt (ts 0) p') := by
              rw [punctureAt_def, Term.relabel, replaceAt_func_cons_def] at hnone
              split_ifs at hnone
              rw [hidx0, mem_varSet_func] at hnone
              obtain ⟨i, hi⟩ := hnone
              by_cases hi0 : i = 0
              · subst hi0; rw [Function.update_self] at hi; exact hi
              · rw [Function.update_of_ne hi0] at hi
                exact absurd hi (notMem_varSet_relabel_some (ts i))
            have hp'_ess : p' ∈ sigmaEssPositions d5CounterAxioms (ts 0) := by
              refine ⟨hp'_pos, M, hStr, hM, hp'_pos, hp'_none, val, b, ?_⟩
              intro heq_sub
              apply hne
              simp only [Term.realize_func, hidx0, d5Counter_hf_fun hM, Function.update_self]
              exact heq_sub
            obtain ⟨ih1, ih2⟩ := ih 0 p' hp'_ess
            refine ⟨?_, ?_⟩
            · intro j hj
              simp only [List.mem_cons] at hj
              rcases hj with rfl | hj
              · rfl
              · exact ih1 j hj
            · intro q hq hne'
              cases q with
              | nil =>
                refine ⟨ts 0, ts 1, ?_⟩
                rw [subtermAt_nil, Option.some.injEq]
                exact d5Func2_eq () ts
              | cons k' q' =>
                have hk' : k' = 1 := (List.cons_prefix_cons.mp hq).1
                subst hk'
                have hq'_pref : q' <+: p' := (List.cons_prefix_cons.mp hq).2
                have hq'_ne : q' ≠ p' := fun h ↦ hne' (congrArg (List.cons 1) h)
                obtain ⟨a, b', hsub_q'⟩ := ih2 q' hq'_pref hq'_ne
                refine ⟨a, b', ?_⟩
                simp only [subtermAt_func_cons_def, hk]
                exact hsub_q'
          · exfalso; apply hne
            have hne0 : (0 : Fin 2) ≠ childIndex k hk := Ne.symm h0
            simp only [Term.realize_func, d5Counter_hf_fun hM, Function.update_of_ne hne0]
            exact realize_congr_of_eq_on_varSet _ fun x hx ↦ by
              cases x with
              | none => exact absurd hx (notMem_varSet_relabel_some _)
              | some y => simp [Function.update]
        | _ + 3 => exact Empty.elim f
      · exfalso; apply hne
        match n with
        | 0 => exact Empty.elim f
        | 1 =>
          have hf : f = () := rfl
          subst hf
          simp only [Term.realize_func]
          exact d5Counter_hg_fun hM _ _
        | 2 =>
          have hf : f = () := rfl
          subst hf
          simp only [Term.realize_func, d5Counter_hf_fun hM]
          exact realize_congr_of_eq_on_varSet _ fun x hx ↦ by
            cases x with
            | none => exact absurd hx (notMem_varSet_relabel_some _)
            | some y => simp [Function.update]
        | _ + 3 => exact Empty.elim f

private lemma d5StripAll_eq_of_mem_sigmaEssSubterms {t r : d5CounterLang.Term ℕ}
    (hr : r ∈ sigmaEssSubterms d5CounterAxioms t) :
    d5StripAll r = d5StripAll t := by
  obtain ⟨p, hp, hsub⟩ := hr
  have hspec := d5Counter_sigmaEssPositions_spec t p hp
  induction t generalizing p with
  | var x =>
    have hp0 : p = [] := Set.mem_singleton_iff.mp hp.1
    subst hp0
    rw [subtermAt_nil, Option.some.injEq] at hsub
    rw [hsub]
  | @func n f ts ih =>
    cases p with
    | nil =>
      rw [subtermAt_nil, Option.some.injEq] at hsub
      rw [hsub]
    | cons k p' =>
      have hk1 : k = 1 := hspec.1 k List.mem_cons_self
      subst hk1
      obtain ⟨a, b, hroot⟩ := hspec.2 [] (List.nil_prefix) (List.cons_ne_nil 1 p').symm
      rw [subtermAt_nil, Option.some.injEq] at hroot
      have hfn : n = 2 := by
        cases hroot
        rfl
      subst hfn
      have hf : f = () := rfl
      subst hf
      have hp'_pos : p' ∈ positions (ts 0) := by
        simpa using hp.1
      have hp'_ess : p' ∈ sigmaEssPositions d5CounterAxioms (ts 0) := by
        obtain ⟨_, M, hStr, hM, _, hnone, val, valB, hne⟩ := hp
        have hk : 1 ≤ 1 ∧ 1 ≤ 2 := ⟨le_rfl, by omega⟩
        have hidx0 : childIndex 1 hk = 0 := rfl
        have hp'_none : none ∈ varSet (punctureAt (ts 0) p') := by
          rw [punctureAt_def, Term.relabel, replaceAt_func_cons_def] at hnone
          split_ifs at hnone
          rw [hidx0, mem_varSet_func] at hnone
          obtain ⟨i, hi⟩ := hnone
          by_cases hi0 : i = 0
          · subst hi0; rw [Function.update_self] at hi; exact hi
          · rw [Function.update_of_ne hi0] at hi
            exact absurd hi (notMem_varSet_relabel_some (ts i))
        refine ⟨hp'_pos, M, hStr, hM, hp'_pos, hp'_none, val, valB, ?_⟩
        intro heq_sub
        apply hne
        rw [punctureAt_def, Term.relabel, replaceAt_func_cons_def]
        split_ifs
        simp only [Term.realize_func, hidx0, d5Counter_hf_fun hM, Function.update_self]
        exact heq_sub
      have hk : 1 ≤ 1 ∧ 1 ≤ 2 := ⟨le_rfl, by omega⟩
      have hsub' : subtermAt (ts 0) p' = some r := by
        simp only [subtermAt_func_cons_def, hk] at hsub
        exact hsub
      have hspec' : (∀ j ∈ p', j = 1) ∧
          ∀ q, q <+: p' → q ≠ p' → ∃ a' b', subtermAt (ts 0) q = some (d5F a' b') := by
        refine ⟨fun j hj ↦ hspec.1 j (List.mem_cons_of_mem 1 hj), fun q hq hne' ↦ ?_⟩
        obtain ⟨a', b', hq_sub⟩ := hspec.2 (1 :: q) (List.cons_prefix_cons.mpr ⟨rfl, hq⟩)
          (fun h ↦ hne' (List.cons.inj h).2)
        refine ⟨a', b', ?_⟩
        simp only [subtermAt_func_cons_def, hk] at hq_sub
        exact hq_sub
      rw [d5Func2_eq () ts, d5StripAll_d5F]
      exact ih 0 p' hp'_ess hsub' hspec'

private lemma d5StripPair_semModels (t : d5CounterLang.Term ℕ) :
    SemModels d5CounterAxioms (d5StripAll t) t ∧
    SemModels d5CounterAxioms (d5G (d5StripRight t)) (d5G t) := by
  induction t with
  | var x => exact ⟨SemModels.refl _ _, SemModels.refl _ _⟩
  | @func n f ts ih =>
    match n with
    | 0 => exact Empty.elim f
    | 1 =>
      rw [d5Func1_eq f ts, d5StripAll_d5G, d5StripRight_d5G]
      refine ⟨(ih 0).2, fun M _ hM val ↦ ?_⟩
      have h1 := (ih 0).2 M hM val
      rw [d5G_realize (d5G (d5StripRight (ts 0))), d5G_realize (d5G (ts 0)), h1]
    | 2 =>
      rw [d5Func2_eq f ts, d5StripAll_d5F, d5StripRight_d5F]
      refine ⟨fun M _ hM val ↦ ?_, fun M _ hM val ↦ ?_⟩
      · rw [d5F_realize, d5Counter_hf_left hM]
        exact (ih 0).1 M hM val
      · have hax2 : SatisfiesEquation M (d5G (d5F (.var 1) (.var 2))) (d5G (.var 2)) :=
          hM _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        let w : ℕ → M := fun k ↦ if k = 1 then (ts 0).realize val else (ts 1).realize val
        have h2w := hax2 w
        rw [d5G_realize (d5F (.var 1) (.var 2)), d5F_realize, d5G_realize (.var 2),
          d5Counter_hf_left hM] at h2w
        simp only [Term.realize_var, w, ↓reduceIte, show (2 : ℕ) ≠ 1 by decide] at h2w
        have h1 := (ih 1).2 M hM val
        rw [d5G_realize (d5StripRight (ts 1)), d5G_realize (ts 1)] at h1
        rw [d5G_realize (d5StripRight (ts 1)), d5G_realize (d5F (ts 0) (ts 1)),
          d5F_realize, d5Counter_hf_left hM]
        exact h1.trans h2w.symm
    | _ + 3 => exact Empty.elim f

private lemma d5StripAll_eq_of_sigmaRDerives {u w : d5CounterLang.Term ℕ}
    (h : SigmaRDerives d5CounterAxioms u w) :
    d5StripAll u = d5StripAll w := by
  induction h with
  | @mem t₀ s₀ he =>
    simp only [d5CounterAxioms, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with h1 | h2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      exact d5StripAll_d5F _ _
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      exact d5StripAll_d5G _
  | d1 t => rfl
  | d2 _ ih => exact ih.symm
  | d3 _ _ ih1 ih2 => exact ih1.trans ih2
  | @d4 t₀ s₀ x r _ ih =>
    rw [indComp_var_eq_subst, indComp_var_eq_subst,
      (d5StripPair_subst t₀ _).1, (d5StripPair_subst s₀ _).1, ih]
  | @sigmaR1 t₀ s₀ r₀ v₀ u₀ w₀ _ _ _ hr hv _ _ ihuw =>
    have hsem_tr : SemModels d5CounterAxioms t₀ r₀ := by
      have h1 := (d5StripPair_semModels r₀).1
      rw [d5StripAll_eq_of_mem_sigmaEssSubterms hr] at h1
      exact (d5StripPair_semModels t₀).1.symm.trans h1
    have hsem_sv : SemModels d5CounterAxioms s₀ v₀ := by
      have h1 := (d5StripPair_semModels v₀).1
      rw [d5StripAll_eq_of_mem_sigmaEssSubterms hv] at h1
      exact (d5StripPair_semModels s₀).1.symm.trans h1
    rw [sigmaComp_of_semModels hsem_tr, sigmaComp_of_semModels hsem_sv]
    exact ihuw

end D5Counterexample

/-- **Counterexample to unguarded $D_5$-closure in Theorem 3.3** (`\label{t-TCclosure}`,
`main.tex:1087-1112`): for `S = {f(x₁, x₂) ≈ x₁, g(f(x₁, x₂)) ≈ g(x₂)}` in `d5CounterLang`,
`g(x₁) ≈ g(x₂)` belongs to `dClosure S` (by `D_5` at the `S`-fictive position `[1]` of
`g(f(x₁, x₂)) ≈ g(x₂)`) without belonging to `sigmaRClosure S`. Thus `sigmaRClosure S` is not
$D$-deductively closed, and an `IsSigmaRClosed` set need not satisfy `D_5` without `dClosure S ⊆ S`.
-/
theorem theorem3_3_d5_counterexample :
    ¬ IsDDeductivelyClosed (sigmaRClosure d5CounterAxioms) ∧
    ∃ T : Set (d5CounterLang.Equation ℕ), IsSigmaRClosed T ∧ ¬ IsDDeductivelyClosed T := by
  have hd_mem : (d5G (.var 1), d5G (.var 2)) ∈ dClosure d5CounterAxioms := by
    have hax1 : DDerives d5CounterAxioms (d5F (.var 1) (.var 2)) (.var 1) :=
      DDerives.of_mem (t := d5F (.var 1) (.var 2)) (s := .var 1) (Set.mem_insert _ _)
    have hax2 : DDerives d5CounterAxioms (d5G (d5F (.var 1) (.var 2))) (d5G (.var 2)) :=
      DDerives.of_mem (t := d5G (d5F (.var 1) (.var 2))) (s := d5G (.var 2))
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hsub : subtermAt (d5G (d5F (.var 1) (.var 2))) [1] =
        some (d5F (.var 1) (.var 2)) := by
      rw [d5G, subtermAt_func_cons_def]
      rfl
    have hd5 := (isDDeductivelyClosed_dClosure d5CounterAxioms).d5 hax1 hsub
    have hrep : replaceAt (d5G (d5F (.var 1) (.var 2))) [1] (.var 1) = d5G (.var 1) := by
      rw [d5G, d5G, replaceAt_func_cons_def]
      split_ifs with hk
      · simp only [Term.func.injEq, heq_eq_eq, true_and]
        ext i; fin_cases i; rfl
      · omega
    rw [hrep] at hd5
    exact (isDDeductivelyClosed_dClosure d5CounterAxioms).d3 hd5 hax2
  have hnot_sig : (d5G (.var 1), d5G (.var 2)) ∉ sigmaRClosure d5CounterAxioms := by
    intro hmem
    have heq := d5StripAll_eq_of_sigmaRDerives hmem
    simp only [d5StripAll_d5G, d5StripRight_var] at heq
    have h12 := Term.var.inj (d5G_inj heq)
    omega
  have hnot_d : ¬ IsDDeductivelyClosed (sigmaRClosure d5CounterAxioms) := by
    intro hcl
    have hsub : ∀ t s, DDerives d5CounterAxioms t s → (t, s) ∈ sigmaRClosure d5CounterAxioms := by
      intro t s he
      induction he with
      | of_mem h => exact SigmaRDerives.mem h
      | d1 t => exact hcl.d1 t
      | d2 _ ih => exact hcl.d2 ih
      | d3 _ _ ih1 ih2 => exact hcl.d3 ih1 ih2
      | d4 x r _ ih => exact hcl.d4 x r ih
      | d5 _ hsub ih => exact hcl.d5 ih hsub
    exact hnot_sig (hsub _ _ hd_mem)
  refine ⟨hnot_d, ?_⟩
  let T : Set (d5CounterLang.Equation ℕ) := {e | d5StripAll e.1 = d5StripAll e.2}
  have hsub_T : d5CounterAxioms ⊆ T := by
    intro e he
    simp only [d5CounterAxioms, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl
    · exact d5StripAll_d5F _ _
    · exact d5StripAll_d5G _
  have hT_closed : IsSigmaRClosed T := by
    refine ⟨fun t ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2, fun {t s} h x r ↦ ?_,
      fun {t s r v u w} h1 _ h3 hr hv ↦ ?_⟩
    · change d5StripAll t = d5StripAll s at h
      change d5StripAll (indComp t (.var x) r) = d5StripAll (indComp s (.var x) r)
      rw [indComp_var_eq_subst, indComp_var_eq_subst,
        (d5StripPair_subst t _).1, (d5StripPair_subst s _).1, h]
    · change d5StripAll t = d5StripAll s at h1
      change d5StripAll u = d5StripAll w at h3
      change d5StripAll (sigmaComp T t r u) = d5StripAll (sigmaComp T s v w)
      have hr' : r ∈ sigmaEssSubterms d5CounterAxioms t := by
        obtain ⟨p, ⟨hp_pos, M, hStr, hM, hp_ess⟩, hsub_p⟩ := hr
        exact ⟨p, ⟨hp_pos, M, hStr, fun e he ↦ hM e (hsub_T he), hp_ess⟩, hsub_p⟩
      have hv' : v ∈ sigmaEssSubterms d5CounterAxioms s := by
        obtain ⟨p, ⟨hp_pos, M, hStr, hM, hp_ess⟩, hsub_p⟩ := hv
        exact ⟨p, ⟨hp_pos, M, hStr, fun e he ↦ hM e (hsub_T he), hp_ess⟩, hsub_p⟩
      have hsem_tr : SemModels T t r := by
        have h1' := (d5StripPair_semModels r).1
        rw [d5StripAll_eq_of_mem_sigmaEssSubterms hr'] at h1'
        have hbase := (d5StripPair_semModels t).1.symm.trans h1'
        exact fun M _ hM ↦ hbase M fun e he ↦ hM e (hsub_T he)
      have hsem_sv : SemModels T s v := by
        have h1' := (d5StripPair_semModels v).1
        rw [d5StripAll_eq_of_mem_sigmaEssSubterms hv'] at h1'
        have hbase := (d5StripPair_semModels s).1.symm.trans h1'
        exact fun M _ hM ↦ hbase M fun e he ↦ hM e (hsub_T he)
      rw [sigmaComp_of_semModels hsem_tr, sigmaComp_of_semModels hsem_sv]
      exact h3
  have hT_not_d : ¬ IsDDeductivelyClosed T := by
    intro hcl
    have hsub : ∀ t s, DDerives d5CounterAxioms t s → (t, s) ∈ T := by
      intro t s he
      induction he with
      | of_mem h => exact hsub_T h
      | d1 t => exact hcl.d1 t
      | d2 _ ih => exact hcl.d2 ih
      | d3 _ _ ih1 ih2 => exact hcl.d3 ih1 ih2
      | d4 x r _ ih => exact hcl.d4 x r ih
      | d5 _ hsub ih => exact hcl.d5 ih hsub
    have hmemT := hsub _ _ hd_mem
    change d5StripAll (d5G (.var 1)) = d5StripAll (d5G (.var 2)) at hmemT
    simp only [d5StripAll_d5G, d5StripRight_var] at hmemT
    have h12 := Term.var.inj (d5G_inj hmemT)
    omega
  exact ⟨T, hT_closed, hT_not_d⟩

/-- **Lemma 3.1** (`\label{l-4.1.}`, `main.tex:1011-1016`): for any `S` whose $\Sigma R$-closure
is closed under positional replacement `D_5` (needed at fictive positions, see
`theorem3_3_d5_counterexample`), `S ⊢_{ΣR} t ≈ s` if and only if `ΣR(S) ⊢ t ≈ s`. -/
theorem sigmaRDerives_iff_dDerives_sigmaRClosure {S : Set (L.Equation α)}
    (hd5 : ∀ {t s r : L.Term α} {p : List ℕ},
      (t, s) ∈ sigmaRClosure S → subtermAt r p = some t →
      (replaceAt r p s, r) ∈ sigmaRClosure S)
    (t s : L.Term α) :
    SigmaRDerives S t s ↔ DDerives (sigmaRClosure S) t s := by
  refine ⟨fun h ↦ DDerives.of_mem h, fun h ↦ ?_⟩
  induction h with
  | of_mem h => exact h
  | d1 t => exact SigmaRDerives.d1 t
  | d2 _ ih => exact SigmaRDerives.d2 ih
  | d3 _ _ ih₁ ih₂ => exact SigmaRDerives.d3 ih₁ ih₂
  | d4 x r _ ih => exact SigmaRDerives.d4 ih x r
  | d5 _ hsub ih => exact hd5 ih hsub

private lemma sigmaComp_sub_sigmaComp_self {S₁ S₂ : Set (L.Equation α)} (hsub : S₁ ⊆ S₂)
    (a r u : L.Term α) :
    sigmaComp S₁ (sigmaComp S₂ a r r) r u = sigmaComp S₂ a r u := by
  induction a with
  | var x =>
    by_cases h : SemModels S₂ (.var x) r
    · rw [sigmaComp_of_semModels h r, sigmaComp_of_semModels h u,
        sigmaComp_of_semModels (SemModels.refl S₁ r) u]
    · have h₁ : ¬ SemModels S₁ (.var x) r :=
        fun hS₁ ↦ h fun M _ hM ↦ hS₁ M fun e he ↦ hM e (hsub he)
      rw [sigmaComp_var_of_not_semModels x h r, sigmaComp_var_of_not_semModels x h u,
        sigmaComp_var_of_not_semModels x h₁ u]
  | func f ts ih =>
    by_cases h : SemModels S₂ (.func f ts) r
    · rw [sigmaComp_of_semModels h r, sigmaComp_of_semModels h u,
        sigmaComp_of_semModels (SemModels.refl S₁ r) u]
    · rw [sigmaComp_func_of_not_semModels f ts h r, sigmaComp_func_of_not_semModels f ts h u]
      have h₁ : ¬ SemModels S₁ (.func f fun i ↦ sigmaComp S₂ (ts i) r r) r := by
        intro hS₁
        apply h
        have hS₂ : SemModels S₂ (.func f fun i ↦ sigmaComp S₂ (ts i) r r) r :=
          fun M _ hM ↦ hS₁ M fun e he ↦ hM e (hsub he)
        have hself := sigmaComp_self_semModels S₂ (.func f ts) r
        rw [sigmaComp_func_of_not_semModels f ts h r] at hself
        exact hself.symm.trans hS₂
      rw [sigmaComp_func_of_not_semModels f _ h₁ u]
      congr 1; funext i; exact ih i

private lemma sigmaComp_self_minSigmaPos_spec {T : Set (L.Equation α)} {a r : L.Term α}
    {q : List ℕ} (hq : q ∈ minSigmaPositions T a r) :
    q ∈ positions (sigmaComp T a r r) ∧
      subtermAt (sigmaComp T a r r) q = some r ∧
      ∀ z : L.Term α, SemModels T (replaceAt (sigmaComp T a r r) q z) (replaceAt a q z) := by
  induction a generalizing q with
  | var x =>
    have hq_pos := hq.1.1
    rw [mem_positions_var] at hq_pos
    subst hq_pos
    obtain ⟨w, hw, hrw⟩ := hq.1.2
    rw [subtermAt_nil, Option.some.injEq] at hw
    subst hw
    rw [sigmaComp_of_semModels hrw.symm]
    exact ⟨nil_mem_positions r, subtermAt_nil r,
      fun z ↦ by simp [replaceAt_nil, SemModels.refl]⟩
  | func f ts ih =>
    by_cases h : SemModels T (.func f ts) r
    · have hnil_sig : ([] : List ℕ) ∈ sigmaPositions T (.func f ts) r :=
        ⟨nil_mem_positions _, .func f ts, subtermAt_nil _, h.symm⟩
      have hq_nil : q = [] := by
        by_contra hne
        exact hq.2 [] hnil_sig ⟨List.nil_prefix, Ne.symm hne⟩
      subst hq_nil
      rw [sigmaComp_of_semModels h]
      exact ⟨nil_mem_positions r, subtermAt_nil r,
        fun z ↦ by simp [replaceAt_nil, SemModels.refl]⟩
    · have hq_pos := hq.1.1
      rw [mem_positions_func] at hq_pos
      rcases hq_pos with rfl | ⟨i, q', hq'_pos, rfl⟩
      · obtain ⟨w, hw, hrw⟩ := hq.1.2
        rw [subtermAt_nil, Option.some.injEq] at hw
        subst hw
        exact absurd hrw.symm h
      · have hq'_sig : q' ∈ sigmaPositions T (ts i) r := by
          obtain ⟨w, hw, hrw⟩ := hq.1.2
          rw [subtermAt_func_cons] at hw
          exact ⟨hq'_pos, w, hw, hrw⟩
        have hq'_min : q' ∈ minSigmaPositions T (ts i) r := by
          refine ⟨hq'_sig, fun p' hp' ⟨hpref, hne⟩ ↦ ?_⟩
          obtain ⟨w', hw', hrw'⟩ := hp'.2
          have hp_sig : (i.val + 1) :: p' ∈ sigmaPositions T (.func f ts) r :=
            ⟨(mem_positions_func f ts).mpr (Or.inr ⟨i, p', hp'.1, rfl⟩),
              w', by rw [subtermAt_func_cons]; exact hw', hrw'⟩
          exact hq.2 _ hp_sig
            ⟨List.cons_prefix_cons.mpr ⟨rfl, hpref⟩, fun heq ↦ hne (List.cons.inj heq).2⟩
        obtain ⟨hq'_pos2, hq'_sub2, hq'_rep2⟩ := ih i hq'_min
        rw [sigmaComp_func_of_not_semModels f ts h]
        refine ⟨(mem_positions_func f _).mpr (Or.inr ⟨i, q', hq'_pos2, rfl⟩),
          by rw [subtermAt_func_cons]; exact hq'_sub2, fun z M _ hM val ↦ ?_⟩
        rw [replaceAt_func_cons, replaceAt_func_cons]
        simp only [Term.realize_func]
        congr 1; funext j
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self, Function.update_self]
          exact hq'_rep2 z M hM val
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]
          exact sigmaComp_self_semModels T (ts j) r M hM val

private lemma mem_sigmaEssSubterms_sigmaComp_self [Infinite α] {T : Set (L.Equation α)}
    {a r : L.Term α} (hr : r ∈ sigmaEssSubterms T a) :
    r ∈ sigmaEssSubterms T (sigmaComp T a r r) := by
  classical
  obtain ⟨p, hp_ess, hp_sub⟩ := hr
  have hp_sig : p ∈ sigmaPositions T a r :=
    ⟨hp_ess.1, r, hp_sub, SemModels.refl T r⟩
  have hex : ∃ n, ∃ q ∈ sigmaPositions T a r, q <+: p ∧ q.length = n :=
    ⟨p.length, p, hp_sig, List.prefix_rfl, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨q₀, hq₀_sig, hq₀_pref, hq₀_len⟩ := Nat.find_spec hex
  have hq₀_min : q₀ ∈ minSigmaPositions T a r := by
    refine ⟨hq₀_sig, fun q' hq' ⟨hpref, hne⟩ ↦ ?_⟩
    have hlt : q'.length < n₀ := by
      dsimp only [n₀]
      rw [← hq₀_len]
      exact Nat.lt_of_le_of_ne (List.IsPrefix.length_le hpref)
        fun hlen ↦ hne (List.IsPrefix.eq_of_length hpref hlen)
    exact Nat.find_min hex hlt ⟨q', hq', hpref.trans hq₀_pref, rfl⟩
  have hq₀_ess : q₀ ∈ sigmaEssPositions T a :=
    mem_sigmaEssPositions_of_prefix hp_ess hq₀_pref
  obtain ⟨_, v_wit, hnotsem⟩ := mem_sigmaEssPositions_iff.mp hq₀_ess
  obtain ⟨hq₀_pos, hq₀_sub, hq₀_rep⟩ := sigmaComp_self_minSigmaPos_spec hq₀_min
  refine ⟨q₀, mem_sigmaEssPositions_iff.mpr ⟨hq₀_pos, v_wit, fun hsem ↦ hnotsem ?_⟩, hq₀_sub⟩
  exact (sigmaComp_self_semModels T a r).symm.trans (hsem.trans (hq₀_rep v_wit))

/-- **Theorem 3.1 (iii) ($\Sigma R$-closedness of $\Sigma R(S)$)** (`\label{p-TCclosure}`,
`main.tex:1007`): over an infinite variable type `α`, whenever `ΣR(S)` is closed under positional
replacement `D_5`, `ΣR(S)` is itself $\Sigma R$-deductively closed. -/
theorem isSigmaRClosed_sigmaRClosure [Infinite α] {S : Set (L.Equation α)}
    (hd5 : ∀ {t s r : L.Term α} {p : List ℕ},
      (t, s) ∈ sigmaRClosure S → subtermAt r p = some t →
      (replaceAt r p s, r) ∈ sigmaRClosure S) :
    IsSigmaRClosed (sigmaRClosure S) where
  d1 := SigmaRDerives.d1
  d2 h := SigmaRDerives.d2 h
  d3 h₁ h₂ := SigmaRDerives.d3 h₁ h₂
  d4 h x r := SigmaRDerives.d4 h x r
  sigmaR1 {t s r v u w} hts hrv huw hr hv := by
    let T := sigmaRClosure S
    have hsub : S ⊆ T := subset_sigmaRClosure S
    have hts_sem : SemModels T t s := (dDerives_iff_semModels).mp (DDerives.of_mem hts)
    have hrv_sem : SemModels T r v := (dDerives_iff_semModels).mp (DDerives.of_mem hrv)
    have ht_self : SemModels T (sigmaComp T t r r) t := sigmaComp_self_semModels T t r
    have hs_self : SemModels T (sigmaComp T s v v) s := sigmaComp_self_semModels T s v
    have htr_sv : SigmaRDerives S (sigmaComp T t r r) (sigmaComp T s v v) :=
      (sigmaRDerives_iff_dDerives_sigmaRClosure hd5 _ _).mpr
        ((dDerives_iff_semModels).mpr (ht_self.trans (hts_sem.trans hs_self.symm)))
    have hr_ess : r ∈ sigmaEssSubterms S (sigmaComp T t r r) := by
      obtain ⟨q, ⟨hq_pos, M, hStr, hM, hq_ess⟩, hq_sub⟩ := mem_sigmaEssSubterms_sigmaComp_self hr
      exact ⟨q, ⟨hq_pos, M, hStr, fun e he ↦ hM e (hsub he), hq_ess⟩, hq_sub⟩
    have hv_ess : v ∈ sigmaEssSubterms S (sigmaComp T s v v) := by
      obtain ⟨q, ⟨hq_pos, M, hStr, hM, hq_ess⟩, hq_sub⟩ := mem_sigmaEssSubterms_sigmaComp_self hv
      exact ⟨q, ⟨hq_pos, M, hStr, fun e he ↦ hM e (hsub he), hq_ess⟩, hq_sub⟩
    have hstep := SigmaRDerives.sigmaR1 htr_sv hrv huw hr_ess hv_ess
    rwa [sigmaComp_sub_sigmaComp_self hsub t r u,
      sigmaComp_sub_sigmaComp_self hsub s v w] at hstep

/-- **Theorem 3.1 (iii) (idempotence of $\Sigma R$-closure)** (`\label{p-TCclosure}`,
`main.tex:1007`): over an infinite variable type `α` and under `D_5`-closure of `ΣR(S)`,
`ΣR(ΣR(S)) = ΣR(S)` without assuming `IsSigmaRClosed S`. -/
theorem sigmaRClosure_sigmaRClosure [Infinite α] {S : Set (L.Equation α)}
    (hd5 : ∀ {t s r : L.Term α} {p : List ℕ},
      (t, s) ∈ sigmaRClosure S → subtermAt r p = some t →
      (replaceAt r p s, r) ∈ sigmaRClosure S) :
    sigmaRClosure (sigmaRClosure S) = sigmaRClosure S :=
  sigmaRClosure_eq_self_of_isSigmaRClosed (isSigmaRClosed_sigmaRClosure hd5)

/-- **Theorem 3.1 (iii) on semantically sound closures** (`\label{p-TCclosure}`, `main.tex:1007`):
whenever every identity in `ΣR(S)` is semantically entailed by `S` (even without `D_5`-closure, e.g.
for `d5CounterAxioms` or any stable variety), `ΣR(ΣR(S)) = ΣR(S)`. -/
theorem sigmaRClosure_sigmaRClosure_of_semModels {S : Set (L.Equation α)}
    (hsem_all : ∀ e ∈ sigmaRClosure S, SemModels S e.1 e.2) :
    sigmaRClosure (sigmaRClosure S) = sigmaRClosure S := by
  have hiff : ∀ a b : L.Term α, SemModels (sigmaRClosure S) a b ↔ SemModels S a b :=
    fun a b ↦ ⟨fun h M _ hM ↦ h M fun e he ↦ hsem_all e he M hM,
      fun h M _ hM ↦ h M fun e he ↦ hM e (subset_sigmaRClosure S he)⟩
  have hcomp : ∀ a r u : L.Term α,
      sigmaComp (sigmaRClosure S) a r u = sigmaComp S a r u := by
    intro a r u
    induction a with
    | var x =>
      by_cases h : SemModels S (.var x) r
      · rw [sigmaComp_of_semModels ((hiff _ _).mpr h), sigmaComp_of_semModels h]
      · rw [sigmaComp_var_of_not_semModels x (mt (hiff _ _).mp h),
          sigmaComp_var_of_not_semModels x h]
    | func f ts ih =>
      by_cases h : SemModels S (.func f ts) r
      · rw [sigmaComp_of_semModels ((hiff _ _).mpr h), sigmaComp_of_semModels h]
      · rw [sigmaComp_func_of_not_semModels f ts (mt (hiff _ _).mp h),
          sigmaComp_func_of_not_semModels f ts h]
        congr 1; funext i; exact ih i
  refine sigmaRClosure_eq_self_of_isSigmaRClosed
    ⟨SigmaRDerives.d1, SigmaRDerives.d2, SigmaRDerives.d3, SigmaRDerives.d4, ?_⟩
  intro t s r v u w hts hrv huw hr hv
  rw [hcomp t r u, hcomp s v w]
  have hr' : r ∈ sigmaEssSubterms S t := by
    obtain ⟨p, ⟨hp_pos, M, hStr, hM, hp_ess⟩, hsub_p⟩ := hr
    exact ⟨p, ⟨hp_pos, M, hStr, fun e he ↦ hM e (subset_sigmaRClosure S he), hp_ess⟩, hsub_p⟩
  have hv' : v ∈ sigmaEssSubterms S s := by
    obtain ⟨p, ⟨hp_pos, M, hStr, hM, hp_ess⟩, hsub_p⟩ := hv
    exact ⟨p, ⟨hp_pos, M, hStr, fun e he ↦ hM e (subset_sigmaRClosure S he), hp_ess⟩, hsub_p⟩
  exact SigmaRDerives.sigmaR1 hts hrv huw hr' hv'

/-- Verbatim algebra satisfaction `A ⊨_{ΣR} t ≈ s` from `main.tex:978-981`:
`A ⊨ t^S(r ← v) ≈ s^S(r ← v)` for all `r ∈ SEss(t, S) ∩ SEss(s, S)` and all terms `v`. -/
def AlgModelsSigmaRVerbatim (S : Set (L.Equation α)) (M : Type w) [L.Structure M]
    (t s : L.Term α) : Prop :=
  ∀ r ∈ sigmaEssSubterms S t ∩ sigmaEssSubterms S s, ∀ v : L.Term α,
    SatisfiesEquation M (sigmaComp S t r v) (sigmaComp S s r v)

/-- Verbatim semantic consequence `S ⊨_{ΣR} t ≈ s` from `main.tex:985-989`. -/
def SemModelsSigmaRVerbatim (S : Set (L.Equation α)) (t s : L.Term α) : Prop :=
  ∀ (M : Type (max u u')) [L.Structure M],
    (∀ e ∈ S, AlgModelsSigmaRVerbatim S M e.1 e.2) → AlgModelsSigmaRVerbatim S M t s

/-- Semantic $\Sigma R$-model of `S` (`main.tex:977-989, 1025-1030`): an `L`-structure `M`
satisfying every identity in `S` whose equational theory `Id(M)` is closed under
$\Sigma$-replacement `ΣR_1` relative to `S`. -/
structure IsSigmaRModel (S : Set (L.Equation α)) (M : Type w) [L.Structure M] : Prop where
  /-- `M` satisfies every axiom in `S`. -/
  models_mem : ∀ e ∈ S, SatisfiesEquation M e.1 e.2
  /-- `Id(M)` is closed under `ΣR_1` at `S`-essential subterms. -/
  sigmaR1 : ∀ {t s r v u w : L.Term α},
    SatisfiesEquation M t s → SatisfiesEquation M r v → SatisfiesEquation M u w →
    r ∈ sigmaEssSubterms S t → v ∈ sigmaEssSubterms S s →
    SatisfiesEquation M (sigmaComp S t r u) (sigmaComp S s v w)

/-- Every identity satisfied in an `IsSigmaRModel S M` also satisfies Shtrakov's literal formula
`AlgModelsSigmaRVerbatim S M t s` (`main.tex:978-981`). -/
theorem IsSigmaRModel.algModelsSigmaRVerbatim {S : Set (L.Equation α)} {M : Type w}
    [L.Structure M] (hM : IsSigmaRModel S M) {t s : L.Term α}
    (hts : SatisfiesEquation M t s) :
    AlgModelsSigmaRVerbatim S M t s :=
  fun _ hr _ ↦ hM.sigmaR1 hts (fun _ ↦ rfl) (fun _ ↦ rfl) hr.1 hr.2

/-- Semantic $\Sigma R$-consequence `S ⊨_{ΣR} t ≈ s` (`main.tex:985-989`): every semantic
$\Sigma R$-model of `S` satisfies `t ≈ s`. -/
def SemModelsSigmaR (S : Set (L.Equation α)) (t s : L.Term α) : Prop :=
  ∀ (M : Type (max u u')) [L.Structure M], IsSigmaRModel S M → SatisfiesEquation M t s

/-- **Soundness of $\Sigma R$-Equational Logic** (`main.tex:1025-1030`): `S ⊢_{ΣR} t ≈ s` implies
`S ⊨_{ΣR} t ≈ s` unconditionally. -/
theorem SigmaRDerives.sound {S : Set (L.Equation α)} {t s : L.Term α}
    (h : SigmaRDerives S t s) :
    SemModelsSigmaR S t s := by
  intro M _ hM
  induction h with
  | mem he => exact hM.models_mem _ he
  | d1 t => exact fun _ ↦ rfl
  | d2 _ ih => exact fun val ↦ (ih val).symm
  | d3 _ _ ih₁ ih₂ => exact fun val ↦ (ih₁ val).trans (ih₂ val)
  | d4 _ x r ih =>
    intro val
    classical
    rw [realize_indComp_var, realize_indComp_var]
    exact ih (Function.update val x (r.realize val))
  | sigmaR1 _ _ _ hr hv ihts ihrv ihuw =>
    exact hM.sigmaR1 ihts ihrv ihuw hr hv

private lemma sigmaR_term_subst_var (t : L.Term α) : t.subst Term.var = t := by
  induction t <;> simp [Term.subst, *]

private lemma sigmaR_term_subst_subst {β γ : Type*} (t : L.Term α) (σ : α → L.Term β)
    (τ : β → L.Term γ) :
    (t.subst σ).subst τ = t.subst fun x ↦ (σ x).subst τ := by
  induction t <;> simp [Term.subst, *]

private lemma sigmaR_notMem_varSet_subst_singleSubst_var (u : L.Term α) {a z x : α}
    (hu : x ∉ varSet u) (hxz : x ≠ z) :
    x ∉ varSet (u.subst (singleSubst a (Term.var z))) := by
  induction u with
  | var y =>
    by_cases hya : y = a
    · subst hya; simp [singleSubst_self, hxz]
    · simp [singleSubst_of_ne hya, hu]
  | func f ts ih =>
    simp only [Term.subst, mem_varSet_func, not_exists] at hu ⊢
    exact fun i ↦ ih i (hu i)

/-- Simultaneous substitution lemma for `SigmaRDerives S` over an infinite variable type `α`. -/
theorem SigmaRDerives.subst [Infinite α] {S : Set (L.Equation α)} {t s : L.Term α}
    (h : SigmaRDerives S t s) (σ : α → L.Term α) :
    SigmaRDerives S (t.subst σ) (s.subst σ) := by
  classical
  suffices hfin : ∀ (F : Finset α) (t s : L.Term α),
      SigmaRDerives S t s → ∀ (σ : α → L.Term α),
      (∀ x ∈ varSet t ∪ varSet s, x ∉ F → σ x = Term.var x) →
      SigmaRDerives S (t.subst σ) (s.subst σ) by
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
    rw [ht, hs, sigmaR_term_subst_var, sigmaR_term_subst_var]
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
    have hstep1 : SigmaRDerives S (t.subst (singleSubst a (Term.var z)))
        (s.subst (singleSubst a (Term.var z))) := by
      simp only [← indComp_var_eq_subst]
      exact hts.d4 a (Term.var z)
    let τ : α → L.Term α :=
      fun y ↦ if y = z then Term.var z else if y = a then Term.var a else σ y
    have hstep2 : SigmaRDerives S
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
            · exact absurd hxt (sigmaR_notMem_varSet_subst_singleSubst_var t
                (fun h ↦ hmem (Or.inl h)) hxz)
            · exact absurd hxs (sigmaR_notMem_varSet_subst_singleSubst_var s
                (fun h ↦ hmem (Or.inr h)) hxz)
    have hstep3 : SigmaRDerives S
        (((t.subst (singleSubst a (Term.var z))).subst τ).subst (singleSubst z (σ a)))
        (((s.subst (singleSubst a (Term.var z))).subst τ).subst (singleSubst z (σ a))) := by
      rw [← indComp_var_eq_subst ((t.subst (singleSubst a (Term.var z))).subst τ),
        ← indComp_var_eq_subst ((s.subst (singleSubst a (Term.var z))).subst τ)]
      exact hstep2.d4 z (σ a)
    have hcomp_t :
        ((t.subst (singleSubst a (Term.var z))).subst τ).subst (singleSubst z (σ a)) =
          t.subst σ := by
      rw [sigmaR_term_subst_subst, sigmaR_term_subst_subst]
      refine subst_congr_of_eq_on_varSet t fun x hx ↦ ?_
      by_cases hxa : x = a
      · subst hxa; simp [τ]
      · have hxz : x ≠ z := fun h ↦ hzt (h ▸ hx)
        simp only [singleSubst_of_ne hxa, Term.subst, τ, hxz, hxa, ↓reduceIte]
        by_cases hxF : x ∈ F
        · have hz_sigma : z ∉ varSet (σ x) := fun h ↦ hz (Finset.mem_insert_of_mem
            (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨x, hxF, mem_varSet_iff_mem_varFinset.mp h⟩)))
          conv_rhs => rw [← sigmaR_term_subst_var (σ x)]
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
      rw [sigmaR_term_subst_subst, sigmaR_term_subst_subst]
      refine subst_congr_of_eq_on_varSet s fun x hx ↦ ?_
      by_cases hxa : x = a
      · subst hxa; simp [τ]
      · have hxz : x ≠ z := fun h ↦ hzs (h ▸ hx)
        simp only [singleSubst_of_ne hxa, Term.subst, τ, hxz, hxa, ↓reduceIte]
        by_cases hxF : x ∈ F
        · have hz_sigma : z ∉ varSet (σ x) := fun h ↦ hz (Finset.mem_insert_of_mem
            (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨x, hxF, mem_varSet_iff_mem_varFinset.mp h⟩)))
          conv_rhs => rw [← sigmaR_term_subst_var (σ x)]
          refine subst_congr_of_eq_on_varSet (σ x) fun w hw ↦ ?_
          have hwz : w ≠ z := fun h ↦ hz_sigma (h ▸ hw)
          simp [hwz]
        · have hxnot : x ∉ insert a F := by
            simp only [Finset.mem_insert, not_or]; exact ⟨hxa, hxF⟩
          rw [hsupp x (Or.inr hx) hxnot]
          simp [hxz]
    rwa [hcomp_t, hcomp_s] at hstep3

/-- Syntactic $L$-congruence on `L.Term α` induced by `SigmaRDerives S` under `D_5`-closure of
`ΣR(S)` (`main.tex:1032-1041`). -/
def sigmaRClosureCongruence {S : Set (L.Equation α)}
    (hd5 : ∀ {t s r : L.Term α} {p : List ℕ},
      (t, s) ∈ sigmaRClosure S → subtermAt r p = some t →
      (replaceAt r p s, r) ∈ sigmaRClosure S) :
    L.Congruence (L.Term α) where
  toSetoid := ⟨SigmaRDerives S, ⟨SigmaRDerives.d1, SigmaRDerives.d2, SigmaRDerives.d3⟩⟩
  fun_equiv' := fun f _ _ h ↦
    (sigmaRDerives_iff_dDerives_sigmaRClosure hd5 _ _).mpr
      (DDerives.func f fun i ↦ (sigmaRDerives_iff_dDerives_sigmaRClosure hd5 _ _).mp (h i))

/-- Over an infinite variable type `α`, `sigmaRClosureCongruence hd5` is a fully invariant
congruence on `L.Term α`. -/
theorem isFullyInvariant_sigmaRClosureCongruence [Infinite α] {S : Set (L.Equation α)}
    (hd5 : ∀ {t s r : L.Term α} {p : List ℕ},
      (t, s) ∈ sigmaRClosure S → subtermAt r p = some t →
      (replaceAt r p s, r) ∈ sigmaRClosure S) :
    (sigmaRClosureCongruence hd5).IsFullyInvariant :=
  Congruence.isFullyInvariant_iff_subst.mpr fun σ _ _ h ↦ h.subst σ

/-- The quotient term algebra `L.Term α / sigmaRClosure S` is a semantic $\Sigma R$-model of `S`
(`main.tex:1042-1080`). -/
theorem isSigmaRModel_quotient [Infinite α] {S : Set (L.Equation α)}
    (hd5 : ∀ {t s r : L.Term α} {p : List ℕ},
      (t, s) ∈ sigmaRClosure S → subtermAt r p = some t →
      (replaceAt r p s, r) ∈ sigmaRClosure S) :
    IsSigmaRModel S (sigmaRClosureCongruence hd5).Quotient := by
  let c := sigmaRClosureCongruence hd5
  have hfi : c.IsFullyInvariant := isFullyInvariant_sigmaRClosureCongruence hd5
  have hq : ∀ a b : L.Term α, SigmaRDerives S a b ↔ SatisfiesEquation c.Quotient a b :=
    fun a b ↦ Congruence.isFullyInvariant_iff_quotient.mp hfi a b
  refine ⟨fun e he ↦ (hq e.1 e.2).mp (SigmaRDerives.mem he),
    fun {t s r v u w} hts hrv huw hr hv ↦ ?_⟩
  exact (hq _ _).mp
    (SigmaRDerives.sigmaR1 ((hq t s).mpr hts) ((hq r v).mpr hrv) ((hq u w).mpr huw) hr hv)

/-- **Theorem 3.2 (Completeness of $\Sigma R$-Equational Logic)** (`\label{t-TCcompleteness}`,
`main.tex:1018-1085`): over an infinite variable type `α` and under `D_5`-closure of `ΣR(S)`
(needed at fictive positions, see `semModelsSigmaR_d5Counter_not_sigmaRDerives`),
`S ⊨_{ΣR} t ≈ s ↔ S ⊢_{ΣR} t ≈ s`, proved via the quotient term algebra
`(sigmaRClosureCongruence hd5).Quotient`. -/
theorem semModelsSigmaR_iff_sigmaRDerives [Infinite α] {S : Set (L.Equation α)}
    (hd5 : ∀ {t s r : L.Term α} {p : List ℕ},
      (t, s) ∈ sigmaRClosure S → subtermAt r p = some t →
      (replaceAt r p s, r) ∈ sigmaRClosure S)
    (t s : L.Term α) :
    SemModelsSigmaR S t s ↔ SigmaRDerives S t s := by
  refine ⟨fun hsem ↦ ?_, SigmaRDerives.sound⟩
  let c := sigmaRClosureCongruence hd5
  have hfi : c.IsFullyInvariant := isFullyInvariant_sigmaRClosureCongruence hd5
  exact (Congruence.isFullyInvariant_iff_quotient.mp hfi t s).mpr
    (hsem c.Quotient (isSigmaRModel_quotient hd5))

/-- Sharpness of the `D_5`-closure hypothesis in Theorem 3.2: on `d5CounterAxioms`,
`SemModelsSigmaR d5CounterAxioms (g(x₁)) (g(x₂))` holds while
`¬ SigmaRDerives d5CounterAxioms (g(x₁)) (g(x₂))`. -/
theorem semModelsSigmaR_d5Counter_not_sigmaRDerives :
    SemModelsSigmaR d5CounterAxioms (d5G (.var 1)) (d5G (.var 2)) ∧
      ¬ SigmaRDerives d5CounterAxioms (d5G (.var 1)) (d5G (.var 2)) := by
  refine ⟨fun M _ hM val ↦ ?_, fun hder ↦ ?_⟩
  · rw [d5G_realize, d5G_realize]
    exact d5Counter_hg_const hM.models_mem _ _
  · have heq := d5StripAll_eq_of_sigmaRDerives hder
    simp only [d5StripAll_d5G, d5StripRight_var] at heq
    have h12 := Term.var.inj (d5G_inj heq)
    omega

/-- Unconditional direction of Lemma 3.2: every identity entailed by `ΣR(S)` holds in all
$\Sigma R$-models of `S`. -/
theorem semModelsSigmaR_of_semModels_sigmaRClosure {S : Set (L.Equation α)} {t s : L.Term α}
    (h : SemModels (sigmaRClosure S) t s) :
    SemModelsSigmaR S t s :=
  fun M _ hM ↦ h M fun _ he ↦ he.sound M hM

/-- **Lemma 3.2** (`\label{l-4.2.}`, `main.tex:1144-1152`): over an infinite variable type `α` and
under `D_5`-closure of `ΣR(S)`, `S ⊨_{ΣR} t ≈ s ↔ ΣR(S) ⊨ t ≈ s`, deduced from Theorem 3.2,
Lemma 3.1, and Birkhoff completeness. -/
theorem semModelsSigmaR_iff_semModels_sigmaRClosure [Infinite α] {S : Set (L.Equation α)}
    (hd5 : ∀ {t s r : L.Term α} {p : List ℕ},
      (t, s) ∈ sigmaRClosure S → subtermAt r p = some t →
      (replaceAt r p s, r) ∈ sigmaRClosure S)
    (t s : L.Term α) :
    SemModelsSigmaR S t s ↔ SemModels (sigmaRClosure S) t s := by
  rw [semModelsSigmaR_iff_sigmaRDerives hd5, sigmaRDerives_iff_dDerives_sigmaRClosure hd5,
    dDerives_iff_semModels]

end SigmaRClosure

end Papers.arxiv_0802_2385
