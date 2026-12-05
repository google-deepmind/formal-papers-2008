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

public import Papers.arxiv_0802_2385.RectangularBands
public import Papers.arxiv_0802_2385.StableVarieties

/-!
# Semigroup Counterexamples, Globally Invariant Congruences, and Stable vs. Solid Varieties

This module formalizes the remaining results of Section 3 of Slavcho Shtrakov, *Essential variables
and positions in terms* (`arXiv:0802.2385v1`):

- Semigroups `SG = Mod({f(x₁, f(x₂, x₃)) ≈ f(f(x₁, x₂), x₃)})` (`sgAxioms`): every position of
  every term is `SG`-essential (`sg_sigmaEssPositions_eq_positions`), `D(SG)` is strictly
  contained in `ΣR(SG)` (`dClosure_sgAxioms_ssubset_sigmaRClosure`, Theorem 3.3), and `SG ⊆ RB`
  refutes monotonicity of `ΣR(-)`
  (`theorem3_1_ii_counterexample`, Theorem 3.1 `(ii)`).
- Unamended semantic consequence `SemModelsSigmaRVerbatim` fails soundness on `Σ = ∅` for
  `f(x₁, x₁) ≈ f(x₂, x₂)` in the two-element left-zero band (`theorem3_2_verbatim_counterexample`,
  Theorem 3.2).
- Globally invariant congruences and stable varieties (`IsGloballyInvariant`, `IsStableVariety`,
  Definition 3.3), and stability of rectangular bands `RB`
  (`isGloballyInvariant_dClosure_rbAxioms`, `isStableVariety_rbAxioms`, Example 3.1).
- Hypersubstitutions and solid varieties (`Hypersubstitution`, `applyHypersubst`,
  `IsSolidVariety`), non-solidity of `LA = Mod({f(f(x₁, x₂), x₁) ≈ f(x₁, x₁)})`
  (`laAxioms`, `not_isSolidVariety_laAxioms`, Proposition 3.2), and non-solidity of `RA`, `L0`,
  and `R0` (`raAxioms`, `l0Axioms`,
  `r0Axioms`, `remark3_1_not_solid`, Remark 3.1).

## Main declarations

- `sgAxioms`, `sg_sigmaEssPositions_eq_positions`, `dClosure_sgAxioms_subset_sigmaRClosure`,
  `dClosure_sgAxioms_ssubset_sigmaRClosure`, `var1_eq_var2_mem_sigmaRClosure_sgAxioms`,
  `sigmaRClosure_sgAxioms_eq_univ`, `not_rb_subvariety_sigmaRClosure_sgAxioms`:
  Theorem 3.3 (`\label{t-TCclosure}`, `main.tex:1114-1142`).
- `theorem3_1_ii_counterexample`: Theorem 3.1 `(ii)` counterexample.
- `theorem3_2_verbatim_counterexample`: Theorem 3.2 literal-formula soundness counterexample.
- `IsGloballyInvariant`, `IsStableVariety`: Definition 3.3.
- `isGloballyInvariant_dClosure_rbAxioms`, `isStableVariety_rbAxioms`: Example 3.1.
- `Hypersubstitution`, `applyHypersubst`, `IsSolidVariety`, `laAxioms`,
  `not_isSolidVariety_laAxioms`: Proposition 3.2.
- `raAxioms`, `l0Axioms`, `r0Axioms`, `remark3_1_not_solid`: Remark 3.1.

## Formalization notes

- Theorem 3.1 `(ii)` (`\label{p-TCclosure}`, `main.tex:1004-1005`): monotonicity fails (`SG ⊆ RB`,
  witnessed by `theorem3_1_ii_counterexample`).
- Theorem 3.2 (`\label{t-TCcompleteness}`, `main.tex:978-981, 1018-1085`): literal
  `SemModelsSigmaRVerbatim` is unsound (`theorem3_2_verbatim_counterexample`).
- Semigroup closure `ΣR(SG)` (`main.tex:1139-1141`): iterating `ΣR_1` on
  `f(f(x₁, x₁), x₂) ≈ f(x₁, x₁)` and its left-right dual derives `f(x₁, x₂) ≈ x₁` and
  `f(x₁, x₂) ≈ x₂`, collapsing `ΣR(SG)` to the trivial theory `x₁ ≈ x₂`
  (`var1_eq_var2_mem_sigmaRClosure_sgAxioms`, `sigmaRClosure_sgAxioms_eq_univ`); thus
  `Mod(ΣR(SG))` consists solely of one-element algebras and does not contain nontrivial rectangular
  bands (`not_rb_subvariety_sigmaRClosure_sgAxioms`).
-/

@[expose] public section

universe u v u'

open FirstOrder FirstOrder.Language

namespace Papers.arxiv_0802_2385

/-! ### Semigroup Counterexamples (Theorem 3.3 and Theorem 3.2) -/

section SemigroupExamples

/-- Defining associativity axiom of the variety `SG` of semigroups (`main.tex:1116-1117`):
`f(x₁, f(x₂, x₃)) ≈ f(f(x₁, x₂), x₃)`. -/
def sgAxioms : Set (magmaLang.Equation ℕ) :=
  { (binApp (.var 1) (binApp (.var 2) (.var 3)), binApp (binApp (.var 1) (.var 2)) (.var 3)) }

/-- Definitional unfolding of `sgAxioms`. -/
theorem sgAxioms_def :
    sgAxioms =
      { (binApp (.var 1) (binApp (.var 2) (.var 3)),
          binApp (binApp (.var 1) (.var 2)) (.var 3)) } := rfl

/-- Free-semigroup structure on `List ℕ` via list concatenation. -/
@[instance_reducible]
private def listSemigroupStructure : magmaLang.Structure (List ℕ) where
  funMap {n} f xs := match n, f with
    | 2, () => xs 0 ++ xs 1
    | 0, f => f.elim
    | 1, f => f.elim
    | _ + 3, f => f.elim
  RelMap r _ := Empty.elim r

private lemma listSemigroupStructure_satisfies_sgAxioms :
    ∀ e ∈ sgAxioms,
      @SatisfiesEquation magmaLang (List ℕ) listSemigroupStructure ℕ e.1 e.2 := by
  intro e he w
  simp only [sgAxioms, Set.mem_singleton_iff] at he
  subst he
  simp [binApp_def, Term.realize_func, Structure.funMap, List.append_assoc]

private lemma length_realize_listSemigroup_pos (t : magmaLang.Term ℕ) :
    1 ≤ (@Term.realize magmaLang (List ℕ) listSemigroupStructure ℕ (fun n ↦ [n]) t).length := by
  induction t with
  | var x => simp [Term.realize_var]
  | @func n f ts ih =>
    match n, f with
    | 2, () =>
      simp only [Term.realize_func, Structure.funMap, List.length_append]
      have h0 := ih 0; have h1 := ih 1; omega
    | 0, f => exact Empty.elim f
    | 1, f => exact Empty.elim f
    | n + 3, f => exact Empty.elim f

private lemma length_realize_listSemigroup_eq_one_iff (t : magmaLang.Term ℕ) :
    (@Term.realize magmaLang (List ℕ) listSemigroupStructure ℕ (fun n ↦ [n]) t).length = 1 ↔
      ∃ x, t = .var x := by
  cases t with
  | var x => simp [Term.realize_var]
  | @func n f ts =>
    match n, f with
    | 2, () =>
      simp only [Term.realize_func, Structure.funMap, List.length_append, reduceCtorEq,
        exists_false, iff_false]
      have h0 := length_realize_listSemigroup_pos (ts 0)
      have h1 := length_realize_listSemigroup_pos (ts 1)
      omega
    | 0, f => exact Empty.elim f
    | 1, f => exact Empty.elim f
    | n + 3, f => exact Empty.elim f

private lemma mem_realize_listSemigroup_iff {t : magmaLang.Term ℕ} {x : ℕ} :
    x ∈ @Term.realize magmaLang (List ℕ) listSemigroupStructure ℕ (fun n ↦ [n]) t ↔
      x ∈ varSet t := by
  induction t with
  | var y =>
    simp [Term.realize_var]
  | @func n f ts ih =>
    match n, f with
    | 2, () =>
      simp [Term.realize_func, Structure.funMap, mem_varSet_func, Fin.exists_fin_two, ih 0, ih 1]
    | 0, f => exact Empty.elim f
    | 1, f => exact Empty.elim f
    | n + 3, f => exact Empty.elim f

private lemma realize_listSemigroup_replaceAt_ne {t : magmaLang.Term ℕ} {p : List ℕ}
    (hp : p ∈ positions t) {y : ℕ} (hy : y ∉ varSet t) :
    @Term.realize magmaLang (List ℕ) listSemigroupStructure ℕ (fun n ↦ [n])
        (replaceAt t p (.var y)) ≠
      @Term.realize magmaLang (List ℕ) listSemigroupStructure ℕ (fun n ↦ [n]) t := by
  induction t generalizing p with
  | var x =>
    rw [mem_positions_var] at hp; subst hp
    intro heq
    simp only [replaceAt_nil, Term.realize_var, List.singleton_inj] at heq
    exact hy (by simp [heq])
  | @func n f ts ih =>
    match n, f with
    | 2, () =>
      rw [mem_positions_func] at hp
      rcases hp with rfl | ⟨i, q, hq, rfl⟩
      · intro heq
        have hy_mem : y ∈ @Term.realize magmaLang (List ℕ) listSemigroupStructure ℕ
            (fun n ↦ [n]) (replaceAt (Term.func (L := magmaLang) (l := 2) () ts) [] (.var y)) := by
          simp [replaceAt_nil, Term.realize_var]
        rw [heq, mem_realize_listSemigroup_iff] at hy_mem
        exact hy hy_mem
      · fin_cases i
        · change @Term.realize magmaLang (List ℕ) listSemigroupStructure ℕ (fun n ↦ [n])
              (replaceAt (binApp (ts 0) (ts 1)) (1 :: q) (.var y)) ≠
            @Term.realize magmaLang (List ℕ) listSemigroupStructure ℕ (fun n ↦ [n])
              (binApp (ts 0) (ts 1))
          rw [replaceAt_binApp_one]
          simp only [binApp_def, Term.realize_func, Structure.funMap, Matrix.cons_val_zero,
            Matrix.cons_val_one, ne_eq, List.append_cancel_right_eq]
          exact ih 0 hq (fun h ↦ hy ((mem_varSet_func _ _).mpr ⟨0, h⟩))
        · change @Term.realize magmaLang (List ℕ) listSemigroupStructure ℕ (fun n ↦ [n])
              (replaceAt (binApp (ts 0) (ts 1)) (2 :: q) (.var y)) ≠
            @Term.realize magmaLang (List ℕ) listSemigroupStructure ℕ (fun n ↦ [n])
              (binApp (ts 0) (ts 1))
          rw [replaceAt_binApp_two]
          simp only [binApp_def, Term.realize_func, Structure.funMap, Matrix.cons_val_zero,
            Matrix.cons_val_one, ne_eq, List.append_cancel_left_eq]
          exact ih 1 hq (fun h ↦ hy ((mem_varSet_func _ _).mpr ⟨1, h⟩))
    | 0, f => exact Empty.elim f
    | 1, f => exact Empty.elim f
    | n + 3, f => exact Empty.elim f

/-- Every position of every term is `SG`-essential (`PEss(z, SG) = Pos(z)`, `main.tex:1129`). -/
theorem sg_sigmaEssPositions_eq_positions (z : magmaLang.Term ℕ) :
    sigmaEssPositions sgAxioms z = positions z := by
  ext p
  refine ⟨fun hp ↦ hp.1, fun hp ↦ ?_⟩
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset z.varFinset
  have hyz : y ∉ varSet z := fun h ↦ hy (mem_varSet_iff_mem_varFinset.mp h)
  refine mem_sigmaEssPositions_iff.mpr ⟨hp, .var y, fun hsem ↦ ?_⟩
  have hsat := @hsem (List ℕ) listSemigroupStructure listSemigroupStructure_satisfies_sgAxioms
    (fun n ↦ [n])
  exact realize_listSemigroup_replaceAt_ne hp hyz hsat.symm

private lemma subtermAt_replaceAt_eq_var_iff {r : magmaLang.Term ℕ} {p q : List ℕ}
    (hp : p ∈ positions r) {y : ℕ} (hy : y ∉ varSet r) :
    subtermAt (replaceAt r p (.var y)) q = some (.var y) ↔ q = p := by
  refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
  · induction r generalizing p q with
    | var x =>
      rw [mem_positions_var] at hp; subst hp
      cases q with
      | nil => rfl
      | cons _ _ => simp [replaceAt_nil] at hq
    | func f ts ih =>
      rw [mem_positions_func] at hp
      rcases hp with rfl | ⟨i, p', hp', rfl⟩
      · cases q with
        | nil => rfl
        | cons _ _ => simp [replaceAt_nil] at hq
      · cases q with
        | nil =>
          rw [replaceAt_func_cons, subtermAt_nil] at hq
          simp at hq
        | cons kq q' =>
          rw [replaceAt_func_cons] at hq
          rw [subtermAt_func_cons_def] at hq
          split_ifs at hq with hkq
          by_cases hi : childIndex kq hkq = i
          · rw [hi, Function.update_self] at hq
            have hq' := ih i hp' (fun h ↦ hy ((mem_varSet_func f ts).mpr ⟨i, h⟩)) hq
            subst hq'
            have hkeq : kq = i.val + 1 := by
              have hv := congrArg Fin.val hi; simp only [childIndex_def] at hv; omega
            subst hkeq; rfl
          · rw [Function.update_of_ne hi] at hq
            have hy_sub : y ∈ varSet (Term.var (L := magmaLang) y) := by simp
            have hy_not : y ∉ varSet (ts (childIndex kq hkq)) :=
              fun h ↦ hy ((mem_varSet_func f ts).mpr ⟨childIndex kq hkq, h⟩)
            exfalso
            have hmem : ∀ (z : magmaLang.Term ℕ) (qs : List ℕ) (w : magmaLang.Term ℕ),
                subtermAt z qs = some w → y ∉ varSet z → y ∉ varSet w := by
              intro z qs w hs hyz
              induction z generalizing qs with
              | var x => cases qs with
                | nil => simp only [subtermAt_nil, Option.some.injEq] at hs; subst hs; exact hyz
                | cons _ _ => simp at hs
              | func g gs ihg => cases qs with
                | nil => simp only [subtermAt_nil, Option.some.injEq] at hs; subst hs; exact hyz
                | cons k1 q1 =>
                  rw [subtermAt_func_cons_def] at hs
                  split_ifs at hs with hk1
                  exact ihg (childIndex k1 hk1) q1 hs
                    (fun h ↦ hyz ((mem_varSet_func g gs).mpr ⟨_, h⟩))
            exact hmem _ _ _ hq hy_not hy_sub
  · subst hq
    exact subtermAt_replaceAt_self hp

private lemma sg_semModels_var_iff {w : magmaLang.Term ℕ} {y : ℕ} :
    SemModels sgAxioms w (.var y) ↔ w = .var y := by
  refine ⟨fun hsem ↦ ?_, fun h ↦ h ▸ SemModels.refl sgAxioms _⟩
  have hsat := @hsem (List ℕ) listSemigroupStructure listSemigroupStructure_satisfies_sgAxioms
    (fun n ↦ [n])
  simp only [Term.realize_var] at hsat
  have hlen : (@Term.realize magmaLang (List ℕ) listSemigroupStructure ℕ (fun n ↦ [n]) w).length =
      1 := by rw [hsat]; rfl
  obtain ⟨x, rfl⟩ := (length_realize_listSemigroup_eq_one_iff w).mp hlen
  simp only [Term.realize_var, List.singleton_inj] at hsat
  rw [hsat]

/-- Every $D$-derivable identity of semigroups lies in `ΣR(SG)` (`D(SG) ⊆ ΣR(SG)`,
`main.tex:1137-1138`). -/
theorem dClosure_sgAxioms_subset_sigmaRClosure :
    dClosure sgAxioms ⊆ sigmaRClosure sgAxioms := by
  intro ⟨t, s⟩ h
  change DDerives sgAxioms t s at h
  change SigmaRDerives sgAxioms t s
  induction h with
  | of_mem h => exact SigmaRDerives.mem h
  | d1 t => exact SigmaRDerives.d1 t
  | d2 _ ih => exact SigmaRDerives.d2 ih
  | d3 _ _ ih₁ ih₂ => exact SigmaRDerives.d3 ih₁ ih₂
  | d4 x r _ ih => exact SigmaRDerives.d4 ih x r
  | @d5 t0 s0 r p _ hsub ih =>
    have hp : p ∈ positions r :=
      isSome_subtermAt_iff_mem_positions.mp (by rw [hsub]; rfl)
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset r.varFinset
    have hyr : y ∉ varSet r := fun h ↦ hy (mem_varSet_iff_mem_varFinset.mp h)
    let u := replaceAt r p (.var y)
    have hp_pos_u : p ∈ positions u := by
      have hp_copy := hp
      clear hp hsub ih hy hyr
      induction r generalizing p with
      | var x => rw [mem_positions_var] at hp_copy; subst hp_copy; exact nil_mem_positions _
      | func f ts ih_r =>
        rw [mem_positions_func] at hp_copy
        rcases hp_copy with rfl | ⟨i, q, hq, rfl⟩
        · exact nil_mem_positions _
        · dsimp only [u]; rw [replaceAt_func_cons, mem_positions_func]
          exact Or.inr ⟨i, q, by rw [Function.update_self]; exact ih_r i hq, rfl⟩
    have hy_sub_u : (.var y : magmaLang.Term ℕ) ∈ sigmaEssSubterms sgAxioms u :=
      ⟨p, (sg_sigmaEssPositions_eq_positions u).symm ▸ hp_pos_u, subtermAt_replaceAt_self hp⟩
    have hmin_u : ∀ q, q ∈ ([p] : List (List ℕ)) ↔ q ∈ minSigmaPositions sgAxioms u (.var y) := by
      intro q
      simp only [List.mem_singleton]
      constructor
      · rintro rfl
        refine ⟨⟨hp_pos_u, .var y, subtermAt_replaceAt_self hp, SemModels.refl _ _⟩,
          fun q' hq' ⟨_, hne⟩ ↦ ?_⟩
        obtain ⟨_, w, hsub_q, hsem_w⟩ := hq'
        obtain rfl := sg_semModels_var_iff.mp hsem_w.symm
        exact hne ((subtermAt_replaceAt_eq_var_iff hp hyr).mp hsub_q)
      · intro hq
        obtain ⟨_, w, hsub_q, hsem_w⟩ := hq.1
        obtain rfl := sg_semModels_var_iff.mp hsem_w.symm
        exact (subtermAt_replaceAt_eq_var_iff hp hyr).mp hsub_q
    have hcomp_w : ∀ z : magmaLang.Term ℕ, sigmaComp sgAxioms u (.var y) z = replaceAt r p z := by
      intro z
      rw [sigmaComp_eq_replaceAtList sgAxioms u (.var y) z [p] (List.nodup_singleton p) hmin_u,
        replaceAtList_cons, replaceAtList_nil]
      dsimp only [u]
      clear hp hp_pos_u hy_sub_u hmin_u hsub ih hy hyr
      induction r generalizing p with
      | var x => cases p <;> simp [replaceAt_nil, replaceAt_var_cons]
      | func f ts ih_r => cases p with
        | nil => simp [replaceAt_nil]
        | cons k q =>
          rw [replaceAt_func_cons_def]
          split_ifs with hk
          · rw [replaceAt_func_cons_def, replaceAt_func_cons_def, dite_eq_left hk, dite_eq_left hk]
            simp only [Function.update_self, Function.update_idem, ih_r]
          · rw [replaceAt_func_cons_def, dite_eq_right (fun h ↦ absurd h hk)]
    have hstep := SigmaRDerives.sigmaR1 (SigmaRDerives.d1 u) (SigmaRDerives.d1 (.var y))
      ih hy_sub_u hy_sub_u
    rw [hcomp_w t0, hcomp_w s0] at hstep
    have hrt : replaceAt r p t0 = r := by
      clear hp hp_pos_u hy_sub_u hmin_u hcomp_w hstep ih hy hyr
      induction r generalizing p with
      | var x => cases p with
        | nil => simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub; rfl
        | cons _ _ => simp at hsub
      | func f ts ih_r => cases p with
        | nil => simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub; rfl
        | cons k q =>
          rw [subtermAt_func_cons_def] at hsub
          split_ifs at hsub with hk
          rw [replaceAt_func_cons_def, dite_eq_left hk]
          simp only [Term.func.injEq, heq_eq_eq, true_and]
          funext i
          by_cases hi : i = childIndex k hk
          · subst hi; rw [Function.update_self]; exact ih_r (childIndex k hk) hsub
          · rw [Function.update_of_ne hi]
    rw [hrt] at hstep
    exact SigmaRDerives.d2 hstep

/-- Witness identity `f(f(x₁, x₁), x₂) ≈ f(x₁, x₁)` from `main.tex:1132-1137`. -/
private def sgStrictWitness : magmaLang.Equation ℕ :=
  (binApp (binApp (.var 1) (.var 1)) (.var 2), binApp (.var 1) (.var 1))

private lemma sgStrictWitness_mem_sigmaRClosure :
    sgStrictWitness ∈ sigmaRClosure sgAxioms := by
  let t := binApp (binApp (binApp (.var 1) (.var 2)) (.var 1)) (.var 2)
  let s := binApp (binApp (.var 1) (.var 2)) (binApp (.var 1) (.var 2))
  let r := binApp (.var 1) (.var 2)
  have ht_pos : ∀ q0 ∈ positionsFinset t,
      q0 = [] ∨ q0 = [1] ∨ q0 = [1, 1] ∨ q0 = [1, 1, 1] ∨
        q0 = [1, 1, 2] ∨ q0 = [1, 2] ∨ q0 = [2] := by
    decide
  have hs_pos : ∀ q0 ∈ positionsFinset s,
      q0 = [] ∨ q0 = [1] ∨ q0 = [1, 1] ∨ q0 = [1, 2] ∨
        q0 = [2] ∨ q0 = [2, 1] ∨ q0 = [2, 2] := by
    decide
  have hts : SigmaRDerives sgAxioms t s := by
    have hmem : (t, s) ∈ sigmaRClosure sgAxioms := by
      apply dClosure_sgAxioms_subset_sigmaRClosure
      let σ : ℕ → magmaLang.Term ℕ := fun k ↦ match k with
        | 1 => binApp (.var 1) (.var 2)
        | 2 => .var 1
        | 3 => .var 2
        | _ => .var 1
      have hsub_ax : DDerives sgAxioms
          ((binApp (.var 1) (binApp (.var 2) (.var 3))).subst σ)
          ((binApp (binApp (.var 1) (.var 2)) (.var 3)).subst σ) :=
        DDerives.subst (DDerives.of_mem (Set.mem_singleton _)) σ
      have hsub_bin : ∀ (a b : magmaLang.Term ℕ),
          (binApp a b).subst σ = binApp (a.subst σ) (b.subst σ) := by
        intro a b
        simp only [binApp_def, Term.subst, Term.func.injEq, heq_eq_eq, true_and]
        funext i; fin_cases i <;> rfl
      have hl : (binApp (.var 1) (binApp (.var 2) (.var 3))).subst σ = s := by
        simp [s, hsub_bin, σ]
      have hr : (binApp (binApp (.var 1) (.var 2)) (.var 3)).subst σ = t := by
        simp [t, hsub_bin, σ]
      rw [hl, hr] at hsub_ax
      exact hsub_ax.d2
    exact hmem
  have hr_t : r ∈ sigmaEssSubterms sgAxioms t :=
    ⟨[1, 1], (sg_sigmaEssPositions_eq_positions t).symm ▸
      by rw [← mem_positionsFinset_iff]; decide, rfl⟩
  have hr_s : r ∈ sigmaEssSubterms sgAxioms s :=
    ⟨[1], (sg_sigmaEssPositions_eq_positions s).symm ▸
      by rw [← mem_positionsFinset_iff]; decide, rfl⟩
  have hmin_t : ∀ q, q ∈ ([([1, 1] : List ℕ)]) ↔ q ∈ minSigmaPositions sgAxioms t r := by
    intro q
    simp only [List.mem_singleton]
    have h11_sig : [1, 1] ∈ sigmaPositions sgAxioms t r :=
      ⟨by rw [← mem_positionsFinset_iff]; decide, r, rfl, SemModels.refl _ _⟩
    constructor
    · rintro rfl
      refine ⟨h11_sig, fun q' hq' ⟨hpref, hne⟩ ↦ ?_⟩
      obtain ⟨hq'_pos, w, hsub_q, hsem_w⟩ := hq'
      have hlen :
          (@Term.realize magmaLang (List ℕ) listSemigroupStructure ℕ (fun n ↦ [n]) w).length =
            2 := by
        have hsat :=
          @hsem_w (List ℕ) listSemigroupStructure listSemigroupStructure_satisfies_sgAxioms
            (fun n ↦ [n])
        rw [← hsat]; rfl
      rcases ht_pos q' (mem_positionsFinset_iff.mpr hq'_pos) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [t, subtermAt_nil, subtermAt_binApp_one, subtermAt_binApp_two,
        Option.some.injEq] at hsub_q
      all_goals subst hsub_q
      all_goals simp [binApp_def, Term.realize_func, Term.realize_var, Structure.funMap] at hlen
      exact hne rfl
    · intro hq
      obtain ⟨hq_pos, w, hsub_q, hsem_w⟩ := hq.1
      have hlen :
          (@Term.realize magmaLang (List ℕ) listSemigroupStructure ℕ (fun n ↦ [n]) w).length =
            2 := by
        have hsat :=
          @hsem_w (List ℕ) listSemigroupStructure listSemigroupStructure_satisfies_sgAxioms
            (fun n ↦ [n])
        rw [← hsat]; rfl
      rcases ht_pos q (mem_positionsFinset_iff.mpr hq_pos) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [t, subtermAt_nil, subtermAt_binApp_one, subtermAt_binApp_two,
        Option.some.injEq] at hsub_q
      all_goals subst hsub_q
      all_goals simp [binApp_def, Term.realize_func, Term.realize_var, Structure.funMap] at hlen
      rfl
  have hmin_s :
      ∀ q, q ∈ ([([1] : List ℕ), ([2] : List ℕ)]) ↔ q ∈ minSigmaPositions sgAxioms s r := by
    intro q
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    have h1_sig : [1] ∈ sigmaPositions sgAxioms s r :=
      ⟨by rw [← mem_positionsFinset_iff]; decide, r, rfl, SemModels.refl _ _⟩
    have h2_sig : [2] ∈ sigmaPositions sgAxioms s r :=
      ⟨by rw [← mem_positionsFinset_iff]; decide, r, rfl, SemModels.refl _ _⟩
    constructor
    · rintro (rfl | rfl)
      · refine ⟨h1_sig, fun q' hq' ⟨hpref, hne⟩ ↦ ?_⟩
        cases q' with
        | nil =>
          obtain ⟨_, w, hsub_q, hsem_w⟩ := hq'
          simp only [s, subtermAt_nil, Option.some.injEq] at hsub_q; subst hsub_q
          have hsat := @hsem_w (List ℕ) listSemigroupStructure
            listSemigroupStructure_satisfies_sgAxioms (fun n ↦ [n])
          simp [r, binApp_def, Term.realize_func, Term.realize_var, Structure.funMap] at hsat
        | cons a bs =>
          cases bs with
          | nil =>
            have h1 : a = 1 := by simpa using hpref
            subst h1; exact hne rfl
          | cons _ _ => simp at hpref
      · refine ⟨h2_sig, fun q' hq' ⟨hpref, hne⟩ ↦ ?_⟩
        cases q' with
        | nil =>
          obtain ⟨_, w, hsub_q, hsem_w⟩ := hq'
          simp only [s, subtermAt_nil, Option.some.injEq] at hsub_q; subst hsub_q
          have hsat := @hsem_w (List ℕ) listSemigroupStructure
            listSemigroupStructure_satisfies_sgAxioms (fun n ↦ [n])
          simp [r, binApp_def, Term.realize_func, Term.realize_var, Structure.funMap] at hsat
        | cons a bs =>
          cases bs with
          | nil =>
            have h2 : a = 2 := by simpa using hpref
            subst h2; exact hne rfl
          | cons _ _ => simp at hpref
    · intro hq
      obtain ⟨hq_pos, w, hsub_q, hsem_w⟩ := hq.1
      have hlen :
          (@Term.realize magmaLang (List ℕ) listSemigroupStructure ℕ (fun n ↦ [n]) w).length =
            2 := by
        have hsat :=
          @hsem_w (List ℕ) listSemigroupStructure listSemigroupStructure_satisfies_sgAxioms
            (fun n ↦ [n])
        rw [← hsat]; rfl
      rcases hs_pos q (mem_positionsFinset_iff.mpr hq_pos) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [s, subtermAt_nil, subtermAt_binApp_one, subtermAt_binApp_two,
        Option.some.injEq] at hsub_q
      all_goals subst hsub_q
      all_goals simp [binApp_def, Term.realize_func, Term.realize_var, Structure.funMap] at hlen
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hcomp_t : sigmaComp sgAxioms t r (.var 1) = sgStrictWitness.1 := by
    rw [sigmaComp_eq_replaceAtList sgAxioms t r (.var 1) [([1, 1] : List ℕ)] (by decide) hmin_t]
    simp [t, sgStrictWitness, replaceAt_binApp_one, replaceAt_nil]
  have hcomp_s : sigmaComp sgAxioms s r (.var 1) = sgStrictWitness.2 := by
    rw [sigmaComp_eq_replaceAtList sgAxioms s r (.var 1) [([1] : List ℕ), ([2] : List ℕ)]
      (by decide) hmin_s]
    simp [s, sgStrictWitness, replaceAt_binApp_one, replaceAt_binApp_two,
      replaceAt_nil]
  have hres := SigmaRDerives.sigmaR1 hts (SigmaRDerives.d1 r) (SigmaRDerives.d1 (.var 1)) hr_t hr_s
  rw [hcomp_t, hcomp_s] at hres
  exact hres

private lemma sgStrictWitness_notMem_dClosure :
    sgStrictWitness ∉ dClosure sgAxioms := by
  intro hmem
  have hsem := (dDerives_iff_semModels).mp hmem
  have hsat := @hsem (List ℕ) listSemigroupStructure listSemigroupStructure_satisfies_sgAxioms
    (fun n ↦ [n])
  simp [sgStrictWitness, binApp_def, Term.realize_func, Term.realize_var, Structure.funMap] at hsat

/-- **Theorem 3.3 (`D(SG) ⊂ ΣR(SG)`)** (`\label{t-TCclosure}`, `main.tex:1114-1142`): for the
variety `SG` of semigroups, the deductive closure `D(SG)` is a strict subset of `ΣR(SG)`. -/
theorem dClosure_sgAxioms_ssubset_sigmaRClosure :
    dClosure sgAxioms ⊂ sigmaRClosure sgAxioms :=
  ⟨dClosure_sgAxioms_subset_sigmaRClosure,
    fun hsub ↦ sgStrictWitness_notMem_dClosure (hsub sgStrictWitness_mem_sigmaRClosure)⟩

private lemma sg_binApp_two_eq (ts : Fin 2 → magmaLang.Term ℕ) :
    Term.func (L := magmaLang) (l := 2) (() : magmaLang.Functions 2) ts =
      binApp (ts 0) (ts 1) := by
  rw [binApp_def]
  congr 1; funext i; fin_cases i <;> rfl

private lemma sg_not_semModels_of_len_ne {a b : magmaLang.Term ℕ}
    (hne : (@Term.realize magmaLang (List ℕ) listSemigroupStructure ℕ (fun n ↦ [n]) a).length ≠
      (@Term.realize magmaLang (List ℕ) listSemigroupStructure ℕ (fun n ↦ [n]) b).length) :
    ¬ SemModels sgAxioms a b := by
  intro hsem
  have hsat :=
    @hsem (List ℕ) listSemigroupStructure listSemigroupStructure_satisfies_sgAxioms (fun n ↦ [n])
  exact hne (congrArg List.length hsat)

private lemma sgLeftZero_mem_sigmaRClosure :
    (binApp (.var 1) (.var 2), .var 1) ∈ sigmaRClosure sgAxioms := by
  let r₁ := binApp (.var 1) (.var 1)
  let t₁ := binApp r₁ (.var 2)
  have hts : SigmaRDerives sgAxioms t₁ r₁ := sgStrictWitness_mem_sigmaRClosure
  have hr_t₁ : r₁ ∈ sigmaEssSubterms sgAxioms t₁ :=
    ⟨[1], (sg_sigmaEssPositions_eq_positions t₁).symm ▸
      by rw [← mem_positionsFinset_iff]; decide, rfl⟩
  have hr_s₁ : r₁ ∈ sigmaEssSubterms sgAxioms r₁ :=
    ⟨[], (sg_sigmaEssPositions_eq_positions r₁).symm ▸ nil_mem_positions r₁, rfl⟩
  have hnot_t₁ : ¬ SemModels sgAxioms t₁ r₁ := sg_not_semModels_of_len_ne (by
    simp [t₁, r₁, binApp_def, Term.realize_func, Term.realize_var, Structure.funMap])
  have hnot_x2 : ¬ SemModels sgAxioms (.var 2) r₁ := sg_not_semModels_of_len_ne (by
    simp [r₁, binApp_def, Term.realize_func, Term.realize_var, Structure.funMap])
  have hstep := SigmaRDerives.sigmaR1 hts (SigmaRDerives.d1 r₁) (SigmaRDerives.d1 (.var 1))
    hr_t₁ hr_s₁
  have ht_comp : sigmaComp sgAxioms t₁ r₁ (.var 1) = binApp (.var 1) (.var 2) := by
    dsimp only [t₁]
    rw [binApp_def, sigmaComp_func_of_not_semModels _ _ hnot_t₁, sg_binApp_two_eq]
    change binApp (sigmaComp sgAxioms r₁ r₁ (.var 1))
      (sigmaComp sgAxioms (.var 2) r₁ (.var 1)) = binApp (.var 1) (.var 2)
    rw [sigmaComp_of_semModels (SemModels.refl _ r₁),
      sigmaComp_var_of_not_semModels 2 hnot_x2]
  have hs_comp : sigmaComp sgAxioms r₁ r₁ (.var 1) = .var 1 :=
    sigmaComp_of_semModels (SemModels.refl _ r₁) (.var 1)
  rwa [ht_comp, hs_comp] at hstep

private lemma sgRightZero_mem_sigmaRClosure :
    (binApp (.var 1) (.var 2), .var 2) ∈ sigmaRClosure sgAxioms := by
  let r₂ := binApp (.var 1) (.var 2)
  let t₂ := binApp (.var 1) (binApp (.var 2) r₂)
  let s₂ := binApp r₂ r₂
  have hts₂ : SigmaRDerives sgAxioms t₂ s₂ := by
    change (t₂, s₂) ∈ sigmaRClosure sgAxioms
    apply dClosure_sgAxioms_subset_sigmaRClosure
    let σ : ℕ → magmaLang.Term ℕ := fun k ↦ match k with
      | 1 => .var 1
      | 2 => .var 2
      | 3 => r₂
      | _ => .var 1
    have hsub_ax : DDerives sgAxioms
        ((binApp (.var 1) (binApp (.var 2) (.var 3))).subst σ)
        ((binApp (binApp (.var 1) (.var 2)) (.var 3)).subst σ) :=
      DDerives.subst (DDerives.of_mem (Set.mem_singleton _)) σ
    have hsub_bin : ∀ (a b : magmaLang.Term ℕ),
        (binApp a b).subst σ = binApp (a.subst σ) (b.subst σ) := by
      intro a b
      simp only [binApp_def, Term.subst, Term.func.injEq, heq_eq_eq, true_and]
      funext i; fin_cases i <;> rfl
    have hl : (binApp (.var 1) (binApp (.var 2) (.var 3))).subst σ = t₂ := by
      simp [t₂, r₂, hsub_bin, σ]
    have hr : (binApp (binApp (.var 1) (.var 2)) (.var 3)).subst σ = s₂ := by
      simp [s₂, r₂, hsub_bin, σ]
    rwa [hl, hr] at hsub_ax
  have hr_t₂ : r₂ ∈ sigmaEssSubterms sgAxioms t₂ :=
    ⟨[2, 2], (sg_sigmaEssPositions_eq_positions t₂).symm ▸
      by rw [← mem_positionsFinset_iff]; decide, rfl⟩
  have hr_s₂ : r₂ ∈ sigmaEssSubterms sgAxioms s₂ :=
    ⟨[1], (sg_sigmaEssPositions_eq_positions s₂).symm ▸
      by rw [← mem_positionsFinset_iff]; decide, rfl⟩
  have hnot_t₂ : ¬ SemModels sgAxioms t₂ r₂ := sg_not_semModels_of_len_ne (by
    simp [t₂, r₂, binApp_def, Term.realize_func, Term.realize_var, Structure.funMap])
  have hnot_2r₂ : ¬ SemModels sgAxioms (binApp (.var 2) r₂) r₂ := sg_not_semModels_of_len_ne (by
    simp [r₂, binApp_def, Term.realize_func, Term.realize_var, Structure.funMap])
  have hnot_x1_r₂ : ¬ SemModels sgAxioms (.var 1) r₂ := sg_not_semModels_of_len_ne (by
    simp [r₂, binApp_def, Term.realize_func, Term.realize_var, Structure.funMap])
  have hnot_x2_r₂ : ¬ SemModels sgAxioms (.var 2) r₂ := sg_not_semModels_of_len_ne (by
    simp [r₂, binApp_def, Term.realize_func, Term.realize_var, Structure.funMap])
  have hnot_s₂ : ¬ SemModels sgAxioms s₂ r₂ := sg_not_semModels_of_len_ne (by
    simp [s₂, r₂, binApp_def, Term.realize_func, Term.realize_var, Structure.funMap])
  have hstep₂ := SigmaRDerives.sigmaR1 hts₂ (SigmaRDerives.d1 r₂) (SigmaRDerives.d1 (.var 2))
    hr_t₂ hr_s₂
  have ht₂_comp : sigmaComp sgAxioms t₂ r₂ (.var 2) =
      binApp (.var 1) (binApp (.var 2) (.var 2)) := by
    dsimp only [t₂]
    rw [binApp_def, sigmaComp_func_of_not_semModels _ _ hnot_t₂, sg_binApp_two_eq]
    change binApp (sigmaComp sgAxioms (.var 1) r₂ (.var 2))
      (sigmaComp sgAxioms (binApp (.var 2) r₂) r₂ (.var 2)) =
      binApp (.var 1) (binApp (.var 2) (.var 2))
    rw [sigmaComp_var_of_not_semModels 1 hnot_x1_r₂]
    congr 1
    rw [binApp_def, sigmaComp_func_of_not_semModels _ _ hnot_2r₂, sg_binApp_two_eq]
    change binApp (sigmaComp sgAxioms (.var 2) r₂ (.var 2))
      (sigmaComp sgAxioms r₂ r₂ (.var 2)) = binApp (.var 2) (.var 2)
    rw [sigmaComp_var_of_not_semModels 2 hnot_x2_r₂,
      sigmaComp_of_semModels (SemModels.refl _ r₂)]
  have hs₂_comp : sigmaComp sgAxioms s₂ r₂ (.var 2) = binApp (.var 2) (.var 2) := by
    dsimp only [s₂]
    rw [binApp_def, sigmaComp_func_of_not_semModels _ _ hnot_s₂, sg_binApp_two_eq]
    change binApp (sigmaComp sgAxioms r₂ r₂ (.var 2))
      (sigmaComp sgAxioms r₂ r₂ (.var 2)) = binApp (.var 2) (.var 2)
    rw [sigmaComp_of_semModels (SemModels.refl _ r₂)]
  rw [ht₂_comp, hs₂_comp] at hstep₂
  let r₃ := binApp (.var 2) (.var 2)
  let t₃ := binApp (.var 1) r₃
  have hr_t₃ : r₃ ∈ sigmaEssSubterms sgAxioms t₃ :=
    ⟨[2], (sg_sigmaEssPositions_eq_positions t₃).symm ▸
      by rw [← mem_positionsFinset_iff]; decide, rfl⟩
  have hr_s₃ : r₃ ∈ sigmaEssSubterms sgAxioms r₃ :=
    ⟨[], (sg_sigmaEssPositions_eq_positions r₃).symm ▸ nil_mem_positions r₃, rfl⟩
  have hnot_t₃ : ¬ SemModels sgAxioms t₃ r₃ := sg_not_semModels_of_len_ne (by
    simp [t₃, r₃, binApp_def, Term.realize_func, Term.realize_var, Structure.funMap])
  have hnot_x1_r₃ : ¬ SemModels sgAxioms (.var 1) r₃ := sg_not_semModels_of_len_ne (by
    simp [r₃, binApp_def, Term.realize_func, Term.realize_var, Structure.funMap])
  have hstep₃ := SigmaRDerives.sigmaR1 hstep₂ (SigmaRDerives.d1 r₃) (SigmaRDerives.d1 (.var 2))
    hr_t₃ hr_s₃
  have ht₃_comp : sigmaComp sgAxioms t₃ r₃ (.var 2) = binApp (.var 1) (.var 2) := by
    dsimp only [t₃]
    rw [binApp_def, sigmaComp_func_of_not_semModels _ _ hnot_t₃, sg_binApp_two_eq]
    change binApp (sigmaComp sgAxioms (.var 1) r₃ (.var 2))
      (sigmaComp sgAxioms r₃ r₃ (.var 2)) = binApp (.var 1) (.var 2)
    rw [sigmaComp_var_of_not_semModels 1 hnot_x1_r₃,
      sigmaComp_of_semModels (SemModels.refl _ r₃)]
  have hs₃_comp : sigmaComp sgAxioms r₃ r₃ (.var 2) = .var 2 :=
    sigmaComp_of_semModels (SemModels.refl _ r₃) (.var 2)
  rwa [ht₃_comp, hs₃_comp] at hstep₃

/-- **Collapse of `ΣR(SG)` to `x₁ ≈ x₂`** (`main.tex:1139-1141`): iterating `ΣR_1` on `SG` derives
both `f(x₁, x₂) ≈ x₁` and `f(x₁, x₂) ≈ x₂`, hence the trivial identity `x₁ ≈ x₂`. -/
theorem var1_eq_var2_mem_sigmaRClosure_sgAxioms :
    (Term.var 1, Term.var 2) ∈ sigmaRClosure sgAxioms :=
  SigmaRDerives.d3 (SigmaRDerives.d2 sgLeftZero_mem_sigmaRClosure) sgRightZero_mem_sigmaRClosure

/-- **Triviality of `ΣR(SG)`** (`main.tex:1139-1141`): the $\Sigma R$-closure of `sgAxioms`
contains every magma identity (`ΣR(SG) = Set.univ`). -/
theorem sigmaRClosure_sgAxioms_eq_univ :
    sigmaRClosure sgAxioms = Set.univ := by
  ext ⟨a, b⟩
  simp only [Set.mem_univ, iff_true]
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (insert 1 a.varFinset)
  have hz1 : z ≠ 1 := fun h ↦ hz (by subst h; exact Finset.mem_insert_self 1 _)
  have hza : z ∉ varSet a :=
    fun h ↦ hz (Finset.mem_insert_of_mem (mem_varSet_iff_mem_varFinset.mp h))
  have h1z : SigmaRDerives sgAxioms (.var 1) (.var z) := by
    have h := var1_eq_var2_mem_sigmaRClosure_sgAxioms.d4 2 (.var z)
    have hne12 : (Term.var 1 : magmaLang.Term ℕ) ≠ .var 2 :=
      fun heq ↦ by have h12 := Term.var.inj heq; omega
    rwa [indComp_var_of_ne 1 hne12, indComp_self] at h
  have haz : SigmaRDerives sgAxioms a (.var z) := by
    have h := h1z.d4 1 a
    have hne : (Term.var z : magmaLang.Term ℕ) ≠ .var 1 := fun heq ↦ hz1 (Term.var.inj heq)
    rwa [indComp_self, indComp_var_of_ne z hne] at h
  have hab : SigmaRDerives sgAxioms (indComp a (.var z) b) b := by
    have h := haz.d4 z b
    rwa [indComp_self] at h
  have hind_a : indComp a (.var z) b = a := by
    rw [indComp_var_eq_subst]
    have hvar : ∀ u : magmaLang.Term ℕ, u.subst Term.var = u := fun u ↦ by
      induction u <;> simp [Term.subst, *]
    conv_rhs => rw [← hvar a]
    exact subst_congr_of_eq_on_varSet a fun x hx ↦
      singleSubst_of_ne (fun hxz ↦ hza (by subst hxz; exact hx)) b
  rwa [hind_a] at hab

/-- Refutation of the subvariety containment claimed at `main.tex:1139-1141`: nontrivial
rectangular bands `Bool × Bool` satisfy `rbAxioms` while refuting `ΣR(SG)` (`x₁ ≈ x₂`). -/
theorem not_rb_subvariety_sigmaRClosure_sgAxioms :
    (∀ e ∈ rbAxioms,
      @SatisfiesEquation magmaLang (Bool × Bool) (rbProdStructure Bool Bool) ℕ e.1 e.2) ∧
      ¬ (∀ e ∈ sigmaRClosure sgAxioms,
        @SatisfiesEquation magmaLang (Bool × Bool) (rbProdStructure Bool Bool) ℕ e.1 e.2) := by
  refine ⟨rbProdStructure_satisfies_rbAxioms Bool Bool, fun hall ↦ ?_⟩
  have hsat := hall (.var 1, .var 2) var1_eq_var2_mem_sigmaRClosure_sgAxioms
    (fun k ↦ (decide (k = 1), false))
  simp [Term.realize_var] at hsat

/-- Two-element left-zero band on `Bool` (`a * b = a`). -/
@[instance_reducible]
private def leftZeroBoolStructure : magmaLang.Structure Bool where
  funMap {n} f xs := match n, f with
    | 2, () => xs 0
    | 0, f => f.elim
    | 1, f => f.elim
    | _ + 3, f => f.elim
  RelMap r _ := Empty.elim r

/-- Two-element right-zero band on `Bool` (`a * b = b`). -/
@[instance_reducible]
private def rightZeroBoolStructure : magmaLang.Structure Bool where
  funMap {n} f xs := match n, f with
    | 2, () => xs 1
    | 0, f => f.elim
    | 1, f => f.elim
    | _ + 3, f => f.elim
  RelMap r _ := Empty.elim r

/-- **Theorem 3.2 unamended soundness counterexample** (`\label{t-TCcompleteness}`,
`main.tex:978-981, 1018-1085`): for `Σ = ∅`, `SEss(f(x₁, x₁), Σ) ∩ SEss(f(x₂, x₂), Σ) = ∅`, so
every algebra vacuously satisfies `A ⊨_{ΣR} Σ`, whereas the two-element left-zero band refutes
`f(x₁, x₁) ≈ f(x₂, x₂)`. -/
theorem theorem3_2_verbatim_counterexample :
    ∃ (S : Set (magmaLang.Equation ℕ)) (t s : magmaLang.Term ℕ),
      SemModelsSigmaRVerbatim S t s ∧ ¬ SemModels S t s := by
  let t := binApp (.var 1) (.var 1)
  let s := binApp (.var 2) (.var 2)
  let S : Set (magmaLang.Equation ℕ) := ∅
  have ht_pos : ∀ p0 ∈ positionsFinset t, p0 = [] ∨ p0 = [1] ∨ p0 = [2] := by decide
  have hs_pos : ∀ p0 ∈ positionsFinset s, p0 = [] ∨ p0 = [1] ∨ p0 = [2] := by decide
  have hsub_t : ∀ u ∈ sigmaEssSubterms S t, u = t ∨ u = .var 1 := by
    rintro u ⟨p, hp, hsub⟩
    rcases ht_pos p (mem_positionsFinset_iff.mpr hp.1) with rfl | rfl | rfl
    · simp [subtermAt_nil] at hsub; exact Or.inl hsub.symm
    · simp [t, subtermAt_binApp_one, subtermAt_nil] at hsub; exact Or.inr hsub.symm
    · simp [t, subtermAt_binApp_two, subtermAt_nil] at hsub; exact Or.inr hsub.symm
  have hsub_s : ∀ u ∈ sigmaEssSubterms S s, u = s ∨ u = .var 2 := by
    rintro u ⟨p, hp, hsub⟩
    rcases hs_pos p (mem_positionsFinset_iff.mpr hp.1) with rfl | rfl | rfl
    · simp [subtermAt_nil] at hsub; exact Or.inl hsub.symm
    · simp [s, subtermAt_binApp_one, subtermAt_nil] at hsub; exact Or.inr hsub.symm
    · simp [s, subtermAt_binApp_two, subtermAt_nil] at hsub; exact Or.inr hsub.symm
  refine ⟨S, t, s, ?_, ?_⟩
  · intro M _ _ r hr
    rcases hr with ⟨hrt, hrs⟩
    rcases hsub_t r hrt with hrt' | hrt' <;> rcases hsub_s r hrs with hrs' | hrs' <;>
      rw [hrt'] at hrs' <;> simp [t, s, binApp_def] at hrs'
  · intro hsem
    have hsat := @hsem Bool leftZeroBoolStructure (fun _ he ↦ False.elim he)
      (fun k ↦ decide (k = 1))
    dsimp only [t, s] at hsat
    simp [binApp_def, Term.realize_func, Term.realize_var, Structure.funMap] at hsat

end SemigroupExamples

/-! ### Globally Invariant Congruences, Stable Varieties, and Solid Varieties -/

section StableAndSolidVarieties

/-- **Definition 3.3 (globally invariant congruence)** (`\label{d-stableVar}`,
`main.tex:1156-1157`): a set of identities `S` is a *globally invariant congruence* if it is
$\Sigma R$-deductively closed (`IsSigmaRClosed S`). -/
def IsGloballyInvariant {L : Language.{u, v}} {α : Type u'} (S : Set (L.Equation α)) : Prop :=
  IsSigmaRClosed S

/-- **Definition 3.3 (stable variety)** (`\label{d-stableVar}`, `main.tex:1159-1161`): a variety
`Mod(Eqs)` is *stable* if its equational theory `Id(Mod(Eqs)) = {e | SemModels Eqs e.1 e.2}` is
$\Sigma R$-deductively closed. -/
def IsStableVariety {L : Language.{u, v}} {α : Type u'} (Eqs : Set (L.Equation α)) : Prop :=
  IsGloballyInvariant {e | SemModels Eqs e.1 e.2}

/-- A hypersubstitution `σ : Hyp(τ)` assigns to each `n`-ary operation symbol an `n`-ary term
(`main.tex:1221-1228`). -/
def Hypersubstitution (L : Language.{u, v}) : Type u :=
  ∀ {n : ℕ}, L.Functions n → L.Term (Fin n)

/-- Homomorphic extension `σ̂[t]` of a hypersubstitution `σ` to terms (`main.tex:1223-1227`). -/
def applyHypersubst {L : Language.{u, v}} {α : Type u'} (σ : Hypersubstitution L) :
    L.Term α → L.Term α
  | .var x => .var x
  | @Term.func _ _ n f ts => (@σ n f).subst (fun i ↦ applyHypersubst σ (ts i))

/-- Hypersubstitution extension on variables. -/
@[simp] theorem applyHypersubst_var {L : Language.{u, v}} {α : Type u'}
    (σ : Hypersubstitution L) (x : α) :
    applyHypersubst σ (.var x) = .var x := rfl

/-- Hypersubstitution extension on compound terms. -/
theorem applyHypersubst_func {L : Language.{u, v}} {α : Type u'}
    (σ : Hypersubstitution L) {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) :
    applyHypersubst σ (.func f ts) = (@σ n f).subst (fun i ↦ applyHypersubst σ (ts i)) := rfl

/-- A variety `Mod(Eqs)` is *solid* (`main.tex:1239-1258`) if its equational theory `Id(Mod(Eqs))`
is closed under the hypersubstitution rule `H_1`: whenever `Eqs ⊨ t ≈ s`, `Eqs ⊨ σ̂[t] ≈ σ̂[s]` for
all hypersubstitutions `σ`. -/
def IsSolidVariety {L : Language.{u, v}} {α : Type u'} (Eqs : Set (L.Equation α)) : Prop :=
  ∀ (e : L.Equation α), SemModels Eqs e.1 e.2 →
    ∀ (σ : Hypersubstitution L), SemModels Eqs (applyHypersubst σ e.1) (applyHypersubst σ e.2)

private lemma magma_func_two_eq_binApp {β : Type*} (ts : Fin 2 → magmaLang.Term β) :
    Term.func (L := magmaLang) (l := 2) (() : magmaLang.Functions 2) ts = binApp (ts 0) (ts 1) := by
  rw [binApp_def]
  congr 1; funext i; fin_cases i <;> rfl

private lemma rb_sigmaEssPositions_left_or_right {t : magmaLang.Term ℕ} {p : List ℕ}
    (hp : p ∈ sigmaEssPositions rbAxioms t) :
    (∀ z, leftmostVar (replaceAt t p z) = leftmostVar z) ∨
      (∀ z, rightmostVar (replaceAt t p z) = rightmostVar z) := by
  by_contra hneither
  push Not at hneither
  obtain ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩ := hneither
  have hleft_eq : ∀ z, leftmostVar (replaceAt t p z) = leftmostVar t := by
    have hp_pos := hp.1
    clear hp hz₂ z₂
    induction t generalizing p with
    | var x => rw [mem_positions_var] at hp_pos; subst hp_pos; exact absurd rfl hz₁
    | @func n f ts ih =>
      match n, f with
      | 2, () =>
        rw [mem_positions_func] at hp_pos
        rw [magma_func_two_eq_binApp] at hz₁ ⊢
        rcases hp_pos with rfl | ⟨i, q, hq, rfl⟩
        · exact absurd rfl hz₁
        · fin_cases i
          · intro z
            change leftmostVar (replaceAt (binApp (ts 0) (ts 1)) (1 :: q) z) =
              leftmostVar (binApp (ts 0) (ts 1))
            rw [replaceAt_binApp_one, leftmostVar_binApp, leftmostVar_binApp]
            exact ih 0 (by simpa [replaceAt_binApp_one] using hz₁) hq z
          · intro z
            change leftmostVar (replaceAt (binApp (ts 0) (ts 1)) (2 :: q) z) =
              leftmostVar (binApp (ts 0) (ts 1))
            rw [replaceAt_binApp_two, leftmostVar_binApp, leftmostVar_binApp]
      | 0, f => exact Empty.elim f
      | 1, f => exact Empty.elim f
      | n + 3, f => exact Empty.elim f
  have hright_eq : ∀ z, rightmostVar (replaceAt t p z) = rightmostVar t := by
    have hp_pos := hp.1
    clear hp hz₁ z₁ hleft_eq
    induction t generalizing p with
    | var x => rw [mem_positions_var] at hp_pos; subst hp_pos; exact absurd rfl hz₂
    | @func n f ts ih =>
      match n, f with
      | 2, () =>
        rw [mem_positions_func] at hp_pos
        rw [magma_func_two_eq_binApp] at hz₂ ⊢
        rcases hp_pos with rfl | ⟨i, q, hq, rfl⟩
        · exact absurd rfl hz₂
        · fin_cases i
          · intro z
            change rightmostVar (replaceAt (binApp (ts 0) (ts 1)) (1 :: q) z) =
              rightmostVar (binApp (ts 0) (ts 1))
            rw [replaceAt_binApp_one, rightmostVar_binApp, rightmostVar_binApp]
          · intro z
            change rightmostVar (replaceAt (binApp (ts 0) (ts 1)) (2 :: q) z) =
              rightmostVar (binApp (ts 0) (ts 1))
            rw [replaceAt_binApp_two, rightmostVar_binApp, rightmostVar_binApp]
            exact ih 1 (by simpa [replaceAt_binApp_two] using hz₂) hq z
      | 0, f => exact Empty.elim f
      | 1, f => exact Empty.elim f
      | n + 3, f => exact Empty.elim f
  obtain ⟨_, v_wit, hnotsem⟩ := mem_sigmaEssPositions_iff.mp hp
  apply hnotsem
  rw [rb_semModels_iff]
  exact ⟨(hleft_eq v_wit).symm, (hright_eq v_wit).symm⟩

private lemma replaceAt_subtermAt_self_eq {t r : magmaLang.Term ℕ} {p : List ℕ}
    (hp : p ∈ positions t) (hsub : subtermAt t p = some r) : replaceAt t p r = t := by
  induction t generalizing p with
  | var x =>
    rw [mem_positions_var] at hp; subst hp
    simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub; rfl
  | func f ts ih =>
    rw [mem_positions_func] at hp
    rcases hp with rfl | ⟨i, q, hq, rfl⟩
    · simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub; rfl
    · rw [replaceAt_func_cons]
      simp only [subtermAt_func_cons] at hsub
      simp only [Term.func.injEq, heq_eq_eq, true_and]
      funext j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact ih j hq hsub
      · rw [Function.update_of_ne hj]

private lemma rb_leftmost_rightmost_sigmaEssSubterms {t r : magmaLang.Term ℕ}
    (hr : r ∈ sigmaEssSubterms rbAxioms t) :
    leftmostVar r = leftmostVar t ∨ rightmostVar r = rightmostVar t := by
  obtain ⟨p, hp, hsub⟩ := hr
  rcases rb_sigmaEssPositions_left_or_right hp with hleft | hright
  · left
    have h1 := hleft r
    rw [replaceAt_subtermAt_self_eq hp.1 hsub] at h1
    exact h1.symm
  · right
    have h1 := hright r
    rw [replaceAt_subtermAt_self_eq hp.1 hsub] at h1
    exact h1.symm

private lemma rb_leftmost_sigmaComp {S : Set (magmaLang.Equation ℕ)}
    (hS : ∀ a b, SemModels S a b ↔ SemModels rbAxioms a b)
    (t r u : magmaLang.Term ℕ) (hr : r ∈ sigmaEssSubterms rbAxioms t) :
    leftmostVar (sigmaComp S t r u) =
      if leftmostVar r = leftmostVar t then leftmostVar u else leftmostVar t := by
  induction t with
  | var x =>
    have hreq : r = .var x := by
      obtain ⟨p, hp, hsub⟩ := hr
      have hp0 := hp.1
      rw [mem_positions_var] at hp0; subst hp0
      simp only [subtermAt_nil, Option.some.injEq] at hsub; exact hsub.symm
    subst hreq
    rw [sigmaComp_of_semModels (SemModels.refl S (.var x))]
    simp
  | @func n f ts ih =>
    match n, f with
    | 2, () =>
      rw [magma_func_two_eq_binApp] at hr ⊢
      by_cases htr : SemModels S (binApp (ts 0) (ts 1)) r
      · rw [sigmaComp_of_semModels htr]
        have hlr : leftmostVar r = leftmostVar (binApp (ts 0) (ts 1)) :=
          ((rb_semModels_iff _ _).mp ((hS _ _).mp htr)).1.symm
        simp [hlr]
      · rw [binApp_def, sigmaComp_func_of_not_semModels _ _ htr]
        change leftmostVar (binApp (sigmaComp S (ts 0) r u) (sigmaComp S (ts 1) r u)) =
          if leftmostVar r = leftmostVar (binApp (ts 0) (ts 1)) then leftmostVar u
          else leftmostVar (binApp (ts 0) (ts 1))
        rw [leftmostVar_binApp, leftmostVar_binApp]
        by_cases hr0 : r ∈ sigmaEssSubterms rbAxioms (ts 0)
        · exact ih 0 hr0
        · have hne_left : leftmostVar r ≠ leftmostVar (ts 0) := by
            intro hleq
            have hreq : rightmostVar r ≠ rightmostVar (binApp (ts 0) (ts 1)) := by
              intro hreq
              apply htr
              rw [hS, rb_semModels_iff]
              exact ⟨hleq.symm, hreq.symm⟩
            obtain ⟨p, hp, hsub⟩ := hr
            have hp_pos := hp.1
            rw [binApp_def, mem_positions_func] at hp_pos
            rcases hp_pos with rfl | ⟨i, q, hq, rfl⟩
            · simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub
              exact htr (SemModels.refl S _)
            · fin_cases i
              · apply hr0
                refine ⟨q, ?_, hsub⟩
                rw [mem_sigmaEssPositions_iff] at hp ⊢
                obtain ⟨_, v_wit, hnotsem⟩ := hp
                refine ⟨hq, v_wit, fun hsem ↦ hnotsem ?_⟩
                intro M _ hM val
                have h0 := hsem M hM val
                change (binApp (ts 0) (ts 1)).realize val =
                  (replaceAt (binApp (ts 0) (ts 1)) (1 :: q) v_wit).realize val
                rw [replaceAt_binApp_one, binApp_def, binApp_def, Term.realize_func,
                  Term.realize_func]
                congr 1; funext j; fin_cases j
                · exact h0
                · rfl
              · have hright1 : rightmostVar r = rightmostVar (ts 1) := by
                  rcases rb_sigmaEssPositions_left_or_right hp with hl0 | hr0'
                  · exfalso
                    have h0 := hl0 (.var (leftmostVar (ts 0) + 1))
                    change leftmostVar (replaceAt (binApp (ts 0) (ts 1)) (2 :: q)
                      (.var (leftmostVar (ts 0) + 1))) = _ at h0
                    rw [replaceAt_binApp_two, leftmostVar_binApp, leftmostVar_var] at h0
                    omega
                  · have h0 := hr0' r
                    rw [replaceAt_subtermAt_self_eq hp.1 hsub] at h0
                    exact h0.symm
                exact hreq (hright1.trans (rightmostVar_binApp (ts 0) (ts 1)).symm)
          simp only [hne_left, ↓reduceIte]
          clear ih hr hr0 htr
          generalize hts0 : ts 0 = u0 at hne_left
          clear hts0
          induction u0 with
          | var y =>
            have hne_y : ¬ SemModels S (.var y) r := by
              intro hsem
              apply hne_left
              exact ((rb_semModels_iff _ _).mp ((hS _ _).mp hsem)).1.symm
            rw [sigmaComp_var_of_not_semModels y hne_y]
          | @func m g gs ihg =>
            match m, g with
            | 2, () =>
              rw [magma_func_two_eq_binApp] at hne_left ⊢
              have hne_g : ¬ SemModels S (binApp (gs 0) (gs 1)) r := by
                intro hsem
                apply hne_left
                exact ((rb_semModels_iff _ _).mp ((hS _ _).mp hsem)).1.symm
              rw [binApp_def, sigmaComp_func_of_not_semModels _ _ hne_g]
              change leftmostVar (binApp (sigmaComp S (gs 0) r u) (sigmaComp S (gs 1) r u)) =
                leftmostVar (binApp (gs 0) (gs 1))
              rw [leftmostVar_binApp, leftmostVar_binApp]
              exact ihg 0 hne_left
            | 0, g => exact Empty.elim g
            | 1, g => exact Empty.elim g
            | m + 3, g => exact Empty.elim g
    | 0, f => exact Empty.elim f
    | 1, f => exact Empty.elim f
    | n + 3, f => exact Empty.elim f

private lemma rb_rightmost_sigmaComp {S : Set (magmaLang.Equation ℕ)}
    (hS : ∀ a b, SemModels S a b ↔ SemModels rbAxioms a b)
    (t r u : magmaLang.Term ℕ) (hr : r ∈ sigmaEssSubterms rbAxioms t) :
    rightmostVar (sigmaComp S t r u) =
      if rightmostVar r = rightmostVar t then rightmostVar u else rightmostVar t := by
  induction t with
  | var x =>
    have hreq : r = .var x := by
      obtain ⟨p, hp, hsub⟩ := hr
      have hp0 := hp.1
      rw [mem_positions_var] at hp0; subst hp0
      simp only [subtermAt_nil, Option.some.injEq] at hsub; exact hsub.symm
    subst hreq
    rw [sigmaComp_of_semModels (SemModels.refl S (.var x))]
    simp
  | @func n f ts ih =>
    match n, f with
    | 2, () =>
      rw [magma_func_two_eq_binApp] at hr ⊢
      by_cases htr : SemModels S (binApp (ts 0) (ts 1)) r
      · rw [sigmaComp_of_semModels htr]
        have hrr : rightmostVar r = rightmostVar (binApp (ts 0) (ts 1)) :=
          ((rb_semModels_iff _ _).mp ((hS _ _).mp htr)).2.symm
        simp [hrr]
      · rw [binApp_def, sigmaComp_func_of_not_semModels _ _ htr]
        change rightmostVar (binApp (sigmaComp S (ts 0) r u) (sigmaComp S (ts 1) r u)) =
          if rightmostVar r = rightmostVar (binApp (ts 0) (ts 1)) then rightmostVar u
          else rightmostVar (binApp (ts 0) (ts 1))
        rw [rightmostVar_binApp, rightmostVar_binApp]
        by_cases hr1 : r ∈ sigmaEssSubterms rbAxioms (ts 1)
        · exact ih 1 hr1
        · have hne_right : rightmostVar r ≠ rightmostVar (ts 1) := by
            intro hreq
            have hleq : leftmostVar r ≠ leftmostVar (binApp (ts 0) (ts 1)) := by
              intro hleq
              apply htr
              rw [hS, rb_semModels_iff]
              exact ⟨hleq.symm, hreq.symm⟩
            obtain ⟨p, hp, hsub⟩ := hr
            have hp_pos := hp.1
            rw [binApp_def, mem_positions_func] at hp_pos
            rcases hp_pos with rfl | ⟨i, q, hq, rfl⟩
            · simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub
              exact htr (SemModels.refl S _)
            · fin_cases i
              · rcases rb_sigmaEssPositions_left_or_right hp with hl0 | hr0'
                · have h0 := hl0 r
                  rw [replaceAt_subtermAt_self_eq hp.1 hsub] at h0
                  exact hleq h0.symm
                · exfalso
                  have h0 := hr0' (.var (rightmostVar (ts 1) + 1))
                  change rightmostVar (replaceAt (binApp (ts 0) (ts 1)) (1 :: q)
                    (.var (rightmostVar (ts 1) + 1))) = _ at h0
                  rw [replaceAt_binApp_one, rightmostVar_binApp, rightmostVar_var] at h0
                  omega
              · apply hr1
                refine ⟨q, ?_, hsub⟩
                rw [mem_sigmaEssPositions_iff] at hp ⊢
                obtain ⟨_, v_wit, hnotsem⟩ := hp
                refine ⟨hq, v_wit, fun hsem ↦ hnotsem ?_⟩
                intro M _ hM val
                have h1 := hsem M hM val
                change (binApp (ts 0) (ts 1)).realize val =
                  (replaceAt (binApp (ts 0) (ts 1)) (2 :: q) v_wit).realize val
                rw [replaceAt_binApp_two, binApp_def, binApp_def, Term.realize_func,
                  Term.realize_func]
                congr 1; funext j; fin_cases j
                · rfl
                · exact h1
          simp only [hne_right, ↓reduceIte]
          clear ih hr hr1 htr
          generalize hts1 : ts 1 = u1 at hne_right
          clear hts1
          induction u1 with
          | var y =>
            have hne_y : ¬ SemModels S (.var y) r := by
              intro hsem
              apply hne_right
              exact ((rb_semModels_iff _ _).mp ((hS _ _).mp hsem)).2.symm
            rw [sigmaComp_var_of_not_semModels y hne_y]
          | @func m g gs ihg =>
            match m, g with
            | 2, () =>
              rw [magma_func_two_eq_binApp] at hne_right ⊢
              have hne_g : ¬ SemModels S (binApp (gs 0) (gs 1)) r := by
                intro hsem
                apply hne_right
                exact ((rb_semModels_iff _ _).mp ((hS _ _).mp hsem)).2.symm
              rw [binApp_def, sigmaComp_func_of_not_semModels _ _ hne_g]
              change rightmostVar (binApp (sigmaComp S (gs 0) r u) (sigmaComp S (gs 1) r u)) =
                rightmostVar (binApp (gs 0) (gs 1))
              rw [rightmostVar_binApp, rightmostVar_binApp]
              exact ihg 1 hne_right
            | 0, g => exact Empty.elim g
            | 1, g => exact Empty.elim g
            | m + 3, g => exact Empty.elim g
    | 0, f => exact Empty.elim f
    | 1, f => exact Empty.elim f
    | n + 3, f => exact Empty.elim f

private lemma isSigmaRClosed_of_semModels_rbAxioms {S : Set (magmaLang.Equation ℕ)}
    (hS : ∀ a b, (a, b) ∈ S ↔ SemModels rbAxioms a b) :
    IsSigmaRClosed S := by
  have hS_sem : ∀ a b, SemModels S a b ↔ SemModels rbAxioms a b := by
    intro a b
    refine ⟨fun h M _ hM ↦ h M fun e he ↦ ((hS e.1 e.2).mp he) M hM,
      fun h M _ hM ↦ h M fun e he ↦ ?_⟩
    simp only [rbAxioms_def, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      exact hM _ ((hS _ _).mpr (by
        rw [rb_semModels_iff]
        simp only [leftmostVar_binApp, rightmostVar_binApp, leftmostVar_var, rightmostVar_var,
          and_self]))
  have hS_ess_sub : ∀ z w, w ∈ sigmaEssSubterms S z → w ∈ sigmaEssSubterms rbAxioms z := by
    rintro z w ⟨p, hp, hsub⟩
    refine ⟨p, ?_, hsub⟩
    rw [mem_sigmaEssPositions_iff] at hp ⊢
    obtain ⟨hp_pos, v_wit, hnotsem⟩ := hp
    exact ⟨hp_pos, v_wit, fun h ↦ hnotsem ((hS_sem _ _).mpr h)⟩
  refine
    { d1 := fun t ↦ (hS t t).mpr (SemModels.refl rbAxioms t)
      d2 := fun h ↦ (hS _ _).mpr ((hS _ _).mp h).symm
      d3 := fun h₁ h₂ ↦ (hS _ _).mpr (((hS _ _).mp h₁).trans ((hS _ _).mp h₂))
      d4 := fun h x r ↦ by
        rw [hS, indComp_var_eq_subst, indComp_var_eq_subst]
        exact ((hS _ _).mp h).subst (singleSubst x r)
      sigmaR1 := fun {t s r v u w} hts hrv huw hr hv ↦ ?_ }
  rw [hS, rb_semModels_iff, rb_leftmost_sigmaComp hS_sem t r u (hS_ess_sub t r hr),
    rb_leftmost_sigmaComp hS_sem s v w (hS_ess_sub s v hv),
    rb_rightmost_sigmaComp hS_sem t r u (hS_ess_sub t r hr),
    rb_rightmost_sigmaComp hS_sem s v w (hS_ess_sub s v hv)]
  obtain ⟨hl_ts, hr_ts⟩ := (rb_semModels_iff t s).mp ((hS _ _).mp hts)
  obtain ⟨hl_rv, hr_rv⟩ := (rb_semModels_iff r v).mp ((hS _ _).mp hrv)
  obtain ⟨hl_uw, hr_uw⟩ := (rb_semModels_iff u w).mp ((hS _ _).mp huw)
  refine ⟨?_, ?_⟩
  · by_cases hlt : leftmostVar r = leftmostVar t
    · have hls : leftmostVar v = leftmostVar s := hl_rv.symm.trans (hlt.trans hl_ts)
      simp [hlt, hls, hl_uw]
    · have hls : leftmostVar v ≠ leftmostVar s :=
        fun h ↦ hlt (hl_rv.trans (h.trans hl_ts.symm))
      split_ifs
      exact hl_ts
  · by_cases hrt : rightmostVar r = rightmostVar t
    · have hrs : rightmostVar v = rightmostVar s := hr_rv.symm.trans (hrt.trans hr_ts)
      simp [hrt, hrs, hr_uw]
    · have hrs : rightmostVar v ≠ rightmostVar s :=
        fun h ↦ hrt (hr_rv.trans (h.trans hr_ts.symm))
      split_ifs
      exact hr_ts

/-- **Example 3.1 (`D(RB)` is globally invariant)** (`\label{ex4}`, `main.tex:1166-1213`):
the equational theory `D(RB)` of rectangular bands is $\Sigma R$-deductively closed. -/
theorem isGloballyInvariant_dClosure_rbAxioms :
    IsGloballyInvariant (dClosure rbAxioms) :=
  isSigmaRClosed_of_semModels_rbAxioms fun _ _ ↦ dDerives_iff_semModels

/-- **Example 3.1 (`RB` is a stable variety)** (`\label{ex4}`, `main.tex:1166-1213`): the variety
`RB` of rectangular bands is stable. -/
theorem isStableVariety_rbAxioms :
    IsStableVariety rbAxioms :=
  isSigmaRClosed_of_semModels_rbAxioms fun _ _ ↦ Iff.rfl

/-- **Theorem 3.1 (ii) counterexample** (`\label{p-TCclosure}`, `main.tex:1004-1005`): `SG ⊆ D(RB)`
holds, yet `ΣR(SG) ⊆ ΣR(D(RB))` fails because enlarging the theory shrinks the sets of essential
subterms. -/
theorem theorem3_1_ii_counterexample :
    sgAxioms ⊆ dClosure rbAxioms ∧
      ¬ (sigmaRClosure sgAxioms ⊆ sigmaRClosure (dClosure rbAxioms)) := by
  refine ⟨fun e he ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [sgAxioms_def, Set.mem_singleton_iff] at he
    subst he
    apply (dDerives_iff_semModels).mpr
    rw [rb_semModels_iff]
    change leftmostVar (binApp (.var 1) (binApp (.var 2) (.var 3))) =
        leftmostVar (binApp (binApp (.var 1) (.var 2)) (.var 3)) ∧
      rightmostVar (binApp (.var 1) (binApp (.var 2) (.var 3))) =
        rightmostVar (binApp (binApp (.var 1) (.var 2)) (.var 3))
    simp
  · have hmem : sgStrictWitness ∈ sigmaRClosure (dClosure rbAxioms) :=
      hsub sgStrictWitness_mem_sigmaRClosure
    rw [sigmaRClosure_eq_self_of_isSigmaRClosed isGloballyInvariant_dClosure_rbAxioms] at hmem
    have hsem := (dDerives_iff_semModels).mp hmem
    rw [rb_semModels_iff] at hsem
    change leftmostVar (binApp (binApp (.var 1) (.var 1)) (.var 2)) =
        leftmostVar (binApp (.var 1) (.var 1)) ∧
      rightmostVar (binApp (binApp (.var 1) (.var 1)) (.var 2)) =
        rightmostVar (binApp (.var 1) (.var 1)) at hsem
    simp at hsem

/-- Defining axiom of `LA = Mod({f(f(x₁, x₂), x₁) ≈ f(x₁, x₁)})` (`main.tex:1271`). -/
def laAxioms : Set (magmaLang.Equation ℕ) :=
  { (binApp (binApp (.var 1) (.var 2)) (.var 1), binApp (.var 1) (.var 1)) }

/-- Definitional unfolding of `laAxioms`. -/
theorem laAxioms_def :
    laAxioms = { (binApp (binApp (.var 1) (.var 2)) (.var 1), binApp (.var 1) (.var 1)) } := rfl

/-- Defining axiom of `RA = Mod({f(x₁, f(x₂, x₁)) ≈ f(x₁, x₁)})` (`main.tex:1352-1353`). -/
def raAxioms : Set (magmaLang.Equation ℕ) :=
  { (binApp (.var 1) (binApp (.var 2) (.var 1)), binApp (.var 1) (.var 1)) }

/-- Definitional unfolding of `raAxioms`. -/
theorem raAxioms_def :
    raAxioms = { (binApp (.var 1) (binApp (.var 2) (.var 1)), binApp (.var 1) (.var 1)) } := rfl

/-- Defining axiom of left-zero bands `L0 = Mod({f(x₁, x₂) ≈ x₁})` (`main.tex:1356`). -/
def l0Axioms : Set (magmaLang.Equation ℕ) :=
  { (binApp (.var 1) (.var 2), .var 1) }

/-- Definitional unfolding of `l0Axioms`. -/
theorem l0Axioms_def :
    l0Axioms = { (binApp (.var 1) (.var 2), .var 1) } := rfl

/-- Defining axiom of right-zero bands `R0 = Mod({f(x₁, x₂) ≈ x₂})` (`main.tex:1357`). -/
def r0Axioms : Set (magmaLang.Equation ℕ) :=
  { (binApp (.var 1) (.var 2), .var 2) }

/-- Definitional unfolding of `r0Axioms`. -/
theorem r0Axioms_def :
    r0Axioms = { (binApp (.var 1) (.var 2), .var 2) } := rfl

/-- Two-element magma witnessing non-solidity of `LA` (`false * _ = false`, `true * false = true`,
`true * true = false`). -/
@[instance_reducible]
private def laCounterBoolStructure : magmaLang.Structure Bool where
  funMap {n} f xs := match n, f with
    | 2, () => xs 0 && !xs 1
    | 0, f => f.elim
    | 1, f => f.elim
    | _ + 3, f => f.elim
  RelMap r _ := Empty.elim r

/-- Dual two-element magma witnessing non-solidity of `RA` (`_ * false = false`,
`false * true = true`, `true * true = false`). -/
@[instance_reducible]
private def raCounterBoolStructure : magmaLang.Structure Bool where
  funMap {n} f xs := match n, f with
    | 2, () => !xs 0 && xs 1
    | 0, f => f.elim
    | 1, f => f.elim
    | _ + 3, f => f.elim
  RelMap r _ := Empty.elim r

/-- Swap hypersubstitution `σ(f(x₁, x₂)) = f(x₂, x₁)` (`main.tex:1344`). -/
private def swapHypersubst : Hypersubstitution magmaLang
  | 2, () => binApp (.var 1) (.var 0)
  | 0, f => Empty.elim f
  | 1, f => Empty.elim f
  | _ + 3, f => Empty.elim f

private lemma applyHypersubst_swap_binApp {β : Type*} (a b : magmaLang.Term β) :
    applyHypersubst swapHypersubst (binApp a b) =
      binApp (applyHypersubst swapHypersubst b) (applyHypersubst swapHypersubst a) := by
  change (binApp (.var 1) (.var 0)).subst
    (fun i : Fin 2 ↦ applyHypersubst swapHypersubst (![a, b] i)) = _
  simp only [binApp_def, Term.subst, Term.func.injEq, heq_eq_eq, true_and]
  funext i; fin_cases i <;> rfl

/-- **Proposition 3.2 (non-solidity part)** (`\label{p-StabSolid}`, `main.tex:1341-1348`):
the variety `LA = Mod({f(f(x₁, x₂), x₁) ≈ f(x₁, x₁)})` is not solid. -/
theorem not_isSolidVariety_laAxioms : ¬ IsSolidVariety laAxioms := by
  intro hsolid
  have hsem_ax : SemModels laAxioms
      (binApp (binApp (.var 1) (.var 2)) (.var 1)) (binApp (.var 1) (.var 1)) :=
    fun M _ hM ↦ hM _ (Set.mem_singleton _)
  have hhyp := hsolid (binApp (binApp (.var 1) (.var 2)) (.var 1), binApp (.var 1) (.var 1))
    hsem_ax swapHypersubst
  rw [applyHypersubst_swap_binApp, applyHypersubst_swap_binApp,
    applyHypersubst_swap_binApp] at hhyp
  simp only [applyHypersubst_var] at hhyp
  have hsat := @hhyp Bool laCounterBoolStructure (fun e he ↦ by
    simp only [laAxioms_def, Set.mem_singleton_iff] at he; subst he
    intro w
    cases hw1 : w 1 <;> cases hw2 : w 2 <;>
      simp [binApp_def, Term.realize_func, Term.realize_var, Structure.funMap, hw1, hw2])
    (fun _ ↦ true)
  simp [binApp_def, Term.realize_func, Term.realize_var, Structure.funMap] at hsat

/-- **Remark 3.1** (`\label{r2}`, `main.tex:1351-1358`): the varieties `RA`, `L0`, and `R0` are
not solid. -/
theorem remark3_1_not_solid :
    ¬ IsSolidVariety raAxioms ∧ ¬ IsSolidVariety l0Axioms ∧ ¬ IsSolidVariety r0Axioms := by
  refine ⟨?_, ?_, ?_⟩
  · intro hsolid
    have hsem_ax : SemModels raAxioms
        (binApp (.var 1) (binApp (.var 2) (.var 1))) (binApp (.var 1) (.var 1)) :=
      fun M _ hM ↦ hM _ (Set.mem_singleton _)
    have hhyp := hsolid (binApp (.var 1) (binApp (.var 2) (.var 1)), binApp (.var 1) (.var 1))
      hsem_ax swapHypersubst
    rw [applyHypersubst_swap_binApp, applyHypersubst_swap_binApp,
      applyHypersubst_swap_binApp] at hhyp
    simp only [applyHypersubst_var] at hhyp
    have hsat := @hhyp Bool raCounterBoolStructure (fun e he ↦ by
      simp only [raAxioms_def, Set.mem_singleton_iff] at he; subst he
      intro w
      cases hw1 : w 1 <;> cases hw2 : w 2 <;>
        simp [binApp_def, Term.realize_func, Term.realize_var, Structure.funMap, hw1, hw2])
      (fun _ ↦ true)
    simp [binApp_def, Term.realize_func, Term.realize_var, Structure.funMap] at hsat
  · intro hsolid
    have hsem_ax : SemModels l0Axioms (binApp (.var 1) (.var 2)) (.var 1) :=
      fun M _ hM ↦ hM _ (Set.mem_singleton _)
    have hhyp := hsolid (binApp (.var 1) (.var 2), .var 1) hsem_ax swapHypersubst
    rw [applyHypersubst_swap_binApp] at hhyp
    simp only [applyHypersubst_var] at hhyp
    have hsat := @hhyp Bool leftZeroBoolStructure (fun e he ↦ by
      simp only [l0Axioms_def, Set.mem_singleton_iff] at he; subst he
      intro w
      simp [binApp_def, Term.realize_func, Term.realize_var, Structure.funMap])
      (fun k ↦ decide (k = 1))
    simp [binApp_def, Term.realize_func, Term.realize_var, Structure.funMap] at hsat
  · intro hsolid
    have hsem_ax : SemModels r0Axioms (binApp (.var 1) (.var 2)) (.var 2) :=
      fun M _ hM ↦ hM _ (Set.mem_singleton _)
    have hhyp := hsolid (binApp (.var 1) (.var 2), .var 2) hsem_ax swapHypersubst
    rw [applyHypersubst_swap_binApp] at hhyp
    simp only [applyHypersubst_var] at hhyp
    have hsat := @hhyp Bool rightZeroBoolStructure (fun e he ↦ by
      simp only [r0Axioms_def, Set.mem_singleton_iff] at he; subst he
      intro w
      simp [binApp_def, Term.realize_func, Term.realize_var, Structure.funMap])
      (fun k ↦ decide (k = 1))
    simp [binApp_def, Term.realize_func, Term.realize_var, Structure.funMap] at hsat

end StableAndSolidVarieties

end Papers.arxiv_0802_2385
