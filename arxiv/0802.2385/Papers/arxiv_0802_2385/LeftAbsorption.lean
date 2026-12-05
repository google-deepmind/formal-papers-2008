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

public import Papers.arxiv_0802_2385.StabilityExamples

/-!
# Stability of `L0`/`R0` and Non-Stability of `LA`/`RA` (Proposition 3.2 & Remark 3.1)

This module resolves Proposition 3.2 (`\label{p-StabSolid}`, `main.tex:1267-1349`) and Remark 3.1
(`\label{r2}`, `main.tex:1351-1362`) of Slavcho Shtrakov, *Essential variables and positions in
terms* (`arXiv:0802.2385v1`):

- `not_isStableVariety_laAxioms` and `not_isStableVariety_raAxioms`: refute the claims in the proof
  of Proposition 3.2 (`main.tex:1270-1340`) and Remark 3.1 (`main.tex:1352-1354`) that
  `LA = Mod({f(f(x₁, x₂), x₁) ≈ f(x₁, x₁)})` and its dual
  `RA = Mod({f(x₁, f(x₂, x₁)) ≈ f(x₁, x₁)})` are stable.
- `isStableVariety_l0Axioms`, `isStableVariety_r0Axioms`, and `not_isSolidVariety_l0Axioms`: prove
  Remark 3.1 (`\label{r2}`, `main.tex:1355-1358`) for left-zero bands `L0 = Mod({f(x₁, x₂) ≈ x₁})`
  and right-zero bands `R0 = Mod({f(x₁, x₂) ≈ x₂})`, thereby confirming the existential statement
  of Proposition 3.2 (`proposition3_2_exists_stable_not_solid`).

## Main declarations

- `not_isStableVariety_laAxioms`: counterexample showing `¬ IsStableVariety laAxioms`.
- `not_isStableVariety_raAxioms`: dual counterexample showing `¬ IsStableVariety raAxioms`.
- `isStableVariety_l0Axioms`: Remark 3.1, proving `IsStableVariety l0Axioms`.
- `isStableVariety_r0Axioms`: Remark 3.1, proving `IsStableVariety r0Axioms`.
- `not_isSolidVariety_l0Axioms`: Remark 3.1, proving `¬ IsSolidVariety l0Axioms`.
- `proposition3_2_exists_stable_not_solid`: Proposition 3.2, proving
  `∃ Eqs : Set (magmaLang.Equation ℕ), IsStableVariety Eqs ∧ ¬ IsSolidVariety Eqs`.

## Source correspondence

- `\label{p-StabSolid}` (`main.tex:1267-1349`): `not_isStableVariety_laAxioms`,
  `proposition3_2_exists_stable_not_solid`.
- `\label{r2}` (`main.tex:1351-1362`): `not_isStableVariety_raAxioms`, `isStableVariety_l0Axioms`,
  `isStableVariety_r0Axioms`, `not_isSolidVariety_l0Axioms`.

## Formalization notes

- **Proposition 3.2 & Remark 3.1 (`\label{p-StabSolid}`, `main.tex:1270-1358`)**:
  The existential statement of Proposition 3.2 (*there exists a stable variety which is not solid*)
  is true and witnessed by left-zero bands `L0` and right-zero bands `R0`
  (`proposition3_2_exists_stable_not_solid`, `isStableVariety_l0Axioms`,
  `isStableVariety_r0Axioms`). However, `LA` and `RA` are not stable
  (`not_isStableVariety_laAxioms`, `not_isStableVariety_raAxioms`): in `LA`, while positions
  strictly inside $t_{12}$ are $LA$-fictive in $t = f(f(t_{11}, t_{12}), t_2)$, position $1$ itself
  ($f(t_{11}, t_{12})$) is $LA$-essential, and replacing $f(x_1, x_2)$ by $x_3$ in
  $f(f(x_1, x_2), x_1) \approx f(f(f(x_1, x_2), x_1), x_1)$ yields
  $f(x_3, x_1) \approx f(f(x_3, x_1), x_1)$, refuted in `laCounterStructure` (and dually for `RA`
  in `raCounterStructure`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace Papers.arxiv_0802_2385

section LeftAbsorptionCounterexample

/-- Three-element `LA`-algebra on `Fin 3` defined by `0 * _ = 0`, `1 * 0 = 2`, `1 * 1 = 0`,
`1 * 2 = 0`, `2 * 0 = 1`, `2 * 1 = 0`, `2 * 2 = 0`. Every `(a * b) * a = 0 = a * a`, so it
models `LA`, while `1 * 0 = 2 ≠ 1 = (1 * 0) * 0`. -/
@[instance_reducible]
private def laCounterStructure : magmaLang.Structure (Fin 3) where
  funMap {n} f xs := match n, f with
    | 2, () =>
      if xs 0 = 1 ∧ xs 1 = 0 then 2
      else if xs 0 = 2 ∧ xs 1 = 0 then 1
      else 0
    | 0, f => f.elim
    | 1, f => f.elim
    | _ + 3, f => f.elim
  RelMap r _ := Empty.elim r

private lemma laCounterStructure_satisfies_laAxioms :
    let _ : magmaLang.Structure (Fin 3) := laCounterStructure
    ∀ e ∈ laAxioms, SatisfiesEquation (Fin 3) e.1 e.2 := by
  intro _ e he
  rw [laAxioms_def, Set.mem_singleton_iff] at he; subst he
  intro v
  have hall : ∀ a b : Fin 3,
      @Structure.funMap magmaLang (Fin 3) laCounterStructure 2 ()
        ![@Structure.funMap magmaLang (Fin 3) laCounterStructure 2 () ![a, b], a] =
      @Structure.funMap magmaLang (Fin 3) laCounterStructure 2 () ![a, a] := by decide
  exact hall (v 1) (v 2)

private lemma magma_func_two_eq {β : Type*} (ts : Fin 2 → magmaLang.Term β) :
    Term.func (L := magmaLang) (l := 2) (() : magmaLang.Functions 2) ts = binApp (ts 0) (ts 1) := by
  rw [binApp_def]
  congr 1; funext i; fin_cases i <;> rfl

private lemma la_axiom_holds_counter (a b : magmaLang.Term ℕ) :
    SemModels laAxioms (binApp (binApp a b) a) (binApp a a) := by
  intro M _ hM v
  let σ : ℕ → M := fun k ↦ match k with | 1 => a.realize v | 2 => b.realize v | _ => a.realize v
  have h1 := hM (binApp (binApp (.var 1) (.var 2)) (.var 1), binApp (.var 1) (.var 1))
    (Set.mem_singleton _) σ
  have hl : (binApp (binApp (.var 1) (.var 2)) (.var 1)).realize σ =
      (binApp (binApp a b) a).realize v := by
    simp only [binApp_def, Term.realize_func]
    congr 1; funext i; fin_cases i
    · change (Term.func (L := magmaLang) (l := 2) () ![Term.var 1, Term.var 2]).realize σ =
        (Term.func (L := magmaLang) (l := 2) () ![a, b]).realize v
      simp only [Term.realize_func]
      congr 1; funext j; fin_cases j <;> rfl
    · rfl
  have hr : (binApp (.var 1) (.var 1)).realize σ = (binApp a a).realize v := by
    simp only [binApp_def, Term.realize_func]
    congr 1; funext i; fin_cases i <;> rfl
  exact hl.symm.trans (h1.trans hr)

private lemma la_binApp_congr_counter {a a' b b' : magmaLang.Term ℕ}
    (ha : SemModels laAxioms a a') (hb : SemModels laAxioms b b') :
    SemModels laAxioms (binApp a b) (binApp a' b') := by
  intro M _ hM v
  have ha' := ha M hM v
  have hb' := hb M hM v
  simp only [binApp_def, Term.realize_func]
  congr 1; funext i; fin_cases i
  · exact ha'
  · exact hb'

private lemma la_not_semModels_binApp_var12_binApp_var11 :
    ¬ SemModels laAxioms (binApp (.var 1) (.var 2)) (binApp (.var 1) (.var 1)) := by
  intro hsem
  have hsat := @hsem (Fin 3) laCounterStructure laCounterStructure_satisfies_laAxioms
    (fun k ↦ match k with | 1 => 1 | 2 => 0 | _ => 0)
  simp [binApp_def, Term.realize_func, Term.realize_var, Structure.funMap] at hsat

private lemma la_not_semModels_binApp_var12_var1 :
    ¬ SemModels laAxioms (binApp (.var 1) (.var 2)) (.var 1) := by
  intro hsem
  have hsat := @hsem (Fin 3) laCounterStructure laCounterStructure_satisfies_laAxioms
    (fun k ↦ match k with | 1 => 1 | 2 => 0 | _ => 0)
  simp [binApp_def, Term.realize_func, Term.realize_var, Structure.funMap] at hsat

/-- **Counterexample to Proposition 3.2 (`LA` is not stable)** (`\label{p-StabSolid}`,
`main.tex:1270-1340`): for `LA = Mod({f(f(x₁, x₂), x₁) ≈ f(x₁, x₁)})`, taking
$t = f(f(x_1, x_2), x_1)$, $s = f(f(f(x_1, x_2), x_1), x_1)$, $r = v = f(x_1, x_2)$, and
$u = w = x_3$, we have $LA \models t \approx s$, $r \in SEss(t, Id(LA))$, and
$v \in SEss(s, Id(LA))$, yet
$LA \not\models t^{Id(LA)}(r \leftarrow x_3) \approx s^{Id(LA)}(v \leftarrow x_3)$. -/
theorem not_isStableVariety_laAxioms : ¬ IsStableVariety laAxioms := by
  intro hstab
  let IdLA : Set (magmaLang.Equation ℕ) := {e | SemModels laAxioms e.1 e.2}
  have hIdLA : ∀ a b, SemModels IdLA a b ↔ SemModels laAxioms a b := by
    intro a b
    refine ⟨fun h M _ hM ↦ h M fun e he ↦ he M hM,
      fun h M _ hM ↦ h M fun e he ↦ ?_⟩
    rw [laAxioms_def, Set.mem_singleton_iff] at he; subst he
    exact hM _ (la_axiom_holds_counter (.var 1) (.var 2))
  let r := binApp (.var 1) (.var 2)
  let t := binApp r (.var 1)
  let s := binApp t (.var 1)
  let u : magmaLang.Term ℕ := .var 3
  have hs_eq_11 : SemModels laAxioms s (binApp (.var 1) (.var 1)) :=
    (la_binApp_congr_counter (la_axiom_holds_counter (.var 1) (.var 2))
      (SemModels.refl _ _)).trans (la_axiom_holds_counter (.var 1) (.var 1))
  have hts : (t, s) ∈ IdLA := show SemModels laAxioms t s from
    (la_axiom_holds_counter (.var 1) (.var 2)).trans hs_eq_11.symm
  have hr_ess : r ∈ sigmaEssSubterms IdLA t := by
    refine ⟨[1], ?_, by simp [t, subtermAt_binApp_one, subtermAt_nil]⟩
    rw [mem_sigmaEssPositions_iff]
    refine ⟨by rw [← mem_positionsFinset_iff]; decide, .var 4, fun hsem ↦ ?_⟩
    have hsem' := (hIdLA _ _).mp hsem
    have hsat := @hsem' (Fin 3) laCounterStructure laCounterStructure_satisfies_laAxioms
      (fun k ↦ match k with | 1 => 0 | 2 => 0 | 4 => 1 | _ => 0)
    let _ : magmaLang.Structure (Fin 3) := laCounterStructure
    change t.realize _ = (replaceAt t [1] (.var 4)).realize _ at hsat
    have hrep : replaceAt t [1] (.var 4) = binApp (.var 4) (.var 1) := by
      simp [t, replaceAt_binApp_one, replaceAt_nil]
    rw [hrep] at hsat
    simp [t, r, binApp_def, Term.realize_func, Term.realize_var, Structure.funMap] at hsat
  have hv_ess : r ∈ sigmaEssSubterms IdLA s := by
    refine ⟨[1, 1], ?_, by simp [s, t, subtermAt_binApp_one, subtermAt_nil]⟩
    rw [mem_sigmaEssPositions_iff]
    refine ⟨by rw [← mem_positionsFinset_iff]; decide, .var 4, fun hsem ↦ ?_⟩
    have hsem' := (hIdLA _ _).mp hsem
    have hsat := @hsem' (Fin 3) laCounterStructure laCounterStructure_satisfies_laAxioms
      (fun k ↦ match k with | 1 => 0 | 2 => 0 | 4 => 1 | _ => 0)
    let _ : magmaLang.Structure (Fin 3) := laCounterStructure
    change s.realize _ = (replaceAt s [1, 1] (.var 4)).realize _ at hsat
    have hrep : replaceAt s [1, 1] (.var 4) = binApp (binApp (.var 4) (.var 1)) (.var 1) := by
      simp [s, t, replaceAt_binApp_one, replaceAt_nil]
    rw [hrep] at hsat
    simp [s, t, r, binApp_def, Term.realize_func, Term.realize_var, Structure.funMap] at hsat
  have hcomp_mem := hstab.sigmaR1 hts (hstab.d1 r) (hstab.d1 u) hr_ess hv_ess
  have hnot_tr : ¬ SemModels IdLA t r := fun h ↦
    la_not_semModels_binApp_var12_binApp_var11
      (((hIdLA _ _).mp h).symm.trans (la_axiom_holds_counter (.var 1) (.var 2)))
  have hnot_sr : ¬ SemModels IdLA s r := fun h ↦
    la_not_semModels_binApp_var12_binApp_var11
      (((hIdLA _ _).mp h).symm.trans hs_eq_11)
  have hnot_x1r : ¬ SemModels IdLA (.var 1) r := fun h ↦
    la_not_semModels_binApp_var12_var1 ((hIdLA _ _).mp h).symm
  have ht_comp : sigmaComp IdLA t r u = binApp u (.var 1) := by
    dsimp only [t]
    rw [binApp_def, sigmaComp_func_of_not_semModels _ _ hnot_tr, magma_func_two_eq]
    change binApp (sigmaComp IdLA r r u) (sigmaComp IdLA (.var 1) r u) = binApp u (.var 1)
    rw [sigmaComp_of_semModels (SemModels.refl IdLA r),
      sigmaComp_var_of_not_semModels 1 hnot_x1r]
  have hs_comp : sigmaComp IdLA s r u = binApp (binApp u (.var 1)) (.var 1) := by
    dsimp only [s]
    rw [binApp_def, sigmaComp_func_of_not_semModels _ _ hnot_sr, magma_func_two_eq]
    change binApp (sigmaComp IdLA t r u) (sigmaComp IdLA (.var 1) r u) =
      binApp (binApp u (.var 1)) (.var 1)
    rw [ht_comp, sigmaComp_var_of_not_semModels 1 hnot_x1r]
  rw [ht_comp, hs_comp] at hcomp_mem
  have hsat := @hcomp_mem (Fin 3) laCounterStructure laCounterStructure_satisfies_laAxioms
    (fun k ↦ match k with | 1 => 0 | 3 => 1 | _ => 0)
  simp [u, binApp_def, Term.realize_func, Term.realize_var, Structure.funMap] at hsat

end LeftAbsorptionCounterexample

/-! ### Stability and Non-Solidity of Left-Zero Bands `L0` (Proposition 3.2 & Remark 3.1) -/

section LeftZeroBands

/-- Left-zero magma on `ℕ` (`a * b = a`). -/
@[instance_reducible]
private def leftZeroNatStructure : magmaLang.Structure ℕ where
  funMap {n} f xs := match n, f with
    | 2, () => xs 0
    | 0, f => f.elim
    | 1, f => f.elim
    | _ + 3, f => f.elim
  RelMap r _ := Empty.elim r

private lemma leftZeroNatStructure_satisfies_l0Axioms :
    let _ : magmaLang.Structure ℕ := leftZeroNatStructure
    ∀ e ∈ l0Axioms, SatisfiesEquation ℕ e.1 e.2 := by
  intro _ e he
  rw [l0Axioms_def, Set.mem_singleton_iff] at he; subst he
  intro _
  rfl

private lemma leftZeroNat_realize_eq_leftmostVar (t : magmaLang.Term ℕ) :
    let _ : magmaLang.Structure ℕ := leftZeroNatStructure
    Term.realize id t = leftmostVar t := by
  let _ : magmaLang.Structure ℕ := leftZeroNatStructure
  induction t with
  | var x => rfl
  | @func n f ts ih =>
    match n, f with
    | 2, () =>
      rw [magma_func_two_eq, leftmostVar_binApp]
      simp [binApp_def, Term.realize_func, Structure.funMap, ih 0]
    | 0, f => exact Empty.elim f
    | 1, f => exact Empty.elim f
    | n + 3, f => exact Empty.elim f

private lemma l0_semModels_leftmostVar (t : magmaLang.Term ℕ) :
    SemModels l0Axioms t (.var (leftmostVar t)) := by
  induction t with
  | var x => exact SemModels.refl l0Axioms (.var x)
  | @func n f ts ih =>
    match n, f with
    | 2, () =>
      rw [magma_func_two_eq]
      have hstep : SemModels l0Axioms (binApp (ts 0) (ts 1)) (ts 0) := by
        intro M _ hM v
        let σ : ℕ → M := fun k ↦
          match k with | 1 => (ts 0).realize v | 2 => (ts 1).realize v | _ => (ts 0).realize v
        have h1 := hM (binApp (.var 1) (.var 2), .var 1) (Set.mem_singleton _) σ
        have hl : (binApp (.var 1) (.var 2)).realize σ = (binApp (ts 0) (ts 1)).realize v := by
          simp only [binApp_def, Term.realize_func]
          congr 1; funext i; fin_cases i <;> rfl
        exact hl.symm.trans h1
      rw [leftmostVar_binApp]
      exact hstep.trans (ih 0)
    | 0, f => exact Empty.elim f
    | 1, f => exact Empty.elim f
    | n + 3, f => exact Empty.elim f

private lemma l0_semModels_iff (t s : magmaLang.Term ℕ) :
    SemModels l0Axioms t s ↔ leftmostVar t = leftmostVar s := by
  constructor
  · intro hsem
    have hsat := @hsem ℕ leftZeroNatStructure leftZeroNatStructure_satisfies_l0Axioms id
    rwa [leftZeroNat_realize_eq_leftmostVar, leftZeroNat_realize_eq_leftmostVar] at hsat
  · intro h
    exact (l0_semModels_leftmostVar t).trans (h ▸ (l0_semModels_leftmostVar s).symm)

private lemma l0_leftmostVar_sigmaComp {S : Set (magmaLang.Equation ℕ)}
    (hS : ∀ a b, SemModels S a b ↔ SemModels l0Axioms a b)
    (t r u : magmaLang.Term ℕ) :
    leftmostVar (sigmaComp S t r u) =
      if leftmostVar r = leftmostVar t then leftmostVar u else leftmostVar t := by
  induction t with
  | var x =>
    by_cases hrx : leftmostVar r = x
    · have hsem : SemModels S (.var x) r :=
        (hS _ _).mpr ((l0_semModels_iff _ _).mpr hrx.symm)
      rw [sigmaComp_of_semModels hsem]
      simp [hrx]
    · have hnot : ¬ SemModels S (.var x) r := fun h ↦
        hrx ((l0_semModels_iff _ _).mp ((hS _ _).mp h)).symm
      rw [sigmaComp_var_of_not_semModels x hnot]
      simp [hrx]
  | @func n f ts ih =>
    match n, f with
    | 2, () =>
      rw [magma_func_two_eq]
      by_cases hrt : leftmostVar r = leftmostVar (binApp (ts 0) (ts 1))
      · have hsem : SemModels S (binApp (ts 0) (ts 1)) r :=
          (hS _ _).mpr ((l0_semModels_iff _ _).mpr hrt.symm)
        rw [sigmaComp_of_semModels hsem]
        simp [hrt]
      · have hnot : ¬ SemModels S (binApp (ts 0) (ts 1)) r := fun h ↦
          hrt ((l0_semModels_iff _ _).mp ((hS _ _).mp h)).symm
        rw [binApp_def, sigmaComp_func_of_not_semModels _ _ hnot, magma_func_two_eq]
        have hr0 : leftmostVar r ≠ leftmostVar (ts 0) := by
          simpa [leftmostVar_binApp] using hrt
        change leftmostVar (binApp (sigmaComp S (ts 0) r u) (sigmaComp S (ts 1) r u)) =
          if leftmostVar r = leftmostVar (binApp (ts 0) (ts 1)) then leftmostVar u
          else leftmostVar (binApp (ts 0) (ts 1))
        rw [leftmostVar_binApp, leftmostVar_binApp, ih 0, ite_eq_right (fun h ↦ hr0 h)]
    | 0, f => exact Empty.elim f
    | 1, f => exact Empty.elim f
    | n + 3, f => exact Empty.elim f

/-- **Remark 3.1 (`L0` is stable)** (`\label{r2}`, `main.tex:1355-1358`): the variety of left-zero
bands `L0 = Mod({f(x₁, x₂) ≈ x₁})` is stable. -/
theorem isStableVariety_l0Axioms : IsStableVariety l0Axioms := by
  have hS : ∀ a b, SemModels {e | SemModels l0Axioms e.1 e.2} a b ↔ SemModels l0Axioms a b := by
    intro a b
    refine ⟨fun h M _ hM ↦ h M fun e he ↦ he M hM,
      fun h M _ hM ↦ h M fun e he ↦ ?_⟩
    rw [l0Axioms_def, Set.mem_singleton_iff] at he; subst he
    exact hM _ ((l0_semModels_iff _ _).mpr rfl)
  refine
    { d1 := fun t ↦ SemModels.refl l0Axioms t
      d2 := fun h ↦ h.symm
      d3 := fun h₁ h₂ ↦ h₁.trans h₂
      d4 := fun h x r ↦ by
        rw [Set.mem_ofPred_eq, indComp_var_eq_subst, indComp_var_eq_subst]
        exact h.subst (singleSubst x r)
      sigmaR1 := fun {t s r v u w} hts hrv huw _ _ ↦ ?_ }
  rw [Set.mem_ofPred_eq, l0_semModels_iff, l0_leftmostVar_sigmaComp hS, l0_leftmostVar_sigmaComp hS]
  have hl_ts := (l0_semModels_iff t s).mp hts
  have hl_rv := (l0_semModels_iff r v).mp hrv
  have hl_uw := (l0_semModels_iff u w).mp huw
  by_cases hlt : leftmostVar r = leftmostVar t
  · have hls : leftmostVar v = leftmostVar s := hl_rv.symm.trans (hlt.trans hl_ts)
    simp [hlt, hls, hl_uw]
  · have hls : leftmostVar v ≠ leftmostVar s :=
      fun h ↦ hlt (hl_rv.trans (h.trans hl_ts.symm))
    rw [ite_eq_right (fun h ↦ hlt h), ite_eq_right (fun h ↦ hls h)]
    exact hl_ts

/-- **Remark 3.1 (`L0` is not solid)** (`\label{r2}`, `main.tex:1355-1358`): under the dualizing
hypersubstitution `σ(f(x₁, x₂)) = f(x₂, x₁)`, `L0 ⊨ f(x₁, x₂) ≈ x₁` maps to
`f(x₂, x₁) ≈ x₁`, which fails in `L0`. -/
theorem not_isSolidVariety_l0Axioms : ¬ IsSolidVariety l0Axioms := by
  intro hsolid
  let σ : Hypersubstitution magmaLang := fun {n} f ↦ match n, f with
    | 2, () => binApp (.var ⟨1, by omega⟩) (.var ⟨0, by omega⟩)
    | 0, f => f.elim
    | 1, f => f.elim
    | _ + 3, f => f.elim
  have hsem : SemModels l0Axioms (binApp (.var 1) (.var 2)) (.var 1) :=
    (l0_semModels_iff _ _).mpr rfl
  have hhyp := hsolid (binApp (.var 1) (.var 2), .var 1) hsem σ
  have hl : leftmostVar (applyHypersubst σ (binApp (.var 1) (.var 2))) = 2 := by
    change leftmostVar (binApp (applyHypersubst σ (.var 2)) (applyHypersubst σ (.var 1))) = 2
    simp [leftmostVar_binApp]
  have hr : leftmostVar (applyHypersubst σ (.var 1)) = 1 := rfl
  have heq := (l0_semModels_iff _ _).mp hhyp
  change leftmostVar (applyHypersubst σ (binApp (.var 1) (.var 2))) =
    leftmostVar (applyHypersubst σ (.var 1)) at heq
  omega

/-- **Proposition 3.2** (`\label{p-StabSolid}`, `main.tex:1267-1269`): there exists a stable
variety which is not a solid variety (witnessed by left-zero bands `l0Axioms`). -/
theorem proposition3_2_exists_stable_not_solid :
    ∃ Eqs : Set (magmaLang.Equation ℕ), IsStableVariety Eqs ∧ ¬ IsSolidVariety Eqs :=
  ⟨l0Axioms, isStableVariety_l0Axioms, not_isSolidVariety_l0Axioms⟩

end LeftZeroBands

/-! ### Non-Stability of `RA` and Stability of Right-Zero Bands `R0` (Remark 3.1) -/

section RightAbsorptionAndRightZero

/-- Dual three-element `RA`-algebra on `Fin 3` defined by `0 * 1 = 2`, `0 * 2 = 1`, and `a * b = 0`
otherwise. Every `a * (b * a) = 0 = a * a`, while `0 * 1 = 2 ≠ 1 = 0 * (0 * 1)`. -/
@[instance_reducible]
private def raCounterStructure : magmaLang.Structure (Fin 3) where
  funMap {n} f xs := match n, f with
    | 2, () =>
      if xs 0 = 0 ∧ xs 1 = 1 then 2
      else if xs 0 = 0 ∧ xs 1 = 2 then 1
      else 0
    | 0, f => f.elim
    | 1, f => f.elim
    | _ + 3, f => f.elim
  RelMap r _ := Empty.elim r

private lemma raCounterStructure_satisfies_raAxioms :
    let _ : magmaLang.Structure (Fin 3) := raCounterStructure
    ∀ e ∈ raAxioms, SatisfiesEquation (Fin 3) e.1 e.2 := by
  intro _ e he
  rw [raAxioms_def, Set.mem_singleton_iff] at he; subst he
  intro v
  have hall : ∀ a b : Fin 3,
      @Structure.funMap magmaLang (Fin 3) raCounterStructure 2 ()
        ![a, @Structure.funMap magmaLang (Fin 3) raCounterStructure 2 () ![b, a] ] =
      @Structure.funMap magmaLang (Fin 3) raCounterStructure 2 () ![a, a] := by decide
  exact hall (v 1) (v 2)

private lemma ra_axiom_holds_counter (a b : magmaLang.Term ℕ) :
    SemModels raAxioms (binApp a (binApp b a)) (binApp a a) := by
  intro M _ hM v
  let σ : ℕ → M := fun k ↦ match k with | 1 => a.realize v | 2 => b.realize v | _ => a.realize v
  have h1 := hM (binApp (.var 1) (binApp (.var 2) (.var 1)), binApp (.var 1) (.var 1))
    (Set.mem_singleton _) σ
  have hl : (binApp (.var 1) (binApp (.var 2) (.var 1))).realize σ =
      (binApp a (binApp b a)).realize v := by
    simp only [binApp_def, Term.realize_func]
    congr 1; funext i; fin_cases i
    · rfl
    · change (Term.func (L := magmaLang) (l := 2) () ![Term.var 2, Term.var 1]).realize σ =
        (Term.func (L := magmaLang) (l := 2) () ![b, a]).realize v
      simp only [Term.realize_func]
      congr 1; funext j; fin_cases j <;> rfl
  have hr : (binApp (.var 1) (.var 1)).realize σ = (binApp a a).realize v := by
    simp only [binApp_def, Term.realize_func]
    congr 1; funext i; fin_cases i <;> rfl
  exact hl.symm.trans (h1.trans hr)

private lemma ra_binApp_congr_counter {a a' b b' : magmaLang.Term ℕ}
    (ha : SemModels raAxioms a a') (hb : SemModels raAxioms b b') :
    SemModels raAxioms (binApp a b) (binApp a' b') := by
  intro M _ hM v
  have ha' := ha M hM v
  have hb' := hb M hM v
  simp only [binApp_def, Term.realize_func]
  congr 1; funext i; fin_cases i
  · exact ha'
  · exact hb'

private lemma ra_not_semModels_binApp_var21_binApp_var11 :
    ¬ SemModels raAxioms (binApp (.var 2) (.var 1)) (binApp (.var 1) (.var 1)) := by
  intro hsem
  have hsat := @hsem (Fin 3) raCounterStructure raCounterStructure_satisfies_raAxioms
    (fun k ↦ match k with | 1 => 1 | 2 => 0 | _ => 0)
  simp [binApp_def, Term.realize_func, Term.realize_var, Structure.funMap] at hsat

private lemma ra_not_semModels_binApp_var21_var1 :
    ¬ SemModels raAxioms (binApp (.var 2) (.var 1)) (.var 1) := by
  intro hsem
  have hsat := @hsem (Fin 3) raCounterStructure raCounterStructure_satisfies_raAxioms
    (fun k ↦ match k with | 1 => 1 | 2 => 0 | _ => 0)
  simp [binApp_def, Term.realize_func, Term.realize_var, Structure.funMap] at hsat

/-- **Counterexample to Remark 3.1 (`RA` is not stable)** (`\label{r2}`, `main.tex:1352-1354`):
for `RA = Mod({f(x₁, f(x₂, x₁)) ≈ f(x₁, x₁)})`, taking $t = f(x_1, f(x_2, x_1))$,
$s = f(x_1, f(x_1, f(x_2, x_1)))$, $r = v = f(x_2, x_1)$, and $u = w = x_3$, we have
$RA \models t \approx s$, $r \in SEss(t, Id(RA))$, and $v \in SEss(s, Id(RA))$, yet
$RA \not\models t^{Id(RA)}(r \leftarrow x_3) \approx s^{Id(RA)}(v \leftarrow x_3)$. -/
theorem not_isStableVariety_raAxioms : ¬ IsStableVariety raAxioms := by
  intro hstab
  let IdRA : Set (magmaLang.Equation ℕ) := {e | SemModels raAxioms e.1 e.2}
  have hIdRA : ∀ a b, SemModels IdRA a b ↔ SemModels raAxioms a b := by
    intro a b
    refine ⟨fun h M _ hM ↦ h M fun e he ↦ he M hM,
      fun h M _ hM ↦ h M fun e he ↦ ?_⟩
    rw [raAxioms_def, Set.mem_singleton_iff] at he; subst he
    exact hM _ (ra_axiom_holds_counter (.var 1) (.var 2))
  let r := binApp (.var 2) (.var 1)
  let t := binApp (.var 1) r
  let s := binApp (.var 1) t
  let u : magmaLang.Term ℕ := .var 3
  have hs_eq_11 : SemModels raAxioms s (binApp (.var 1) (.var 1)) :=
    (ra_binApp_congr_counter (SemModels.refl _ _)
      (ra_axiom_holds_counter (.var 1) (.var 2))).trans (ra_axiom_holds_counter (.var 1) (.var 1))
  have hts : (t, s) ∈ IdRA := show SemModels raAxioms t s from
    (ra_axiom_holds_counter (.var 1) (.var 2)).trans hs_eq_11.symm
  have hr_ess : r ∈ sigmaEssSubterms IdRA t := by
    refine ⟨[2], ?_, by simp [t, subtermAt_binApp_two, subtermAt_nil]⟩
    rw [mem_sigmaEssPositions_iff]
    refine ⟨by rw [← mem_positionsFinset_iff]; decide, .var 4, fun hsem ↦ ?_⟩
    have hsem' := (hIdRA _ _).mp hsem
    have hsat := @hsem' (Fin 3) raCounterStructure raCounterStructure_satisfies_raAxioms
      (fun k ↦ match k with | 1 => 0 | 2 => 0 | 4 => 1 | _ => 0)
    let _ : magmaLang.Structure (Fin 3) := raCounterStructure
    change t.realize _ = (replaceAt t [2] (.var 4)).realize _ at hsat
    have hrep : replaceAt t [2] (.var 4) = binApp (.var 1) (.var 4) := by
      simp [t, replaceAt_binApp_two, replaceAt_nil]
    rw [hrep] at hsat
    simp [t, r, binApp_def, Term.realize_func, Term.realize_var, Structure.funMap] at hsat
  have hv_ess : r ∈ sigmaEssSubterms IdRA s := by
    refine ⟨[2, 2], ?_, by simp [s, t, subtermAt_binApp_two, subtermAt_nil]⟩
    rw [mem_sigmaEssPositions_iff]
    refine ⟨by rw [← mem_positionsFinset_iff]; decide, .var 4, fun hsem ↦ ?_⟩
    have hsem' := (hIdRA _ _).mp hsem
    have hsat := @hsem' (Fin 3) raCounterStructure raCounterStructure_satisfies_raAxioms
      (fun k ↦ match k with | 1 => 0 | 2 => 0 | 4 => 1 | _ => 0)
    let _ : magmaLang.Structure (Fin 3) := raCounterStructure
    change s.realize _ = (replaceAt s [2, 2] (.var 4)).realize _ at hsat
    have hrep : replaceAt s [2, 2] (.var 4) = binApp (.var 1) (binApp (.var 1) (.var 4)) := by
      simp [s, t, replaceAt_binApp_two, replaceAt_nil]
    rw [hrep] at hsat
    simp [s, t, r, binApp_def, Term.realize_func, Term.realize_var, Structure.funMap] at hsat
  have hcomp_mem := hstab.sigmaR1 hts (hstab.d1 r) (hstab.d1 u) hr_ess hv_ess
  have hnot_tr : ¬ SemModels IdRA t r := fun h ↦
    ra_not_semModels_binApp_var21_binApp_var11
      (((hIdRA _ _).mp h).symm.trans (ra_axiom_holds_counter (.var 1) (.var 2)))
  have hnot_sr : ¬ SemModels IdRA s r := fun h ↦
    ra_not_semModels_binApp_var21_binApp_var11
      (((hIdRA _ _).mp h).symm.trans hs_eq_11)
  have hnot_x1r : ¬ SemModels IdRA (.var 1) r := fun h ↦
    ra_not_semModels_binApp_var21_var1 ((hIdRA _ _).mp h).symm
  have ht_comp : sigmaComp IdRA t r u = binApp (.var 1) u := by
    dsimp only [t]
    rw [binApp_def, sigmaComp_func_of_not_semModels _ _ hnot_tr, magma_func_two_eq]
    change binApp (sigmaComp IdRA (.var 1) r u) (sigmaComp IdRA r r u) = binApp (.var 1) u
    rw [sigmaComp_var_of_not_semModels 1 hnot_x1r,
      sigmaComp_of_semModels (SemModels.refl IdRA r)]
  have hs_comp : sigmaComp IdRA s r u = binApp (.var 1) (binApp (.var 1) u) := by
    dsimp only [s]
    rw [binApp_def, sigmaComp_func_of_not_semModels _ _ hnot_sr, magma_func_two_eq]
    change binApp (sigmaComp IdRA (.var 1) r u) (sigmaComp IdRA t r u) =
      binApp (.var 1) (binApp (.var 1) u)
    rw [sigmaComp_var_of_not_semModels 1 hnot_x1r, ht_comp]
  rw [ht_comp, hs_comp] at hcomp_mem
  have hsat := @hcomp_mem (Fin 3) raCounterStructure raCounterStructure_satisfies_raAxioms
    (fun k ↦ match k with | 1 => 0 | 3 => 1 | _ => 0)
  simp [u, binApp_def, Term.realize_func, Term.realize_var, Structure.funMap] at hsat

/-- Right-zero magma on `ℕ` (`a * b = b`). -/
@[instance_reducible]
private def rightZeroNatStructure : magmaLang.Structure ℕ where
  funMap {n} f xs := match n, f with
    | 2, () => xs 1
    | 0, f => f.elim
    | 1, f => f.elim
    | _ + 3, f => f.elim
  RelMap r _ := Empty.elim r

private lemma rightZeroNatStructure_satisfies_r0Axioms :
    let _ : magmaLang.Structure ℕ := rightZeroNatStructure
    ∀ e ∈ r0Axioms, SatisfiesEquation ℕ e.1 e.2 := by
  intro _ e he
  rw [r0Axioms_def, Set.mem_singleton_iff] at he; subst he
  intro _
  rfl

private lemma rightZeroNat_realize_eq_rightmostVar (t : magmaLang.Term ℕ) :
    let _ : magmaLang.Structure ℕ := rightZeroNatStructure
    Term.realize id t = rightmostVar t := by
  let _ : magmaLang.Structure ℕ := rightZeroNatStructure
  induction t with
  | var x => rfl
  | @func n f ts ih =>
    match n, f with
    | 2, () =>
      rw [magma_func_two_eq, rightmostVar_binApp]
      simp [binApp_def, Term.realize_func, Structure.funMap, ih 1]
    | 0, f => exact Empty.elim f
    | 1, f => exact Empty.elim f
    | n + 3, f => exact Empty.elim f

private lemma r0_semModels_rightmostVar (t : magmaLang.Term ℕ) :
    SemModels r0Axioms t (.var (rightmostVar t)) := by
  induction t with
  | var x => exact SemModels.refl r0Axioms (.var x)
  | @func n f ts ih =>
    match n, f with
    | 2, () =>
      rw [magma_func_two_eq]
      have hstep : SemModels r0Axioms (binApp (ts 0) (ts 1)) (ts 1) := by
        intro M _ hM v
        let σ : ℕ → M := fun k ↦
          match k with | 1 => (ts 0).realize v | 2 => (ts 1).realize v | _ => (ts 1).realize v
        have h1 := hM (binApp (.var 1) (.var 2), .var 2) (Set.mem_singleton _) σ
        have hl : (binApp (.var 1) (.var 2)).realize σ = (binApp (ts 0) (ts 1)).realize v := by
          simp only [binApp_def, Term.realize_func]
          congr 1; funext i; fin_cases i <;> rfl
        exact hl.symm.trans h1
      rw [rightmostVar_binApp]
      exact hstep.trans (ih 1)
    | 0, f => exact Empty.elim f
    | 1, f => exact Empty.elim f
    | n + 3, f => exact Empty.elim f

private lemma r0_semModels_iff (t s : magmaLang.Term ℕ) :
    SemModels r0Axioms t s ↔ rightmostVar t = rightmostVar s := by
  constructor
  · intro hsem
    have hsat := @hsem ℕ rightZeroNatStructure rightZeroNatStructure_satisfies_r0Axioms id
    rwa [rightZeroNat_realize_eq_rightmostVar, rightZeroNat_realize_eq_rightmostVar] at hsat
  · intro h
    exact (r0_semModels_rightmostVar t).trans (h ▸ (r0_semModels_rightmostVar s).symm)

private lemma r0_rightmostVar_sigmaComp {S : Set (magmaLang.Equation ℕ)}
    (hS : ∀ a b, SemModels S a b ↔ SemModels r0Axioms a b)
    (t r u : magmaLang.Term ℕ) :
    rightmostVar (sigmaComp S t r u) =
      if rightmostVar r = rightmostVar t then rightmostVar u else rightmostVar t := by
  induction t with
  | var x =>
    by_cases hrx : rightmostVar r = x
    · have hsem : SemModels S (.var x) r :=
        (hS _ _).mpr ((r0_semModels_iff _ _).mpr hrx.symm)
      rw [sigmaComp_of_semModels hsem]
      simp [hrx]
    · have hnot : ¬ SemModels S (.var x) r := fun h ↦
        hrx ((r0_semModels_iff _ _).mp ((hS _ _).mp h)).symm
      rw [sigmaComp_var_of_not_semModels x hnot]
      simp [hrx]
  | @func n f ts ih =>
    match n, f with
    | 2, () =>
      rw [magma_func_two_eq]
      by_cases hrt : rightmostVar r = rightmostVar (binApp (ts 0) (ts 1))
      · have hsem : SemModels S (binApp (ts 0) (ts 1)) r :=
          (hS _ _).mpr ((r0_semModels_iff _ _).mpr hrt.symm)
        rw [sigmaComp_of_semModels hsem]
        simp [hrt]
      · have hnot : ¬ SemModels S (binApp (ts 0) (ts 1)) r := fun h ↦
          hrt ((r0_semModels_iff _ _).mp ((hS _ _).mp h)).symm
        rw [binApp_def, sigmaComp_func_of_not_semModels _ _ hnot, magma_func_two_eq]
        have hr1 : rightmostVar r ≠ rightmostVar (ts 1) := by
          simpa [rightmostVar_binApp] using hrt
        change rightmostVar (binApp (sigmaComp S (ts 0) r u) (sigmaComp S (ts 1) r u)) =
          if rightmostVar r = rightmostVar (binApp (ts 0) (ts 1)) then rightmostVar u
          else rightmostVar (binApp (ts 0) (ts 1))
        rw [rightmostVar_binApp, rightmostVar_binApp, ih 1, ite_eq_right (fun h ↦ hr1 h)]
    | 0, f => exact Empty.elim f
    | 1, f => exact Empty.elim f
    | n + 3, f => exact Empty.elim f

/-- **Remark 3.1 (`R0` is stable)** (`\label{r2}`, `main.tex:1355-1358`): the variety of right-zero
bands `R0 = Mod({f(x₁, x₂) ≈ x₂})` is stable. -/
theorem isStableVariety_r0Axioms : IsStableVariety r0Axioms := by
  have hS : ∀ a b, SemModels {e | SemModels r0Axioms e.1 e.2} a b ↔ SemModels r0Axioms a b := by
    intro a b
    refine ⟨fun h M _ hM ↦ h M fun e he ↦ he M hM,
      fun h M _ hM ↦ h M fun e he ↦ ?_⟩
    rw [r0Axioms_def, Set.mem_singleton_iff] at he; subst he
    exact hM _ ((r0_semModels_iff _ _).mpr rfl)
  refine
    { d1 := fun t ↦ SemModels.refl r0Axioms t
      d2 := fun h ↦ h.symm
      d3 := fun h₁ h₂ ↦ h₁.trans h₂
      d4 := fun h x r ↦ by
        rw [Set.mem_ofPred_eq, indComp_var_eq_subst, indComp_var_eq_subst]
        exact h.subst (singleSubst x r)
      sigmaR1 := fun {t s r v u w} hts hrv huw _ _ ↦ ?_ }
  rw [Set.mem_ofPred_eq, r0_semModels_iff, r0_rightmostVar_sigmaComp hS,
    r0_rightmostVar_sigmaComp hS]
  have hr_ts := (r0_semModels_iff t s).mp hts
  have hr_rv := (r0_semModels_iff r v).mp hrv
  have hr_uw := (r0_semModels_iff u w).mp huw
  by_cases hrt : rightmostVar r = rightmostVar t
  · have hrs : rightmostVar v = rightmostVar s := hr_rv.symm.trans (hrt.trans hr_ts)
    simp [hrt, hrs, hr_uw]
  · have hrs : rightmostVar v ≠ rightmostVar s :=
      fun h ↦ hrt (hr_rv.trans (h.trans hr_ts.symm))
    rw [ite_eq_right (fun h ↦ hrt h), ite_eq_right (fun h ↦ hrs h)]
    exact hr_ts

end RightAbsorptionAndRightZero

end Papers.arxiv_0802_2385
