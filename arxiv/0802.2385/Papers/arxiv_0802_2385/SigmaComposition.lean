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

/-!
# $\Sigma$-Composition of Terms

This module formalizes term $\Sigma$-composition and its algebraic properties from Section 2 of
Slavcho Shtrakov, *Essential variables and positions in terms* (`arXiv:0802.2385v1`), on canonical
first-order terms `FirstOrder.Language.Term`:

- $\Sigma$-equivalent subterms $\Sigma S^t_r$ (`sigmaSubterms`), positions $\Sigma P^t_r$
  (`sigmaPositions`), prefix-minimal positions $P^t_r$ (`minSigmaPositions`), and term
  $\Sigma$-composition $t^\Sigma(r \leftarrow s)$ (`sigmaComp`, Definition 2.5), together with
  its positional characterization
  (`sigmaComp_eq_replaceAtList`) and Example 2.3.
- Congruence and idempotence properties of $\Sigma$-composition (Proposition 2.2, and Corollary
  2.7, including the counterexample and sharp
  condition for Corollary 2.7 `(i)`).
- Soundness of simultaneous replacement at prefix-minimal $\Sigma$-fictive positions
  (`minSigmaPositions_semModels_of_subset_sigmaFicPositions`), together with the rectangular-band
  counterexample to the unrestricted equivalence in Proposition 2.3.

## Main declarations

- `sigmaSubterms`, `sigmaPositions`, `minSigmaPositions`, `sigmaComp`,
  `sigmaComp_eq_replaceAtList`: Definition 2.5.
- `example2_3_sigmaPositions`, `example2_3_minSigmaPositions`, `example2_3_sigmaComp`:
  Example 2.3.
- `sigmaComp_self_semModels`, `minSigmaPositions_congr_of_semModels`,
  `sigmaComp_congr_left_of_semModels`: Proposition 2.2.
- `sigmaComp_idem_sigmaComp_eq_indComp`, `corollary2_7_i_counterexample`,
  `minSigmaPositions_sigmaComp_self_eq`: Corollary 2.7.
- `minSigmaPositions_semModels_of_subset_sigmaFicPositions`, `proposition2_3_counterexample`:
  Proposition 2.3.

## Source correspondence

- `\label{d-SigmaComp}`: `sigmaSubterms`, `sigmaPositions`, `minSigmaPositions`, `sigmaComp`,
  `sigmaComp_eq_replaceAtList`.
- `\label{ex3}`: `example2_3_sigmaPositions`, `example2_3_minSigmaPositions`,
  `example2_3_sigmaComp`.
- `\label{p-Sigma}`: `sigmaComp_self_semModels`, `minSigmaPositions_congr_of_semModels`,
  `sigmaComp_congr_left_of_semModels`.
- `\label{c-Sigma1}`: `sigmaComp_idem_sigmaComp_eq_indComp`, `corollary2_7_i_counterexample`,
  `minSigmaPositions_sigmaComp_self_eq`.
- `\label{p-PFic}`: `minSigmaPositions_semModels_of_subset_sigmaFicPositions`,
  `proposition2_3_counterexample`.

## Formalization Notes

- Corollary 2.7 `(i)` (`\label{c-Sigma1}`, `main.tex:766`) fails when $u$ has a proper subterm
  $\Sigma$-equivalent to $u$ (e.g., $t = u = f(x_1, x_1)$ in rectangular bands); it holds
  whenever no proper subterm of $u$ is $\Sigma$-equivalent to $u$
  (`minSigmaPositions_sigmaComp_self_eq`).
- Proposition 2.3 (`\label{p-PFic}`, `main.tex:774-777`) fails for general theories $\Sigma$ that
  are not $\Sigma R$-deductively closed (e.g., in rectangular bands with
  $t = f(f(x_1, x_2), f(x_1, x_3))$, $s = f(x_1, f(f(x_1, x_2), x_3))$, and
  $r = v = f(x_1, x_2)$).
-/

@[expose] public section

universe u v u' w

open FirstOrder FirstOrder.Language

namespace Papers.arxiv_0802_2385

/-! ### $\Sigma$-Composition of Terms (Definition 2.5, Proposition 2.2, Corollary 2.7) -/

section SigmaComposition

variable {L : Language.{u, v}} {α : Type u'}

/-- The set `Σ S^t_r = {v ∈ Sub(t) | S ⊨ r ≈ v}` of subterms of `t` that are `S`-equivalent to `r`
(Definition 2.5, `main.tex:664-666`). -/
def sigmaSubterms (S : Set (L.Equation α)) (t r : L.Term α) : Set (L.Term α) :=
  {v ∈ subterms t | SemModels S r v}

/-- The set `Σ P^t_r = {p ∈ Pos(t) | sub_t(p) ∈ Σ S^t_r}` of positions in `t` whose subterm is
`S`-equivalent to `r` (`main.tex:692-694`). -/
def sigmaPositions (S : Set (L.Equation α)) (t r : L.Term α) : Set (List ℕ) :=
  {p ∈ positions t | ∃ v, subtermAt t p = some v ∧ SemModels S r v}

/-- Definitional unfolding of `sigmaPositions`. -/
theorem sigmaPositions_def (S : Set (L.Equation α)) (t r : L.Term α) :
    sigmaPositions S t r = {p ∈ positions t | ∃ v, subtermAt t p = some v ∧ SemModels S r v} :=
  rfl

/-- The set `P^t_r` of prefix-minimal positions in `Σ P^t_r` (`main.tex:694-697`). -/
def minSigmaPositions (S : Set (L.Equation α)) (t r : L.Term α) : Set (List ℕ) :=
  {p ∈ sigmaPositions S t r | ∀ q ∈ sigmaPositions S t r, ¬ (q <+: p ∧ q ≠ p)}

/-- Definitional unfolding of `minSigmaPositions`. -/
theorem minSigmaPositions_def (S : Set (L.Equation α)) (t r : L.Term α) :
    minSigmaPositions S t r =
      {p ∈ sigmaPositions S t r | ∀ q ∈ sigmaPositions S t r, ¬ (q <+: p ∧ q ≠ p)} :=
  rfl

/-- **Definition 2.5** (`\label{d-SigmaComp}`, `main.tex:668-689`): term $\Sigma$-composition
`sigmaComp S t r s` ($t^\Sigma(r \leftarrow s)$), obtained by replacing `r` by `s` at every
prefix-minimal position of `t` whose subterm is `S`-equivalent to `r`. -/
noncomputable def sigmaComp (S : Set (L.Equation α)) :
    L.Term α → L.Term α → L.Term α → L.Term α
  | .var x, r, s => by
    classical exact if SemModels S (.var x) r then s else .var x
  | .func f ts, r, s => by
    classical exact if SemModels S (.func f ts) r then s
      else .func f fun i ↦ sigmaComp S (ts i) r s

/-- Clause `(ii)` of Definition 2.5: if `S ⊨ t ≈ r`, then `t^S(r ← s) = s`. -/
theorem sigmaComp_of_semModels {S : Set (L.Equation α)} {t r : L.Term α}
    (h : SemModels S t r) (s : L.Term α) :
    sigmaComp S t r s = s := by
  cases t <;> simp [sigmaComp, h]

/-- Clause `(i)` specialized to a variable `.var x` not `S`-equivalent to `r`. -/
theorem sigmaComp_var_of_not_semModels {S : Set (L.Equation α)} (x : α) {r : L.Term α}
    (h : ¬ SemModels S (.var x) r) (s : L.Term α) :
    sigmaComp S (.var x) r s = .var x := by
  simp [sigmaComp, h]

/-- Recursive clause `(iii)` of Definition 2.5: when `S ⊭ f(t₁, ..., tₙ) ≈ r`, `sigmaComp`
descends to each immediate argument. -/
theorem sigmaComp_func_of_not_semModels {S : Set (L.Equation α)} {n : ℕ} (f : L.Functions n)
    (ts : Fin n → L.Term α) {r : L.Term α} (h : ¬ SemModels S (.func f ts) r) (s : L.Term α) :
    sigmaComp S (.func f ts) r s = .func f fun i ↦ sigmaComp S (ts i) r s := by
  simp [sigmaComp, h]

/-- Clause `(i)` of Definition 2.5: if `Σ S^t_r = ∅`, then `t^S(r ← s) = t`. -/
theorem sigmaComp_of_sigmaSubterms_eq_empty {S : Set (L.Equation α)} {t r : L.Term α}
    (h : sigmaSubterms S t r = ∅) (s : L.Term α) :
    sigmaComp S t r s = t := by
  induction t with
  | var x =>
    have hnot : ¬ SemModels S (.var x) r := by
      intro hsem
      have hmem : (.var x : L.Term α) ∈ sigmaSubterms S (.var x) r :=
        ⟨self_mem_subterms _, hsem.symm⟩
      rw [h] at hmem
      exact Set.notMem_empty _ hmem
    simp [sigmaComp, hnot]
  | func f ts ih =>
    have hnot : ¬ SemModels S (.func f ts) r := by
      intro hsem
      have hmem : (.func f ts : L.Term α) ∈ sigmaSubterms S (.func f ts) r :=
        ⟨self_mem_subterms _, hsem.symm⟩
      rw [h] at hmem
      exact Set.notMem_empty _ hmem
    rw [sigmaComp_func_of_not_semModels f ts hnot]
    congr 1; funext i
    refine ih i (Set.eq_empty_of_forall_notMem fun v hv ↦ ?_)
    have hmem : v ∈ sigmaSubterms S (.func f ts) r :=
      ⟨(mem_subterms_func f ts).mpr (Or.inr ⟨i, hv.1⟩), hv.2⟩
    rw [h] at hmem
    exact Set.notMem_empty _ hmem

/-- **Proposition 2.2 (i)** (`\label{p-Sigma}`, `main.tex:729`): `S ⊨ t^S(u ← u) ≈ t`. -/
theorem sigmaComp_self_semModels (S : Set (L.Equation α)) (t u : L.Term α) :
    SemModels S (sigmaComp S t u u) t := by
  induction t with
  | var x =>
    by_cases h : SemModels S (.var x) u
    · rw [sigmaComp_of_semModels h]; exact h.symm
    · simp [sigmaComp, h, SemModels.refl]
  | func f ts ih =>
    by_cases h : SemModels S (.func f ts) u
    · rw [sigmaComp_of_semModels h]; exact h.symm
    · rw [sigmaComp_func_of_not_semModels f ts h]
      intro M _ hM v
      simp only [Term.realize_func]
      exact congrArg (Structure.funMap f) (funext fun i ↦ ih i M hM v)

/-- **Proposition 2.2 (ii)** (`\label{p-Sigma}`, `main.tex:731`): if `S ⊨ r ≈ v`, then
`P^t_r = P^t_v`. -/
theorem minSigmaPositions_congr_of_semModels {S : Set (L.Equation α)} {r v : L.Term α}
    (hrv : SemModels S r v) (t : L.Term α) :
    minSigmaPositions S t r = minSigmaPositions S t v := by
  have hpos : sigmaPositions S t r = sigmaPositions S t v := by
    ext p
    simp only [sigmaPositions, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hp, w, hsub, hrw⟩ ↦ ⟨hp, w, hsub, hrv.symm.trans hrw⟩,
      fun ⟨hp, w, hsub, hvw⟩ ↦ ⟨hp, w, hsub, hrv.trans hvw⟩⟩
  simp [minSigmaPositions, hpos]

/-- **Proposition 2.2 (iii)** (`\label{p-Sigma}`, `main.tex:733`): if `S ⊨ r ≈ v`, then
`t^S(r ← u) = t^S(v ← u)` (and in particular `S ⊨ t^S(r ← u) ≈ t^S(v ← u)`). -/
theorem sigmaComp_eq_of_semModels_left {S : Set (L.Equation α)} {r v : L.Term α}
    (hrv : SemModels S r v) (t u : L.Term α) :
    sigmaComp S t r u = sigmaComp S t v u := by
  induction t with
  | var x =>
    have hiff : SemModels S (.var x) r ↔ SemModels S (.var x) v :=
      ⟨fun h ↦ h.trans hrv, fun h ↦ h.trans hrv.symm⟩
    by_cases h : SemModels S (.var x) r
    · rw [sigmaComp_of_semModels h, sigmaComp_of_semModels (hiff.mp h)]
    · simp [sigmaComp, h, mt hiff.mpr h]
  | func f ts ih =>
    have hiff : SemModels S (.func f ts) r ↔ SemModels S (.func f ts) v :=
      ⟨fun h ↦ h.trans hrv, fun h ↦ h.trans hrv.symm⟩
    by_cases h : SemModels S (.func f ts) r
    · rw [sigmaComp_of_semModels h, sigmaComp_of_semModels (hiff.mp h)]
    · rw [sigmaComp_func_of_not_semModels f ts h,
        sigmaComp_func_of_not_semModels f ts (mt hiff.mpr h)]
      congr 1; funext i; exact ih i

/-- **Proposition 2.2 (iii)** (`\label{p-Sigma}`, `main.tex:733`): if `S ⊨ r ≈ v`, then
`S ⊨ t^S(r ← u) ≈ t^S(v ← u)`. -/
theorem sigmaComp_congr_left_of_semModels {S : Set (L.Equation α)} {r v : L.Term α}
    (hrv : SemModels S r v) (t u : L.Term α) :
    SemModels S (sigmaComp S t r u) (sigmaComp S t v u) := by
  rw [sigmaComp_eq_of_semModels_left hrv t u]
  exact SemModels.refl S _

/-- **Corollary 2.7 (ii)** (`\label{c-Sigma1}`, `main.tex:768-770`):
`t^S(u ← u)^S(u ← v) = t^S(u ← u)(u ← v)` for every `t, u, v`. -/
theorem sigmaComp_idem_sigmaComp_eq_indComp (S : Set (L.Equation α)) (t u v : L.Term α) :
    sigmaComp S (sigmaComp S t u u) u v = indComp (sigmaComp S t u u) u v := by
  induction t with
  | var x =>
    by_cases h : SemModels S (.var x) u
    · rw [sigmaComp_of_semModels h, sigmaComp_of_semModels (SemModels.refl S u), indComp_self]
    · have hne : (.var x : L.Term α) ≠ u := fun heq ↦ h (heq ▸ SemModels.refl S u)
      rw [sigmaComp_var_of_not_semModels x h, sigmaComp_var_of_not_semModels x h,
        indComp_var_of_ne x hne]
  | func f ts ih =>
    by_cases h : SemModels S (.func f ts) u
    · rw [sigmaComp_of_semModels h, sigmaComp_of_semModels (SemModels.refl S u), indComp_self]
    · rw [sigmaComp_func_of_not_semModels f ts h]
      have hnot_w : ¬ SemModels S (.func f fun i ↦ sigmaComp S (ts i) u u) u := by
        intro hw
        apply h
        have hself := sigmaComp_self_semModels S (.func f ts) u
        rw [sigmaComp_func_of_not_semModels f ts h] at hself
        exact hself.symm.trans hw
      have hne_u : (.func f fun i ↦ sigmaComp S (ts i) u u) ≠ u := fun heq ↦
        hnot_w (by rw [heq]; exact SemModels.refl S u)
      rw [sigmaComp_func_of_not_semModels f _ hnot_w, indComp_func_of_ne f _ hne_u]
      congr 1; funext i; exact ih i

/-- **Corollary 2.7 (i) (repaired)** (`\label{c-Sigma1}`, `main.tex:766`): when no proper subterm of
`u` is `S`-equivalent to `u`, every position in `Σ P^{t^S(u ← u)}_u` is already prefix-minimal, so
`P^{t^S(u ← u)}_u = Σ P^{t^S(u ← u)}_u`. -/
theorem minSigmaPositions_sigmaComp_self_eq {S : Set (L.Equation α)} {u : L.Term α}
    (hmin_u : ∀ w ∈ subterms u, w ≠ u → ¬ SemModels S u w) (t : L.Term α) :
    minSigmaPositions S (sigmaComp S t u u) u = sigmaPositions S (sigmaComp S t u u) u := by
  ext p
  refine ⟨fun hp ↦ hp.1, fun hp ↦ ⟨hp, ?_⟩⟩
  rintro q hq ⟨hqp, hne⟩
  obtain ⟨r, rfl⟩ := hqp
  have hr : r ≠ [] := fun hnil ↦ hne (by simp [hnil])
  obtain ⟨_, v₁, hsub₁, huv₁⟩ := hp
  obtain ⟨_, v₂, hsub₂, huv₂⟩ := hq
  rw [subtermAt_append, hsub₂, Option.bind_some] at hsub₁
  have hsub_u : ∀ (z : L.Term α) (p' : List ℕ) (w : L.Term α),
      subtermAt (sigmaComp S z u u) p' = some w → SemModels S u w → w = u := by
    intro z
    induction z with
    | var x =>
      intro p' w hsub huw
      by_cases h : SemModels S (.var x) u
      · rw [sigmaComp_of_semModels h] at hsub
        by_contra hwu
        exact hmin_u w (mem_subterms_of_subtermAt_eq_some hsub) hwu huw
      · rw [sigmaComp_var_of_not_semModels x h] at hsub
        cases p' with
        | nil =>
          simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub
          exact absurd huw.symm h
        | cons _ _ => simp at hsub
    | func f ts ih =>
      intro p' w hsub huw
      by_cases h : SemModels S (.func f ts) u
      · rw [sigmaComp_of_semModels h] at hsub
        by_contra hwu
        exact hmin_u w (mem_subterms_of_subtermAt_eq_some hsub) hwu huw
      · rw [sigmaComp_func_of_not_semModels f ts h] at hsub
        cases p' with
        | nil =>
          simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub
          exfalso; apply h
          have hself := sigmaComp_self_semModels S (.func f ts) u
          rw [sigmaComp_func_of_not_semModels f ts h] at hself
          exact hself.symm.trans huw.symm
        | cons k q' =>
          rw [subtermAt_func_cons_def] at hsub
          split_ifs at hsub with hk
          exact ih (childIndex k hk) q' w hsub huw
  have hv₂_eq : v₂ = u := hsub_u t q v₂ hsub₂ huv₂
  rw [hv₂_eq] at hsub₁
  have hv₁_mem : v₁ ∈ subterms u := mem_subterms_of_subtermAt_eq_some hsub₁
  have hv₁_ne : v₁ ≠ u := by
    intro heq; subst v₁
    exact not_prefix_of_subtermAt_eq_some (subtermAt_nil u) hsub₁ (Ne.symm hr) List.nil_prefix
  exact hmin_u v₁ hv₁_mem hv₁_ne (hv₂_eq ▸ huv₁)

private def projPosSigma {n : ℕ} (i : Fin n) : List ℕ → Option (List ℕ)
  | k :: q => if k = i.val + 1 then some q else none
  | [] => none

private theorem sigmaComp_eq_replaceAtList_aux :
    ∀ (S : Set (L.Equation α)) (t r s : L.Term α) (ps : List (List ℕ)),
      ps.Nodup →
      (∀ p, p ∈ ps ↔ p ∈ minSigmaPositions S t r) →
      sigmaComp S t r s = replaceAtList t ps s
  | S, .var x, r, s, ps, hnodup, hmem => by
    by_cases hxr : SemModels S (.var x) r
    · have hnil : [] ∈ ps := (hmem []).mpr ⟨⟨nil_mem_positions _, .var x, rfl, hxr.symm⟩, by
        rintro q ⟨hq, _⟩ ⟨_, hne⟩
        rw [mem_positions_var] at hq
        exact hne hq⟩
      have heq_ps : ps = [ [] ] := by
        cases ps with
        | nil => simp at hnil
        | cons p qs =>
          have hp0 : p = [] := mem_positions_var.mp ((hmem p).mp List.mem_cons_self).1.1
          subst hp0
          cases qs with
          | nil => rfl
          | cons q qs' =>
            have hq0 : q = [] := mem_positions_var.mp ((hmem q).mp (by simp)).1.1
            subst hq0
            simp at hnodup
      subst heq_ps
      rw [sigmaComp_of_semModels hxr, replaceAtList_cons, replaceAt_nil, replaceAtList_nil]
    · have hemp : ps = [] := by
        cases ps with
        | nil => rfl
        | cons p qs =>
          obtain ⟨⟨hp, v, hsub, hrv⟩, _⟩ := (hmem p).mp List.mem_cons_self
          rw [mem_positions_var] at hp; subst hp
          simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub
          exact absurd hrv.symm hxr
      subst hemp
      simp [sigmaComp, hxr]
  | S, @Term.func _ _ n f ts, r, s, ps, hnodup, hmem => by
    by_cases hfr : SemModels S (.func f ts) r
    · have hnil : [] ∈ ps := (hmem []).mpr ⟨⟨nil_mem_positions _, .func f ts, rfl, hfr.symm⟩, by
        rintro q ⟨_, _⟩ ⟨hpref, hne⟩
        exact hne (List.prefix_nil.mp hpref)⟩
      have heq_ps : ps = [ [] ] := by
        cases ps with
        | nil => simp at hnil
        | cons p qs =>
          have hp0 : p = [] := by
            by_contra hpne
            have hnil_sig : [] ∈ sigmaPositions S (.func f ts) r :=
              ⟨nil_mem_positions _, .func f ts, rfl, hfr.symm⟩
            exact ((hmem p).mp List.mem_cons_self).2 [] hnil_sig ⟨List.nil_prefix, Ne.symm hpne⟩
          subst hp0
          cases qs with
          | nil => rfl
          | cons q qs' =>
            have hq0 : q = [] := by
              by_contra hqne
              have hnil_sig : [] ∈ sigmaPositions S (.func f ts) r :=
                ⟨nil_mem_positions _, .func f ts, rfl, hfr.symm⟩
              exact ((hmem q).mp (by simp)).2 [] hnil_sig ⟨List.nil_prefix, Ne.symm hqne⟩
            subst hq0
            simp at hnodup
      subst heq_ps
      rw [sigmaComp_of_semModels hfr, replaceAtList_cons, replaceAt_nil, replaceAtList_nil]
    · have hno_nil : [] ∉ ps := by
        intro hnil
        obtain ⟨⟨_, v, hsub, hrv⟩, _⟩ := (hmem []).mp hnil
        simp only [subtermAt_nil, Option.some.injEq] at hsub; subst hsub
        exact hfr hrv.symm
      have hchild : ∀ p ∈ ps, ∃ (i : Fin n) (q : List ℕ), p = (i.val + 1) :: q := by
        intro p hp
        have hpos := ((hmem p).mp hp).1.1
        rw [mem_positions_func] at hpos
        rcases hpos with rfl | ⟨i, q, _, rfl⟩
        · exact absurd hp hno_nil
        · exact ⟨i, q, rfl⟩
      have hfold : ∀ (qs : List (List ℕ)) (us : Fin n → L.Term α),
          (∀ p ∈ qs, ∃ (i : Fin n) (q : List ℕ), p = (i.val + 1) :: q) →
          replaceAtList (.func f us) qs s =
            .func f fun i ↦ replaceAtList (us i) (qs.filterMap (projPosSigma i)) s := by
        intro qs
        induction qs with
        | nil => intro us _; rfl
        | cons p qs ih =>
          intro us hqs
          obtain ⟨i₀, q₀, rfl⟩ := hqs p List.mem_cons_self
          simp only [replaceAtList_cons, replaceAt_func_cons, List.filterMap_cons]
          rw [ih (Function.update us i₀ (replaceAt (us i₀) q₀ s))
            (fun p' hp' ↦ hqs p' (List.mem_cons_of_mem _ hp'))]
          congr 1; funext i
          by_cases hi : i = i₀
          · subst hi; simp [Function.update_self, projPosSigma]
          · simp [Function.update_of_ne hi, projPosSigma, Fin.val_inj, Ne.symm hi]
      rw [sigmaComp_func_of_not_semModels f ts hfr, hfold ps ts hchild]
      congr 1; funext i
      have hnodup_i : (ps.filterMap (projPosSigma i)).Nodup := by
        refine hnodup.filterMap fun a b ha hb hsome ↦ ?_
        cases a with
        | nil => simp [projPosSigma] at hb
        | cons ka qa =>
          cases b with
          | nil => simp [projPosSigma] at hsome
          | cons kb qb =>
            simp only [projPosSigma] at hb hsome
            split_ifs at hb hsome with hka hkb <;>
              simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at hb hsome
            subst hka; subst hkb; subst hb; subst hsome; rfl
      have hmem_i : ∀ q, q ∈ ps.filterMap (projPosSigma i) ↔ q ∈ minSigmaPositions S (ts i) r := by
        intro q
        simp only [List.mem_filterMap]
        constructor
        · rintro ⟨p, hp, hsome⟩
          cases p with
          | nil => simp [projPosSigma] at hsome
          | cons k q' =>
            simp only [projPosSigma] at hsome
            split_ifs at hsome with hk
            cases hsome
            obtain ⟨⟨hpos, v, hsub, hrv⟩, hmin⟩ := (hmem (k :: q)).mp hp
            subst hk
            rw [subtermAt_func_cons] at hsub
            rw [mem_positions_func] at hpos
            rcases hpos with hnil | ⟨j, q'', hq'', heq⟩
            · simp at hnil
            · obtain ⟨hk_eq, hq_eq⟩ := List.cons.inj heq
              have hij : i = j := Fin.ext (Nat.add_right_cancel hk_eq)
              subst hij; subst hq_eq
              refine ⟨⟨hq'', v, hsub, hrv⟩, ?_⟩
              rintro q₀ ⟨hq₀_pos, v₀, hsub₀, hrv₀⟩ ⟨hpref, hne⟩
              have hq₀'_sig : ((i.val + 1) :: q₀) ∈ sigmaPositions S (.func f ts) r :=
                ⟨(mem_positions_func f ts).mpr (Or.inr ⟨i, q₀, hq₀_pos, rfl⟩), v₀,
                  by rw [subtermAt_func_cons]; exact hsub₀, hrv₀⟩
              exact hmin ((i.val + 1) :: q₀) hq₀'_sig
                ⟨List.cons_prefix_cons.mpr ⟨rfl, hpref⟩, fun heq' ↦ hne (List.cons.inj heq').2⟩
        · rintro ⟨⟨hq_pos, v, hsub, hrv⟩, hmin⟩
          refine ⟨(i.val + 1) :: q, (hmem _).mpr ⟨⟨?_, v, ?_, hrv⟩, ?_⟩, by simp [projPosSigma]⟩
          · exact (mem_positions_func f ts).mpr (Or.inr ⟨i, q, hq_pos, rfl⟩)
          · rwa [subtermAt_func_cons]
          · rintro q₀ ⟨hq₀_pos, v₀, hsub₀, hrv₀⟩ ⟨hpref, hne⟩
            cases q₀ with
            | nil =>
              simp only [subtermAt_nil, Option.some.injEq] at hsub₀; subst hsub₀
              exact hfr hrv₀.symm
            | cons k q₀' =>
              obtain ⟨hk, hpref'⟩ := List.cons_prefix_cons.mp hpref
              subst hk
              have hq₀'_pos : q₀' ∈ positions (ts i) := by
                rw [mem_positions_func] at hq₀_pos
                rcases hq₀_pos with hnil | ⟨j, q'', hq'', heq⟩
                · simp at hnil
                · obtain ⟨hk_eq, hq_eq⟩ := List.cons.inj heq
                  have hij : i = j := Fin.ext (Nat.add_right_cancel hk_eq)
                  subst hij; subst hq_eq; exact hq''
              rw [subtermAt_func_cons] at hsub₀
              exact hmin q₀' ⟨hq₀'_pos, v₀, hsub₀, hrv₀⟩
                ⟨hpref', fun heq' ↦ hne (congrArg _ heq')⟩
      exact sigmaComp_eq_replaceAtList_aux S (ts i) r s (ps.filterMap (projPosSigma i))
        hnodup_i hmem_i

/-- Positional characterization of `sigmaComp` (`main.tex:699`): `t^S(r ← s)` equals simultaneous
positional replacement of `s` along any duplicate-free listing `ps` of `P^t_r`. -/
theorem sigmaComp_eq_replaceAtList (S : Set (L.Equation α)) (t r s : L.Term α)
    (ps : List (List ℕ)) (hnodup : ps.Nodup) (hmem : ∀ p, p ∈ ps ↔ p ∈ minSigmaPositions S t r) :
    sigmaComp S t r s = replaceAtList t ps s :=
  sigmaComp_eq_replaceAtList_aux S t r s ps hnodup hmem

/-- **Proposition 2.3 (single-position soundness)** (`\label{p-PFic}`, `main.tex:774-777`): when `t`
has at most one prefix-minimal `r`-position (`P^t_r` is a subsingleton) and `P^t_r ⊆ PFic(t, S)`,
then `S ⊨ t^S(r ← w) ≈ t` for every term `w`. (When `|P^t_r| ≥ 2`, two individually `S`-fictive
positions need not be jointly `S`-fictive; see `proposition2_3_counterexample`.) -/
theorem minSigmaPositions_semModels_of_subsingleton_subset_sigmaFicPositions
    {S : Set (L.Equation α)} {t r : L.Term α}
    (hsub : minSigmaPositions S t r ⊆ sigmaFicPositions S t)
    (hcard : (minSigmaPositions S t r).Subsingleton) (w : L.Term α) :
    SemModels S (sigmaComp S t r w) t := by
  by_cases hemp : minSigmaPositions S t r = ∅
  · have hsub_empty : sigmaSubterms S t r = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun v hv ↦ ?_
      obtain ⟨p, hp_pos, hp_sub⟩ := exists_position_subtermAt_eq_some hv.1
      have hp_sig : p ∈ sigmaPositions S t r := ⟨hp_pos, v, hp_sub, hv.2⟩
      have hex : ∃ n, ∃ q ∈ sigmaPositions S t r, q.length = n := ⟨p.length, p, hp_sig, rfl⟩
      classical
      let n₀ := Nat.find hex
      obtain ⟨q₀, hq₀_sig, hq₀_len⟩ := Nat.find_spec hex
      have hq₀_min : q₀ ∈ minSigmaPositions S t r := by
        refine ⟨hq₀_sig, fun q' hq' ⟨hpref, hne⟩ ↦ ?_⟩
        have hlt : q'.length < n₀ := by
          dsimp only [n₀]
          rw [← hq₀_len]
          exact Nat.lt_of_le_of_ne (List.IsPrefix.length_le hpref)
            fun hlen ↦ hne (List.IsPrefix.eq_of_length hpref hlen)
        exact Nat.find_min hex hlt ⟨q', hq', rfl⟩
      rw [hemp] at hq₀_min
      exact Set.notMem_empty _ hq₀_min
    rw [sigmaComp_of_sigmaSubterms_eq_empty hsub_empty w]
    exact SemModels.refl S t
  · obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    have heq_p : ∀ q, q ∈ ([p] : List (List ℕ)) ↔ q ∈ minSigmaPositions S t r := by
      intro q
      simp only [List.mem_singleton]
      exact ⟨fun hq ↦ hq ▸ hp, fun hq ↦ hcard hq hp⟩
    rw [sigmaComp_eq_replaceAtList S t r w [p] (List.nodup_singleton p) heq_p,
      replaceAtList_cons, replaceAtList_nil]
    exact (semModels_replaceAt_of_mem_sigmaFicPositions (hsub hp) w).symm

end SigmaComposition

/-! ### Example 2.3 and Counterexamples to Corollary 2.7 (i) & Proposition 2.3 -/

section ExamplesAndCounterexamples

/-- **Example 2.3** (`\label{ex3}`, `main.tex:700-713`): in rectangular bands `RB`, with
`r = f(x₁, x₂)` and `t, u` from Example 2.1, `Σ P^t_r = {[1, 2, 1, 1], [1, 2, 1]}`. -/
theorem example2_3_sigmaPositions :
    sigmaPositions rbAxioms ex1TermT (binApp (.var 1) (.var 2)) = {[1, 2, 1, 1], [1, 2, 1]} := by
  ext p
  simp only [sigmaPositions, Set.mem_ofPred_eq, ← mem_positionsFinset_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, v, hsub, hrv⟩
    have hmem : ∀ q ∈ positionsFinset ex1TermT,
        q = [] ∨ q = [1] ∨ q = [1, 1] ∨ q = [1, 2] ∨ q = [1, 2, 1] ∨
          q = [1, 2, 1, 1] ∨ q = [1, 2, 1, 1, 1] ∨ q = [1, 2, 1, 1, 2] ∨ q = [1, 2, 1, 2] ∨
          q = [1, 2, 2] ∨ q = [2] := by
      decide
    rw [rb_semModels_iff] at hrv
    rcases hmem p hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [ex1TermT_def, subtermAt_binApp_one, subtermAt_binApp_two, subtermAt_nil,
        Option.some.injEq] at hsub
      subst hsub
      simp at hrv
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · refine ⟨by decide, binApp (.var 1) (.var 2), rfl, ?_⟩
      exact SemModels.refl _ _
    · refine ⟨by decide, binApp (binApp (.var 1) (.var 2)) (.var 2), rfl, ?_⟩
      rw [rb_semModels_iff]; simp

/-- **Example 2.3** (`\label{ex3}`, `main.tex:705`): `P^t_r = {[1, 2, 1]}`. -/
theorem example2_3_minSigmaPositions :
    minSigmaPositions rbAxioms ex1TermT (binApp (.var 1) (.var 2)) = {[1, 2, 1]} := by
  ext p
  simp only [minSigmaPositions, example2_3_sigmaPositions, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, hmin⟩
    · exact absurd ⟨⟨[1], rfl⟩, by decide⟩ (hmin [1, 2, 1] (Or.inr rfl))
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl, ?_⟩
    rintro q (rfl | rfl) ⟨hpref, _⟩
    · simp at hpref
    · exact absurd rfl ‹[1, 2, 1] ≠ [1, 2, 1]›

/-- **Example 2.3** (`\label{ex3}`, `main.tex:706`): `t^{RB}(r ← u) = t(121; u)`. -/
theorem example2_3_sigmaComp :
    sigmaComp rbAxioms ex1TermT (binApp (.var 1) (.var 2)) ex1TermU =
      replaceAt ex1TermT [1, 2, 1] ex1TermU := by
  rw [example2_1_replaceAt]
  have h0 : ¬ SemModels rbAxioms ex1TermT (binApp (.var 1) (.var 2)) := by
    rw [rb_semModels_iff]; simp [ex1TermT_def]
  have h1 : ¬ SemModels rbAxioms
      (binApp (.var 1) (binApp (binApp (binApp (.var 1) (.var 2)) (.var 2)) (.var 3)))
      (binApp (.var 1) (.var 2)) := by
    rw [rb_semModels_iff]; simp
  have h2 : ¬ SemModels rbAxioms
      (binApp (binApp (binApp (.var 1) (.var 2)) (.var 2)) (.var 3))
      (binApp (.var 1) (.var 2)) := by
    rw [rb_semModels_iff]; simp
  have h3 : SemModels rbAxioms
      (binApp (binApp (.var 1) (.var 2)) (.var 2))
      (binApp (.var 1) (.var 2)) := by
    rw [rb_semModels_iff]; simp
  have hx1 : ¬ SemModels rbAxioms (.var 1) (binApp (.var 1) (.var 2)) := by
    rw [rb_semModels_iff]; simp
  have hx3 : ¬ SemModels rbAxioms (.var 3) (binApp (.var 1) (.var 2)) := by
    rw [rb_semModels_iff]; simp
  have hx4 : ¬ SemModels rbAxioms (.var 4) (binApp (.var 1) (.var 2)) := by
    rw [rb_semModels_iff]; simp
  have h0' : ¬ SemModels rbAxioms
      (Term.func (L := magmaLang) (l := 2) (() : magmaLang.Functions 2)
        ![binApp (.var 1) (binApp (binApp (binApp (.var 1) (.var 2)) (.var 2)) (.var 3)), .var 4])
      (binApp (.var 1) (.var 2)) := h0
  have h1' : ¬ SemModels rbAxioms
      (Term.func (L := magmaLang) (l := 2) (() : magmaLang.Functions 2)
        ![.var 1, binApp (binApp (binApp (.var 1) (.var 2)) (.var 2)) (.var 3)])
      (binApp (.var 1) (.var 2)) := h1
  have h2' : ¬ SemModels rbAxioms
      (Term.func (L := magmaLang) (l := 2) (() : magmaLang.Functions 2)
        ![binApp (binApp (.var 1) (.var 2)) (.var 2), .var 3])
      (binApp (.var 1) (.var 2)) := h2
  rw [ex1TermT_def]
  change sigmaComp rbAxioms (Term.func (L := magmaLang) (l := 2) (() : magmaLang.Functions 2) _)
    _ _ = _
  rw [sigmaComp_func_of_not_semModels _ _ h0']
  congr 1; funext i; fin_cases i
  · change sigmaComp rbAxioms (Term.func (L := magmaLang) (l := 2) (() : magmaLang.Functions 2) _)
      _ _ = _
    rw [sigmaComp_func_of_not_semModels _ _ h1']
    congr 1; funext j; fin_cases j
    · simp [sigmaComp, hx1]
    · change sigmaComp rbAxioms
        (Term.func (L := magmaLang) (l := 2) (() : magmaLang.Functions 2) _) _ _ = _
      rw [sigmaComp_func_of_not_semModels _ _ h2']
      congr 1; funext k; fin_cases k
      · exact sigmaComp_of_semModels h3 ex1TermU
      · simp [sigmaComp, hx3]
  · simp [sigmaComp, hx4]

/-- **Counterexample to Corollary 2.7 (i)** (`\label{c-Sigma1}`, `main.tex:766`): in rectangular
bands `RB`, for `t = u = f(x₁, x₁)`, position `[1]` lies in `Σ P^{t^S(u ← u)}_u` but is not
prefix-minimal (`[1] ∉ P^{t^S(u ← u)}_u`). -/
theorem corollary2_7_i_counterexample :
    let u := binApp (.var 1) (.var 1)
    [1] ∈ sigmaPositions rbAxioms (sigmaComp rbAxioms u u u) u ∧
      [1] ∉ minSigmaPositions rbAxioms (sigmaComp rbAxioms u u u) u := by
  intro u
  rw [sigmaComp_of_semModels (SemModels.refl rbAxioms u)]
  have h1 : [1] ∈ sigmaPositions rbAxioms u u := by
    refine ⟨by rw [← mem_positionsFinset_iff]; decide, .var 1, rfl, ?_⟩
    rw [rb_semModels_iff]; simp [u]
  have h0 : [] ∈ sigmaPositions rbAxioms u u :=
    ⟨nil_mem_positions u, u, rfl, SemModels.refl rbAxioms u⟩
  exact ⟨h1, fun hmin ↦ hmin.2 [] h0 ⟨List.nil_prefix, by decide⟩⟩

/-- Signature with one binary operation `f` and one unary operation `g`. -/
abbrev fgLang : Language.{0, 0} where
  Functions
    | 2 => Unit
    | 1 => Unit
    | _ => Empty
  Relations _ := Empty

/-- Binary application `f(a, b)` in `fgLang`. -/
def fgApp {β : Type*} (a b : fgLang.Term β) : fgLang.Term β :=
  Term.func (L := fgLang) (l := 2) (() : fgLang.Functions 2) ![a, b]

/-- Unary application `g(a)` in `fgLang`. -/
def fgUn {β : Type*} (a : fgLang.Term β) : fgLang.Term β :=
  Term.func (L := fgLang) (l := 1) (() : fgLang.Functions 1) ![a]

@[simp] private theorem subtermAt_fgApp_one {β : Type*} (a b : fgLang.Term β) (p : List ℕ) :
    subtermAt (fgApp a b) (1 :: p) = subtermAt a p := by
  change subtermAt (Term.func (L := fgLang) (l := 2) (() : fgLang.Functions 2) ![a, b])
    (((0 : Fin 2).val + 1) :: p) = _
  rw [subtermAt_func_cons]; rfl

@[simp] private theorem subtermAt_fgApp_two {β : Type*} (a b : fgLang.Term β) (p : List ℕ) :
    subtermAt (fgApp a b) (2 :: p) = subtermAt b p := by
  change subtermAt (Term.func (L := fgLang) (l := 2) (() : fgLang.Functions 2) ![a, b])
    (((1 : Fin 2).val + 1) :: p) = _
  rw [subtermAt_func_cons]; rfl

@[simp] private theorem subtermAt_fgUn_one {β : Type*} (a : fgLang.Term β) (p : List ℕ) :
    subtermAt (fgUn a) (1 :: p) = subtermAt a p := by
  change subtermAt (Term.func (L := fgLang) (l := 1) (() : fgLang.Functions 1) ![a])
    (((0 : Fin 1).val + 1) :: p) = _
  rw [subtermAt_func_cons]; rfl

@[instance_reducible]
private def instFgFin3 : fgLang.Structure (Fin 3) where
  funMap {n} f xs := match n, f with
    | 2, () => if xs 0 == 1 || xs 1 == 1 then 0 else 2
    | 1, () => 1
    | 0, f => f.elim
    | _ + 3, f => f.elim
  RelMap _ _ := False

private lemma realize_fgApp_fin3 {β : Type*} (a b : fgLang.Term β) (w : β → Fin 3) :
    @Term.realize fgLang (Fin 3) instFgFin3 β w (fgApp a b) =
      (if @Term.realize fgLang (Fin 3) instFgFin3 β w a == 1 ||
          @Term.realize fgLang (Fin 3) instFgFin3 β w b == 1 then 0 else 2) := by
  let _ := instFgFin3
  simp only [fgApp, Term.realize_func]
  rfl

private lemma realize_fgUn_fin3 {β : Type*} (a : fgLang.Term β) (w : β → Fin 3) :
    @Term.realize fgLang (Fin 3) instFgFin3 β w (fgUn a) = 1 := rfl

/-- **Counterexample to Proposition 2.3** (`\label{p-PFic}`, `main.tex:774-777`):
1. In rectangular bands `RB`, with `t = f(f(x₁, x₂), f(x₁, x₃))`,
   `s = f(x₁, f(f(x₁, x₂), x₃))`, and `r = f(x₁, x₂)`, we have `RB ⊨ t ≈ s` and
   `P^s_r = {[2, 1]} ⊆ PFic(s, RB)`, yet `P^t_r = {[1]} ⊈ PFic(t, RB)`.
2. For `S = {f(g(x₁), g(x₂)) ≈ f(g(x₁), x₃), f(x₁, g(x₂)) ≈ f(x₄, g(x₂)), g(x₁) ≈ g(x₂)}`,
   `t' = f(g(x₁), g(x₂))`, and `r' = g(x₁)`, we have `P^{t'}_{r'} = {[1], [2]} ⊆ PFic(t', S)`, yet
   `S ⊭ {t'}^S(r' ← x₅) ≈ t'`. -/
theorem proposition2_3_counterexample :
    (let t := binApp (binApp (.var 1) (.var 2)) (binApp (.var 1) (.var 3))
     let s := binApp (.var 1) (binApp (binApp (.var 1) (.var 2)) (.var 3))
     let r := binApp (.var 1) (.var 2)
     SemModels rbAxioms t s ∧
       minSigmaPositions rbAxioms s r ⊆ sigmaFicPositions rbAxioms s ∧
       ¬ minSigmaPositions rbAxioms t r ⊆ sigmaFicPositions rbAxioms t) ∧
    (let S : Set (fgLang.Equation ℕ) :=
       { (fgApp (fgUn (.var 1)) (fgUn (.var 2)), fgApp (fgUn (.var 1)) (.var 3)),
         (fgApp (.var 1) (fgUn (.var 2)), fgApp (.var 4) (fgUn (.var 2))),
         (fgUn (.var 1), fgUn (.var 2)) }
     let t' := fgApp (fgUn (.var 1)) (fgUn (.var 2))
     let r' := fgUn (.var 1)
     minSigmaPositions S t' r' ⊆ sigmaFicPositions S t' ∧
       ¬ SemModels S (sigmaComp S t' r' (.var 5)) t') := by
  refine ⟨?_, ?_⟩
  · intro t s r
    refine ⟨?_, ?_, ?_⟩
    · rw [rb_semModels_iff]; simp [t, s]
    · intro p hp
      have hmem : ∀ q ∈ positionsFinset s,
          q = [] ∨ q = [1] ∨ q = [2] ∨ q = [2, 1] ∨ q = [2, 1, 1] ∨
            q = [2, 1, 2] ∨ q = [2, 2] := by
        decide
      obtain ⟨_, v, hsub, hrv⟩ := hp.1
      rw [rb_semModels_iff] at hrv
      rcases hmem p (mem_positionsFinset_iff.mpr hp.1.1) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [s, subtermAt_binApp_one, subtermAt_binApp_two, subtermAt_nil,
          Option.some.injEq] at hsub <;> subst hsub <;> simp [r] at hrv
      refine ⟨mem_positionsFinset_iff.mp (by decide), fun hess ↦ ?_⟩
      obtain ⟨_, w, hnotsem⟩ := mem_sigmaEssPositions_iff.mp hess
      apply hnotsem
      rw [rb_semModels_iff]
      simp [s]
    · intro hsub
      have h1_min : [1] ∈ minSigmaPositions rbAxioms t r := by
        refine ⟨⟨mem_positionsFinset_iff.mp (by decide), r, rfl, SemModels.refl rbAxioms r⟩, ?_⟩
        rintro q ⟨_, v, hsubq, hrv⟩ ⟨hpref, hne⟩
        cases q with
        | nil =>
          simp only [subtermAt_nil, Option.some.injEq] at hsubq; subst hsubq
          rw [rb_semModels_iff] at hrv; simp [t, r] at hrv
        | cons k q' =>
          cases q' with
          | nil =>
            obtain ⟨hk, _⟩ := List.cons_prefix_cons.mp hpref
            subst hk; exact hne rfl
          | cons k' q'' =>
            have hlen := List.IsPrefix.length_le hpref
            simp at hlen
      have h1_fic := hsub h1_min
      apply h1_fic.2
      refine mem_sigmaEssPositions_iff.mpr
        ⟨mem_positionsFinset_iff.mp (by decide), .var 4, fun hsem ↦ ?_⟩
      rw [rb_semModels_iff] at hsem
      simp [t] at hsem
  · intro S t' r'
    let _ := instFgFin3
    have hM_fin3 : ∀ e ∈ S, @SatisfiesEquation fgLang (Fin 3) instFgFin3 ℕ e.1 e.2 := by
      intro e he
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl <;> intro w <;>
        simp [realize_fgApp_fin3, realize_fgUn_fin3]
    refine ⟨?_, ?_⟩
    · intro p hp
      have hmem : ∀ q ∈ positionsFinset t',
          q = [] ∨ q = [1] ∨ q = [1, 1] ∨ q = [2] ∨ q = [2, 1] := by
        decide
      obtain ⟨_, v, hsub, hrv⟩ := hp.1
      rcases hmem p (mem_positionsFinset_iff.mpr hp.1.1) with rfl | rfl | rfl | rfl | rfl
      · simp only [t', subtermAt_nil, Option.some.injEq] at hsub; subst hsub
        have hfalse := @hrv (Fin 3) instFgFin3 hM_fin3 (fun _ ↦ 2)
        simp [r', realize_fgApp_fin3, realize_fgUn_fin3] at hfalse
      · refine ⟨mem_positionsFinset_iff.mp (by decide), fun hess ↦ ?_⟩
        obtain ⟨_, w, hnotsem⟩ := mem_sigmaEssPositions_iff.mp hess
        apply hnotsem
        intro M _ hM val
        have hrep : replaceAt t' [1] w = fgApp w (fgUn (.var 2)) := by
          change replaceAt (Term.func (L := fgLang) (l := 2) (() : fgLang.Functions 2)
            ![fgUn (.var 1), fgUn (.var 2)]) (((0 : Fin 2).val + 1) :: []) w = _
          rw [replaceAt_func_cons]; dsimp only [fgApp]; congr 1; funext i; fin_cases i <;> rfl
        rw [hrep]
        have hax := hM (fgApp (.var 1) (fgUn (.var 2)), fgApp (.var 4) (fgUn (.var 2)))
          (by simp [S]) (fun k ↦ match k with
            | 1 => Term.realize val (fgUn (.var 1))
            | 4 => Term.realize val w
            | k => val k)
        dsimp only [t', fgApp] at hax ⊢
        simp only [Term.realize_func] at hax ⊢
        convert hax using 2 <;>
          (funext i; fin_cases i <;> simp [fgUn, Term.realize_func])
      · simp only [t', subtermAt_fgApp_one, subtermAt_fgUn_one, subtermAt_nil,
          Option.some.injEq] at hsub; subst hsub
        have hfalse := @hrv (Fin 3) instFgFin3 hM_fin3 (fun _ ↦ 2)
        simp [r', realize_fgUn_fin3] at hfalse
      · refine ⟨mem_positionsFinset_iff.mp (by decide), fun hess ↦ ?_⟩
        obtain ⟨_, w, hnotsem⟩ := mem_sigmaEssPositions_iff.mp hess
        apply hnotsem
        intro M _ hM val
        have hrep : replaceAt t' [2] w = fgApp (fgUn (.var 1)) w := by
          change replaceAt (Term.func (L := fgLang) (l := 2) (() : fgLang.Functions 2)
            ![fgUn (.var 1), fgUn (.var 2)]) (((1 : Fin 2).val + 1) :: []) w = _
          rw [replaceAt_func_cons]; dsimp only [fgApp]; congr 1; funext i; fin_cases i <;> rfl
        rw [hrep]
        have hax := hM (fgApp (fgUn (.var 1)) (fgUn (.var 2)), fgApp (fgUn (.var 1)) (.var 3))
          (by simp [S]) (fun k ↦ match k with
            | 3 => Term.realize val w
            | k => val k)
        dsimp only [t', fgApp] at hax ⊢
        simp only [Term.realize_func] at hax ⊢
        convert hax using 2 <;>
          (funext i; fin_cases i <;> simp [fgUn, Term.realize_func])
      · simp only [t', subtermAt_fgApp_two, subtermAt_fgUn_one, subtermAt_nil,
          Option.some.injEq] at hsub; subst hsub
        have hfalse := @hrv (Fin 3) instFgFin3 hM_fin3 (fun _ ↦ 2)
        simp [r', realize_fgUn_fin3] at hfalse
    · intro hsem
      have hnot0 : ¬ SemModels S t' r' := by
        intro h0
        have hfalse := @h0 (Fin 3) instFgFin3 hM_fin3 (fun _ ↦ 2)
        simp [t', r', realize_fgApp_fin3, realize_fgUn_fin3] at hfalse
      have h1_eq : SemModels S (fgUn (.var 1)) r' := SemModels.refl S r'
      have h2_eq : SemModels S (fgUn (.var 2)) r' := fun M _ hM val ↦
        (hM (fgUn (.var 1), fgUn (.var 2)) (by simp [S]) val).symm
      have hcomp : sigmaComp S t' r' (.var 5) = fgApp (.var 5) (.var 5) := by
        dsimp only [t']
        unfold fgApp at hnot0 ⊢
        rw [sigmaComp_func_of_not_semModels _ _ hnot0]
        congr 1; funext i; fin_cases i
        · exact sigmaComp_of_semModels h1_eq (.var 5)
        · exact sigmaComp_of_semModels h2_eq (.var 5)
      rw [hcomp] at hsem
      have hfalse := @hsem (Fin 3) instFgFin3 hM_fin3 (fun _ ↦ 2)
      simp [t', realize_fgApp_fin3, realize_fgUn_fin3, Term.realize_var] at hfalse

end ExamplesAndCounterexamples

end Papers.arxiv_0802_2385
