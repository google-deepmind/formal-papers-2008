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

public import Papers.arxiv_0802_2385.Essential

/-!
# Boolean Algebra and Rectangular Band Examples

This module formalizes the concrete algebraic models and examples from Section 2 of Slavcho
Shtrakov, *Essential variables and positions in terms* (`arXiv:0802.2385v1`):

- The Boolean algebra example (`main.tex:646-654`): $t = x_1 \wedge (x_2 \vee \neg x_2)$ satisfies
  $\Sigma \models t \approx x_1$ while every position of $t$ is $\Sigma$-essential.
- Helper `subterms`, `subtermAt`, and `replaceAt` reduction rules for binary terms `binApp a b`.
- The variety $RB$ of rectangular bands (`rbAxioms`, `rbProdStructure`), the leftmost/rightmost
  variable decision criterion (`rb_semModels_iff`), and Example 2.2 (`\label{e-EssPoss1}`,
  `main.tex:494-563`), computing $PEss(t, RB)$, $PFic(t, RB)$, $SEss(t, RB)$, and $SFic(t, RB)$
  for $t = f(f(x_1, x_2), f(f(x_1, x_2), x_3))$.

## Main declarations

- `boolAlgLang`, `boolAlgIdentities`, `ba_semModels_t_x1`, `ba_sigmaEssPositions_eq_positions`:
  the Boolean algebra example (`main.tex:646-654`).
- `subterms_binApp`, `subtermAt_binApp_one`, `subtermAt_binApp_two`, `replaceAt_binApp_one`,
  `replaceAt_binApp_two`: simplification rules for binary magma terms.
- `rbAxioms`, `rbProdStructure`, `leftmostVar`, `rightmostVar`, `rb_semModels_iff`:
  rectangular bands and their equational decision procedure.
- `ex2TermT`, `example2_2_sigmaEssPositions`, `example2_2_sigmaFicPositions`,
  `example2_2_sigmaEssSubterms`, `example2_2_sigmaFicSubterms`: Example 2.2.

## Source correspondence

- `main.tex:646-654`: `boolAlgLang`, `boolAlgIdentities`, `ba_semModels_t_x1`,
  `ba_sigmaEssPositions_eq_positions`.
- `\label{e-EssPoss1}`: `rbAxioms`, `rb_semModels_iff`, `example2_2_sigmaEssPositions`,
  `example2_2_sigmaFicPositions`, `example2_2_sigmaEssSubterms`, `example2_2_sigmaFicSubterms`.

## Formalization Notes

None in the results formalized in this module.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace Papers.arxiv_0802_2385

/-! ### Binary Term Lookup and Replacement Helpers -/

section BinaryHelpers

/-- Subterms of a binary term `binApp a b`. -/
@[simp] theorem subterms_binApp {β : Type*} (a b : magmaLang.Term β) :
    subterms (binApp a b) = insert (binApp a b) (subterms a ∪ subterms b) := by
  ext u
  simp only [binApp_def, mem_subterms_func, Set.mem_insert_iff, Set.mem_union]
  constructor
  · rintro (rfl | ⟨i, hi⟩)
    · exact Or.inl rfl
    · fin_cases i
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
  · rintro (rfl | ha | hb)
    · exact Or.inl rfl
    · exact Or.inr ⟨0, ha⟩
    · exact Or.inr ⟨1, hb⟩

/-- Subterm lookup at child `1 :: p` of `binApp a b` descends to `a`. -/
@[simp] theorem subtermAt_binApp_one {β : Type*} (a b : magmaLang.Term β) (p : List ℕ) :
    subtermAt (binApp a b) (1 :: p) = subtermAt a p := by
  change subtermAt (Term.func (L := magmaLang) (l := 2) (() : magmaLang.Functions 2) ![a, b])
    (((0 : Fin 2).val + 1) :: p) = _
  rw [subtermAt_func_cons]
  rfl

/-- Subterm lookup at child `2 :: p` of `binApp a b` descends to `b`. -/
@[simp] theorem subtermAt_binApp_two {β : Type*} (a b : magmaLang.Term β) (p : List ℕ) :
    subtermAt (binApp a b) (2 :: p) = subtermAt b p := by
  change subtermAt (Term.func (L := magmaLang) (l := 2) (() : magmaLang.Functions 2) ![a, b])
    (((1 : Fin 2).val + 1) :: p) = _
  rw [subtermAt_func_cons]
  rfl

/-- Positional replacement at child `1 :: p` of `binApp a b` updates `a`. -/
@[simp] theorem replaceAt_binApp_one {β : Type*} (a b r : magmaLang.Term β) (p : List ℕ) :
    replaceAt (binApp a b) (1 :: p) r = binApp (replaceAt a p r) b := by
  change replaceAt (Term.func (L := magmaLang) (l := 2) (() : magmaLang.Functions 2) ![a, b])
    (((0 : Fin 2).val + 1) :: p) r = _
  rw [replaceAt_func_cons, binApp_def]
  congr 1; funext i; fin_cases i <;> rfl

/-- Positional replacement at child `2 :: p` of `binApp a b` updates `b`. -/
@[simp] theorem replaceAt_binApp_two {β : Type*} (a b r : magmaLang.Term β) (p : List ℕ) :
    replaceAt (binApp a b) (2 :: p) r = binApp a (replaceAt b p r) := by
  change replaceAt (Term.func (L := magmaLang) (l := 2) (() : magmaLang.Functions 2) ![a, b])
    (((1 : Fin 2).val + 1) :: p) r = _
  rw [replaceAt_func_cons, binApp_def]
  congr 1; funext i; fin_cases i <;> rfl

end BinaryHelpers

/-! ### Boolean Algebra Example (`main.tex:646-654`) -/

section BooleanAlgebraExample

/-- Signature `τ = (2, 2, 1)` of Boolean algebras (`∨` = `false`, `∧` = `true`, `¬` = `()`). -/
abbrev boolAlgLang : Language.{0, 0} where
  Functions
    | 2 => Bool
    | 1 => Unit
    | _ => Empty
  Relations _ := Empty

/-- Standard two-element Boolean algebra structure on `Bool`. -/
instance instBoolAlgStructureBool : boolAlgLang.Structure Bool where
  funMap {n} f xs := match n, f with
    | 2, false => xs 0 || xs 1
    | 2, true => xs 0 && xs 1
    | 1, () => !xs 0
    | 0, f => f.elim
    | _ + 3, f => f.elim
  RelMap r _ := Empty.elim r

/-- Disjunction term `a ∨ b` in `boolAlgLang`. -/
def baOr {β : Type*} (a b : boolAlgLang.Term β) : boolAlgLang.Term β :=
  Term.func (L := boolAlgLang) (l := 2) (false : boolAlgLang.Functions 2) ![a, b]

/-- Conjunction term `a ∧ b` in `boolAlgLang`. -/
def baAnd {β : Type*} (a b : boolAlgLang.Term β) : boolAlgLang.Term β :=
  Term.func (L := boolAlgLang) (l := 2) (true : boolAlgLang.Functions 2) ![a, b]

/-- Negation term `¬ a` in `boolAlgLang`. -/
def baNot {β : Type*} (a : boolAlgLang.Term β) : boolAlgLang.Term β :=
  Term.func (L := boolAlgLang) (l := 1) (() : boolAlgLang.Functions 1) ![a]

@[simp] private theorem replaceAt_baAnd_one {β : Type*} (a b r : boolAlgLang.Term β)
    (p : List ℕ) : replaceAt (baAnd a b) (1 :: p) r = baAnd (replaceAt a p r) b := by
  change replaceAt (Term.func (L := boolAlgLang) (l := 2) (true : boolAlgLang.Functions 2) ![a, b])
    (((0 : Fin 2).val + 1) :: p) r = _
  rw [replaceAt_func_cons]; dsimp only [baAnd]; congr 1; funext i; fin_cases i <;> rfl

@[simp] private theorem replaceAt_baAnd_two {β : Type*} (a b r : boolAlgLang.Term β)
    (p : List ℕ) : replaceAt (baAnd a b) (2 :: p) r = baAnd a (replaceAt b p r) := by
  change replaceAt (Term.func (L := boolAlgLang) (l := 2) (true : boolAlgLang.Functions 2) ![a, b])
    (((1 : Fin 2).val + 1) :: p) r = _
  rw [replaceAt_func_cons]; dsimp only [baAnd]; congr 1; funext i; fin_cases i <;> rfl

@[simp] private theorem replaceAt_baOr_one {β : Type*} (a b r : boolAlgLang.Term β)
    (p : List ℕ) : replaceAt (baOr a b) (1 :: p) r = baOr (replaceAt a p r) b := by
  change replaceAt (Term.func (L := boolAlgLang) (l := 2) (false : boolAlgLang.Functions 2) ![a, b])
    (((0 : Fin 2).val + 1) :: p) r = _
  rw [replaceAt_func_cons]; dsimp only [baOr]; congr 1; funext i; fin_cases i <;> rfl

@[simp] private theorem replaceAt_baOr_two {β : Type*} (a b r : boolAlgLang.Term β)
    (p : List ℕ) : replaceAt (baOr a b) (2 :: p) r = baOr a (replaceAt b p r) := by
  change replaceAt (Term.func (L := boolAlgLang) (l := 2) (false : boolAlgLang.Functions 2) ![a, b])
    (((1 : Fin 2).val + 1) :: p) r = _
  rw [replaceAt_func_cons]; dsimp only [baOr]; congr 1; funext i; fin_cases i <;> rfl

@[simp] private theorem replaceAt_baNot_one {β : Type*} (a r : boolAlgLang.Term β)
    (p : List ℕ) : replaceAt (baNot a) (1 :: p) r = baNot (replaceAt a p r) := by
  change replaceAt (Term.func (L := boolAlgLang) (l := 1) (() : boolAlgLang.Functions 1) ![a])
    (((0 : Fin 1).val + 1) :: p) r = _
  rw [replaceAt_func_cons]; dsimp only [baNot]; congr 1; funext i; fin_cases i; rfl

/-- The equational theory `Id(BA)` of Boolean algebras (coinciding with identities valid in the
two-element Boolean algebra `Bool`). -/
def boolAlgIdentities : Set (boolAlgLang.Equation ℕ) :=
  {e | SatisfiesEquation Bool e.1 e.2}

/-- The term `t = x₁ ∧ (x₂ ∨ ¬ x₂)` from `main.tex:652`. -/
def baTermT : boolAlgLang.Term ℕ :=
  baAnd (.var 1) (baOr (.var 2) (baNot (.var 2)))

/-- `BA ⊨ x₁ ∧ (x₂ ∨ ¬ x₂) ≈ x₁` (`main.tex:652-653`). -/
theorem ba_semModels_t_x1 : SemModels boolAlgIdentities baTermT (.var 1) := by
  intro M _ hM v
  exact hM (baTermT, .var 1) (fun w ↦ by
    simp [baTermT, baAnd, baOr, baNot, Term.realize_func, Structure.funMap]) v

/-- Every position of `t = x₁ ∧ (x₂ ∨ ¬ x₂)` is `BA`-essential (`PEss(t, BA) = Pos(t)`,
`main.tex:653`). -/
theorem ba_sigmaEssPositions_eq_positions :
    sigmaEssPositions boolAlgIdentities baTermT = positions baTermT := by
  ext p
  refine ⟨fun hp ↦ hp.1, fun hp ↦ ?_⟩
  have hcases : p = [] ∨ p = [1] ∨ p = [2] ∨ p = [2, 1] ∨ p = [2, 2] ∨ p = [2, 2, 1] := by
    have hp' := hp
    simp only [baTermT, baAnd, baOr, baNot, mem_positions_func, mem_positions_var,
      Fin.exists_fin_two, Fin.exists_fin_one, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hp'
    rcases hp' with rfl | (⟨q, rfl, rfl⟩ |
      ⟨q, (rfl | ⟨r, rfl, rfl⟩ | ⟨r, rfl | ⟨s, rfl, rfl⟩, rfl⟩), rfl⟩) <;> simp
  refine mem_sigmaEssPositions_iff.mpr ⟨hp, .var 3, fun hsem ↦ ?_⟩
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · have h := hsem Bool (fun _ he ↦ he) (fun n ↦ decide (n = 1))
    simp [baTermT, baAnd, baOr, baNot, Term.realize_func, Structure.funMap] at h
  · have h := hsem Bool (fun _ he ↦ he) (fun n ↦ n == 1)
    rw [baTermT, replaceAt_baAnd_one] at h
    simp [baAnd, baOr, baNot, Term.realize_func, Structure.funMap] at h
  · have h := hsem Bool (fun _ he ↦ he) (fun n ↦ n == 1)
    rw [baTermT, replaceAt_baAnd_two] at h
    simp [baAnd, baOr, baNot, Term.realize_func, Structure.funMap] at h
  · have h := hsem Bool (fun _ he ↦ he) (fun n ↦ decide (n = 1 ∨ n = 2))
    rw [baTermT, replaceAt_baAnd_two, replaceAt_baOr_one] at h
    simp [baAnd, baOr, baNot, Term.realize_func, Structure.funMap] at h
  · have h := hsem Bool (fun _ he ↦ he) (fun n ↦ decide (n = 1))
    rw [baTermT, replaceAt_baAnd_two, replaceAt_baOr_two] at h
    simp [baAnd, baOr, baNot, Term.realize_func, Structure.funMap] at h
  · have h := hsem Bool (fun _ he ↦ he) (fun n ↦ decide (n = 1 ∨ n = 3))
    rw [baTermT, replaceAt_baAnd_two, replaceAt_baOr_two, replaceAt_baNot_one] at h
    simp [baAnd, baOr, baNot, Term.realize_func, Structure.funMap] at h

end BooleanAlgebraExample

/-! ### Rectangular Bands and Example 2.2 (`\label{e-EssPoss1}`, `main.tex:494-563`) -/

section RectangularBands

/-- The defining identities of the variety `RB` of rectangular bands (`main.tex:498-499`):
`f(x₁, f(x₂, x₃)) ≈ f(f(x₁, x₂), x₃)`, `f(f(x₁, x₂), x₃) ≈ f(x₁, x₃)`,
`f(x₁, f(x₂, x₃)) ≈ f(x₁, x₃)`, and `f(x₁, x₁) ≈ x₁`. -/
def rbAxioms : Set (magmaLang.Equation ℕ) :=
  { (binApp (.var 1) (binApp (.var 2) (.var 3)), binApp (binApp (.var 1) (.var 2)) (.var 3)),
    (binApp (binApp (.var 1) (.var 2)) (.var 3), binApp (.var 1) (.var 3)),
    (binApp (.var 1) (binApp (.var 2) (.var 3)), binApp (.var 1) (.var 3)),
    (binApp (.var 1) (.var 1), .var 1) }

/-- Definitional unfolding of `rbAxioms`. -/
theorem rbAxioms_def :
    rbAxioms =
      { (binApp (.var 1) (binApp (.var 2) (.var 3)), binApp (binApp (.var 1) (.var 2)) (.var 3)),
        (binApp (binApp (.var 1) (.var 2)) (.var 3), binApp (.var 1) (.var 3)),
        (binApp (.var 1) (binApp (.var 2) (.var 3)), binApp (.var 1) (.var 3)),
        (binApp (.var 1) (.var 1), .var 1) } := rfl

/-- Canonical rectangular band structure on a product `A × B` with `(a₁, b₁) * (a₂, b₂) = (a₁, b₂)`.
-/
@[instance_reducible]
def rbProdStructure (A B : Type*) : magmaLang.Structure (A × B) where
  funMap {n} f xs := match n, f with
    | 2, () => ((xs 0).1, (xs 1).2)
    | 0, f => f.elim
    | 1, f => f.elim
    | _ + 3, f => f.elim
  RelMap r _ := Empty.elim r

/-- Every rectangular band `rbProdStructure A B` satisfies all identities in `rbAxioms`. -/
theorem rbProdStructure_satisfies_rbAxioms (A B : Type*) :
    ∀ e ∈ rbAxioms,
      @SatisfiesEquation magmaLang (A × B) (rbProdStructure A B) ℕ e.1 e.2 := by
  intro e he
  simp only [rbAxioms, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl | rfl <;> intro w <;>
    simp [binApp_def, Term.realize_func, Structure.funMap]

/-- Leftmost variable occurring in a magma term. -/
def leftmostVar {β : Type*} : magmaLang.Term β → β
  | .var x => x
  | @Term.func _ _ 2 _ ts => leftmostVar (ts 0)
  | @Term.func _ _ 0 f _ => Empty.elim f
  | @Term.func _ _ 1 f _ => Empty.elim f
  | @Term.func _ _ (_ + 3) f _ => Empty.elim f

/-- Rightmost variable occurring in a magma term. -/
def rightmostVar {β : Type*} : magmaLang.Term β → β
  | .var x => x
  | @Term.func _ _ 2 _ ts => rightmostVar (ts 1)
  | @Term.func _ _ 0 f _ => Empty.elim f
  | @Term.func _ _ 1 f _ => Empty.elim f
  | @Term.func _ _ (_ + 3) f _ => Empty.elim f

@[simp] theorem leftmostVar_var {β : Type*} (x : β) : leftmostVar (.var x) = x := rfl

@[simp] theorem rightmostVar_var {β : Type*} (x : β) : rightmostVar (.var x) = x := rfl

@[simp] theorem leftmostVar_binApp {β : Type*} (a b : magmaLang.Term β) :
    leftmostVar (binApp a b) = leftmostVar a := rfl

@[simp] theorem rightmostVar_binApp {β : Type*} (a b : magmaLang.Term β) :
    rightmostVar (binApp a b) = rightmostVar b := rfl

private lemma realize_rbProdStructure {A B β : Type*} (t : magmaLang.Term β) (w : β → A × B) :
    @Term.realize magmaLang (A × B) (rbProdStructure A B) β w t =
      ((w (leftmostVar t)).1, (w (rightmostVar t)).2) := by
  induction t with
  | var x => rfl
  | @func n f ts ih =>
    match n, f with
    | 2, () =>
      simp only [Term.realize_func, Structure.funMap, leftmostVar, rightmostVar, ih 0, ih 1]
    | 0, f => exact Empty.elim f
    | 1, f => exact Empty.elim f
    | n + 3, f => exact Empty.elim f

private lemma realize_eq_funMap_leftmost_rightmost {M : Type*} [magmaLang.Structure M]
    (hM : ∀ e ∈ rbAxioms, SatisfiesEquation M e.1 e.2) {β : Type*} (t : magmaLang.Term β)
    (v : β → M) :
    t.realize v =
      Structure.funMap (L := magmaLang) (M := M) (n := 2) (() : magmaLang.Functions 2)
        ![v (leftmostVar t), v (rightmostVar t)] := by
  let f2 : magmaLang.Functions 2 := ()
  have hmid : ∀ a b c d : M,
      Structure.funMap (L := magmaLang) (M := M) (n := 2) f2
        ![Structure.funMap (L := magmaLang) (M := M) (n := 2) f2 ![a, b],
          Structure.funMap (L := magmaLang) (M := M) (n := 2) f2 ![c, d] ] =
      Structure.funMap (L := magmaLang) (M := M) (n := 2) f2 ![a, d] := by
    intro a b c d
    let w : ℕ → M := fun k ↦ match k with | 1 => a | 2 => c | 3 => d | _ => a
    have h3 := hM (binApp (.var 1) (binApp (.var 2) (.var 3)), binApp (.var 1) (.var 3))
      (by simp [rbAxioms]) w
    simp only [realize_binApp, Term.realize_var, w] at h3
    let w' : ℕ → M := fun k ↦ match k with
      | 1 => a | 2 => b | 3 => Structure.funMap (L := magmaLang) (n := 2) f2 ![c, d] | _ => a
    have h2' := hM (binApp (binApp (.var 1) (.var 2)) (.var 3), binApp (.var 1) (.var 3))
      (by simp [rbAxioms]) w'
    simp only [realize_binApp, Term.realize_var, w'] at h2'
    exact h2'.trans h3
  induction t with
  | var x =>
    let w : ℕ → M := fun _ ↦ v x
    have hid := hM (binApp (.var 1) (.var 1), .var 1) (by simp [rbAxioms]) w
    simp only [realize_binApp, Term.realize_var, w] at hid
    exact hid.symm
  | @func n f ts ih =>
    match n, f with
    | 2, () =>
      change Structure.funMap (L := magmaLang) (n := 2) f2 _ = _
      simp only [leftmostVar, rightmostVar]
      have h0 : Structure.funMap (L := magmaLang) (n := 2) f2 (fun i ↦ Term.realize v (ts i)) =
          Structure.funMap (L := magmaLang) (n := 2) f2
            ![Term.realize v (ts 0), Term.realize v (ts 1)] := by
        congr 1; funext i; fin_cases i <;> rfl
      rw [h0, ih 0, ih 1]
      exact hmid _ _ _ _
    | 0, f => exact Empty.elim f
    | 1, f => exact Empty.elim f
    | n + 3, f => exact Empty.elim f

/-- Characterization of semantic consequence in rectangular bands `RB`: `RB ⊨ t ≈ s` iff `t` and
`s` share the same leftmost and rightmost variables (`main.tex:1173-1178`). -/
theorem rb_semModels_iff (t s : magmaLang.Term ℕ) :
    SemModels rbAxioms t s ↔ leftmostVar t = leftmostVar s ∧ rightmostVar t = rightmostVar s := by
  constructor
  · intro hsem
    have hsat := @hsem (ℕ × ℕ) (rbProdStructure ℕ ℕ)
      (rbProdStructure_satisfies_rbAxioms ℕ ℕ) (fun k ↦ (k, k))
    rw [realize_rbProdStructure, realize_rbProdStructure] at hsat
    exact ⟨(Prod.ext_iff.mp hsat).1, (Prod.ext_iff.mp hsat).2⟩
  · rintro ⟨hl, hr⟩ M _ hM v
    rw [realize_eq_funMap_leftmost_rightmost hM t v, realize_eq_funMap_leftmost_rightmost hM s v,
      hl, hr]

/-- Sample term `t = f(f(x₁, x₂), f(f(x₁, x₂), x₃))` from Example 2.2. -/
def ex2TermT : magmaLang.Term ℕ :=
  binApp (binApp (.var 1) (.var 2)) (binApp (binApp (.var 1) (.var 2)) (.var 3))

private lemma ex2TermT_positions_cases {p : List ℕ} (hp : p ∈ positions ex2TermT) :
    p = [] ∨ p = [1] ∨ p = [1, 1] ∨ p = [1, 2] ∨ p = [2] ∨ p = [2, 1] ∨
      p = [2, 1, 1] ∨ p = [2, 1, 2] ∨ p = [2, 2] := by
  simp only [ex2TermT, binApp_def, mem_positions_func, mem_positions_var, Fin.exists_fin_two,
    Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one] at hp
  rcases hp with rfl | (⟨q, (rfl | ⟨r, rfl, rfl⟩ | ⟨r, rfl, rfl⟩), rfl⟩ |
    ⟨q, (rfl | ⟨r, (rfl | ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩), rfl⟩ | ⟨r, rfl, rfl⟩), rfl⟩) <;>
    simp

/-- **Example 2.2** (`\label{e-EssPoss1}`, `main.tex:504`):
`PEss(t, RB) = {[], [1], [1, 1], [2], [2, 2]}`. -/
theorem example2_2_sigmaEssPositions :
    sigmaEssPositions rbAxioms ex2TermT = {[], [1], [1, 1], [2], [2, 2]} := by
  ext p
  constructor
  · intro hp
    obtain ⟨_, v, hnotsem⟩ := mem_sigmaEssPositions_iff.mp hp
    rcases ex2TermT_positions_cases hp.1 with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · exfalso; apply hnotsem; rw [rb_semModels_iff]; simp [ex2TermT]
    · simp
    · exfalso; apply hnotsem; rw [rb_semModels_iff]; simp [ex2TermT]
    · exfalso; apply hnotsem; rw [rb_semModels_iff]; simp [ex2TermT]
    · exfalso; apply hnotsem; rw [rb_semModels_iff]; simp [ex2TermT]
    · simp
  · intro hp
    have hp_pos : p ∈ positions ex2TermT := by
      rw [← mem_positionsFinset_iff]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
    refine mem_sigmaEssPositions_iff.mpr ⟨hp_pos, .var 4, fun hsem ↦ ?_⟩
    rw [rb_semModels_iff] at hsem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [ex2TermT] at hsem

/-- **Example 2.2** (`\label{e-EssPoss1}`, `main.tex:506`):
`PFic(t, RB) = {[1, 2], [2, 1], [2, 1, 1], [2, 1, 2]}`. -/
theorem example2_2_sigmaFicPositions :
    sigmaFicPositions rbAxioms ex2TermT = {[1, 2], [2, 1], [2, 1, 1], [2, 1, 2]} := by
  ext p
  simp only [sigmaFicPositions_def, Set.mem_sdiff, example2_2_sigmaEssPositions,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hnot⟩
    rcases ex2TermT_positions_cases hp with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  · rintro (rfl | rfl | rfl | rfl) <;>
      exact ⟨by rw [← mem_positionsFinset_iff]; decide, by simp⟩

/-- **Example 2.2** (`\label{e-EssPoss1}`, `main.tex:505`):
`SEss(t, RB) = {t, f(x₁, x₂), x₁, f(f(x₁, x₂), x₃), x₃}`. -/
theorem example2_2_sigmaEssSubterms :
    sigmaEssSubterms rbAxioms ex2TermT =
      {ex2TermT, binApp (.var 1) (.var 2), .var 1,
        binApp (binApp (.var 1) (.var 2)) (.var 3), .var 3} := by
  ext u
  simp only [sigmaEssSubterms_def, Set.mem_ofPred_eq, example2_2_sigmaEssPositions,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, rfl | rfl | rfl | rfl | rfl, hsub⟩
    · simp [subtermAt_nil] at hsub; exact Or.inl hsub.symm
    · simp [ex2TermT, subtermAt_nil] at hsub; exact Or.inr (Or.inl hsub.symm)
    · simp [ex2TermT, subtermAt_nil] at hsub; exact Or.inr (Or.inr (Or.inl hsub.symm))
    · simp [ex2TermT, subtermAt_nil] at hsub; exact Or.inr (Or.inr (Or.inr (Or.inl hsub.symm)))
    · simp [ex2TermT, subtermAt_nil] at hsub; exact Or.inr (Or.inr (Or.inr (Or.inr hsub.symm)))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨[], Or.inl rfl, rfl⟩
    · exact ⟨[1], Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨[1, 1], Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨[2], Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
    · exact ⟨[2, 2], Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩

/-- **Example 2.2** (`\label{e-EssPoss1}`, `main.tex:506`): `SFic(t, RB) = {x₂}`. -/
theorem example2_2_sigmaFicSubterms :
    sigmaFicSubterms rbAxioms ex2TermT = {.var 2} := by
  ext u
  rw [sigmaFicSubterms_def, Set.mem_sdiff, example2_2_sigmaEssSubterms]
  simp only [ex2TermT, subterms_binApp, mem_subterms_var, Set.mem_insert_iff, Set.mem_union,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hu, hnot⟩
    rcases hu with rfl | (rfl | rfl | rfl) | rfl | (rfl | rfl | rfl) | rfl <;> simp_all
  · rintro rfl
    refine ⟨Or.inr (Or.inl (Or.inr (Or.inr rfl))), ?_⟩
    rintro (h | h | h | h | h) <;> cases h

end RectangularBands

end Papers.arxiv_0802_2385
