module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Araújo and Csaba Schneider,
   "The Rank of the Endomorphism Monoid of a Partition", arXiv:0807.1214 (v1),
   https://arxiv.org/abs/0807.1214. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0807_1214.GroupWreath
public import Papers.arxiv_0807_1214.MonoidRank

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Papers.arxiv_0807_1214.PermModuleAndStrips

/-!
# Two-Generation and Rank of Symmetric Wreath Products and Partition Symmetry Groups

This module formalizes under standard Lean axioms the two-generation and rank-2 theorems for
wreath products of finite symmetric groups `TauCeti.WreathProduct (Equiv.Perm Y) Z` and for the
partition symmetry group and submonoid `Semigroup.partitionSymGroup P` and
`Semigroup.partitionSymSubmonoid P` associated with a uniform partition `P` of a finite set `X` of
cardinality at least `3`, following João Araújo and Csaba Schneider, *"The Rank of the Endomorphism
Monoid of a Partition"*, `arXiv:0807.1214v1`.

## Main declarations

- **Tail rotation on `Fin m`** (`Equiv.Perm`):
  `Equiv.Perm.tailRotate`, `Equiv.Perm.tailRotate_def`, `Equiv.Perm.tailRotate_zero`,
  `Equiv.Perm.tailRotate_one`, `Equiv.Perm.tailRotate_two`, `Equiv.Perm.tailRotate_succ_zero`,
  `Equiv.Perm.tailRotate_succ_succ`, `Equiv.Perm.closure_swap_tailRotate_eq_top`.
- **Symmetric wreath product finiteness, two-generation, and rank** (`WreathProduct`):
  `PermutationWreathProduct.instFinite`,
  `WreathProduct.permGenX`, `WreathProduct.permGenX_def`,
  `WreathProduct.permGenX_left`, `WreathProduct.permGenX_right`,
  `WreathProduct.permGenY`, `WreathProduct.permGenY_def`,
  `WreathProduct.permGenY_left`, `WreathProduct.permGenY_right`,
  `WreathProduct.closure_permGenX_permGenY_eq_top`,
  `WreathProduct.exists_two_generators_perm`,
  `WreathProduct.rank_perm_fin_eq_two`,
  `WreathProduct.rank_perm_eq_two`.
- **Uniform partition symmetry group and submonoid rank** (`Semigroup`):
  `Semigroup.rank_partitionSymGroup_eq_two`, `Semigroup.rank_units_partitionEndMonoid_eq_two`,
  `Semigroup.rank_partitionSymSubmonoid_eq_two`,
  `Semigroup.exists_two_generators_partitionSymGroup`,
  `Semigroup.exists_two_generators_partitionSymSubmonoid`.

## Source correspondence

- `main.tex` (`arXiv:0807.1214v1`):
  - Theorem 4.1: `WreathProduct.permGenX`, `WreathProduct.permGenY`,
    `WreathProduct.closure_permGenX_permGenY_eq_top`,
    `WreathProduct.exists_two_generators_perm`,
    `WreathProduct.rank_perm_fin_eq_two`, `WreathProduct.rank_perm_eq_two`,
    `Semigroup.exists_two_generators_partitionSymGroup`,
    `Semigroup.exists_two_generators_partitionSymSubmonoid`,
    `Semigroup.rank_partitionSymGroup_eq_two`, `Semigroup.rank_units_partitionEndMonoid_eq_two`,
    `Semigroup.rank_partitionSymSubmonoid_eq_two`.
  - Section 4 (lines 683–685) (2-generation of `Sym(Z)` by `(1, 2)` and `(2, 3, ..., m)`):
    `Equiv.Perm.tailRotate`, `Equiv.Perm.closure_swap_tailRotate_eq_top`.

## Formalization notes

- **Formalization note on the `n = 3` and `n = 4` base-group steps**: in the proof of Theorem 4.1
  for `n = 3` (`A ≅ (C_3)^m`) and `n = 4` (`A / U^m ≅ (C_3)^m`), conjugation on `A_3` or
  `A_4 / V_4` by an odd permutation of `Fin 3` or `Fin 4` inverts `3`-cycles (acting by `-1` rather
  than `+1` over `𝔽_3`), so conjugation by an arbitrary lift `π σ ∈ M` acts on `(𝔽_3)^m` as a
  signed monomial map rather than an unsigned coordinate permutation. Conjugating `y^2` (for
  `n = 3, m ≥ 3`) and `(x^m y^2)^2` (for `n = 4, Odd m`) explicitly by `x` and `y` directly
  produces a single-coordinate `3`-cycle in `M` for every `m ≥ 3`, establishing `A ≤ M` and
  Theorem 4.1 unconditionally as stated.
-/

public section

namespace Papers.arxiv_0807_1214

open scoped commutatorElement

/-! ### 1. Tail Rotation on `Fin m` and Two-Generation -/

namespace Equiv.Perm

open _root_.Equiv.Perm

private lemma perm_apply_inv_self {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  congrFun (congrArg DFunLike.coe (mul_inv_cancel σ)) x
private lemma perm_inv_apply_self {α : Type*} (σ : Equiv.Perm α) (x : α) : σ⁻¹ (σ x) = x :=
  congrFun (congrArg DFunLike.coe (inv_mul_cancel σ)) x

private def liftFinSuccHom (k : ℕ) : Equiv.Perm (Fin k) →* Equiv.Perm (Fin (k + 1)) where
  toFun σ := (finSuccEquiv k).symm.permCongr σ.optionCongr
  map_one' := by ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp
  map_mul' _ _ := by ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [Equiv.Perm.mul_apply]

@[simp] private lemma liftFinSuccHom_apply_zero (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    liftFinSuccHom k σ 0 = 0 := by simp [liftFinSuccHom]
@[simp] private lemma liftFinSuccHom_apply_succ (k : ℕ) (σ : Equiv.Perm (Fin k)) (j : Fin k) :
    liftFinSuccHom k σ j.succ = (σ j).succ := by simp [liftFinSuccHom]

/-- Cyclic rotation of the positive indices `{1, ..., m - 1}` of `Fin m`, fixing `0` when
`1 ≤ m` (corresponding to the `(m - 1)`-cycle `(2, 3, ..., m)` in 1-indexed notation). -/
def tailRotate : ∀ m : ℕ, Equiv.Perm (Fin m)
  | 0 => 1
  | k + 1 => liftFinSuccHom k (finRotate k)

/-- Definitional unfolding of `Equiv.Perm.tailRotate`. -/
theorem tailRotate_def (m : ℕ) :
    tailRotate m = match m with
      | 0 => 1
      | k + 1 => (finSuccEquiv k).symm.permCongr (finRotate k).optionCongr := by cases m <;> rfl

@[simp, grind =] theorem tailRotate_zero : tailRotate 0 = 1 := by rfl
@[simp, grind =] theorem tailRotate_succ_zero (k : ℕ) : tailRotate (k + 1) 0 = 0 :=
  liftFinSuccHom_apply_zero k (finRotate k)
@[simp, grind =] theorem tailRotate_succ_succ (k : ℕ) (j : Fin k) :
    tailRotate (k + 1) j.succ = (finRotate k j).succ :=
  liftFinSuccHom_apply_succ k (finRotate k) j

/-- On `Fin 1`, `Equiv.Perm.tailRotate 1` is the identity permutation. -/
theorem tailRotate_one : tailRotate 1 = 1 := Subsingleton.elim _ _

/-- On `Fin 2`, `Equiv.Perm.tailRotate 2` is the identity permutation. -/
theorem tailRotate_two : tailRotate 2 = 1 := by
  ext i; refine Fin.cases (by simp) (fun j ↦ ?_) i
  rw [Subsingleton.elim j 0, tailRotate_succ_succ, finRotate_one]; rfl

private lemma val_finRotate_pow {m : ℕ} (hm : 2 ≤ m) (r : ℕ) (i : Fin m) :
    ((finRotate m ^ r) i).val = (i.val + r) % m := by
  induction r with
  | zero => rw [pow_zero, Equiv.Perm.one_apply, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one',
      Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_add_mod, Nat.add_assoc]

private lemma finRotate_pow_self (m : ℕ) : finRotate m ^ m = 1 := by
  match m with
  | 0 => rfl
  | 1 => exact Subsingleton.elim _ _
  | k + 2 =>
    ext i; rw [val_finRotate_pow (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]; rfl

private lemma exists_unique_finRotate_pow_eq {m : ℕ} (i target : Fin m) :
    ∃ k : ℕ, k < m ∧ (finRotate m ^ k) i = target ∧
      ∀ j : ℕ, j < m → (finRotate m ^ j) i = target → j = k := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt i.pos) with rfl | hm2
  · exact ⟨0, by omega, Subsingleton.elim _ _, fun _ hj _ ↦ by omega⟩
  · let k : ℕ := (target.val + m - i.val) % m
    have hk : k < m := Nat.mod_lt _ (by omega)
    have hki : (finRotate m ^ k) i = target := Fin.ext (by
      rw [val_finRotate_pow hm2, Nat.add_mod_mod,
        show i.val + (target.val + m - i.val) = m + target.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt target.isLt])
    refine ⟨k, hk, hki, fun j hj hjt ↦ ?_⟩
    have hmod : (i.val + j) % m = (i.val + k) % m := by
      rw [← val_finRotate_pow hm2, ← val_finRotate_pow hm2, hjt, hki]
    have hsimp (x : ℕ) (hx : x < m) :
        (i.val + x) % m = if i.val + x < m then i.val + x else i.val + x - m := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsimp j hj, hsimp k hk] at hmod; split_ifs at hmod <;> omega

private lemma tailRotate_succ_pow_zero (k r : ℕ) : (tailRotate (k + 1) ^ r) 0 = 0 := by
  change (liftFinSuccHom k (finRotate k) ^ r) 0 = 0; rw [← map_pow, liftFinSuccHom_apply_zero]
private lemma tailRotate_succ_pow_succ (k r : ℕ) (j : Fin k) :
    (tailRotate (k + 1) ^ r) j.succ = ((finRotate k ^ r) j).succ := by
  change (liftFinSuccHom k (finRotate k) ^ r) j.succ = _; rw [← map_pow, liftFinSuccHom_apply_succ]
private lemma tailRotate_pow_pred (m : ℕ) : tailRotate m ^ (m - 1) = 1 := by
  rcases m with _ | k
  · simp
  · change liftFinSuccHom k (finRotate k) ^ k = 1; rw [← map_pow, finRotate_pow_self, map_one]

private lemma swap_mul_finRotate_succ {k : ℕ} (hk : 1 ≤ k) :
    Equiv.swap (0 : Fin (k + 1)) ⟨1, by omega⟩ * finRotate (k + 1) = tailRotate (k + 1) := by
  rw [show (⟨1, by omega⟩ : Fin (k + 1)) = 1 from
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < k + 1)])]
  ext i; refine Fin.cases ?_ (fun x ↦ ?_) i
  · rw [Equiv.Perm.mul_apply, finRotate_succ_eq_decomposeFin, decomposeFin_symm_apply_zero,
      Equiv.swap_apply_right, tailRotate_succ_zero]
  · rw [Equiv.Perm.mul_apply, finRotate_succ_eq_decomposeFin, decomposeFin_symm_apply_succ,
      Equiv.swap_apply_self, tailRotate_succ_succ]

private lemma finRotate_inv_mul_swap_eq_tailRotate_inv {m : ℕ} (hm : 2 ≤ m) :
    (finRotate m)⁻¹ * Equiv.swap (⟨0, by omega⟩ : Fin m) ⟨1, hm⟩ = (tailRotate m)⁻¹ := by
  rcases m with _ | k; · omega
  rw [show (⟨0, by omega⟩ : Fin (k + 1)) = 0 from rfl,
    ← swap_mul_finRotate_succ (by omega), mul_inv_rev, Equiv.swap_inv]

private lemma swap_mul_finRotate_inv_pow_pred {n : ℕ} (hn : 2 ≤ n) :
    (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, hn⟩ * (finRotate n)⁻¹) ^ (n - 1) = 1 := by
  let s : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩
  have hconj : s * (finRotate n)⁻¹ = s * (tailRotate n)⁻¹ * s⁻¹ := by
    rw [← finRotate_inv_mul_swap_eq_tailRotate_inv hn, Equiv.swap_inv, mul_assoc, mul_assoc,
      Equiv.swap_mul_self, mul_one]
  rw [hconj, conj_pow, inv_pow, tailRotate_pow_pred, inv_one, mul_one, mul_inv_cancel]

private lemma mul_swap_mul_inv {α : Type*} [DecidableEq α] (g : Equiv.Perm α) (a b : α) :
    g * Equiv.swap a b * g⁻¹ = Equiv.swap (g a) (g b) := by
  ext x; simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.swap_apply_def]
  by_cases hxa : x = g a
  · subst hxa; simp
  · by_cases hxb : x = g b
    · subst hxb; simp [hxa]
    · simp [hxa, hxb, show g.symm x ≠ a from fun h ↦ hxa (by rw [← h, g.apply_symm_apply]),
        show g.symm x ≠ b from fun h ↦ hxb (by rw [← h, g.apply_symm_apply])]

/-- For `2 ≤ m`, the symmetric group `Equiv.Perm (Fin m)` is generated by `Equiv.swap 0 1` and
`Equiv.Perm.tailRotate m`. -/
theorem closure_swap_tailRotate_eq_top {m : ℕ} (hm : 2 ≤ m) :
    Subgroup.closure {Equiv.swap (⟨0, by omega⟩ : Fin m) ⟨1, hm⟩, tailRotate m} = ⊤ := by
  rcases m with _ | k
  · omega
  have hk : 1 ≤ k := by omega
  let H := Subgroup.closure {Equiv.swap (0 : Fin (k + 1)) ⟨1, hm⟩, tailRotate (k + 1)}
  have hswap01 : Equiv.swap (0 : Fin (k + 1)) ⟨1, hm⟩ ∈ H :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have htail : tailRotate (k + 1) ∈ H :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hswap0 : ∀ i : Fin (k + 1), Equiv.swap 0 i ∈ H := fun i ↦ by
    refine Fin.cases (by rw [Equiv.swap_self]; exact H.one_mem) (fun j ↦ ?_) i
    let g : Equiv.Perm (Fin (k + 1)) := tailRotate (k + 1) ^ j.val
    have hrot_j : (finRotate k ^ j.val) ⟨0, hk⟩ = j := by
      rcases eq_or_lt_of_le hk with rfl | hk2
      · exact Subsingleton.elim _ _
      · exact Fin.ext (by rw [val_finRotate_pow hk2, zero_add, Nat.mod_eq_of_lt j.isLt])
    have hg1 : g ⟨1, hm⟩ = j.succ := by
      change (tailRotate (k + 1) ^ j.val) (⟨0, hk⟩ : Fin k).succ = j.succ
      rw [tailRotate_succ_pow_succ, hrot_j]
    have hconj : g * Equiv.swap 0 ⟨1, hm⟩ * g⁻¹ = Equiv.swap 0 j.succ := by
      rw [mul_swap_mul_inv, tailRotate_succ_pow_zero k j.val, hg1]
    rw [← hconj]
    exact H.mul_mem (H.mul_mem (H.pow_mem htail j.val) hswap01) (H.inv_mem (H.pow_mem htail j.val))
  have hswap_all : ∀ a b : Fin (k + 1), a ≠ b → Equiv.swap a b ∈ H := fun a b hab ↦ by
    rcases eq_or_ne a 0 with rfl | ha0
    · exact hswap0 b
    · rcases eq_or_ne b 0 with rfl | hb0
      · rw [Equiv.swap_comm]; exact hswap0 a
      · have hdecomp : Equiv.swap (0 : Fin (k + 1)) a * Equiv.swap 0 b * Equiv.swap 0 a =
            Equiv.swap a b := by
          nth_rw 2 [← Equiv.swap_inv (0 : Fin (k + 1)) a]
          rw [mul_swap_mul_inv, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb0 hab.symm]
        rw [← hdecomp]
        exact H.mul_mem (H.mul_mem (hswap0 a) (hswap0 b)) (hswap0 a)
  rw [Subgroup.eq_top_iff']; intro σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact H.one_mem
  | swap_mul _ a b hab ih => exact H.mul_mem (hswap_all a b hab) ih

end Equiv.Perm

/-! ### 2. Wreath Product Finiteness, Explicit Generators, and Power Identities -/

/-- A permutation wreath product over a finite index type with finite base and top groups is
finite. -/
instance PermutationWreathProduct.instFinite {D Q X : Type*} [Group D] [Group Q]
    [MulAction Q X] [Finite X] [Finite D] [Finite Q] :
    Finite (TauCeti.PermutationWreathProduct D Q X) :=
  Finite.of_equiv ((X → D) × Q) SemidirectProduct.equivProd.symm

namespace WreathProduct

/-- First generator `x` of `TauCeti.WreathProduct (Equiv.Perm (Fin n)) (Fin m)` for `2 ≤ n` and
`2 ≤ m`, carrying `Equiv.swap 0 1` at base coordinate `1` and top permutation `(finRotate m)⁻¹`
when `Odd n ∨ Odd m` and `(Equiv.Perm.tailRotate m)⁻¹` otherwise. -/
def permGenX {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    TauCeti.WreathProduct (Equiv.Perm (Fin n)) (Fin m) :=
  ⟨Pi.mulSingle (M := fun _ : Fin m ↦ Equiv.Perm (Fin n)) ⟨1, hm⟩
      (Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩),
    if Odd n ∨ Odd m then (finRotate m)⁻¹ else (Equiv.Perm.tailRotate m)⁻¹⟩

/-- Definitional unfolding of `WreathProduct.permGenX`. -/
theorem permGenX_def {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    permGenX hn hm =
      ⟨Pi.mulSingle (M := fun _ : Fin m ↦ Equiv.Perm (Fin n)) ⟨1, hm⟩
          (Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩),
        if Odd n ∨ Odd m then (finRotate m)⁻¹ else (Equiv.Perm.tailRotate m)⁻¹⟩ := by rfl

@[simp, grind =] theorem permGenX_left {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (permGenX hn hm).left = Pi.mulSingle (M := fun _ : Fin m ↦ Equiv.Perm (Fin n)) ⟨1, hm⟩
      (Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩) := by rfl
@[simp, grind =] theorem permGenX_right {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (permGenX hn hm).right =
      if Odd n ∨ Odd m then (finRotate m)⁻¹ else (Equiv.Perm.tailRotate m)⁻¹ := by rfl

/-- Second generator `y` of `TauCeti.WreathProduct (Equiv.Perm (Fin n)) (Fin m)` for `2 ≤ m`,
carrying `(finRotate n)⁻¹` at base coordinate `0` and top transposition `Equiv.swap 0 1`. -/
def permGenY (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    TauCeti.WreathProduct (Equiv.Perm (Fin n)) (Fin m) :=
  ⟨Pi.mulSingle (M := fun _ : Fin m ↦ Equiv.Perm (Fin n)) ⟨0, by omega⟩ (finRotate n)⁻¹,
    Equiv.swap ⟨0, by omega⟩ ⟨1, hm⟩⟩

/-- Definitional unfolding of `WreathProduct.permGenY`. -/
theorem permGenY_def (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    permGenY n hm =
      ⟨Pi.mulSingle (M := fun _ : Fin m ↦ Equiv.Perm (Fin n)) ⟨0, by omega⟩ (finRotate n)⁻¹,
        Equiv.swap ⟨0, by omega⟩ ⟨1, hm⟩⟩ := by rfl

@[simp, grind =] theorem permGenY_left (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    (permGenY n hm).left =
      Pi.mulSingle (M := fun _ : Fin m ↦ Equiv.Perm (Fin n)) ⟨0, by omega⟩ (finRotate n)⁻¹ := by
  rfl
@[simp, grind =] theorem permGenY_right (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    (permGenY n hm).right = Equiv.swap ⟨0, by omega⟩ ⟨1, hm⟩ := by rfl

section WreathHelpers

private lemma list_prod_map_range_eq_one {M : Type*} [Monoid M] {f : ℕ → M} {N : ℕ}
    (h : ∀ j < N, f j = 1) : ((List.range N).map f).prod = 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)), h N (Nat.lt_succ_self N),
      mul_one]

private lemma list_prod_map_range_eq_single {M : Type*} [Monoid M] {f : ℕ → M} {d : M}
    (N k : ℕ) (hk : k < N) (hfk : f k = d) (hother : ∀ j < N, j ≠ k → f j = 1) :
    ((List.range N).map f).prod = d := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · rw [ih hlt (fun j hj hjk ↦ hother j (Nat.lt_succ_of_lt hj) hjk),
        hother N (Nat.lt_succ_self N) hlt.ne', mul_one]
    · rw [list_prod_map_range_eq_one (fun j hj ↦ hother j (Nat.lt_succ_of_lt hj) hj.ne), hfk,
        one_mul]

private lemma conj_inl_eq {D ι : Type*} [Group D] (g : TauCeti.WreathProduct D ι) (f : ι → D) :
    g * SemidirectProduct.inl f * g⁻¹ =
      SemidirectProduct.inl (fun i ↦ g.left i * f (g.right⁻¹ i) * (g.left i)⁻¹) := by
  apply SemidirectProduct.ext
  · funext i
    simp only [TauCeti.PermutationWreathProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, mul_one,
      TauCeti.PermutationWreathProduct.inv_left, Equiv.Perm.smul_def,
      Equiv.Perm.perm_apply_inv_self]
  · simp

private lemma inv_conj_inl_eq {D ι : Type*} [Group D] (g : TauCeti.WreathProduct D ι) (f : ι → D) :
    g⁻¹ * SemidirectProduct.inl f * g =
      SemidirectProduct.inl
        (fun i ↦ (g.left (g.right i))⁻¹ * f (g.right i) * g.left (g.right i)) := by
  simpa using conj_inl_eq g⁻¹ f

private lemma conj_inl_mulSingle {D ι : Type*} [Group D] [DecidableEq ι]
    (g : TauCeti.WreathProduct D ι) (j : ι) (d : D) :
    g * SemidirectProduct.inl (Pi.mulSingle j d) * g⁻¹ =
      SemidirectProduct.inl
        (Pi.mulSingle (g.right j) (g.left (g.right j) * d * (g.left (g.right j))⁻¹)) := by
  rw [conj_inl_eq]; congr 1; funext i
  rcases eq_or_ne i (g.right j) with rfl | hi
  · rw [Equiv.Perm.perm_inv_apply_self, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · have hne : g.right⁻¹ i ≠ j := fun h ↦ hi (by rw [← h, Equiv.Perm.perm_apply_inv_self])
    rw [Pi.mulSingle_eq_of_ne hne, mul_one, mul_inv_cancel, Pi.mulSingle_eq_of_ne hi]

private lemma eq_inl_of_right_eq_one {D ι : Type*} [Group D] {w : TauCeti.WreathProduct D ι}
    (hw : w.right = 1) : w = SemidirectProduct.inl w.left := by ext <;> simp [hw]

private lemma map_rightHom_closure_permGen_eq_top {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (Subgroup.closure {permGenX hn hm, permGenY n hm}).map SemidirectProduct.rightHom = ⊤ := by
  let M := Subgroup.closure {permGenX hn hm, permGenY n hm}
  have hx_mem : permGenX hn hm ∈ M := Subgroup.subset_closure (Set.mem_insert _ _)
  have hy_mem : permGenY n hm ∈ M :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hs_mem : Equiv.swap (⟨0, by omega⟩ : Fin m) ⟨1, hm⟩ ∈ M.map SemidirectProduct.rightHom :=
    ⟨permGenY n hm, hy_mem, permGenY_right n hm⟩
  have hrinv_mem : (permGenX hn hm).right⁻¹ ∈ M.map SemidirectProduct.rightHom :=
    ⟨(permGenX hn hm)⁻¹, M.inv_mem hx_mem, map_inv SemidirectProduct.rightHom _⟩
  rw [eq_top_iff]; by_cases hpar : Odd n ∨ Odd m
  · rw [← Equiv.Perm.closure_swap_finRotate_eq_top hm, Subgroup.closure_le]
    rintro σ (rfl | rfl); · exact hs_mem
    simpa [permGenX_right, hpar] using hrinv_mem
  · rw [← Equiv.Perm.closure_swap_tailRotate_eq_top hm, Subgroup.closure_le]
    rintro σ (rfl | rfl); · exact hs_mem
    simpa [permGenX_right, hpar] using hrinv_mem

private lemma exists_mem_closure_permGen_right_eq {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (σ : Equiv.Perm (Fin m)) :
    ∃ g ∈ Subgroup.closure {permGenX hn hm, permGenY n hm}, g.right = σ := by
  obtain ⟨g, hg, hgr⟩ : σ ∈ (Subgroup.closure {permGenX hn hm, permGenY n hm}).map
      SemidirectProduct.rightHom := by rw [map_rightHom_closure_permGen_eq_top hn hm]; trivial
  exact ⟨g, hg, hgr⟩

private lemma inl_mem_of_normal_of_mulSingle_mem {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {N : Subgroup (Equiv.Perm (Fin n))} [hN : N.Normal] {j₀ : Fin m}
    (hj₀ : ∀ a ∈ N, SemidirectProduct.inl
      (Pi.mulSingle (M := fun _ : Fin m ↦ Equiv.Perm (Fin n)) j₀ a) ∈
      Subgroup.closure {permGenX hn hm, permGenY n hm})
    {f : Fin m → Equiv.Perm (Fin n)} (hf : ∀ i : Fin m, f i ∈ N) :
    SemidirectProduct.inl f ∈ Subgroup.closure {permGenX hn hm, permGenY n hm} := by
  let M := Subgroup.closure {permGenX hn hm, permGenY n hm}
  refine Subgroup.pi_mem_of_mulSingle_mem (H := M.comap SemidirectProduct.inl) f fun i ↦ ?_
  obtain ⟨g, hgM, hgr⟩ := exists_mem_closure_permGen_right_eq hn hm (Equiv.swap j₀ i)
  let b : Equiv.Perm (Fin n) := (g.left i)⁻¹ * f i * g.left i
  have hbN : b ∈ N := by simpa [b, mul_assoc] using hN.conj_mem (f i) (hf i) (g.left i)⁻¹
  have hconj := M.mul_mem (M.mul_mem hgM (hj₀ b hbN)) (M.inv_mem hgM)
  rwa [conj_inl_mulSingle, show g.right j₀ = i by rw [hgr, Equiv.swap_apply_left],
    show g.left i * b * (g.left i)⁻¹ = f i by simp [b, mul_assoc]] at hconj

private lemma permGenY_sq (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    permGenY n hm ^ 2 = SemidirectProduct.inl (fun i : Fin m ↦
      if i = ⟨0, by omega⟩ ∨ i = ⟨1, hm⟩ then (finRotate n)⁻¹ else 1) := by
  rw [sq]; apply SemidirectProduct.ext
  · funext i
    rw [TauCeti.PermutationWreathProduct.mul_left, SemidirectProduct.left_inl]
    simp only [permGenY_left, permGenY_right, Equiv.swap_inv, Equiv.Perm.smul_def]
    have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, hm⟩ := Fin.ne_of_val_ne (by simp)
    rcases eq_or_ne i ⟨0, by omega⟩ with rfl | hi0
    · simp [h01, Equiv.swap_apply_left]
    · rcases eq_or_ne i ⟨1, hm⟩ with rfl | hi1
      · simp [h01.symm, Equiv.swap_apply_right]
      · simp [hi0, hi1, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
  · simp [permGenY_right]

private lemma permGenY_pow_four (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    permGenY n hm ^ 4 = SemidirectProduct.inl (fun i : Fin m ↦
      if i = ⟨0, by omega⟩ ∨ i = ⟨1, hm⟩ then ((finRotate n)⁻¹) ^ 2 else 1) := by
  rw [show permGenY n hm ^ 4 = (permGenY n hm ^ 2) ^ 2 by group, permGenY_sq, ← map_pow]
  congr 1; funext i; by_cases hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, hm⟩ <;> simp [hi]

private lemma permGenX_pow_self {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hpar : Odd n ∨ Odd m) :
    permGenX hn hm ^ m =
      SemidirectProduct.inl (fun _ : Fin m ↦ Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩) := by
  apply SemidirectProduct.ext
  · funext i
    rw [PermutationWreathProduct.pow_left_eq_list_prod, SemidirectProduct.left_inl,
      show (permGenX hn hm).right⁻¹ = finRotate m by simp [permGenX_right, hpar]]
    obtain ⟨k, hkm, hki, huniq⟩ := Equiv.Perm.exists_unique_finRotate_pow_eq i ⟨1, hm⟩
    refine list_prod_map_range_eq_single m k hkm (by simp [Equiv.Perm.smul_def, hki])
      fun j hjm hjk ↦ ?_
    have hne : (finRotate m ^ j) i ≠ ⟨1, hm⟩ := fun heq ↦ hjk (huniq j hjm heq)
    simp [Equiv.Perm.smul_def, hne]
  · rw [show (permGenX hn hm ^ m).right = (permGenX hn hm).right ^ m from
      map_pow SemidirectProduct.rightHom _ m, SemidirectProduct.right_inl]
    simp only [permGenX_right, hpar, ↓reduceIte, inv_pow, Equiv.Perm.finRotate_pow_self, inv_one]

private lemma permGenX_pow_pred {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hpar : ¬ (Odd n ∨ Odd m)) :
    permGenX hn hm ^ (m - 1) = SemidirectProduct.inl (fun i : Fin m ↦
      if i = ⟨0, by omega⟩ then 1 else Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩) := by
  rcases m with _ | l
  · omega
  have hl : 1 ≤ l := by omega
  apply SemidirectProduct.ext
  · funext i
    rw [PermutationWreathProduct.pow_left_eq_list_prod, SemidirectProduct.left_inl,
      show (permGenX hn hm).right⁻¹ = Equiv.Perm.tailRotate (l + 1) by simp [permGenX_right, hpar]]
    change ((List.range l).map fun k ↦
      (permGenX hn hm).left ((Equiv.Perm.tailRotate (l + 1) ^ k) i)).prod = _
    rw [show (⟨0, by omega⟩ : Fin (l + 1)) = 0 from rfl]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [↓reduceIte]
      refine list_prod_map_range_eq_one fun k _ ↦ ?_
      have h01 : (0 : Fin (l + 1)) ≠ ⟨1, hm⟩ := Fin.ne_of_val_ne (by simp)
      rw [Equiv.Perm.tailRotate_succ_pow_zero, permGenX_left]
      exact Pi.mulSingle_eq_of_ne h01 _
    · simp only [Fin.succ_ne_zero j, ↓reduceIte]
      obtain ⟨k, hkl, hkj, huniq⟩ := Equiv.Perm.exists_unique_finRotate_pow_eq j ⟨0, hl⟩
      have h1_eq : (⟨1, hm⟩ : Fin (l + 1)) = (⟨0, hl⟩ : Fin l).succ := rfl
      refine list_prod_map_range_eq_single l k hkl ?_ fun r hrl hrk ↦ ?_
      · rw [Equiv.Perm.tailRotate_succ_pow_succ, hkj, ← h1_eq, permGenX_left, Pi.mulSingle_eq_same]
      · rw [Equiv.Perm.tailRotate_succ_pow_succ, permGenX_left]
        exact Pi.mulSingle_eq_of_ne
          (fun heq ↦ hrk (huniq r hrl (Fin.succ_injective l (heq.trans h1_eq)))) _
  · change (permGenX hn hm ^ l).right = 1
    rw [show (permGenX hn hm ^ l).right = (permGenX hn hm).right ^ l from
      map_pow SemidirectProduct.rightHom _ l]
    simp only [permGenX_right, hpar, ↓reduceIte, inv_pow]
    exact inv_eq_one.mpr (Equiv.Perm.tailRotate_pow_pred (l + 1))

private lemma permGenX_mul_permGenY_fin2 {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    permGenX hn (by decide : 2 ≤ 2) * permGenY n (by decide : 2 ≤ 2) =
      SemidirectProduct.inl
        (Pi.mulSingle (M := fun _ : Fin 2 ↦ Equiv.Perm (Fin n)) 1
          (Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩ * (finRotate n)⁻¹)) := by
  have hpar : Odd n ∨ Odd 2 := Or.inl hodd
  apply SemidirectProduct.ext
  · funext i; rw [TauCeti.PermutationWreathProduct.mul_left, SemidirectProduct.left_inl]
    simp only [permGenX_left, permGenX_right, hpar, ↓reduceIte, inv_inv, permGenY_left,
      Equiv.Perm.smul_def]
    rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
    fin_cases i <;> simp
  · simp only [SemidirectProduct.mul_right, permGenX_right, hpar, ↓reduceIte, permGenY_right,
      SemidirectProduct.right_inl]
    rw [Equiv.Perm.finRotate_inv_mul_swap_eq_tailRotate_inv (by decide),
      Equiv.Perm.tailRotate_two, inv_one]

private lemma finRotate_zero_eq_one {m : ℕ} (hm : 2 ≤ m) :
    finRotate m ⟨0, by omega⟩ = ⟨1, hm⟩ := by
  rcases m with _ | k; · omega
  exact finRotate_of_lt (by omega : 0 < k)
private lemma finRotate_one_eq_two {m : ℕ} (hm3 : 3 ≤ m) :
    finRotate m ⟨1, by omega⟩ = ⟨2, hm3⟩ := by
  rcases m with _ | k; · omega
  exact finRotate_of_lt (by omega : 1 < k)
private lemma finRotate_inv_eq_zero_iff {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    (finRotate m)⁻¹ i = ⟨0, by omega⟩ ↔ i = ⟨1, hm⟩ :=
  ⟨fun h ↦ by
      have h' := congrArg (finRotate m) h
      rwa [Equiv.Perm.perm_apply_inv_self, finRotate_zero_eq_one hm] at h',
    fun h ↦ (finRotate m).injective
      (by rw [Equiv.Perm.perm_apply_inv_self, h, finRotate_zero_eq_one hm])⟩
private lemma finRotate_inv_eq_one_iff {m : ℕ} (hm3 : 3 ≤ m) (i : Fin m) :
    (finRotate m)⁻¹ i = ⟨1, by omega⟩ ↔ i = ⟨2, hm3⟩ :=
  ⟨fun h ↦ by
      have h' := congrArg (finRotate m) h
      rwa [Equiv.Perm.perm_apply_inv_self, finRotate_one_eq_two hm3] at h',
    fun h ↦ (finRotate m).injective
      (by rw [Equiv.Perm.perm_apply_inv_self, h, finRotate_one_eq_two hm3])⟩

private lemma triple_shift_mem_closure {n m : ℕ} (hn : 2 ≤ n) (hm3 : 3 ≤ m)
    (hpar : Odd n ∨ Odd m) (c : Equiv.Perm (Fin n))
    (hcM : SemidirectProduct.inl
      (fun i : Fin m ↦ if i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ then c else 1) ∈
      Subgroup.closure {permGenX hn (by omega), permGenY n (by omega)}) :
    let hm : 2 ≤ m := by omega
    let s : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩
    let M := Subgroup.closure {permGenX hn hm, permGenY n hm}
    SemidirectProduct.inl (fun i : Fin m ↦
      if i = ⟨1, hm⟩ then c else if i = ⟨2, hm3⟩ then s * c * s else 1) ∈ M ∧
    SemidirectProduct.inl (Pi.mulSingle (M := fun _ : Fin m ↦ Equiv.Perm (Fin n))
      ⟨2, hm3⟩ ((s * c * s) ^ 2)) ∈ M := by
  intro hm s M
  have hxM : permGenX hn hm ∈ M := Subgroup.subset_closure (Set.mem_insert _ _)
  have hyM : permGenY n hm ∈ M :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, hm⟩ := Fin.ne_of_val_ne (by simp)
  have h02 : (⟨0, by omega⟩ : Fin m) ≠ ⟨2, hm3⟩ := Fin.ne_of_val_ne (by simp)
  have h12 : (⟨1, hm⟩ : Fin m) ≠ ⟨2, hm3⟩ := Fin.ne_of_val_ne (by simp)
  let f₀ : Fin m → Equiv.Perm (Fin n) :=
    fun i ↦ if i = ⟨0, by omega⟩ ∨ i = ⟨1, hm⟩ then c else 1
  let f₁ : Fin m → Equiv.Perm (Fin n) :=
    fun i ↦ if i = ⟨1, hm⟩ then c else if i = ⟨2, hm3⟩ then s * c * s else 1
  let f₂ : Fin m → Equiv.Perm (Fin n) :=
    fun i ↦ if i = ⟨0, by omega⟩ then c else if i = ⟨2, hm3⟩ then s * c * s else 1
  have hu₁M : SemidirectProduct.inl f₁ ∈ M := by
    have hconj := M.mul_mem (M.mul_mem (M.inv_mem hxM) hcM) hxM
    rw [inv_conj_inl_eq] at hconj
    convert hconj using 2; funext i
    simp only [permGenX_right, hpar, ↓reduceIte, permGenX_left]
    rcases eq_or_ne i ⟨1, hm⟩ with rfl | hi1
    · rw [(finRotate_inv_eq_zero_iff hm _).mpr rfl]; simp [f₁, h01]
    · rcases eq_or_ne i ⟨2, hm3⟩ with rfl | hi2
      · rw [(finRotate_inv_eq_one_iff hm3 _).mpr rfl]; simp [f₁, s]
      · have hr_ne0 : (finRotate m)⁻¹ i ≠ ⟨0, by omega⟩ :=
          mt (finRotate_inv_eq_zero_iff hm i).mp hi1
        have hr_ne1 : (finRotate m)⁻¹ i ≠ ⟨1, hm⟩ :=
          mt (finRotate_inv_eq_one_iff hm3 i).mp hi2
        simp only [f₁, hi1, hi2, hr_ne0, hr_ne1, or_self, ↓reduceIte, mul_one, inv_mul_cancel]
  have hu₂M : SemidirectProduct.inl f₂ ∈ M := by
    have hconj := M.mul_mem (M.mul_mem (M.inv_mem hyM) hu₁M) hyM
    rw [inv_conj_inl_eq] at hconj
    convert hconj using 2; funext i
    simp only [permGenY_right, permGenY_left]
    rcases eq_or_ne i ⟨0, by omega⟩ with rfl | hi0
    · simp [f₁, f₂, Equiv.swap_apply_left, h01.symm]
    · rcases eq_or_ne i ⟨1, hm⟩ with rfl | hi1
      · simp [f₁, f₂, Equiv.swap_apply_right, h01, h02]
      · rcases eq_or_ne i ⟨2, hm3⟩ with rfl | hi2
        · simp [f₁, f₂, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm, h02.symm, h12.symm]
        · simp [f₁, f₂, hi0, hi1, hi2, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
  refine ⟨hu₁M, ?_⟩
  have hprodM := M.mul_mem (M.mul_mem (M.inv_mem hcM) hu₁M) hu₂M
  rw [← map_inv, ← map_mul, ← map_mul] at hprodM
  convert hprodM using 2; funext i
  rcases eq_or_ne i ⟨0, by omega⟩ with rfl | hi0
  · simp [f₁, f₂, h01, h02]
  · rcases eq_or_ne i ⟨1, hm⟩ with rfl | hi1
    · simp [f₁, f₂, h12]
    · rcases eq_or_ne i ⟨2, hm3⟩ with rfl | hi2
      · simp [f₁, f₂, h02.symm, h12.symm, sq]
      · simp [f₁, f₂, hi0, hi1, hi2]

end WreathHelpers

/-! ### 3. Containment of the Alternating Base Subgroup -/

section EvenBaseContainment

private lemma evenBase_le_of_eq_two {m : ℕ} (hm : 2 ≤ m)
    {f : Fin m → Equiv.Perm (Fin 2)} (hf : ∀ i : Fin m, f i ∈ alternatingGroup (Fin 2)) :
    SemidirectProduct.inl f ∈ Subgroup.closure {permGenX le_rfl hm, permGenY 2 hm} := by
  have hbot : alternatingGroup (Fin 2) = ⊥ := alternatingGroup.eq_bot_of_card_le_two (by simp)
  rw [show f = 1 from funext fun i ↦ Subgroup.mem_bot.mp (hbot ▸ hf i), map_one]
  exact Subgroup.one_mem _

private lemma exists_pow_finRotate_inv_fin3 {a : Equiv.Perm (Fin 3)}
    (ha : a ∈ alternatingGroup (Fin 3)) : ∃ k : ℕ, ((finRotate 3)⁻¹) ^ k = a := by
  rw [Equiv.Perm.mem_alternatingGroup] at ha
  have hex : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 →
      ∃ k : Fin 3, ((finRotate 3)⁻¹) ^ k.val = σ := by decide
  obtain ⟨k, hk⟩ := hex a ha; exact ⟨k.val, hk⟩

private lemma fin3_m2_cycle_eq :
    (Equiv.swap (0 : Fin 3) 1 * (finRotate 3)⁻¹) *
      ((finRotate 3)⁻¹ * (Equiv.swap 0 1 * (finRotate 3)⁻¹) * finRotate 3) =
      (finRotate 3)⁻¹ := by decide

private lemma fin3_swap_conj_sq :
    (Equiv.swap (0 : Fin 3) 1 * (finRotate 3)⁻¹ * Equiv.swap 0 1) ^ 2 =
      (finRotate 3)⁻¹ := by decide

private lemma evenBase_le_fin3_fin2
    {f : Fin 2 → Equiv.Perm (Fin 3)} (hf : ∀ i : Fin 2, f i ∈ alternatingGroup (Fin 3)) :
    SemidirectProduct.inl f ∈
      Subgroup.closure {permGenX (by decide : 2 ≤ 3) (by decide : 2 ≤ 2),
        permGenY 3 (by decide : 2 ≤ 2)} := by
  let hn : 2 ≤ 3 := by decide
  let hm : 2 ≤ 2 := by decide
  let M := Subgroup.closure {permGenX hn hm, permGenY 3 hm}
  have hxM : permGenX hn hm ∈ M := Subgroup.subset_closure (Set.mem_insert _ _)
  have hyM : permGenY 3 hm ∈ M :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let xy := permGenX hn hm * permGenY 3 hm
  have hy2_eq : permGenY 3 hm ^ 2 =
      SemidirectProduct.inl (fun _ : Fin 2 ↦ (finRotate 3)⁻¹) := by
    rw [permGenY_sq]; congr 1; funext i
    rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, show (⟨1, hm⟩ : Fin 2) = 1 from rfl]
    fin_cases i <;> simp
  have hxy_M : xy ∈ M := M.mul_mem hxM hyM
  have hy2_M : permGenY 3 hm ^ 2 ∈ M := M.pow_mem hyM 2
  have hprod_M : xy * (permGenY 3 hm ^ 2 * xy * (permGenY 3 hm ^ 2)⁻¹) ∈ M :=
    M.mul_mem hxy_M (M.mul_mem (M.mul_mem hy2_M hxy_M) (M.inv_mem hy2_M))
  have hprod_eq : xy * (permGenY 3 hm ^ 2 * xy * (permGenY 3 hm ^ 2)⁻¹) =
      SemidirectProduct.inl
        (Pi.mulSingle (M := fun _ : Fin 2 ↦ Equiv.Perm (Fin 3)) 1 (finRotate 3)⁻¹) := by
    rw [hy2_eq, show xy = _ from permGenX_mul_permGenY_fin2 hn ⟨1, rfl⟩,
      ← map_inv, ← map_mul, ← map_mul, ← map_mul]
    congr 1; funext i; fin_cases i
    · simp
    · simp only [Pi.mul_apply, Pi.inv_apply, inv_inv]; exact fin3_m2_cycle_eq
  rw [hprod_eq] at hprod_M
  refine inl_mem_of_normal_of_mulSingle_mem hn hm (j₀ := (1 : Fin 2)) (fun a ha ↦ ?_) hf
  obtain ⟨k, rfl⟩ := exists_pow_finRotate_inv_fin3 ha
  rw [Pi.mulSingle_pow, map_pow]; exact M.pow_mem hprod_M k

private lemma evenBase_le_fin3_of_three_le {m : ℕ} (hm3 : 3 ≤ m)
    {f : Fin m → Equiv.Perm (Fin 3)} (hf : ∀ i : Fin m, f i ∈ alternatingGroup (Fin 3)) :
    SemidirectProduct.inl f ∈
      Subgroup.closure {permGenX (by decide : 2 ≤ 3) (by omega), permGenY 3 (by omega)} := by
  let hn : 2 ≤ 3 := by decide
  let hm : 2 ≤ m := by omega
  let M := Subgroup.closure {permGenX hn hm, permGenY 3 hm}
  have hyM : permGenY 3 hm ∈ M :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hy2_M : SemidirectProduct.inl
      (fun i : Fin m ↦ if i = ⟨0, by omega⟩ ∨ i = ⟨1, hm⟩ then (finRotate 3)⁻¹ else 1) ∈ M := by
    rw [← permGenY_sq 3 hm]; exact M.pow_mem hyM 2
  obtain ⟨-, hc2_M⟩ := triple_shift_mem_closure hn hm3 (Or.inl ⟨1, rfl⟩) (finRotate 3)⁻¹ hy2_M
  rw [show (Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩ * (finRotate 3)⁻¹ *
    Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩) ^ 2 = (finRotate 3)⁻¹ from fin3_swap_conj_sq] at hc2_M
  refine inl_mem_of_normal_of_mulSingle_mem hn hm (j₀ := ⟨2, hm3⟩) (fun a ha ↦ ?_) hf
  obtain ⟨k, rfl⟩ := exists_pow_finRotate_inv_fin3 ha
  rw [Pi.mulSingle_pow, map_pow]; exact M.pow_mem hc2_M k

private lemma mem_closure_alternatingGroup_fin4 {H : Subgroup (Equiv.Perm (Fin 4))}
    (hc : Equiv.swap 0 2 * Equiv.swap 0 3 ∈ H) (hv : Equiv.swap 0 1 * Equiv.swap 2 3 ∈ H)
    {a : Equiv.Perm (Fin 4)} (ha : a ∈ alternatingGroup (Fin 4)) : a ∈ H := by
  rw [Equiv.Perm.mem_alternatingGroup] at ha
  let c : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 0 3
  let v : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hex : ∀ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 →
      ∃ (i : Fin 3) (j k : Fin 2), c ^ i.val * v ^ j.val * (c * v * c ^ 2) ^ k.val = σ := by
    decide
  obtain ⟨i, j, k, rfl⟩ := hex a ha
  exact H.mul_mem (H.mul_mem (H.pow_mem hc i.val) (H.pow_mem hv j.val))
    (H.pow_mem (H.mul_mem (H.mul_mem hc hv) (H.pow_mem hc 2)) k.val)

private lemma fin4_rot_inv_pow_four : ((finRotate 4)⁻¹) ^ 4 = 1 := by decide
private lemma fin4_swap_rot_inv_pow_four :
    (Equiv.swap (0 : Fin 4) 1 * (finRotate 4)⁻¹) ^ 4 = Equiv.swap 0 2 * Equiv.swap 0 3 := by
  decide
private lemma fin4_conj_rot_sq_swap :
    (((finRotate 4)⁻¹) ^ 2)⁻¹ * Equiv.swap (0 : Fin 4) 1 * ((finRotate 4)⁻¹) ^ 2 *
      Equiv.swap 0 1 = Equiv.swap 0 1 * Equiv.swap 2 3 := by decide
private lemma fin4_swap_conj_odd_sq :
    Equiv.swap (0 : Fin 4) 1 *
      ((Equiv.swap 0 1 * (Equiv.swap 0 1 * (finRotate 4)⁻¹) ^ 2 * Equiv.swap 0 1) ^ 2) *
      Equiv.swap 0 1 = Equiv.swap 0 2 * Equiv.swap 0 3 := by decide
private lemma fin4_conj_c0_v :
    ((Equiv.swap (0 : Fin 4) 1 * (finRotate 4)⁻¹) ^ 2)⁻¹ * (Equiv.swap 0 1 * Equiv.swap 2 3) *
      (Equiv.swap 0 1 * (finRotate 4)⁻¹) ^ 2 * (Equiv.swap 0 1 * Equiv.swap 2 3) =
      Equiv.swap 0 3 * Equiv.swap 1 2 := by decide
private lemma fin4_conj_c_v' :
    (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 3) * (Equiv.swap 0 3 * Equiv.swap 1 2) *
      (Equiv.swap 0 2 * Equiv.swap 0 3) ^ 2 = Equiv.swap 0 1 * Equiv.swap 2 3 := by decide

private lemma evenBase_le_fin4_even {m : ℕ} (hm : 2 ≤ m) (hpar : ¬ Odd m)
    {f : Fin m → Equiv.Perm (Fin 4)} (hf : ∀ i : Fin m, f i ∈ alternatingGroup (Fin 4)) :
    SemidirectProduct.inl f ∈
      Subgroup.closure {permGenX (by decide : 2 ≤ 4) hm, permGenY 4 hm} := by
  let hn : 2 ≤ 4 := by decide
  let M := Subgroup.closure {permGenX hn hm, permGenY 4 hm}
  have hxM : permGenX hn hm ∈ M := Subgroup.subset_closure (Set.mem_insert _ _)
  have hyM : permGenY 4 hm ∈ M :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hno_odd : ¬ (Odd 4 ∨ Odd m) := not_or.mpr ⟨by decide, hpar⟩
  have hxm1_M : permGenX hn hm ^ (m - 1) ∈ M := M.pow_mem hxM (m - 1)
  have hy4_M : permGenY 4 hm ^ 4 ∈ M := M.pow_mem hyM 4
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, hm⟩ := Fin.ne_of_val_ne (by simp)
  have hz_M : SemidirectProduct.inl (Pi.mulSingle (M := fun _ : Fin m ↦ Equiv.Perm (Fin 4))
      ⟨1, hm⟩ (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 3)) ∈ M := by
    have hmem : (permGenX hn hm ^ (m - 1) * permGenY 4 hm ^ 2) ^ 4 ∈ M :=
      M.pow_mem (M.mul_mem hxm1_M (M.pow_mem hyM 2)) 4
    simp only [permGenX_pow_pred hn hm hno_odd, permGenY_sq, ← map_mul, ← map_pow] at hmem
    convert hmem using 2; funext i
    rcases eq_or_ne i ⟨0, by omega⟩ with rfl | hi0
    · simpa [h01, inv_pow] using fin4_rot_inv_pow_four.symm
    · rcases eq_or_ne i ⟨1, hm⟩ with rfl | hi1
      · simpa [h01.symm] using fin4_swap_rot_inv_pow_four.symm
      · simpa [hi0, hi1] using (by decide : (1 : Equiv.Perm (Fin 4)) = (Equiv.swap 0 1) ^ 4)
  have hw_M : SemidirectProduct.inl (Pi.mulSingle (M := fun _ : Fin m ↦ Equiv.Perm (Fin 4))
      ⟨1, hm⟩ (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3)) ∈ M := by
    have hmem := M.mul_mem (M.mul_mem (M.mul_mem (M.inv_mem hy4_M) hxm1_M) hy4_M) hxm1_M
    simp only [permGenY_pow_four, permGenX_pow_pred hn hm hno_odd, ← map_inv, ← map_mul] at hmem
    convert hmem using 2; funext i
    rcases eq_or_ne i ⟨0, by omega⟩ with rfl | hi0
    · simp [h01]
    · rcases eq_or_ne i ⟨1, hm⟩ with rfl | hi1
      · simpa [h01.symm] using fin4_conj_rot_sq_swap.symm
      · simp [hi0, hi1]
  let H := M.comap (SemidirectProduct.inl.comp
    (MonoidHom.mulSingle (fun _ : Fin m ↦ Equiv.Perm (Fin 4)) ⟨1, hm⟩))
  exact inl_mem_of_normal_of_mulSingle_mem hn hm (j₀ := ⟨1, hm⟩)
    (fun a ha ↦ mem_closure_alternatingGroup_fin4 (H := H) hz_M hw_M ha) hf

private lemma evenBase_le_fin4_odd {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m)
    {f : Fin m → Equiv.Perm (Fin 4)} (hf : ∀ i : Fin m, f i ∈ alternatingGroup (Fin 4)) :
    SemidirectProduct.inl f ∈
      Subgroup.closure {permGenX (by decide : 2 ≤ 4) hm, permGenY 4 hm} := by
  have hm3 : 3 ≤ m := by obtain ⟨k, rfl⟩ := hodd; omega
  let hn : 2 ≤ 4 := by decide
  let M := Subgroup.closure {permGenX hn hm, permGenY 4 hm}
  have hxM : permGenX hn hm ∈ M := Subgroup.subset_closure (Set.mem_insert _ _)
  have hyM : permGenY 4 hm ∈ M :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hpar : Odd 4 ∨ Odd m := Or.inr hodd
  have hxm_M : permGenX hn hm ^ m ∈ M := M.pow_mem hxM m
  have hy4_M : permGenY 4 hm ^ 4 ∈ M := M.pow_mem hyM 4
  let c₀ : Equiv.Perm (Fin 4) := (Equiv.swap 0 1 * (finRotate 4)⁻¹) ^ 2
  have hz₁_M : SemidirectProduct.inl
      (fun i : Fin m ↦ if i = ⟨0, by omega⟩ ∨ i = ⟨1, hm⟩ then c₀ else 1) ∈ M := by
    have hmem := M.pow_mem (M.mul_mem hxm_M (M.pow_mem hyM 2)) 2
    simp only [permGenX_pow_self hn hm hpar, permGenY_sq, ← map_mul, ← map_pow] at hmem
    convert hmem using 2; funext i
    by_cases hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, hm⟩
    · simp [hi, c₀]
    · simpa [hi] using (by decide : (1 : Equiv.Perm (Fin 4)) = (Equiv.swap 0 1) ^ 2)
  obtain ⟨hu₁_M, hc₂_M⟩ := triple_shift_mem_closure hn hm3 hpar c₀ hz₁_M
  have hc₁_M : SemidirectProduct.inl (Pi.mulSingle (M := fun _ : Fin m ↦ Equiv.Perm (Fin 4))
      ⟨1, hm⟩ (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 3)) ∈ M := by
    have hconj := M.mul_mem (M.mul_mem hxM hc₂_M) (M.inv_mem hxM)
    rw [conj_inl_mulSingle] at hconj
    have hr2 : (permGenX hn hm).right ⟨2, hm3⟩ = ⟨1, hm⟩ := by
      simp only [permGenX_right, hpar, ↓reduceIte]
      exact (finRotate_inv_eq_one_iff hm3 _).mpr rfl
    rw [hr2, permGenX_left, Pi.mulSingle_eq_same, Equiv.swap_inv] at hconj
    exact fin4_swap_conj_odd_sq ▸ hconj
  let f_w₁ : Fin m → Equiv.Perm (Fin 4) := fun i ↦
    if i = ⟨0, by omega⟩ ∨ i = ⟨1, hm⟩ then Equiv.swap 0 1 * Equiv.swap 2 3 else 1
  have hw₁_M : SemidirectProduct.inl f_w₁ ∈ M := by
    have hmem := M.mul_mem (M.mul_mem (M.mul_mem (M.inv_mem hy4_M) hxm_M) hy4_M) hxm_M
    simp only [permGenY_pow_four, permGenX_pow_self hn hm hpar, ← map_inv, ← map_mul] at hmem
    convert hmem using 2; funext i
    by_cases hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, hm⟩
    · simpa [f_w₁, hi] using fin4_conj_rot_sq_swap.symm
    · simp [f_w₁, hi]
  have hw_s_M : SemidirectProduct.inl (Pi.mulSingle (M := fun _ : Fin m ↦ Equiv.Perm (Fin 4))
      ⟨1, hm⟩ (Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2)) ∈ M := by
    have hmem := M.mul_mem (M.mul_mem (M.mul_mem (M.inv_mem hu₁_M) hw₁_M) hu₁_M) hw₁_M
    rw [← map_inv, ← map_mul, ← map_mul, ← map_mul] at hmem
    convert hmem using 2; funext i
    have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, hm⟩ := Fin.ne_of_val_ne (by simp)
    have h02 : (⟨0, by omega⟩ : Fin m) ≠ ⟨2, hm3⟩ := Fin.ne_of_val_ne (by simp)
    rcases eq_or_ne i ⟨0, by omega⟩ with rfl | hi0
    · simpa [f_w₁, h01, h02] using
        (by decide : (1 : Equiv.Perm (Fin 4)) =
          (Equiv.swap 0 1 * Equiv.swap 2 3) * (Equiv.swap 0 1 * Equiv.swap 2 3))
    · rcases eq_or_ne i ⟨1, hm⟩ with rfl | hi1
      · simpa [f_w₁, c₀] using fin4_conj_c0_v.symm
      · simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_of_ne hi1, f_w₁, hi0, hi1,
          or_self, ↓reduceIte, mul_one, inv_mul_cancel]
  let H := M.comap (SemidirectProduct.inl.comp
    (MonoidHom.mulSingle (fun _ : Fin m ↦ Equiv.Perm (Fin 4)) ⟨1, hm⟩))
  have hcH : Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 3 ∈ H := hc₁_M
  have hvH : Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 ∈ H := by
    rw [← fin4_conj_c_v']; exact H.mul_mem (H.mul_mem hcH hw_s_M) (H.pow_mem hcH 2)
  exact inl_mem_of_normal_of_mulSingle_mem hn hm (j₀ := ⟨1, hm⟩)
    (fun a ha ↦ mem_closure_alternatingGroup_fin4 hcH hvH ha) hf

private lemma isNonabelianSimple_alternatingGroup {n : ℕ} (hn : 5 ≤ n) :
    Group.IsNonabelianSimple (alternatingGroup (Fin n)) := by
  have hcard : 5 ≤ Nat.card (Fin n) := by simpa using hn
  have : IsSimpleGroup (alternatingGroup (Fin n)) := alternatingGroup.isSimpleGroup hcard
  refine ⟨fun hc ↦ ?_⟩
  have hle := alternatingGroup.isMulCommutative_iff_card_le_three.mp hc
  rw [Nat.card_fin] at hle; omega

private lemma isSubdirect_base_closure {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Subgroup.IsSubdirect
      ((Subgroup.closure {permGenX hn hm, permGenY n hm}).comap SemidirectProduct.inl) := by
  let M := Subgroup.closure {permGenX hn hm, permGenY n hm}
  let Q : Subgroup (Fin m → Equiv.Perm (Fin n)) := M.comap SemidirectProduct.inl
  have hxM : permGenX hn hm ∈ M := Subgroup.subset_closure (Set.mem_insert _ _)
  have hyM : permGenY n hm ∈ M :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hQ1_swap : Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, hn⟩ ∈
      Q.map (Pi.evalMonoidHom (fun _ : Fin m ↦ Equiv.Perm (Fin n)) ⟨1, hm⟩) := by
    by_cases hpar : Odd n ∨ Odd m
    · refine ⟨fun _ ↦ Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩, ?_, rfl⟩
      change SemidirectProduct.inl _ ∈ M
      rw [← permGenX_pow_self hn hm hpar]; exact M.pow_mem hxM m
    · refine ⟨fun i ↦ if i = ⟨0, by omega⟩ then 1 else Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩, ?_, ?_⟩
      · change SemidirectProduct.inl _ ∈ M
        rw [← permGenX_pow_pred hn hm hpar]; exact M.pow_mem hxM (m - 1)
      · have h10 : (⟨1, hm⟩ : Fin m) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by simp)
        simp [h10]
  have hQ1_rot : finRotate n ∈
      Q.map (Pi.evalMonoidHom (fun _ : Fin m ↦ Equiv.Perm (Fin n)) ⟨1, hm⟩) := by
    have hinv : (finRotate n)⁻¹ ∈
        Q.map (Pi.evalMonoidHom (fun _ : Fin m ↦ Equiv.Perm (Fin n)) ⟨1, hm⟩) := by
      refine ⟨fun i ↦ if i = ⟨0, by omega⟩ ∨ i = ⟨1, hm⟩ then (finRotate n)⁻¹ else 1, ?_, by simp⟩
      change SemidirectProduct.inl _ ∈ M
      rw [← permGenY_sq n hm]; exact M.pow_mem hyM 2
    simpa using Subgroup.inv_mem _ hinv
  have hQ1_top : Q.map (Pi.evalMonoidHom (fun _ : Fin m ↦ Equiv.Perm (Fin n)) ⟨1, hm⟩) = ⊤ := by
    rw [eq_top_iff, ← Equiv.Perm.closure_swap_finRotate_eq_top hn, Subgroup.closure_le]
    rintro τ (rfl | rfl)
    · exact hQ1_swap
    · exact hQ1_rot
  rw [Subgroup.isSubdirect_iff_surjective]; intro i τ
  obtain ⟨g, hgM, hgr⟩ := exists_mem_closure_permGen_right_eq hn hm (Equiv.swap i ⟨1, hm⟩)
  have hg_inv : g.right⁻¹ i = ⟨1, hm⟩ := by rw [hgr, Equiv.swap_inv, Equiv.swap_apply_left]
  obtain ⟨q, hqQ, hq1⟩ : (g.left i)⁻¹ * τ * g.left i ∈
      Q.map (Pi.evalMonoidHom (fun _ : Fin m ↦ Equiv.Perm (Fin n)) ⟨1, hm⟩) := by
    rw [hQ1_top]; trivial
  change q ⟨1, hm⟩ = (g.left i)⁻¹ * τ * g.left i at hq1
  have hconj_M := M.mul_mem (M.mul_mem hgM hqQ) (M.inv_mem hgM)
  rw [conj_inl_eq] at hconj_M
  refine ⟨⟨fun j ↦ g.left j * q (g.right⁻¹ j) * (g.left j)⁻¹, hconj_M⟩, ?_⟩
  change g.left i * q (g.right⁻¹ i) * (g.left i)⁻¹ = τ
  rw [hg_inv, hq1]; group

private lemma sq_mem_alternatingGroup {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    σ ^ 2 ∈ alternatingGroup α := by
  rw [Equiv.Perm.mem_alternatingGroup, map_pow]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma finRotate_inv_sq_ne_one {n : ℕ} (hn : 5 ≤ n) : ((finRotate n)⁻¹) ^ 2 ≠ 1 := by
  intro h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin n) ↦ (σ ⟨0, by omega⟩).val)
    (by simpa [inv_pow] using inv_eq_one.mp h : (finRotate n) ^ 2 = 1)
  rw [Equiv.Perm.val_finRotate_pow (by omega), Equiv.Perm.one_apply] at h0
  simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 2 < n)] at h0; omega

private lemma swap_mul_finRotate_inv_sq_ne_one {n : ℕ} (hn : 4 ≤ n) :
    (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ * (finRotate n)⁻¹) ^ 2 ≠ 1 := by
  rcases n with _ | _ | _ | _ | k <;> try omega
  intro h
  let s : Equiv.Perm (Fin (k + 4)) := Equiv.swap 0 1 * (finRotate (k + 4))⁻¹
  have hs0 : s 0 = Fin.last (k + 3) := by
    have hr0 : (finRotate (k + 4))⁻¹ 0 = Fin.last (k + 3) :=
      (finRotate (k + 4)).injective (by rw [Equiv.Perm.perm_apply_inv_self, finRotate_last])
    change Equiv.swap (0 : Fin (k + 4)) 1 ((finRotate (k + 4))⁻¹ 0) = _
    rw [hr0]
    exact Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
  have hslast : s (Fin.last (k + 3)) = ⟨k + 2, by omega⟩ := by
    have hrl : (finRotate (k + 4))⁻¹ (Fin.last (k + 3)) = ⟨k + 2, by omega⟩ :=
      (finRotate (k + 4)).injective (by
        rw [Equiv.Perm.perm_apply_inv_self]
        exact (finRotate_of_lt (by omega : k + 2 < k + 3)).symm)
    change Equiv.swap (0 : Fin (k + 4)) 1 ((finRotate (k + 4))⁻¹ (Fin.last (k + 3))) = _
    rw [hrl]
    exact Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
  have h0 := congrArg (fun σ : Equiv.Perm (Fin (k + 4)) ↦ (σ 0).val) h
  rw [show (Equiv.swap (⟨0, by omega⟩ : Fin (k + 4)) ⟨1, by omega⟩ * (finRotate (k + 4))⁻¹) = s
    from rfl, sq, Equiv.Perm.mul_apply, hs0, hslast, Equiv.Perm.one_apply] at h0
  simp at h0

private lemma isSubdirect_alt_closure {n m : ℕ} (hn5 : 5 ≤ n) (hm : 2 ≤ m) :
    Subgroup.IsSubdirect
      (((Subgroup.closure {permGenX (by omega : 2 ≤ n) hm, permGenY n hm}).comap
        SemidirectProduct.inl).comap
          (MonoidHom.piMap fun _ : Fin m ↦ (alternatingGroup (Fin n)).subtype)) := by
  let hn : 2 ≤ n := by omega
  let Q := (Subgroup.closure {permGenX hn hm, permGenY n hm}).comap SemidirectProduct.inl
  let R := Q.comap (MonoidHom.piMap fun _ : Fin m ↦ (alternatingGroup (Fin n)).subtype)
  have hQ_surj := Subgroup.isSubdirect_iff_surjective.mp (isSubdirect_base_closure hn hm)
  rw [Subgroup.isSubdirect_iff_surjective]; intro i a
  have ha_comm : (a : Equiv.Perm (Fin n)) ∈ commutator (Equiv.Perm (Fin n)) := by
    rw [alternatingGroup.commutator_perm_eq (by simpa using hn5)]; exact a.2
  suffices ∀ x ∈ commutator (Equiv.Perm (Fin n)), ∃ r : R, (r.1 i : Equiv.Perm (Fin n)) = x by
    obtain ⟨r, hr⟩ := this a.1 ha_comm; exact ⟨r, Subtype.ext hr⟩
  intro x hx; rw [commutator_eq_closure] at hx
  refine Subgroup.closure_induction ?_ ⟨1, rfl⟩ ?_ ?_ hx
  · rintro _ ⟨u, v, rfl⟩
    obtain ⟨qu, hqu⟩ := hQ_surj i u; obtain ⟨qv, hqv⟩ := hQ_surj i v
    change qu.1 i = u at hqu; change qv.1 i = v at hqv
    have hcomm_mem : ⁅qu.1, qv.1⁆ ∈ Q :=
      Q.mul_mem (Q.mul_mem (Q.mul_mem qu.2 qv.2) (Q.inv_mem qu.2)) (Q.inv_mem qv.2)
    have hall_alt (j : Fin m) : ⁅qu.1 j, qv.1 j⁆ ∈ alternatingGroup (Fin n) :=
      alternatingGroup.commutator_perm_le (Subgroup.commutator_mem_commutator
        (Subgroup.mem_top _) (Subgroup.mem_top _))
    exact ⟨⟨fun j ↦ ⟨⁅qu.1 j, qv.1 j⁆, hall_alt j⟩, hcomm_mem⟩, by
      change ⁅qu.1 i, qv.1 i⁆ = ⁅u, v⁆; rw [hqu, hqv]⟩
  · rintro x₁ x₂ _ _ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
    exact ⟨r₁ * r₂, by
      change (r₁.1 i : Equiv.Perm (Fin n)) * (r₂.1 i : Equiv.Perm (Fin n)) = x₁ * x₂
      rw [hr₁, hr₂]⟩
  · rintro x₁ _ ⟨r₁, hr₁⟩
    exact ⟨r₁⁻¹, by change ((r₁.1 i : Equiv.Perm (Fin n)))⁻¹ = x₁⁻¹; rw [hr₁]⟩

private lemma evenBase_le_of_five_le {n m : ℕ} (hn5 : 5 ≤ n) (hm : 2 ≤ m)
    {f : Fin m → Equiv.Perm (Fin n)} (hf : ∀ i : Fin m, f i ∈ alternatingGroup (Fin n)) :
    SemidirectProduct.inl f ∈
      Subgroup.closure {permGenX (by omega : 2 ≤ n) hm, permGenY n hm} := by
  let hn : 2 ≤ n := by omega
  let M := Subgroup.closure {permGenX hn hm, permGenY n hm}
  let R := (M.comap SemidirectProduct.inl).comap
    (MonoidHom.piMap fun _ : Fin m ↦ (alternatingGroup (Fin n)).subtype)
  have _ : Group.IsNonabelianSimple (alternatingGroup (Fin n)) :=
    isNonabelianSimple_alternatingGroup hn5
  have hR_sub : Subgroup.IsSubdirect R := isSubdirect_alt_closure hn5 hm
  have hinv : ∀ σ : Equiv.Perm (Fin m), ∃ π : Fin m → MulAut (alternatingGroup (Fin n)),
      ∀ r ∈ R, (fun i ↦ π i (r (σ⁻¹ i))) ∈ R := fun σ ↦ by
    obtain ⟨g, hgM, hgr⟩ := exists_mem_closure_permGen_right_eq hn hm σ
    refine ⟨fun i ↦ @MulAut.conjNormal (Equiv.Perm (Fin n)) _ (alternatingGroup (Fin n))
      inferInstance (g.left i), fun r hr ↦ ?_⟩
    have hconj := M.mul_mem (M.mul_mem hgM hr) (M.inv_mem hgM)
    rwa [conj_inl_eq, hgr] at hconj
  have hR_top : R = ⊤ := by
    have hxM : permGenX hn hm ∈ M := Subgroup.subset_closure (Set.mem_insert _ _)
    have hyM : permGenY n hm ∈ M :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rcases eq_or_lt_of_le hm with rfl | hm3
    · by_cases hodd_n : Odd n
      · have hxy2_M := M.pow_mem (M.mul_mem hxM hyM) 2
        rw [permGenX_mul_permGenY_fin2 hn hodd_n, ← map_pow] at hxy2_M
        let r : Fin 2 → alternatingGroup (Fin n) := fun i ↦
          if i = 1 then ⟨(Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩ * (finRotate n)⁻¹) ^ 2,
            sq_mem_alternatingGroup _⟩ else 1
        have hr_mem : r ∈ R := by
          change SemidirectProduct.inl (fun i ↦ (r i).1) ∈ M
          convert hxy2_M using 2; funext i; fin_cases i <;> simp [r]
        exact Subgroup.eq_top_of_perm_invariant_of_exists_ne_one_and_eq_one hR_sub hinv hr_mem
          (fun (h1 : r 1 = 1) ↦
            swap_mul_finRotate_inv_sq_ne_one (by omega : 4 ≤ n) (congrArg Subtype.val h1))
          (rfl : r 0 = 1)
      · have hno_odd : ¬ (Odd n ∨ Odd 2) := not_or.mpr ⟨hodd_n, by decide⟩
        obtain ⟨k, rfl⟩ : Even n := Nat.not_odd_iff_even.mp hodd_n
        have hx_eq : permGenX hn (by decide : 2 ≤ 2) = SemidirectProduct.inl
            (Pi.mulSingle (M := fun _ : Fin 2 ↦ Equiv.Perm (Fin (k + k))) 1
              (Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩)) := by
          apply SemidirectProduct.ext; · rfl
          simp [permGenX_right, hno_odd, Equiv.Perm.tailRotate_two]
        have hy2_eq : permGenY (k + k) (by decide : 2 ≤ 2) ^ 2 =
            SemidirectProduct.inl (fun _ : Fin 2 ↦ (finRotate (k + k))⁻¹) := by
          rw [permGenY_sq]; congr 1; funext i
          rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
          fin_cases i <;> simp
        let r : Fin 2 → alternatingGroup (Fin (k + k)) := fun i ↦
          if i = 0 then ⟨((finRotate (k + k))⁻¹) ^ 2, sq_mem_alternatingGroup _⟩
          else ⟨(Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩ * (finRotate (k + k))⁻¹) ^ 2,
            sq_mem_alternatingGroup _⟩
        have hr_mem : r ∈ R := by
          change SemidirectProduct.inl (fun i ↦ (r i).1) ∈ M
          have hz2_M := M.pow_mem (M.mul_mem hxM (M.pow_mem hyM 2)) 2
          rw [hx_eq, hy2_eq, ← map_mul, ← map_pow] at hz2_M
          convert hz2_M using 2; funext i; fin_cases i <;> simp [r]
        rcases Subgroup.eq_top_or_exists_fullDiagonal_of_perm_invariant hR_sub hinv with
          htop | ⟨α, hα⟩
        · exact htop
        · exfalso
          have hr0_pow : (r 0) ^ k = 1 := Subtype.ext (by
            change (((finRotate (k + k))⁻¹) ^ 2) ^ k = 1
            rw [← pow_mul, show 2 * k = k + k by omega, inv_pow,
              Equiv.Perm.finRotate_pow_self, inv_one])
          have hr1_pow_k : (r 1) ^ k = 1 := by
            rw [show r 1 = (α 1) ((α 0).symm (r 0)) by
              rw [(hα r).mp hr_mem 0 1, MulEquiv.apply_symm_apply],
              ← map_pow, ← map_pow, hr0_pow, map_one, map_one]
          have hr1_pow_pred : (r 1) ^ (k + k - 1) = 1 := Subtype.ext (by
            change ((Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩ * (finRotate (k + k))⁻¹) ^ 2) ^
              (k + k - 1) = 1
            rw [← pow_mul, mul_comm 2, pow_mul, Equiv.Perm.swap_mul_finRotate_inv_pow_pred hn,
              one_pow])
          have hr1_eq_one : r 1 = 1 := by
            calc
              r 1 = (r 1) ^ (k + k - 1) * r 1 := by rw [hr1_pow_pred, one_mul]
              _ = (r 1) ^ (k * 2) := by rw [← pow_succ]; congr 1; omega
              _ = 1 := by rw [pow_mul, hr1_pow_k, one_pow]
          exact swap_mul_finRotate_inv_sq_ne_one (by omega) (congrArg Subtype.val hr1_eq_one)
    · have hy4_M : permGenY n hm ^ 4 ∈ M := M.pow_mem hyM 4
      rw [permGenY_pow_four] at hy4_M
      let r : Fin m → alternatingGroup (Fin n) := fun i ↦
        if i = ⟨0, by omega⟩ ∨ i = ⟨1, hm⟩ then ⟨((finRotate n)⁻¹) ^ 2, sq_mem_alternatingGroup _⟩
        else 1
      have hr_mem : r ∈ R := by
        change SemidirectProduct.inl (fun i ↦ (r i).1) ∈ M
        convert hy4_M using 2; funext i
        by_cases hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, hm⟩ <;> simp [r, hi]
      have hr0 : r ⟨0, by omega⟩ ≠ 1 := by
        simp only [r, true_or, ↓reduceIte, ne_eq, Subtype.ext_iff]
        exact finRotate_inv_sq_ne_one hn5
      have hr2 : r ⟨2, hm3⟩ = 1 := by
        have h20 : (⟨2, hm3⟩ : Fin m) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by simp)
        have h21 : (⟨2, hm3⟩ : Fin m) ≠ ⟨1, hm⟩ := Fin.ne_of_val_ne (by simp)
        simp [r, h20, h21]
      exact Subgroup.eq_top_of_perm_invariant_of_exists_ne_one_and_eq_one hR_sub hinv
        hr_mem hr0 hr2
  have hfR : (fun i : Fin m ↦ (⟨f i, hf i⟩ : alternatingGroup (Fin n))) ∈ R := by
    rw [hR_top]; trivial
  exact hfR

private lemma evenBase_le_closure_permGen {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {f : Fin m → Equiv.Perm (Fin n)} (hf : ∀ i : Fin m, f i ∈ alternatingGroup (Fin n)) :
    SemidirectProduct.inl f ∈ Subgroup.closure {permGenX hn hm, permGenY n hm} := by
  rcases lt_or_ge n 5 with hn_lt | hn5
  · interval_cases n
    · exact evenBase_le_of_eq_two hm hf
    · rcases eq_or_lt_of_le hm with rfl | hm3
      · exact evenBase_le_fin3_fin2 hf
      · exact evenBase_le_fin3_of_three_le hm3 hf
    · by_cases hodd : Odd m
      · exact evenBase_le_fin4_odd hm hodd hf
      · exact evenBase_le_fin4_even hm hodd hf
  · exact evenBase_le_of_five_le hn5 hm hf

end EvenBaseContainment

/-! ### 4. Quotient Module over `ZMod 2`, Full Two-Generation, and Wreath Product Rank -/

section SignQuotientAndRank

private def signZMod2 {n : ℕ} (σ : Equiv.Perm (Fin n)) : ZMod 2 :=
  if Equiv.Perm.sign σ = 1 then 0 else 1
private lemma signZMod2_one {n : ℕ} : signZMod2 (1 : Equiv.Perm (Fin n)) = 0 := by simp [signZMod2]
private lemma signZMod2_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    signZMod2 (σ * τ) = signZMod2 σ + signZMod2 τ := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hτ | hτ
  all_goals simp only [signZMod2, map_mul, hσ, hτ]; decide
private lemma signZMod2_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    signZMod2 σ⁻¹ = signZMod2 σ := by simp [signZMod2]
private lemma signZMod2_conj {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    signZMod2 (π * σ * π⁻¹) = signZMod2 σ := by
  have hs : Equiv.Perm.sign (π * σ * π⁻¹) = Equiv.Perm.sign σ := by
    rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  simp only [signZMod2, hs]
private lemma signZMod2_eq_zero_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    signZMod2 σ = 0 ↔ σ ∈ alternatingGroup (Fin n) := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
    simp [signZMod2, Equiv.Perm.mem_alternatingGroup, hσ]
private lemma signZMod2_swap {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    signZMod2 (Equiv.swap a b) = 1 := by simp [signZMod2, Equiv.Perm.sign_swap hab]
private lemma sign_finRotate_inv_of_odd {n : ℕ} (hodd : Odd n) :
    Equiv.Perm.sign ((finRotate n)⁻¹) = 1 := by
  obtain ⟨k, rfl⟩ := hodd; rw [map_inv, sign_finRotate]; simp [pow_mul]
private lemma signZMod2_finRotate_inv_of_not_odd {n : ℕ} (hn : 2 ≤ n) (hno : ¬ Odd n) :
    signZMod2 ((finRotate n)⁻¹) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hno
  have hsign : Equiv.Perm.sign ((finRotate (k + k))⁻¹) = -1 := by
    rw [map_inv, sign_finRotate, show k + k - 1 = 2 * (k - 1) + 1 by omega, pow_add, pow_mul]; simp
  simp [signZMod2, hsign]

private def baseSignSubmodule {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Submodule (ZMod 2) (Fin m → ZMod 2) where
  carrier := {v : Fin m → ZMod 2 | ∃ f : Fin m → Equiv.Perm (Fin n),
    SemidirectProduct.inl f ∈ Subgroup.closure {permGenX hn hm, permGenY n hm} ∧
      (fun i ↦ signZMod2 (f i)) = v}
  zero_mem' := ⟨1, by rw [map_one]; exact Subgroup.one_mem _, funext fun _ ↦ signZMod2_one⟩
  add_mem' := by
    rintro _ _ ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, rfl⟩
    exact ⟨f₁ * f₂, by rw [map_mul]; exact Subgroup.mul_mem _ hf₁ hf₂,
      funext fun i ↦ signZMod2_mul (f₁ i) (f₂ i)⟩
  smul_mem' := fun c _ hv ↦ by
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c with rfl | rfl
    · rw [zero_smul]
      exact ⟨1, by rw [map_one]; exact Subgroup.one_mem _, funext fun _ ↦ signZMod2_one⟩
    · rwa [one_smul]

private lemma isPermInvariant_baseSignSubmodule {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Equiv.Perm.IsPermInvariantSubmodule (ZMod 2) m (baseSignSubmodule hn hm) := by
  rintro σ _ ⟨f, hfM, rfl⟩
  obtain ⟨g, hgM, hgr⟩ := exists_mem_closure_permGen_right_eq hn hm σ
  let M := Subgroup.closure {permGenX hn hm, permGenY n hm}
  have hconj := M.mul_mem (M.mul_mem hgM hfM) (M.inv_mem hgM)
  rw [conj_inl_eq, hgr] at hconj
  exact ⟨fun i ↦ g.left i * f (σ⁻¹ i) * (g.left i)⁻¹, hconj, funext fun _ ↦ signZMod2_conj _ _⟩

private lemma tailVec_notMem_diag {m : ℕ} (hm : 2 ≤ m) :
    (fun i : Fin m ↦ if i = ⟨0, by omega⟩ then (0 : ZMod 2) else 1) ∉
      Equiv.Perm.diagSubmodule (ZMod 2) m := by
  rw [Equiv.Perm.mem_diagSubmodule_iff]; rintro ⟨c, hc⟩
  have h0 := hc ⟨0, by omega⟩; have h1 := hc ⟨1, hm⟩
  have h10 : (⟨1, hm⟩ : Fin m) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by simp)
  simp only [↓reduceIte, h10] at h0 h1
  exact zero_ne_one (h0.trans h1.symm)

private lemma tailVec_notMem_zeroSum_of_not_odd {m : ℕ} (hm : 2 ≤ m) (hno : ¬ Odd m) :
    (fun i : Fin m ↦ if i = ⟨0, by omega⟩ then (0 : ZMod 2) else 1) ∉
      Equiv.Perm.zeroSumSubmodule (ZMod 2) m := by
  rw [Equiv.Perm.mem_zeroSumSubmodule_iff]
  have heven : Even m := Nat.not_odd_iff_even.mp hno
  rcases m with _ | d; · omega
  obtain ⟨k, _⟩ := heven
  simp only [show (⟨0, by omega⟩ : Fin (d + 1)) = 0 from rfl]
  rw [Fin.sum_univ_succ]
  simp only [↓reduceIte, Fin.succ_ne_zero, zero_add, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, show d = 2 * (k - 1) + 1 by omega,
    Nat.cast_add, Nat.cast_mul, (by decide : ((2 : ℕ) : ZMod 2) = 0), zero_mul, Nat.cast_one]
  exact one_ne_zero

private lemma eq_top_of_ones_mem_of_notMem_diag_of_odd {m : ℕ} (hodd : Odd m)
    {W : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (hW : Equiv.Perm.IsPermInvariantSubmodule (ZMod 2) m W)
    (hones : (fun _ : Fin m ↦ (1 : ZMod 2)) ∈ W)
    {u : Fin m → ZMod 2} (huW : u ∈ W) (hud : u ∉ Equiv.Perm.diagSubmodule (ZMod 2) m) :
    W = ⊤ := by
  obtain ⟨k, rfl⟩ := hodd
  rcases Equiv.Perm.eq_bot_or_diag_or_zeroSum_or_top_of_isPermInvariant hW with
    hbot | hdiag | hzero | htop
  · rw [hbot, Submodule.mem_bot] at hones
    exact absurd (congrFun hones ⟨0, by omega⟩) one_ne_zero
  · exact absurd (hdiag ▸ huW) hud
  · rw [hzero, Equiv.Perm.mem_zeroSumSubmodule_iff] at hones
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_mul, (by decide : ((2 : ℕ) : ZMod 2) = 0), zero_mul, zero_add,
      Nat.cast_one] at hones
    exact absurd hones one_ne_zero
  · exact htop

private lemma odd_n_tailVec_mem_baseSignSubmodule {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hodd_n : Odd n) :
    (fun i : Fin m ↦ if i = ⟨0, by omega⟩ then (0 : ZMod 2) else 1) ∈
      baseSignSubmodule hn hm := by
  rcases m with _ | l; · omega
  have hl : 1 ≤ l := by omega
  let M := Subgroup.closure {permGenX hn hm, permGenY n hm}
  have hxM : permGenX hn hm ∈ M := Subgroup.subset_closure (Set.mem_insert _ _)
  have hyM : permGenY n hm ∈ M :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h01_n : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, hn⟩ := Fin.ne_of_val_ne (by simp)
  have hpar : Odd n ∨ Odd (l + 1) := Or.inl hodd_n
  let xy := permGenX hn hm * permGenY n hm
  have hxy_right : xy.right = (Equiv.Perm.tailRotate (l + 1))⁻¹ := by
    simp only [xy, SemidirectProduct.mul_right, permGenX_right, hpar, ↓reduceIte, permGenY_right]
    exact Equiv.Perm.finRotate_inv_mul_swap_eq_tailRotate_inv hm
  have hxym1_right : (xy ^ l).right = 1 := by
    rw [show (xy ^ l).right = xy.right ^ l from map_pow SemidirectProduct.rightHom xy l,
      hxy_right, inv_pow]
    exact inv_eq_one.mpr (Equiv.Perm.tailRotate_pow_pred (l + 1))
  have hxym1_M : SemidirectProduct.inl (xy ^ l).left ∈ M := by
    rw [← eq_inl_of_right_eq_one hxym1_right]; exact M.pow_mem (M.mul_mem hxM hyM) l
  have hxy_sign (j : Fin (l + 1)) : Equiv.Perm.sign (xy.left j) =
      if j = ⟨1, hm⟩ then -1 else 1 := by
    have hy_sign (k : Fin (l + 1)) : Equiv.Perm.sign ((permGenY n hm).left k) = 1 := by
      rw [permGenY_left]
      rcases eq_or_ne k ⟨0, by omega⟩ with rfl | hk0
      · rw [Pi.mulSingle_eq_same, sign_finRotate_inv_of_odd hodd_n]
      · rw [Pi.mulSingle_eq_of_ne hk0, map_one]
    change Equiv.Perm.sign ((permGenX hn hm * permGenY n hm).left j) = _
    rw [TauCeti.PermutationWreathProduct.mul_left, map_mul, hy_sign, mul_one, permGenX_left]
    rcases eq_or_ne j ⟨1, hm⟩ with rfl | hj1
    · rw [Pi.mulSingle_eq_same, Equiv.Perm.sign_swap h01_n]; simp
    · rw [Pi.mulSingle_eq_of_ne hj1, map_one]; simp [hj1]
  refine ⟨(xy ^ l).left, hxym1_M, funext fun i ↦ ?_⟩
  have hprod (q : Fin (l + 1)) : Equiv.Perm.sign ((xy ^ l).left q) =
      ∏ k ∈ Finset.range l,
        Equiv.Perm.sign (xy.left ((Equiv.Perm.tailRotate (l + 1) ^ k) q)) := by
    have hp := PermutationWreathProduct.map_pow_left_eq_finset_prod
      Equiv.Perm.sign xy l q
    rwa [hxy_right, inv_inv] at hp
  rw [show (⟨0, by omega⟩ : Fin (l + 1)) = 0 from rfl]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [↓reduceIte]
    have hsign1 : Equiv.Perm.sign ((xy ^ l).left 0) = 1 := by
      rw [hprod 0]; refine Finset.prod_eq_one fun k _ ↦ ?_
      have h01 : (0 : Fin (l + 1)) ≠ ⟨1, hm⟩ := Fin.ne_of_val_ne (by simp)
      rw [Equiv.Perm.tailRotate_succ_pow_zero, hxy_sign]; simp [h01]
    simp [signZMod2, hsign1]
  · simp only [Fin.succ_ne_zero, ↓reduceIte]
    obtain ⟨k, hkl, hkj, huniq⟩ := Equiv.Perm.exists_unique_finRotate_pow_eq j ⟨0, hl⟩
    have h1_eq : (⟨1, hm⟩ : Fin (l + 1)) = (⟨0, hl⟩ : Fin l).succ := rfl
    have hsign_neg : Equiv.Perm.sign ((xy ^ l).left j.succ) = -1 := by
      rw [hprod j.succ]
      refine (Finset.prod_eq_single k (fun r hr hrk ↦ ?_)
        (fun hk_not ↦ absurd (Finset.mem_range.mpr hkl) hk_not)).trans ?_
      · rw [Equiv.Perm.tailRotate_succ_pow_succ, hxy_sign]
        have hne : ((finRotate l ^ r) j).succ ≠ ⟨1, hm⟩ := fun heq ↦
          hrk (huniq r (Finset.mem_range.mp hr) (Fin.succ_injective l (heq.trans h1_eq)))
        simp [hne]
      · rw [Equiv.Perm.tailRotate_succ_pow_succ, hkj, ← h1_eq, hxy_sign]; simp
    simp [signZMod2, hsign_neg]

private lemma baseSignSubmodule_eq_top {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    baseSignSubmodule hn hm = ⊤ := by
  let M := Subgroup.closure {permGenX hn hm, permGenY n hm}
  let W := baseSignSubmodule hn hm
  have hW := isPermInvariant_baseSignSubmodule hn hm
  have hxM : permGenX hn hm ∈ M := Subgroup.subset_closure (Set.mem_insert _ _)
  have hyM : permGenY n hm ∈ M :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h01_n : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, hn⟩ := Fin.ne_of_val_ne (by simp)
  have hones_of_par : Odd n ∨ Odd m → (fun _ : Fin m ↦ (1 : ZMod 2)) ∈ W := fun hpar ↦
    ⟨fun _ ↦ Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩,
      by rw [← permGenX_pow_self hn hm hpar]; exact M.pow_mem hxM m,
      funext fun _ ↦ signZMod2_swap h01_n⟩
  by_cases hodd_n : Odd n
  · have hv_tail := odd_n_tailVec_mem_baseSignSubmodule hn hm hodd_n
    by_cases hodd_m : Odd m
    · exact eq_top_of_ones_mem_of_notMem_diag_of_odd hodd_m hW (hones_of_par (Or.inl hodd_n))
        hv_tail (tailVec_notMem_diag hm)
    · exact Equiv.Perm.eq_top_of_notMem_diag_of_notMem_zeroSum hW hv_tail
        (tailVec_notMem_diag hm) (tailVec_notMem_zeroSum_of_not_odd hm hodd_m)
  · by_cases hodd_m : Odd m
    · have hm3 : 3 ≤ m := by obtain ⟨k, rfl⟩ := hodd_m; omega
      have hv_two : (fun i : Fin m ↦
          if i = ⟨0, by omega⟩ ∨ i = ⟨1, hm⟩ then (1 : ZMod 2) else 0) ∈ W := by
        refine ⟨fun i ↦ if i = ⟨0, by omega⟩ ∨ i = ⟨1, hm⟩ then (finRotate n)⁻¹ else 1,
          by rw [← permGenY_sq n hm]; exact M.pow_mem hyM 2, funext fun i ↦ ?_⟩
        by_cases hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, hm⟩
        · simp [hi, signZMod2_finRotate_inv_of_not_odd hn hodd_n]
        · simp [hi, signZMod2_one]
      have hnot_diag : (fun i : Fin m ↦
          if i = ⟨0, by omega⟩ ∨ i = ⟨1, hm⟩ then (1 : ZMod 2) else 0) ∉
          Equiv.Perm.diagSubmodule (ZMod 2) m := by
        rw [Equiv.Perm.mem_diagSubmodule_iff]; rintro ⟨c, hc⟩
        have h0 := hc ⟨0, by omega⟩; have h2 := hc ⟨2, hm3⟩
        have h20 : (⟨2, hm3⟩ : Fin m) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by simp)
        have h21 : (⟨2, hm3⟩ : Fin m) ≠ ⟨1, hm⟩ := Fin.ne_of_val_ne (by simp)
        simp only [true_or, ↓reduceIte, h20, h21, or_self] at h0 h2
        exact one_ne_zero (h0.trans h2.symm)
      exact eq_top_of_ones_mem_of_notMem_diag_of_odd hodd_m hW (hones_of_par (Or.inr hodd_m))
        hv_two hnot_diag
    · have hno_par : ¬ (Odd n ∨ Odd m) := not_or.mpr ⟨hodd_n, hodd_m⟩
      have hv_tail : (fun i : Fin m ↦ if i = ⟨0, by omega⟩ then (0 : ZMod 2) else 1) ∈ W := by
        refine ⟨fun i ↦ if i = ⟨0, by omega⟩ then 1 else Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩,
          by rw [← permGenX_pow_pred hn hm hno_par]; exact M.pow_mem hxM (m - 1),
          funext fun i ↦ ?_⟩
        by_cases hi : i = ⟨0, by omega⟩
        · simp [hi, signZMod2_one]
        · simp [hi, signZMod2_swap h01_n]
      exact Equiv.Perm.eq_top_of_notMem_diag_of_notMem_zeroSum hW hv_tail
        (tailVec_notMem_diag hm) (tailVec_notMem_zeroSum_of_not_odd hm hodd_m)

/-- For `2 ≤ n` and `2 ≤ m`, the explicit generators `permGenX hn hm` and `permGenY n hm`
generate the full symmetric wreath product `TauCeti.WreathProduct (Equiv.Perm (Fin n)) (Fin m)`. -/
theorem closure_permGenX_permGenY_eq_top {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Subgroup.closure {permGenX hn hm, permGenY n hm} = ⊤ := by
  let M := Subgroup.closure {permGenX hn hm, permGenY n hm}
  have hinl_all : ∀ f : Fin m → Equiv.Perm (Fin n), SemidirectProduct.inl f ∈ M := fun f ↦ by
    obtain ⟨f₀, hf₀M, hsign_eq⟩ : (fun i ↦ signZMod2 (f i)) ∈ baseSignSubmodule hn hm := by
      rw [baseSignSubmodule_eq_top hn hm]; trivial
    have heven : ∀ i : Fin m, (f₀⁻¹ * f) i ∈ alternatingGroup (Fin n) := fun i ↦ by
      change (f₀ i)⁻¹ * f i ∈ alternatingGroup (Fin n)
      rw [← signZMod2_eq_zero_iff, signZMod2_mul, signZMod2_inv, congrFun hsign_eq i,
        CharTwo.add_self_eq_zero]
    have hmul := M.mul_mem hf₀M (evenBase_le_closure_permGen hn hm (f := f₀⁻¹ * f) heven)
    rwa [← map_mul, mul_inv_cancel_left] at hmul
  rw [Subgroup.eq_top_iff']; intro w
  obtain ⟨g, hgM, hgr⟩ := exists_mem_closure_permGen_right_eq hn hm w.right
  have hwg_M : w * g⁻¹ ∈ M := by
    rw [eq_inl_of_right_eq_one (by simp [hgr] : (w * g⁻¹).right = 1)]
    exact hinl_all (w * g⁻¹).left
  simpa [mul_assoc] using M.mul_mem hwg_M hgM

/-- For `2 ≤ n` and `2 ≤ m`, `TauCeti.WreathProduct (Equiv.Perm (Fin n)) (Fin m)` is generated by
two elements. -/
theorem exists_two_generators_perm {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∃ x y : TauCeti.WreathProduct (Equiv.Perm (Fin n)) (Fin m), Subgroup.closure {x, y} = ⊤ :=
  ⟨permGenX hn hm, permGenY n hm, closure_permGenX_permGenY_eq_top hn hm⟩

private lemma two_le_group_rank_of_exists_mul_ne {G : Type*} [Group G] [Group.FG G]
    {a b : G} (hab : a * b ≠ b * a) : 2 ≤ Group.rank G := by
  by_contra hlt
  obtain ⟨S, hScard, hSgen⟩ := Group.rank_spec G
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : S.card ≤ 1) with h0 | h1
  · rw [Finset.card_eq_zero] at h0; subst h0
    have : Subsingleton G := by simpa [subsingleton_iff_bot_eq_top] using hSgen
    exact hab (Subsingleton.elim _ _)
  · obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure] at hSgen
    obtain ⟨k₁, hk₁⟩ := Subgroup.mem_zpowers_iff.mp (hSgen ▸ Subgroup.mem_top a)
    obtain ⟨k₂, hk₂⟩ := Subgroup.mem_zpowers_iff.mp (hSgen ▸ Subgroup.mem_top b)
    exact hab (by rw [← hk₁, ← hk₂, ← zpow_add, ← zpow_add, add_comm])

/-- For `2 ≤ n` and `2 ≤ m`, `TauCeti.WreathProduct (Equiv.Perm (Fin n)) (Fin m)` has group rank
equal to `2`. -/
theorem rank_perm_fin_eq_two {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Group.rank (TauCeti.WreathProduct (Equiv.Perm (Fin n)) (Fin m)) = 2 := by
  classical
  let S : Finset (TauCeti.WreathProduct (Equiv.Perm (Fin n)) (Fin m)) :=
    {permGenX hn hm, permGenY n hm}
  have hgen : Subgroup.closure (S : Set (TauCeti.WreathProduct (Equiv.Perm (Fin n)) (Fin m))) = ⊤ :=
    by simpa [S] using closure_permGenX_permGenY_eq_top hn hm
  have hle : Group.rank (TauCeti.WreathProduct (Equiv.Perm (Fin n)) (Fin m)) ≤ 2 :=
    (Group.rank_le hgen).trans Finset.card_le_two
  let a : TauCeti.WreathProduct (Equiv.Perm (Fin n)) (Fin m) :=
    SemidirectProduct.inl (Pi.mulSingle ⟨0, by omega⟩ (Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩))
  let b : TauCeti.WreathProduct (Equiv.Perm (Fin n)) (Fin m) :=
    SemidirectProduct.inr (Equiv.swap ⟨0, by omega⟩ ⟨1, hm⟩)
  have hab : a * b ≠ b * a := fun hcomm ↦ by
    have h0 := congrArg
      (fun w : TauCeti.WreathProduct (Equiv.Perm (Fin n)) (Fin m) ↦
        (w.left ⟨0, by omega⟩ ⟨0, by omega⟩).val) hcomm
    have hlhs : ((a * b).left ⟨0, by omega⟩ ⟨0, by omega⟩).val = 1 := by
      simp [a, b, TauCeti.PermutationWreathProduct.mul_left, Equiv.swap_apply_left]
    have hrhs : ((b * a).left ⟨0, by omega⟩ ⟨0, by omega⟩).val = 0 := by
      simp [a, b, TauCeti.PermutationWreathProduct.mul_left, Equiv.Perm.smul_def,
        Equiv.swap_apply_left]
    omega
  exact le_antisymm hle (two_le_group_rank_of_exists_mul_ne hab)

private def mapBaseEquiv {D D' ι : Type*} [Group D] [Group D'] (e : D ≃* D') :
    TauCeti.WreathProduct D ι ≃* TauCeti.WreathProduct D' ι :=
  MonoidHom.toMulEquiv (TauCeti.WreathProduct.map e.toMonoidHom)
    (TauCeti.WreathProduct.map e.symm.toMonoidHom) (by ext w <;> simp) (by ext w <;> simp)

/-- For finite nonempty types `Y` and `Z` with `3 ≤ Nat.card Y * Nat.card Z`, the symmetric wreath
product `TauCeti.WreathProduct (Equiv.Perm Y) Z` has group rank equal to `2`. -/
theorem rank_perm_eq_two {Y Z : Type*} [Finite Y] [Finite Z] [Nonempty Y] [Nonempty Z]
    (hcard : 3 ≤ Nat.card Y * Nat.card Z) :
    Group.rank (TauCeti.WreathProduct (Equiv.Perm Y) Z) = 2 := by
  have hn_pos : 1 ≤ Nat.card Y := Nat.card_pos
  have hm_pos : 1 ≤ Nat.card Z := Nat.card_pos
  let eW : TauCeti.WreathProduct (Equiv.Perm Y) Z ≃*
      TauCeti.WreathProduct (Equiv.Perm (Fin (Nat.card Y))) (Fin (Nat.card Z)) :=
    (TauCeti.WreathProduct.congr (Finite.equivFin Z)).trans
      (mapBaseEquiv (Equiv.permCongrHom (Finite.equivFin Y)))
  rw [Group.rank_congr eW]
  generalize Nat.card Y = n at hcard hn_pos ⊢
  generalize Nat.card Z = m at hcard hm_pos ⊢
  rcases eq_or_lt_of_le hn_pos with rfl | hn2
  · rw [Group.rank_congr TauCeti.WreathProduct.subsingletonBaseEquiv]
    exact Group.rank_perm_eq_two (by simp only [Nat.card_fin]; omega)
  · rcases eq_or_lt_of_le hm_pos with rfl | hm2
    · rw [Group.rank_congr TauCeti.WreathProduct.finOneEquiv]
      exact Group.rank_perm_eq_two (by simp only [Nat.card_fin]; omega)
    · exact rank_perm_fin_eq_two hn2 hm2

end SignQuotientAndRank

end WreathProduct

/-! ### 5. Two-Generation and Rank of Uniform Partition Symmetry Groups and Monoids -/

namespace Semigroup

section PartitionSymRank

private lemma partitionSymSubmonoid_mulEquiv_wreath {X : Type*} [Finite X] [Nonempty X]
    {P : Set (Set X)} (hP : Setoid.IsUniformPartition P) :
    ∃ (n m : ℕ), 1 ≤ n ∧ 1 ≤ m ∧ Nat.card X = n * m ∧
      Nonempty (Semigroup.partitionSymSubmonoid P ≃*
        TauCeti.WreathProduct (Equiv.Perm (Fin n)) (Fin m)) := by
  obtain ⟨n, m, e, hn1, hm1, _, _, hcard, himg⟩ := hP.exists_prod_equiv
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  exact ⟨n, m, hn1, hm1, hcard,
    ⟨(Semigroup.partitionSymSubmonoidCongr e himg).trans
      Semigroup.partitionSymSubmonoidProdSndMulEquivWreathProduct⟩⟩

/-- For any finite type `X` with `3 ≤ Nat.card X` and any uniform partition `P` of `X`, the
partition symmetry group `Semigroup.partitionSymGroup P` has group rank `2`. -/
theorem rank_partitionSymGroup_eq_two {X : Type*} [Finite X] (hX : 3 ≤ Nat.card X)
    {P : Set (Set X)} (hP : Setoid.IsUniformPartition P) :
    Group.rank (Semigroup.partitionSymGroup P) = 2 := by
  have : Nonempty X := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card X)).1
  obtain ⟨n, m, hn1, hm1, hcard, ⟨eSub⟩⟩ := partitionSymSubmonoid_mulEquiv_wreath hP
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm1⟩⟩
  let eG : Semigroup.partitionSymGroup P ≃*
      TauCeti.WreathProduct (Equiv.Perm (Fin n)) (Fin m) :=
    (Semigroup.partitionSymSubmonoidMulEquivSymGroup hP.isPartition).symm.trans eSub
  rw [Group.rank_congr eG]
  exact WreathProduct.rank_perm_eq_two (by simp only [Nat.card_fin]; omega)

/-- For any finite type `X` with `3 ≤ Nat.card X` and any uniform partition `P` of `X`, the unit
group `(Semigroup.partitionEndMonoid P)ˣ` has group rank `2`. -/
theorem rank_units_partitionEndMonoid_eq_two {X : Type*} [Finite X] (hX : 3 ≤ Nat.card X)
    {P : Set (Set X)} (hP : Setoid.IsUniformPartition P) :
    Group.rank (Semigroup.partitionEndMonoid P)ˣ = 2 := by
  rw [Group.rank_congr (Semigroup.unitsPartitionEndMulEquivSymGroup P)]
  exact rank_partitionSymGroup_eq_two hX hP

/-- For any finite type `X` with `3 ≤ Nat.card X` and any uniform partition `P` of `X`, the
partition symmetry submonoid `Semigroup.partitionSymSubmonoid P` has monoid rank `2`. -/
theorem rank_partitionSymSubmonoid_eq_two {X : Type*} [Finite X] (hX : 3 ≤ Nat.card X)
    {P : Set (Set X)} (hP : Setoid.IsUniformPartition P) :
    Monoid.rank (Semigroup.partitionSymSubmonoid P) = 2 := by
  have : Nonempty X := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card X)).1
  obtain ⟨n, m, hn1, hm1, hcard, ⟨eSub⟩⟩ := partitionSymSubmonoid_mulEquiv_wreath hP
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm1⟩⟩
  rw [Monoid.rank_congr eSub, Monoid.rank_eq_group_rank]
  exact WreathProduct.rank_perm_eq_two (by simp only [Nat.card_fin]; omega)

/-- For any finite type `X` with `3 ≤ Nat.card X` and any uniform partition `P` of `X`, the
partition symmetry group `Semigroup.partitionSymGroup P` is generated by two elements. -/
theorem exists_two_generators_partitionSymGroup {X : Type*} [Finite X] (hX : 3 ≤ Nat.card X)
    {P : Set (Set X)} (hP : Setoid.IsUniformPartition P) :
    ∃ g₁ g₂ : Semigroup.partitionSymGroup P, Subgroup.closure {g₁, g₂} = ⊤ := by
  classical
  obtain ⟨S, hScard, hSgen⟩ := Group.rank_spec (Semigroup.partitionSymGroup P)
  rw [rank_partitionSymGroup_eq_two hX hP] at hScard
  obtain ⟨g₁, g₂, -, hS⟩ := Finset.card_eq_two.mp hScard
  rw [hS] at hSgen; exact ⟨g₁, g₂, by simpa using hSgen⟩

/-- For any finite type `X` with `3 ≤ Nat.card X` and any uniform partition `P` of `X`, the
partition symmetry submonoid `Semigroup.partitionSymSubmonoid P` is generated as a monoid by two
elements. -/
theorem exists_two_generators_partitionSymSubmonoid {X : Type*} [Finite X] (hX : 3 ≤ Nat.card X)
    {P : Set (Set X)} (hP : Setoid.IsUniformPartition P) :
    ∃ u₁ u₂ : Semigroup.partitionSymSubmonoid P, Submonoid.closure {u₁, u₂} = ⊤ := by
  classical
  obtain ⟨S, hScard, hSgen⟩ := Monoid.rank_spec (Semigroup.partitionSymSubmonoid P)
  rw [rank_partitionSymSubmonoid_eq_two hX hP] at hScard
  obtain ⟨u₁, u₂, -, hS⟩ := Finset.card_eq_two.mp hScard
  rw [hS] at hSgen; exact ⟨u₁, u₂, by simpa using hSgen⟩

end PartitionSymRank

end Semigroup

end Papers.arxiv_0807_1214
