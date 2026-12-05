module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Muneta, "A note on evaluations of
   multiple zeta values", arXiv:0802.4331 (v1), https://arxiv.org/abs/0802.4331v1. Original paper
   copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.Basic
public import PaperLib.NumberTheory.MultipleZeta.HoffmanAlgebra
public import PaperLib.NumberTheory.MultipleZeta.HarmonicRegularization
public import Mathlib.Algebra.FreeAlgebra

import PaperLib.NumberTheory.MultipleZeta.ShuffleRegularization

/-!
# Descending Hoffman Algebra, Free Generation, and Evaluation Map

This module formalizes the descending Hoffman algebra conventions and evaluation map from
Section 2 ("Algebraic setup") of Shuichi Muneta, *A note on evaluations of multiple zeta values*
(`main.tex`, `arXiv:0802.4331v1`) under standard Lean axioms,
bridging Muneta's descending convention directly to `PaperLib.NumberTheory.MultipleZeta`.

Specifically, `MultipleZeta.HoffmanAlgebra` uses the ascending convention $z_k = y x^{k-1}$,
$\mathfrak{H}^1 = \mathbb{Q} + y\mathfrak{H}$, and $\mathfrak{H}^0 = \mathbb{Q} + y\mathfrak{H}x$,
whereas Muneta uses the descending convention $z_k = x^{k-1} y$,
$\mathfrak{H}^1 = \mathbb{Q} + \mathfrak{H}y$, and $\mathfrak{H}^0 = \mathbb{Q} + x\mathfrak{H}y$,
with descending multiple zeta values
$\zeta(k_1, \dots, k_n) = \sum_{m_1 > \dots > m_n > 0} m_1^{-k_1} \cdots m_n^{-k_n}$
(`MultipleZeta.multipleZeta`). Word reversal induces an involutive $\mathbb{Q}$-linear
anti-automorphism `wordRevLinearEquiv` connecting the two conventions.

## Main declarations

- `Papers.arxiv_0802_4331.wordRev`, `Papers.arxiv_0802_4331.wordRevLinearEquiv`:
  word-reversal involution and induced $\mathbb{Q}$-linear shuffle-preserving anti-automorphism.
- `Papers.arxiv_0802_4331.IsDescOneWord`, `Papers.arxiv_0802_4331.IsDescZeroWord`,
  `Papers.arxiv_0802_4331.hoffmanDescOne`, `Papers.arxiv_0802_4331.hoffmanDescZero`:
  descending word predicates and subalgebras $\mathfrak{H}^1 = \mathbb{Q} + \mathfrak{H}y$ and
  $\mathfrak{H}^0 = \mathbb{Q} + x\mathfrak{H}y$, with $\mathrm{sh}$-closure.
- `Papers.arxiv_0802_4331.zGen`, `Papers.arxiv_0802_4331.zWord`,
  `Papers.arxiv_0802_4331.descPosIndexEquiv`,
  `Papers.arxiv_0802_4331.freeAlgebraEquivHoffmanDescOne`:
  generators $z_k = x^{k-1}y$ and $\mathbb{Q}$-algebra isomorphism
  $\mathbb{Q}\langle \mathbb{N}_+ \rangle \simeq \mathfrak{H}^1$.
- `Papers.arxiv_0802_4331.evalZ`, `Papers.arxiv_0802_4331.evalZZero`,
  `Papers.arxiv_0802_4331.evalZ_hoffmanShuffle`:
  evaluation map $Z : \mathfrak{H}^0 \to \mathbb{R}$ agreeing with
  `MultipleZeta.multipleZeta`, its uniqueness on $\mathfrak{H}^0$, and shuffle multiplicativity.
- `Papers.arxiv_0802_4331.hoffmanShuffle_letter_mul_letter_mul`,
  `Papers.arxiv_0802_4331.hoffmanShuffle_hoffmanX_mul_hoffmanX_mul`,
  `Papers.arxiv_0802_4331.hoffmanShuffle_hoffmanX_mul_hoffmanY_mul`,
  `Papers.arxiv_0802_4331.hoffmanShuffle_hoffmanY_mul_hoffmanX_mul`,
  `Papers.arxiv_0802_4331.hoffmanShuffle_hoffmanY_mul_hoffmanY_mul`:
  left-product shuffle step identities.

## Source correspondence

Corresponds to `main.tex` (`arXiv:0802.4331v1`):
- Section 2 (`Algebraic setup`, lines 71--107): descending subalgebras $\mathfrak{H}^1$ and
  $\mathfrak{H}^0$, free generation by $\{z_k\}_{k \ge 1}$, evaluation map $Z$, and shuffle
  product $\mathrm{sh}$ with $Z(w_1 \mathbin{\mathrm{sh}} w_2) = Z(w_1) Z(w_2)$.
-/

public section

namespace Papers.arxiv_0802_4331

open MultipleZeta

/-! ### Word Reversal, Descending Subalgebras, and Free Generation -/

section WordReversalAndSubalgebras

/-- Word reversal on `MultipleZeta.HoffmanWord`: reverses the underlying list of letters in
$\{x, y\}^*$. -/
def wordRev (w : HoffmanWord) : HoffmanWord :=
  FreeMonoid.ofList w.toList.reverse

/-- Definitional expansion of `wordRev`. -/
lemma wordRev_def (w : HoffmanWord) : wordRev w = FreeMonoid.ofList w.toList.reverse := by
  rw [wordRev]

@[simp, grind =]
lemma wordRev_one : wordRev 1 = 1 := by
  rw [wordRev_def]; rfl

@[simp, grind =]
lemma wordRev_of (a : HoffmanLetter) : wordRev (FreeMonoid.of a) = FreeMonoid.of a := by
  rw [wordRev_def]; rfl

lemma wordRev_mul (u v : HoffmanWord) : wordRev (u * v) = wordRev v * wordRev u := by
  apply FreeMonoid.toListEquiv.injective
  simp [wordRev_def, FreeMonoid.toList_mul]

@[simp, grind =]
lemma wordRev_wordRev (w : HoffmanWord) : wordRev (wordRev w) = w := by
  apply FreeMonoid.toListEquiv.injective
  simp [wordRev_def]

lemma wordRev_pow (w : HoffmanWord) (n : ℕ) : wordRev (w ^ n) = wordRev w ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, wordRev_mul, ih, pow_succ']

/-- A word $w \in \{x, y\}^*$ lies in Muneta's descending $\mathfrak{H}^1 = \mathbb{Q} +
\mathfrak{H}y$ iff $w = 1$ or $w$ ends with $y$. -/
def IsDescOneWord (w : HoffmanWord) : Prop :=
  w = 1 ∨ w.toList.getLast? = some .y

/-- A word $w \in \{x, y\}^*$ lies in Muneta's descending $\mathfrak{H}^0 = \mathbb{Q} +
x\mathfrak{H}y$ iff $w = 1$ or $w$ starts with $x$ and ends with $y$. -/
def IsDescZeroWord (w : HoffmanWord) : Prop :=
  w = 1 ∨ (w.toList.head? = some .x ∧ w.toList.getLast? = some .y)

@[simp, grind =]
lemma isDescOneWord_iff (w : HoffmanWord) :
    IsDescOneWord w ↔ w = 1 ∨ w.toList.getLast? = some .y := by
  rw [IsDescOneWord]

@[simp, grind =]
lemma isDescZeroWord_iff (w : HoffmanWord) :
    IsDescZeroWord w ↔ w = 1 ∨ (w.toList.head? = some .x ∧ w.toList.getLast? = some .y) := by
  rw [IsDescZeroWord]

/-- Decidability of `IsDescOneWord`. -/
instance instDecidablePredIsDescOneWord : DecidablePred IsDescOneWord := fun w ↦ by
  rw [isDescOneWord_iff]; infer_instance

/-- Decidability of `IsDescZeroWord`. -/
instance instDecidablePredIsDescZeroWord : DecidablePred IsDescZeroWord := fun w ↦ by
  rw [isDescZeroWord_iff]; infer_instance

lemma isDescZeroWord_imp_one {w : HoffmanWord} (hw : IsDescZeroWord w) :
    IsDescOneWord w := by
  rw [isDescZeroWord_iff] at hw; rw [isDescOneWord_iff]
  exact hw.elim Or.inl (fun h ↦ Or.inr h.2)

lemma isDescOneWord_one : IsDescOneWord 1 := Or.inl rfl
lemma isDescZeroWord_one : IsDescZeroWord 1 := Or.inl rfl

lemma isDescOneWord_mul_y (u : HoffmanWord) : IsDescOneWord (u * FreeMonoid.of .y) := by
  rw [isDescOneWord_iff]; refine Or.inr ?_
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of]
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl

lemma not_isDescOneWord_mul_x (u : HoffmanWord) : ¬ IsDescOneWord (u * FreeMonoid.of .x) := by
  rw [isDescOneWord_iff]; rintro (h | h)
  · have := congr_arg FreeMonoid.toList h; simp [FreeMonoid.toList_mul] at this
  · simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of] at h
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at h; simp at h

lemma isDescZeroWord_x_mul_y (u : HoffmanWord) :
    IsDescZeroWord (FreeMonoid.of .x * u * FreeMonoid.of .y) := by
  rw [isDescZeroWord_iff]; refine Or.inr ⟨by simp [FreeMonoid.toList_mul], ?_⟩
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of]
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl

lemma not_isDescZeroWord_y : ¬ IsDescZeroWord (FreeMonoid.of .y) := by
  rw [isDescZeroWord_iff]; rintro (h | ⟨hx, _⟩)
  · exact FreeMonoid.of_ne_one HoffmanLetter.y h
  · simp at hx

/-- Positive benchmark witness for `IsDescOneWord`: the word $y$. -/
theorem exists_isDescOneWord : ∃ w : HoffmanWord, w ≠ 1 ∧ IsDescOneWord w :=
  ⟨FreeMonoid.of .y, FreeMonoid.of_ne_one HoffmanLetter.y, by simp⟩

/-- Negative benchmark witness for `IsDescOneWord`: the word $x$. -/
theorem exists_not_isDescOneWord : ∃ w : HoffmanWord, ¬ IsDescOneWord w :=
  ⟨FreeMonoid.of .x, by simpa only [one_mul] using not_isDescOneWord_mul_x 1⟩

/-- Positive benchmark witness for `IsDescZeroWord`: the word $xy$. -/
theorem exists_isDescZeroWord : ∃ w : HoffmanWord, w ≠ 1 ∧ IsDescZeroWord w :=
  ⟨FreeMonoid.of .x * FreeMonoid.of .y, fun h ↦ by
    have := congr_arg FreeMonoid.toList h; simp at this,
    by simpa only [mul_one] using isDescZeroWord_x_mul_y 1⟩

/-- Negative benchmark witness for `IsDescZeroWord`: the word $y$. -/
theorem exists_not_isDescZeroWord : ∃ w : HoffmanWord, ¬ IsDescZeroWord w :=
  ⟨FreeMonoid.of .y, not_isDescZeroWord_y⟩

lemma isDescOneWord_mul {u v : HoffmanWord} (hu : IsDescOneWord u) (hv : IsDescOneWord v) :
    IsDescOneWord (u * v) := by
  rw [isDescOneWord_iff] at hu hv ⊢
  rcases hv with rfl | hv
  · simp [hu]
  · have hv_ne : v.toList ≠ [] := fun h0 ↦ by simp [h0] at hv
    exact Or.inr (by simp [FreeMonoid.toList_mul, List.getLast?_append_of_ne_nil _ hv_ne, hv])

lemma isDescZeroWord_mul {u v : HoffmanWord} (hu : IsDescZeroWord u) (hv : IsDescZeroWord v) :
    IsDescZeroWord (u * v) := by
  rw [isDescZeroWord_iff] at hu hv ⊢
  rcases hu with rfl | ⟨hu_h, hu_l⟩
  · simp [hv]
  · rcases hv with rfl | ⟨_, hv_l⟩
    · simp [hu_h, hu_l]
    · refine Or.inr ⟨?_, ?_⟩
      · cases h : u.toList with
        | nil => simp [h] at hu_h
        | cons a l =>
          simp only [h, List.head?_cons, Option.some.injEq] at hu_h; subst hu_h
          simp [FreeMonoid.toList_mul, h]
      · have hv_ne : v.toList ≠ [] := fun h0 ↦ by simp [h0] at hv_l
        simp [FreeMonoid.toList_mul, List.getLast?_append_of_ne_nil _ hv_ne, hv_l]

private lemma wordRev_eq_one_iff (w : HoffmanWord) : wordRev w = 1 ↔ w = 1 :=
  ⟨fun h ↦ by simpa using congrArg wordRev h, fun h ↦ by simp [h]⟩

lemma isHoffmanOneWord_wordRev_iff (w : HoffmanWord) :
    IsHoffmanOneWord (wordRev w) ↔ IsDescOneWord w := by
  rw [isHoffmanOneWord_iff, isDescOneWord_iff, wordRev_eq_one_iff, wordRev_def,
    FreeMonoid.toList_ofList, List.head?_reverse]

lemma isDescOneWord_wordRev_iff (w : HoffmanWord) :
    IsDescOneWord (wordRev w) ↔ IsHoffmanOneWord w := by
  rw [← isHoffmanOneWord_wordRev_iff, wordRev_wordRev]

lemma isHoffmanZeroWord_wordRev_iff (w : HoffmanWord) :
    IsHoffmanZeroWord (wordRev w) ↔ IsDescZeroWord w := by
  rw [isHoffmanZeroWord_iff, isDescZeroWord_iff, wordRev_eq_one_iff, wordRev_def,
    FreeMonoid.toList_ofList, List.head?_reverse, List.getLast?_reverse, and_comm]

lemma isDescZeroWord_wordRev_iff (w : HoffmanWord) :
    IsDescZeroWord (wordRev w) ↔ IsHoffmanZeroWord w := by
  rw [← isHoffmanZeroWord_wordRev_iff, wordRev_wordRev]

private noncomputable def wordRevLinearMap : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  hoffmanLinearLift fun w ↦ MonoidAlgebra.single (wordRev w) 1

private lemma wordRevLinearMap_single (w : HoffmanWord) (c : ℚ) :
    wordRevLinearMap (MonoidAlgebra.single w c) = MonoidAlgebra.single (wordRev w) c := by
  rw [wordRevLinearMap, hoffmanLinearLift_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private lemma wordRevLinearMap_involutive (f : HoffmanAlgebra) :
    wordRevLinearMap (wordRevLinearMap f) = f := by
  rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [wordRevLinearMap_single, wordRevLinearMap_single, wordRev_wordRev]

/-- The involutive $\mathbb{Q}$-linear word-reversal equivalence on `MultipleZeta.HoffmanAlgebra`,
sending each basis word $w$ to `wordRev w`. -/
noncomputable def wordRevLinearEquiv : HoffmanAlgebra ≃ₗ[ℚ] HoffmanAlgebra where
  toLinearMap := wordRevLinearMap
  invFun := wordRevLinearMap
  left_inv := wordRevLinearMap_involutive
  right_inv := wordRevLinearMap_involutive

/-- Definitional expansion of `wordRevLinearEquiv` on a single basis term. -/
@[simp, grind =]
lemma wordRevLinearEquiv_single (w : HoffmanWord) (c : ℚ) :
    wordRevLinearEquiv (MonoidAlgebra.single w c) = MonoidAlgebra.single (wordRev w) c := by
  change wordRevLinearMap (MonoidAlgebra.single w c) = _
  exact wordRevLinearMap_single w c

@[simp]
lemma wordRevLinearEquiv_symm : wordRevLinearEquiv.symm = wordRevLinearEquiv :=
  LinearEquiv.ext fun _ ↦ rfl

lemma wordRevLinearEquiv_involutive (f : HoffmanAlgebra) :
    wordRevLinearEquiv (wordRevLinearEquiv f) = f :=
  wordRevLinearMap_involutive f

@[simp, grind =]
lemma wordRevLinearEquiv_one : wordRevLinearEquiv 1 = 1 := by
  change wordRevLinearEquiv (MonoidAlgebra.single 1 1) = MonoidAlgebra.single 1 1
  simp

lemma wordRevLinearEquiv_mul (f g : HoffmanAlgebra) :
    wordRevLinearEquiv (f * g) = wordRevLinearEquiv g * wordRevLinearEquiv f := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [MonoidAlgebra.single_mul_single, wordRevLinearEquiv_single, wordRevLinearEquiv_single,
    wordRevLinearEquiv_single, MonoidAlgebra.single_mul_single, wordRev_mul,
    mul_comm (f.coeff b) (g.coeff a)]

lemma wordRevLinearEquiv_pow (f : HoffmanAlgebra) (n : ℕ) :
    wordRevLinearEquiv (f ^ n) = wordRevLinearEquiv f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, wordRevLinearEquiv_mul, ih, pow_succ']

@[simp, grind =]
lemma wordRevLinearEquiv_hoffmanX : wordRevLinearEquiv hoffmanX = hoffmanX := by
  rw [hoffmanX_def, wordRevLinearEquiv_single, wordRev_of]

@[simp, grind =]
lemma wordRevLinearEquiv_hoffmanY : wordRevLinearEquiv hoffmanY = hoffmanY := by
  rw [hoffmanY_def, wordRevLinearEquiv_single, wordRev_of]

lemma wordRevLinearEquiv_hoffmanZ (k : ℕ) :
    wordRevLinearEquiv (hoffmanZ k) = hoffmanX ^ (k - 1) * hoffmanY := by
  rw [hoffmanZ_def, wordRevLinearEquiv_mul, wordRevLinearEquiv_pow,
    wordRevLinearEquiv_hoffmanX, wordRevLinearEquiv_hoffmanY]

private lemma listShuffle_concat_perm (x y : List HoffmanLetter) (c d : HoffmanLetter) :
    List.Perm (listShuffle (x ++ [c]) (y ++ [d]))
      ((listShuffle x (y ++ [d])).map (· ++ [c]) ++
        (listShuffle (x ++ [c]) y).map (· ++ [d])) := by
  induction x generalizing y with
  | nil =>
    induction y with
    | nil =>
      simp only [List.nil_append, listShuffle_cons_cons, listShuffle_nil_left,
        listShuffle_nil_right, List.map_singleton, List.cons_append]
      exact List.Perm.swap [d, c] [c, d] []
    | cons e y ihy =>
      have h1 := (List.Perm.refl [c :: e :: (y ++ [d])]).append (ihy.map (e :: ·))
      rw [← Multiset.coe_eq_coe] at h1 ⊢
      simp only [List.nil_append, List.cons_append, listShuffle_cons_cons,
        listShuffle_nil_left, List.map_singleton] at h1 ⊢
      rw [h1]
      simp only [List.map_cons, List.map_map, Function.comp_def, List.cons_append,
        ← Multiset.cons_coe, ← Multiset.singleton_add]
      abel
  | cons e x ihx =>
    induction y with
    | nil =>
      have h1 := ((ihx []).map (e :: ·)).append (List.Perm.refl [d :: e :: (x ++ [c])])
      rw [← Multiset.coe_eq_coe] at h1 ⊢
      simp only [List.nil_append, List.cons_append, listShuffle_cons_cons,
        listShuffle_nil_right, List.map_singleton, List.map_append, List.map_map,
        Function.comp_def] at h1 ⊢
      rw [h1]
      simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
      abel
    | cons f y ihy =>
      have h1 := ((ihx (f :: y)).map (e :: ·)).append (ihy.map (f :: ·))
      rw [← Multiset.coe_eq_coe] at h1 ⊢
      simp only [List.cons_append, listShuffle_cons_cons, List.map_append, List.map_map,
        Function.comp_def] at h1 ⊢
      rw [h1]; simp only [← Multiset.coe_add]; abel

private lemma listShuffle_reverse_perm (u v : List HoffmanLetter) :
    List.Perm ((listShuffle u v).map List.reverse) (listShuffle u.reverse v.reverse) := by
  induction u using List.reverseRecOn generalizing v with
  | nil => simp
  | append_singleton u a ihu =>
    induction v using List.reverseRecOn with
    | nil => simp
    | append_singleton v b ihv =>
      have h1 := (listShuffle_concat_perm u v a b).map List.reverse
      simp only [List.map_append, List.map_map, Function.comp_def, List.reverse_append,
        List.reverse_singleton, List.singleton_append] at h1 ⊢
      rw [listShuffle_cons_cons]
      have hA : List.Perm ((listShuffle u (v ++ [b])).map fun x ↦ a :: x.reverse)
          ((listShuffle u.reverse (b :: v.reverse)).map (a :: ·)) := by
        simpa only [List.map_map, Function.comp_def, List.reverse_append,
          List.reverse_singleton, List.singleton_append] using (ihu (v ++ [b])).map (a :: ·)
      have hB : List.Perm ((listShuffle (u ++ [a]) v).map fun x ↦ b :: x.reverse)
          ((listShuffle (a :: u.reverse) v.reverse).map (b :: ·)) := by
        simpa only [List.map_map, Function.comp_def, List.reverse_append,
          List.reverse_singleton, List.singleton_append] using ihv.map (b :: ·)
      exact h1.trans (hA.append hB)

/-- Word reversal commutes with the letter shuffle product $\mathrm{sh}$ on
`MultipleZeta.HoffmanAlgebra`. -/
theorem wordRevLinearEquiv_hoffmanShuffle (f g : HoffmanAlgebra) :
    wordRevLinearEquiv (hoffmanShuffle f g) =
      hoffmanShuffle (wordRevLinearEquiv f) (wordRevLinearEquiv g) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hoffmanShuffle_single, wordRevLinearEquiv_single, wordRevLinearEquiv_single,
    hoffmanShuffle_single, map_smul]
  congr 1
  have hperm :
      List.Perm ((wordShuffle u v).map wordRev) (wordShuffle (wordRev u) (wordRev v)) := by
    rw [wordShuffle_def, wordShuffle_def, List.map_map]
    have hcomp : wordRev ∘ FreeMonoid.ofList = FreeMonoid.ofList ∘ List.reverse := by
      funext l; apply FreeMonoid.toListEquiv.injective; simp [wordRev_def]
    have hr : (wordRev u).toList = u.toList.reverse := by simp [wordRev_def]
    have hs : (wordRev v).toList = v.toList.reverse := by simp [wordRev_def]
    rw [hcomp, ← List.map_map, hr, hs]
    exact (listShuffle_reverse_perm u.toList v.toList).map FreeMonoid.ofList
  have hmap_rev (L : List HoffmanWord) :
      wordRevLinearEquiv ((L.map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum) =
        ((L.map wordRev).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum := by
    induction L with
    | nil => simp
    | cons w ws ih => simp [List.map_cons, List.sum_cons, map_add, ih]
  rw [hmap_rev]
  exact (hperm.map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum_eq

private lemma algebraMap_eq_single_one (c : ℚ) :
    algebraMap ℚ HoffmanAlgebra c = MonoidAlgebra.single (1 : HoffmanWord) c := by
  rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
    smul_eq_mul, mul_one]

private noncomputable def supportedSubalgebra (P : HoffmanWord → Prop) (h1 : P 1)
    (hmul : ∀ {u v}, P u → P v → P (u * v)) : Subalgebra ℚ HoffmanAlgebra where
  carrier := MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | P w}
  zero_mem' := (MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | P w}).zero_mem
  add_mem' := (MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | P w}).add_mem
  one_mem' := by
    change (1 : HoffmanAlgebra) ∈ MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | P w}
    rw [MonoidAlgebra.one_def, MonoidAlgebra.mem_supported']
    intro w hw; rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exact False.elim (hw (Set.mem_ofPred.mpr (h ▸ h1)))
    · rfl
  mul_mem' {f g} hf hg := by
    change f ∈ MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | P w} at hf
    change g ∈ MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | P w} at hg
    change f * g ∈ MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | P w}
    rw [MonoidAlgebra.mem_supported'] at hf hg
    rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g, Finsupp.sum_mul]
    refine Submodule.sum_mem (MonoidAlgebra.supported ℚ ℚ _) fun u hu ↦ ?_
    dsimp only; rw [Finsupp.mul_sum]
    refine Submodule.sum_mem (MonoidAlgebra.supported ℚ ℚ _) fun v hv ↦ ?_
    dsimp only; rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.mem_supported']
    intro w hw
    have huP : P u := Classical.byContradiction fun hn ↦ Finsupp.mem_support_iff.mp hu (hf u hn)
    have hvP : P v := Classical.byContradiction fun hn ↦ Finsupp.mem_support_iff.mp hv (hg v hn)
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exact False.elim (hw (Set.mem_ofPred.mpr (h ▸ hmul huP hvP)))
    · rfl
  algebraMap_mem' c := by
    change algebraMap ℚ HoffmanAlgebra c ∈ MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | P w}
    rw [algebraMap_eq_single_one, MonoidAlgebra.mem_supported']
    intro w hw
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exact False.elim (hw (Set.mem_ofPred.mpr (h ▸ h1)))
    · rfl

/-- Muneta's descending subalgebra $\mathfrak{H}^1 = \mathbb{Q} + \mathfrak{H}y \subseteq
\mathfrak{H}$. -/
noncomputable def hoffmanDescOne : Subalgebra ℚ HoffmanAlgebra :=
  supportedSubalgebra IsDescOneWord isDescOneWord_one isDescOneWord_mul

/-- Muneta's descending subalgebra $\mathfrak{H}^0 = \mathbb{Q} + x\mathfrak{H}y \subseteq
\mathfrak{H}$. -/
noncomputable def hoffmanDescZero : Subalgebra ℚ HoffmanAlgebra :=
  supportedSubalgebra IsDescZeroWord isDescZeroWord_one isDescZeroWord_mul

lemma hoffmanDescOne_def :
    hoffmanDescOne.toSubmodule = MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | IsDescOneWord w} :=
  Submodule.ext fun _ ↦ Iff.rfl

lemma hoffmanDescZero_def :
    hoffmanDescZero.toSubmodule =
      MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | IsDescZeroWord w} :=
  Submodule.ext fun _ ↦ Iff.rfl

@[simp, grind =]
lemma mem_hoffmanDescOne_iff {f : HoffmanAlgebra} :
    f ∈ hoffmanDescOne ↔ ∀ w : HoffmanWord, f.coeff w ≠ 0 → IsDescOneWord w := by
  change f ∈ hoffmanDescOne.toSubmodule ↔ _
  rw [hoffmanDescOne_def, MonoidAlgebra.mem_supported']
  exact ⟨fun h w hw ↦ Classical.byContradiction fun hn ↦ hw (h w hn),
    fun h w hn ↦ Classical.byContradiction fun hw ↦ hn (h w hw)⟩

@[simp, grind =]
lemma mem_hoffmanDescZero_iff {f : HoffmanAlgebra} :
    f ∈ hoffmanDescZero ↔ ∀ w : HoffmanWord, f.coeff w ≠ 0 → IsDescZeroWord w := by
  change f ∈ hoffmanDescZero.toSubmodule ↔ _
  rw [hoffmanDescZero_def, MonoidAlgebra.mem_supported']
  exact ⟨fun h w hw ↦ Classical.byContradiction fun hn ↦ hw (h w hn),
    fun h w hn ↦ Classical.byContradiction fun hw ↦ hn (h w hw)⟩

lemma hoffmanDescZero_le_hoffmanDescOne : hoffmanDescZero ≤ hoffmanDescOne :=
  fun _ hf ↦ mem_hoffmanDescOne_iff.mpr fun w hw ↦
    isDescZeroWord_imp_one (mem_hoffmanDescZero_iff.mp hf w hw)

lemma single_mem_hoffmanDescOne {w : HoffmanWord} (hw : IsDescOneWord w) (c : ℚ) :
    MonoidAlgebra.single w c ∈ hoffmanDescOne := by
  rw [mem_hoffmanDescOne_iff]; intro w' hw'
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hw'
  split_ifs at hw' with h <;> [exact h ▸ hw; exact absurd rfl hw']

lemma single_mem_hoffmanDescZero {w : HoffmanWord} (hw : IsDescZeroWord w) (c : ℚ) :
    MonoidAlgebra.single w c ∈ hoffmanDescZero := by
  rw [mem_hoffmanDescZero_iff]; intro w' hw'
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hw'
  split_ifs at hw' with h <;> [exact h ▸ hw; exact absurd rfl hw']

private lemma coeff_wordRevLinearEquiv (f : HoffmanAlgebra) (w : HoffmanWord) :
    (wordRevLinearEquiv f).coeff (wordRev w) = f.coeff w := by
  classical
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum]
  have happly (s : Finset HoffmanWord) (F : HoffmanWord → HoffmanAlgebra) (a : HoffmanWord) :
      (∑ i ∈ s, F i).coeff a = ∑ i ∈ s, (F i).coeff a := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ihs =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, MonoidAlgebra.coeff_add,
        Finsupp.add_apply, ihs]
  rw [happly]
  by_cases hw : w ∈ f.coeff.support
  · rw [Finset.sum_eq_single w]
    · simp [MonoidAlgebra.coeff_single]
    · intro u _ hu
      rw [wordRevLinearEquiv_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_eq_right fun h ↦ hu (by simpa using congrArg wordRev h)]
    · intro hnot; exact absurd hw hnot
  · rw [Finsupp.notMem_support_iff.mp hw]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hne : u ≠ w := fun heq ↦ hw (heq ▸ hu)
    rw [wordRevLinearEquiv_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right fun h ↦ hne (by simpa using congrArg wordRev h)]

lemma wordRevLinearEquiv_mem_hoffmanOne_iff {f : HoffmanAlgebra} :
    wordRevLinearEquiv f ∈ HoffmanOne ↔ f ∈ hoffmanDescOne := by
  rw [mem_hoffmanOne_iff, mem_hoffmanDescOne_iff]
  exact ⟨fun h w hw ↦ (isHoffmanOneWord_wordRev_iff w).mp (h (wordRev w)
      (by rwa [coeff_wordRevLinearEquiv])),
    fun h w hw ↦ (isDescOneWord_wordRev_iff w).mp (h (wordRev w)
      (by rwa [← coeff_wordRevLinearEquiv, wordRev_wordRev]))⟩

lemma wordRevLinearEquiv_mem_hoffmanZero_iff {f : HoffmanAlgebra} :
    wordRevLinearEquiv f ∈ HoffmanZero ↔ f ∈ hoffmanDescZero := by
  rw [mem_hoffmanZero_iff, mem_hoffmanDescZero_iff]
  exact ⟨fun h w hw ↦ (isHoffmanZeroWord_wordRev_iff w).mp (h (wordRev w)
      (by rwa [coeff_wordRevLinearEquiv])),
    fun h w hw ↦ (isDescZeroWord_wordRev_iff w).mp (h (wordRev w)
      (by rwa [← coeff_wordRevLinearEquiv, wordRev_wordRev]))⟩

private lemma split_coeff_one (f : HoffmanAlgebra) :
    f = MonoidAlgebra.single 1 (f.coeff 1) +
      ∑ w ∈ f.coeff.support.erase 1, MonoidAlgebra.single w (f.coeff w) := by
  classical
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum]
  by_cases h1 : (1 : HoffmanWord) ∈ f.coeff.support
  · exact (Finset.add_sum_erase f.coeff.support
      (fun w ↦ MonoidAlgebra.single w (f.coeff w)) h1).symm
  · rw [Finsupp.notMem_support_iff.mp h1, MonoidAlgebra.single_zero, zero_add,
      Finset.erase_eq_self.mpr h1]

/-- Characterization $\mathfrak{H}^1 = \mathbb{Q} + \mathfrak{H}y$. -/
theorem mem_hoffmanDescOne_iff_exists_add_mul_hoffmanY {f : HoffmanAlgebra} :
    f ∈ hoffmanDescOne ↔
      ∃ c : ℚ, ∃ g : HoffmanAlgebra, f = algebraMap ℚ HoffmanAlgebra c + g * hoffmanY := by
  classical
  constructor
  · intro hf
    let g : HoffmanAlgebra := ∑ w ∈ f.coeff.support.erase 1,
      MonoidAlgebra.single (FreeMonoid.ofList w.toList.dropLast) (f.coeff w)
    refine ⟨f.coeff 1, g, ?_⟩
    conv_lhs => rw [split_coeff_one f]
    rw [algebraMap_eq_single_one]
    dsimp only [g]
    rw [Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    obtain ⟨hne, hsupp⟩ := Finset.mem_erase.mp hw
    have hw1 := mem_hoffmanDescOne_iff.mp hf w (Finsupp.mem_support_iff.mp hsupp)
    rw [isDescOneWord_iff] at hw1
    rcases hw1 with rfl | hy
    · exact absurd rfl hne
    · have hne_list : w.toList ≠ [] := fun h0 ↦ by simp [h0] at hy
      have hlast : w.toList.getLast hne_list = .y :=
        Option.some.inj (List.getLast?_eq_some_getLast hne_list ▸ hy)
      have hw_eq : w = FreeMonoid.ofList w.toList.dropLast * FreeMonoid.of .y := by
        apply FreeMonoid.toListEquiv.injective
        change w.toList =
          (FreeMonoid.ofList w.toList.dropLast * FreeMonoid.of HoffmanLetter.y).toList
        rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_of, ← hlast]
        exact (List.dropLast_append_getLast hne_list).symm
      rw [hoffmanY_def, MonoidAlgebra.single_mul_single, mul_one, ← hw_eq]
  · rintro ⟨c, g, rfl⟩
    refine hoffmanDescOne.add_mem (hoffmanDescOne.algebraMap_mem c) ?_
    rw [← MonoidAlgebra.sum_coeff_single g, Finsupp.sum, Finset.sum_mul]
    refine Subalgebra.sum_mem hoffmanDescOne fun u _ ↦ ?_
    rw [hoffmanY_def, MonoidAlgebra.single_mul_single, mul_one]
    exact single_mem_hoffmanDescOne (isDescOneWord_mul_y u) _

/-- Characterization $\mathfrak{H}^0 = \mathbb{Q} + x\mathfrak{H}y$. -/
theorem mem_hoffmanDescZero_iff_exists_add_hoffmanX_mul_hoffmanY {f : HoffmanAlgebra} :
    f ∈ hoffmanDescZero ↔
      ∃ c : ℚ, ∃ g : HoffmanAlgebra,
        f = algebraMap ℚ HoffmanAlgebra c + hoffmanX * g * hoffmanY := by
  classical
  constructor
  · intro hf
    let g : HoffmanAlgebra := ∑ w ∈ f.coeff.support.erase 1,
      MonoidAlgebra.single (FreeMonoid.ofList w.toList.tail.dropLast) (f.coeff w)
    refine ⟨f.coeff 1, g, ?_⟩
    conv_lhs => rw [split_coeff_one f]
    rw [algebraMap_eq_single_one]
    dsimp only [g]
    rw [Finset.mul_sum, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    obtain ⟨hne, hsupp⟩ := Finset.mem_erase.mp hw
    have hw0 := mem_hoffmanDescZero_iff.mp hf w (Finsupp.mem_support_iff.mp hsupp)
    rw [isDescZeroWord_iff] at hw0
    rcases hw0 with rfl | ⟨hx, hy⟩
    · exact absurd rfl hne
    · cases hl : w.toList with
      | nil => simp [hl] at hx
      | cons a t =>
        simp only [hl, List.head?_cons, Option.some.injEq] at hx; subst hx
        cases ht : t with
        | nil => simp [hl, ht] at hy
        | cons b bs =>
          have hne_t : t ≠ [] := by simp [ht]
          have hlast_t : t.getLast hne_t = .y := by
            rw [hl, ht, List.getLast?_cons_cons] at hy
            have hy' : t.getLast? = some .y := by rwa [ht]
            exact Option.some.inj (List.getLast?_eq_some_getLast hne_t ▸ hy')
          have hw_eq : w = FreeMonoid.of .x * FreeMonoid.ofList t.dropLast * FreeMonoid.of .y := by
            apply FreeMonoid.toListEquiv.injective
            change w.toList =
              (FreeMonoid.of HoffmanLetter.x * FreeMonoid.ofList t.dropLast *
                FreeMonoid.of HoffmanLetter.y).toList
            simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append, ← hlast_t]
            change w.toList = HoffmanLetter.x :: (t.dropLast ++ [t.getLast hne_t])
            rw [List.dropLast_append_getLast hne_t]
            exact hl
          simp only [List.tail_cons, ← ht]
          rw [hoffmanX_def, hoffmanY_def, MonoidAlgebra.single_mul_single,
            MonoidAlgebra.single_mul_single, one_mul, mul_one, ← hw_eq]
  · rintro ⟨c, g, rfl⟩
    refine hoffmanDescZero.add_mem (hoffmanDescZero.algebraMap_mem c) ?_
    rw [← MonoidAlgebra.sum_coeff_single g, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
    refine Subalgebra.sum_mem hoffmanDescZero fun u _ ↦ ?_
    rw [hoffmanX_def, hoffmanY_def, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, one_mul, mul_one]
    exact single_mem_hoffmanDescZero (isDescZeroWord_x_mul_y u) _

lemma hoffmanY_mem_hoffmanDescOne : hoffmanY ∈ hoffmanDescOne :=
  single_mem_hoffmanDescOne (by simpa only [one_mul] using isDescOneWord_mul_y 1) 1

lemma hoffmanX_notMem_hoffmanDescOne : hoffmanX ∉ hoffmanDescOne := fun h ↦
  not_isDescOneWord_mul_x 1
    (by simpa only [one_mul] using
      mem_hoffmanDescOne_iff.mp h (FreeMonoid.of .x) (by simp [hoffmanX_def]))

lemma hoffmanY_notMem_hoffmanDescZero : hoffmanY ∉ hoffmanDescZero := fun h ↦
  not_isDescZeroWord_y
    (mem_hoffmanDescZero_iff.mp h (FreeMonoid.of .y) (by simp [hoffmanY_def]))

/-- Closure of Muneta's $\mathfrak{H}^1$ under the letter shuffle product $\mathrm{sh}$. -/
theorem hoffmanShuffle_mem_hoffmanDescOne {f g : HoffmanAlgebra} (hf : f ∈ hoffmanDescOne)
    (hg : g ∈ hoffmanDescOne) : hoffmanShuffle f g ∈ hoffmanDescOne := by
  rw [← wordRevLinearEquiv_mem_hoffmanOne_iff, wordRevLinearEquiv_hoffmanShuffle]
  exact hoffmanShuffle_mem_hoffmanOne
    (wordRevLinearEquiv_mem_hoffmanOne_iff.mpr hf)
    (wordRevLinearEquiv_mem_hoffmanOne_iff.mpr hg)

/-- Closure of Muneta's $\mathfrak{H}^0$ under the letter shuffle product $\mathrm{sh}$. -/
theorem hoffmanShuffle_mem_hoffmanDescZero {f g : HoffmanAlgebra} (hf : f ∈ hoffmanDescZero)
    (hg : g ∈ hoffmanDescZero) : hoffmanShuffle f g ∈ hoffmanDescZero := by
  rw [← wordRevLinearEquiv_mem_hoffmanZero_iff, wordRevLinearEquiv_hoffmanShuffle]
  exact hoffmanShuffle_mem_hoffmanZero
    (wordRevLinearEquiv_mem_hoffmanZero_iff.mpr hf)
    (wordRevLinearEquiv_mem_hoffmanZero_iff.mpr hg)

/-- Convert a list of natural numbers $[k_1, \dots, k_r]$ into Muneta's descending Hoffman word
$x^{k_1 - 1} y \cdots x^{k_r - 1} y$. -/
def descWordOfIndex : List ℕ → HoffmanWord
  | [] => 1
  | k :: ks => FreeMonoid.of .x ^ (k - 1) * FreeMonoid.of .y * descWordOfIndex ks

@[simp] lemma descWordOfIndex_nil : descWordOfIndex [] = 1 := by rw [descWordOfIndex]
@[simp] lemma descWordOfIndex_cons (k : ℕ) (ks : List ℕ) :
    descWordOfIndex (k :: ks) =
      FreeMonoid.of .x ^ (k - 1) * FreeMonoid.of .y * descWordOfIndex ks := by
  rw [descWordOfIndex]

lemma descWordOfIndex_append (k l : List ℕ) :
    descWordOfIndex (k ++ l) = descWordOfIndex k * descWordOfIndex l := by
  induction k with
  | nil => simp
  | cons a ks ih => simp [ih, mul_assoc]

lemma wordRev_descWordOfIndex (k : List ℕ) :
    wordRev (descWordOfIndex k) = hoffmanWordOfIndex k.reverse := by
  induction k with
  | nil => simp [wordRev_def]
  | cons a ks ih =>
    rw [descWordOfIndex_cons, wordRev_mul, ih, List.reverse_cons,
      hoffmanWordOfIndex_append, hoffmanWordOfIndex_cons, hoffmanWordOfIndex_nil, mul_one]
    congr 1; rw [wordRev_mul, wordRev_of, wordRev_pow, wordRev_of]

lemma wordRev_hoffmanWordOfIndex (k : List ℕ) :
    wordRev (hoffmanWordOfIndex k) = descWordOfIndex k.reverse := by
  have h := congrArg wordRev (wordRev_descWordOfIndex k.reverse)
  simpa using h.symm

lemma isDescOneWord_descWordOfIndex (k : List ℕ) : IsDescOneWord (descWordOfIndex k) := by
  rw [← isHoffmanOneWord_wordRev_iff, wordRev_descWordOfIndex]
  exact isHoffmanOneWord_wordOfIndex k.reverse

lemma isDescZeroWord_descWordOfIndex {k : List ℕ}
    (hhead : ∀ hne : k ≠ [], 2 ≤ k.head hne) :
    IsDescZeroWord (descWordOfIndex k) := by
  cases k with
  | nil => exact isDescZeroWord_one
  | cons a ks =>
    have ha : 2 ≤ a := hhead (List.cons_ne_nil a ks)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, a - 1 = m + 1 := ⟨a - 2, by omega⟩
    have hhead_x : (descWordOfIndex (a :: ks)).toList.head? = some .x := by
      rw [descWordOfIndex_cons, hm, pow_succ', mul_assoc, mul_assoc, FreeMonoid.toList_mul,
        FreeMonoid.toList_of]; rfl
    have h1 := isDescOneWord_descWordOfIndex (a :: ks)
    rw [isDescOneWord_iff] at h1
    rcases h1 with h1 | hlast
    · have := congrArg (fun w : HoffmanWord ↦ w.toList.head?) h1
      rw [hhead_x] at this; simp at this
    · rw [isDescZeroWord_iff]; exact Or.inr ⟨hhead_x, hlast⟩

/-- The generator $z_k = x^{k-1} y \in \mathfrak{H}^1$ (for $k \ge 1$). -/
noncomputable def zGen (k : ℕ) : HoffmanAlgebra := hoffmanX ^ (k - 1) * hoffmanY

lemma zGen_def (k : ℕ) : zGen k = hoffmanX ^ (k - 1) * hoffmanY := by rw [zGen]
lemma zGen_one : zGen 1 = hoffmanY := by simp [zGen_def]
lemma zGen_two : zGen 2 = hoffmanX * hoffmanY := by simp [zGen_def]
lemma zGen_three : zGen 3 = hoffmanX ^ 2 * hoffmanY := by simp [zGen_def]

/-- Product of generators $z_{k_1} \cdots z_{k_r} \in \mathfrak{H}^1$ for an index list
$[k_1, \dots, k_r]$. -/
noncomputable def zWord (ks : List ℕ) : HoffmanAlgebra := (ks.map zGen).prod

lemma zWord_def (ks : List ℕ) : zWord ks = (ks.map zGen).prod := by rw [zWord]
@[simp] lemma zWord_nil : zWord [] = 1 := by rw [zWord_def]; rfl
@[simp] lemma zWord_cons (k : ℕ) (ks : List ℕ) : zWord (k :: ks) = zGen k * zWord ks := by
  rw [zWord_def, zWord_def]; rfl
lemma zWord_singleton (k : ℕ) : zWord [k] = zGen k := by simp [zWord_def]
lemma zWord_append (ks ls : List ℕ) : zWord (ks ++ ls) = zWord ks * zWord ls := by
  simp [zWord_def]
lemma zWord_replicate (m k : ℕ) : zWord (List.replicate m k) = zGen k ^ m := by
  simp [zWord_def]

lemma zWord_eq_single_descWordOfIndex (ks : List ℕ) :
    zWord ks = MonoidAlgebra.single (descWordOfIndex ks) 1 := by
  induction ks with
  | nil => simp [MonoidAlgebra.one_def]
  | cons k ks ih =>
    have hxpow : hoffmanX ^ (k - 1) = MonoidAlgebra.single (FreeMonoid.of .x ^ (k - 1)) 1 := by
      rw [hoffmanX_def, MonoidAlgebra.single_pow, one_pow]
    rw [zWord_cons, ih, zGen_def, hxpow, hoffmanY_def, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, one_mul, one_mul, descWordOfIndex_cons]

lemma zWord_mem_hoffmanDescOne (ks : List ℕ) : zWord ks ∈ hoffmanDescOne := by
  rw [zWord_eq_single_descWordOfIndex]
  exact single_mem_hoffmanDescOne (isDescOneWord_descWordOfIndex ks) 1

lemma zGen_mem_hoffmanDescOne (k : ℕ) : zGen k ∈ hoffmanDescOne := by
  simpa using zWord_mem_hoffmanDescOne [k]

lemma zWord_mem_hoffmanDescZero {ks : List ℕ} (hhead : ∀ hne : ks ≠ [], 2 ≤ ks.head hne) :
    zWord ks ∈ hoffmanDescZero := by
  rw [zWord_eq_single_descWordOfIndex]
  exact single_mem_hoffmanDescZero (isDescZeroWord_descWordOfIndex hhead) 1

lemma zGen_mem_hoffmanDescZero {k : ℕ} (hk : 2 ≤ k) : zGen k ∈ hoffmanDescZero := by
  simpa using zWord_mem_hoffmanDescZero (ks := [k]) (fun _ ↦ hk)

@[simp, grind =]
lemma wordRevLinearEquiv_zGen (k : ℕ) : wordRevLinearEquiv (zGen k) = hoffmanZ k := by
  rw [zGen_def, wordRevLinearEquiv_mul, wordRevLinearEquiv_pow, wordRevLinearEquiv_hoffmanX,
    wordRevLinearEquiv_hoffmanY, hoffmanZ_def]

lemma wordRevLinearEquiv_zWord (ks : List ℕ) :
    wordRevLinearEquiv (zWord ks) = MonoidAlgebra.single (hoffmanWordOfIndex ks.reverse) 1 := by
  rw [zWord_eq_single_descWordOfIndex, wordRevLinearEquiv_single, wordRev_descWordOfIndex]

/-- Canonical bijection between positive integer lists and descending $\mathfrak{H}^1$ words,
sending $[k_1, \dots, k_r] \mapsto x^{k_1 - 1} y \cdots x^{k_r - 1} y$. -/
def descPosIndexEquiv : List ℕ+ ≃ {w : HoffmanWord // IsDescOneWord w} where
  toFun ks := ⟨descWordOfIndex (ks.map PNat.val), isDescOneWord_descWordOfIndex _⟩
  invFun w :=
    (hoffmanPosIndexEquiv.symm ⟨wordRev w.1, (isHoffmanOneWord_wordRev_iff w.1).mpr w.2⟩).reverse
  left_inv ks := by
    dsimp only
    have hsub :
        (⟨wordRev (descWordOfIndex (ks.map PNat.val)),
            (isHoffmanOneWord_wordRev_iff _).mpr (isDescOneWord_descWordOfIndex _)⟩ :
          {w : HoffmanWord // IsHoffmanOneWord w}) = hoffmanPosIndexEquiv ks.reverse := by
      apply Subtype.ext
      dsimp only
      rw [hoffmanPosIndexEquiv_apply, List.map_reverse, wordRev_descWordOfIndex]
    rw [hsub, Equiv.symm_apply_apply, List.reverse_reverse]
  right_inv w := by
    apply Subtype.ext
    dsimp only
    let ks := hoffmanPosIndexEquiv.symm ⟨wordRev w.1, (isHoffmanOneWord_wordRev_iff w.1).mpr w.2⟩
    have hks : hoffmanWordOfIndex (ks.map PNat.val) = wordRev w.1 :=
      congrArg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply
        ⟨wordRev w.1, (isHoffmanOneWord_wordRev_iff w.1).mpr w.2⟩)
    rw [List.map_reverse, ← wordRev_hoffmanWordOfIndex, hks, wordRev_wordRev]

@[simp, grind =]
lemma descPosIndexEquiv_apply (ks : List ℕ+) :
    (descPosIndexEquiv ks).1 = descWordOfIndex (ks.map PNat.val) := by
  rw [descPosIndexEquiv]; rfl

@[simp, grind =]
lemma descPosIndexEquiv_symm_apply (w : {w : HoffmanWord // IsDescOneWord w}) :
    descPosIndexEquiv.symm w =
      (hoffmanPosIndexEquiv.symm
        ⟨wordRev w.1, (isHoffmanOneWord_wordRev_iff w.1).mpr w.2⟩).reverse := by
  rw [descPosIndexEquiv]; rfl

lemma descPosIndexEquiv_symm_one :
    descPosIndexEquiv.symm ⟨1, isDescOneWord_one⟩ = [] := by
  apply descPosIndexEquiv.injective; apply Subtype.ext
  rw [Equiv.apply_symm_apply, descPosIndexEquiv_apply, List.map_nil, descWordOfIndex_nil]

lemma descWordOfIndex_injective_of_pos {k l : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c)
    (hl : ∀ c ∈ l, 1 ≤ c) (heq : descWordOfIndex k = descWordOfIndex l) : k = l := by
  have hrev := congrArg wordRev heq
  rw [wordRev_descWordOfIndex, wordRev_descWordOfIndex] at hrev
  exact List.reverse_injective (hoffmanWordOfIndex_injective_of_pos
    (fun c hc ↦ hk c (List.mem_reverse.mp hc))
    (fun c hc ↦ hl c (List.mem_reverse.mp hc)) hrev)

private noncomputable def descOneToFreeMonoidAlg :
    hoffmanDescOne →ₗ[ℚ] MonoidAlgebra ℚ (FreeMonoid ℕ+) :=
  (hoffmanLinearLift fun w : HoffmanWord ↦
    if hw : IsDescOneWord w then
      MonoidAlgebra.single (FreeMonoid.ofList (descPosIndexEquiv.symm ⟨w, hw⟩)) 1
    else 0).comp hoffmanDescOne.val.toLinearMap

private lemma freeAlgebra_equiv_ι (a : ℕ+) :
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := ℕ+)) (FreeAlgebra.ι ℚ a) =
      MonoidAlgebra.single (FreeMonoid.of a) 1 := by
  change (FreeAlgebra.lift ℚ fun x ↦ MonoidAlgebra.of ℚ (FreeMonoid ℕ+) (.of x))
    (FreeAlgebra.ι ℚ a) = _
  rw [FreeAlgebra.lift_ι_apply]; rfl

private lemma freeAlgebra_equiv_symm_single (m : FreeMonoid ℕ+) :
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := ℕ+)).symm
        (MonoidAlgebra.single m 1) =
      (m.toList.map (FreeAlgebra.ι ℚ)).prod := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  rw [AlgEquiv.apply_symm_apply, map_list_prod]
  induction m using FreeMonoid.inductionOn' with
  | one => simp [MonoidAlgebra.one_def]
  | of_mul a u ih =>
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append, List.map_cons,
      List.map_cons, List.prod_cons, ← ih, freeAlgebra_equiv_ι, MonoidAlgebra.single_mul_single,
      one_mul]

private lemma coe_prod_zGen (ks : List ℕ+) :
    ((ks.map fun k : ℕ+ ↦ (⟨zGen k.val, zGen_mem_hoffmanDescOne k.val⟩ : hoffmanDescOne)).prod :
      HoffmanAlgebra) = zWord (ks.map PNat.val) := by
  induction ks with
  | nil => simp
  | cons a as ih => simp [zWord_cons, ih]

/-- The $\mathbb{Q}$-algebra isomorphism $\mathbb{Q}\langle \mathbb{N}_+ \rangle \simeq
\mathfrak{H}^1$ sending the free generator indexed by $k \in \mathbb{N}_+$ to $z_k = x^{k-1} y$,
establishing that $\mathfrak{H}^1$ is freely generated by $\{z_k\}_{k \ge 1}$. -/
noncomputable def freeAlgebraEquivHoffmanDescOne : FreeAlgebra ℚ ℕ+ ≃ₐ[ℚ] hoffmanDescOne := by
  let toAlg : FreeAlgebra ℚ ℕ+ →ₐ[ℚ] hoffmanDescOne :=
    FreeAlgebra.lift ℚ fun k : ℕ+ ↦ ⟨zGen k.val, zGen_mem_hoffmanDescOne k.val⟩
  let invLin : hoffmanDescOne →ₗ[ℚ] FreeAlgebra ℚ ℕ+ :=
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := ℕ+)).symm.toLinearMap.comp
      descOneToFreeMonoidAlg
  have hto_prod (ks : List ℕ+) :
      toAlg ((ks.map (FreeAlgebra.ι ℚ)).prod) =
        ⟨MonoidAlgebra.single (descWordOfIndex (ks.map PNat.val)) 1,
          single_mem_hoffmanDescOne (isDescOneWord_descWordOfIndex _) 1⟩ := by
    rw [map_list_prod]
    have hmap :
        (ks.map (FreeAlgebra.ι ℚ)).map toAlg =
          ks.map fun k : ℕ+ ↦ ⟨zGen k.val, zGen_mem_hoffmanDescOne k.val⟩ := by
      rw [List.map_map]
      exact List.map_congr_left fun k _ ↦ FreeAlgebra.lift_ι_apply _ k
    rw [hmap]; apply Subtype.ext; rw [coe_prod_zGen, zWord_eq_single_descWordOfIndex]
  refine AlgEquiv.ofBijective toAlg ⟨?_, ?_⟩
  · have hG : (descOneToFreeMonoidAlg.comp toAlg.toLinearMap).comp
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := ℕ+)).symm.toLinearMap =
        LinearMap.id := by
      ext m a
      congr 1
      dsimp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
        LinearMap.id_apply]
      simp only [MonoidAlgebra.lsingle_apply]
      rw [freeAlgebra_equiv_symm_single, hto_prod]
      dsimp only [descOneToFreeMonoidAlg, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Subalgebra.coe_val]
      rw [hoffmanLinearLift_single, one_smul, dite_eq_left (isDescOneWord_descWordOfIndex _)]
      have hsub :
          (⟨descWordOfIndex (m.toList.map PNat.val), isDescOneWord_descWordOfIndex _⟩ :
            {w : HoffmanWord // IsDescOneWord w}) = descPosIndexEquiv m.toList :=
        Subtype.ext (descPosIndexEquiv_apply m.toList).symm
      rw [hsub, Equiv.symm_apply_apply]
    have hleft : ∀ x : FreeAlgebra ℚ ℕ+, invLin (toAlg x) = x := fun x ↦ by
      have ha := LinearMap.congr_fun hG (FreeAlgebra.equivMonoidAlgebraFreeMonoid x)
      dsimp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
        LinearMap.id_apply] at ha
      rw [AlgEquiv.symm_apply_apply] at ha
      dsimp only [invLin, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
      rw [ha, AlgEquiv.symm_apply_apply]
    intro x y hxy; calc x = invLin (toAlg x) := (hleft x).symm
      _ = invLin (toAlg y) := by rw [hxy]
      _ = y := hleft y
  · intro ⟨y, hy⟩
    refine ⟨invLin ⟨y, hy⟩, ?_⟩
    have hdecomp : (⟨y, hy⟩ : hoffmanDescOne) =
        ∑ w ∈ y.coeff.support.attach, y.coeff w.1 •
          (⟨MonoidAlgebra.single w.1 1, single_mem_hoffmanDescOne
              (mem_hoffmanDescOne_iff.mp hy w.1 (Finsupp.mem_support_iff.mp w.2)) 1⟩ :
            hoffmanDescOne) := by
      apply Subtype.ext; change y = hoffmanDescOne.val (∑ w ∈ y.coeff.support.attach, _)
      rw [map_sum]
      conv_lhs => rw [← MonoidAlgebra.sum_coeff_single y, Finsupp.sum, ← Finset.sum_attach]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [map_smul, Subalgebra.coe_val, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hdecomp, map_sum, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [map_smul, map_smul]; congr 1
    have hw := mem_hoffmanDescOne_iff.mp hy w.1 (Finsupp.mem_support_iff.mp w.2)
    dsimp only [invLin, descOneToFreeMonoidAlg, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      AlgHom.toLinearMap_apply, Subalgebra.coe_val]
    rw [hoffmanLinearLift_single, one_smul, dite_eq_left hw, freeAlgebra_equiv_symm_single,
      FreeMonoid.toList_ofList, hto_prod]
    apply Subtype.ext; dsimp only
    rw [← descPosIndexEquiv_apply, Equiv.apply_symm_apply]

@[simp, grind =]
lemma freeAlgebraEquivHoffmanDescOne_apply_ι (k : ℕ+) :
    freeAlgebraEquivHoffmanDescOne (FreeAlgebra.ι ℚ k) =
      ⟨zGen k.val, zGen_mem_hoffmanDescOne k.val⟩ := by
  rw [freeAlgebraEquivHoffmanDescOne]
  exact FreeAlgebra.lift_ι_apply _ k

lemma freeAlgebraEquivHoffmanDescOne_map_prod_ι (ks : List ℕ+) :
    (freeAlgebraEquivHoffmanDescOne ((ks.map (FreeAlgebra.ι ℚ)).prod) : HoffmanAlgebra) =
      zWord (ks.map PNat.val) := by
  induction ks with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, Subalgebra.coe_mul,
      freeAlgebraEquivHoffmanDescOne_apply_ι, ih, zWord_cons]

end WordReversalAndSubalgebras

/-! ### Evaluation Map, Shuffle Multiplicativity, and Left-Product Shuffle Lemmas -/

section EvaluationAndShuffle

/-- Muneta's evaluation map $Z : \mathfrak{H}^0 \to \mathbb{R}$, extended $\mathbb{Q}$-linearly
to all of $\mathfrak{H}$ by word reversal into `MultipleZeta.hoffmanEval MultipleZeta.mzv`. On
descending generators it satisfies $Z(1) = 1$ and
$Z(z_{k_1} \cdots z_{k_r}) = \zeta(k_1, \dots, k_r)$ (`MultipleZeta.multipleZeta`). -/
noncomputable def evalZ : HoffmanAlgebra →ₗ[ℚ] ℝ :=
  (hoffmanEval mzv).comp wordRevLinearEquiv.toLinearMap

lemma evalZ_def (f : HoffmanAlgebra) :
    evalZ f = hoffmanEval mzv (wordRevLinearEquiv f) := by
  rw [evalZ, LinearMap.comp_apply, LinearEquiv.coe_coe]

@[simp, grind =]
theorem evalZ_one : evalZ 1 = 1 := by
  rw [evalZ_def, wordRevLinearEquiv_one, hoffmanEval_one, mzv_nil]

/-- Rational scalar evaluation under `evalZ`: $Z(q \cdot 1) = q$. -/
@[grind =]
theorem evalZ_algebraMap (q : ℚ) : evalZ (algebraMap ℚ HoffmanAlgebra q) = q := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, evalZ_one, Rat.smul_def, mul_one]

/-- On a word $z_{k_1} \cdots z_{k_r}$ with $k_i \ge 1$, `evalZ` equals the descending multiple zeta
value `MultipleZeta.multipleZeta [k₁, ..., kᵣ]`. -/
theorem evalZ_zWord {ks : List ℕ} (hks : ∀ k ∈ ks, 1 ≤ k) :
    evalZ (zWord ks) = multipleZeta ks := by
  rw [evalZ_def, wordRevLinearEquiv_zWord, hoffmanEval_wordOfIndex mzv
      (fun c hc ↦ hks c (List.mem_reverse.mp hc)), mzv_def, List.reverse_reverse]

/-- On a single generator $z_k$ with $k \ge 1$,
`evalZ (zGen k) = MultipleZeta.multipleZeta [k]`. -/
theorem evalZ_zGen {k : ℕ} (hk : 1 ≤ k) : evalZ (zGen k) = multipleZeta [k] := by
  simpa using evalZ_zWord (ks := [k]) (by simpa using hk)

/-- Restriction of `evalZ` to Muneta's subalgebra $\mathfrak{H}^0 \subseteq \mathfrak{H}$. -/
noncomputable def evalZZero : hoffmanDescZero →ₗ[ℚ] ℝ :=
  evalZ.comp hoffmanDescZero.val.toLinearMap

lemma evalZZero_def : evalZZero = evalZ.comp hoffmanDescZero.val.toLinearMap := by rw [evalZZero]
@[simp, grind =] lemma evalZZero_apply (f : hoffmanDescZero) : evalZZero f = evalZ f.1 := by
  rw [evalZZero_def]; rfl

/-- Evaluation of $1 \in \mathfrak{H}^0$ under `evalZZero`: $Z(1) = 1$. -/
@[grind =]
theorem evalZZero_one : evalZZero 1 = 1 := by
  rw [evalZZero_apply, OneMemClass.coe_one, evalZ_one]

/-- On an admissible descending word $z_{k_1} \cdots z_{k_r} \in \mathfrak{H}^0$ (all $k_i \ge 1$
and $k_1 \ge 2$ when nonempty), `evalZZero` equals `MultipleZeta.multipleZeta [k₁, ..., kᵣ]`. -/
theorem evalZZero_zWord {ks : List ℕ} (hks : ∀ k ∈ ks, 1 ≤ k)
    (hhead : ∀ hne : ks ≠ [], 2 ≤ ks.head hne) :
    evalZZero ⟨zWord ks, zWord_mem_hoffmanDescZero hhead⟩ = multipleZeta ks :=
  evalZ_zWord hks

/-- On a single admissible generator $z_k \in \mathfrak{H}^0$ ($k \ge 2$), `evalZZero` equals
`MultipleZeta.multipleZeta [k]`. -/
theorem evalZZero_zGen {k : ℕ} (hk : 2 ≤ k) :
    evalZZero ⟨zGen k, zGen_mem_hoffmanDescZero hk⟩ = multipleZeta [k] :=
  evalZ_zGen (by omega)

/-- Uniqueness of `evalZZero` on $\mathfrak{H}^0$: any $\mathbb{Q}$-linear map
$L : \mathfrak{H}^0 \to \mathbb{R}$ satisfying $L(1) = 1$ and
$L(z_{k_1} \cdots z_{k_r}) = \zeta(k_1, \dots, k_r)$ for all admissible indices agrees with
`evalZZero`. -/
theorem evalZZero_unique (L : hoffmanDescZero →ₗ[ℚ] ℝ)
    (h1 : L 1 = 1)
    (hL : ∀ {ks : List ℕ} (hne : ks ≠ []), (∀ k ∈ ks, 1 ≤ k) → (hhead : 2 ≤ ks.head hne) →
      L ⟨zWord ks, zWord_mem_hoffmanDescZero (fun _ ↦ hhead)⟩ = multipleZeta ks) :
    L = evalZZero := by
  ext ⟨f, hf⟩
  have hdecomp : (⟨f, hf⟩ : hoffmanDescZero) =
      ∑ w ∈ f.coeff.support.attach, f.coeff w.1 •
        (⟨MonoidAlgebra.single w.1 1, single_mem_hoffmanDescZero
            (mem_hoffmanDescZero_iff.mp hf w.1 (Finsupp.mem_support_iff.mp w.2)) 1⟩ :
          hoffmanDescZero) := by
    apply Subtype.ext; change f = hoffmanDescZero.val (∑ w ∈ f.coeff.support.attach, _)
    rw [map_sum]
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [map_smul, Subalgebra.coe_val, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hdecomp, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul, map_smul]; congr 1
  have hw0 := mem_hoffmanDescZero_iff.mp hf w.1 (Finsupp.mem_support_iff.mp w.2)
  have hw0' := hw0; rw [isDescZeroWord_iff] at hw0'
  rcases hw0' with hw1 | ⟨hx, _⟩
  · have hsub :
        (⟨MonoidAlgebra.single w.1 1, single_mem_hoffmanDescZero hw0 1⟩ : hoffmanDescZero) = 1 :=
      Subtype.ext (by simp [hw1, MonoidAlgebra.one_def])
    rw [hsub, h1, evalZZero_one]
  · have hw_one := isDescZeroWord_imp_one hw0
    let ks := descPosIndexEquiv.symm ⟨w.1, hw_one⟩
    have hks_eq : descWordOfIndex (ks.map PNat.val) = w.1 := by
      have h := congrArg Subtype.val (descPosIndexEquiv.apply_symm_apply ⟨w.1, hw_one⟩)
      rwa [descPosIndexEquiv_apply] at h
    have hks_ne' : ks ≠ [] := fun hnil ↦ by
      rw [hnil, List.map_nil, descWordOfIndex_nil] at hks_eq; rw [← hks_eq] at hx; simp at hx
    have hks_ne : ks.map PNat.val ≠ [] := by simp [hks_ne']
    have hpos : ∀ c ∈ ks.map PNat.val, 1 ≤ c := fun c hc ↦ by
      rcases List.mem_map.mp hc with ⟨p, _, rfl⟩; exact p.pos
    have hhead : 2 ≤ (ks.map PNat.val).head hks_ne := by
      obtain ⟨a, as, hk⟩ := List.exists_cons_of_ne_nil hks_ne'
      simp only [hk, List.map_cons, List.head_cons]
      by_contra hlt
      have ha1 : a.val = 1 := by have := a.pos; omega
      have hword : w.1 = FreeMonoid.of .y * descWordOfIndex (as.map PNat.val) := by
        rw [← hks_eq, hk, List.map_cons, descWordOfIndex_cons, ha1, Nat.sub_self, pow_zero,
          one_mul]
      rw [hword, FreeMonoid.toList_mul, FreeMonoid.toList_of] at hx; simp at hx
    have hsub :
        (⟨MonoidAlgebra.single w.1 1, single_mem_hoffmanDescZero hw0 1⟩ : hoffmanDescZero) =
          ⟨zWord (ks.map PNat.val), zWord_mem_hoffmanDescZero (fun _ ↦ hhead)⟩ := by
      apply Subtype.ext; dsimp only
      rw [zWord_eq_single_descWordOfIndex, hks_eq]
    rw [hsub, hL hks_ne hpos hhead, evalZZero_zWord hpos (fun _ ↦ hhead)]

/-- **Shuffle product formula for $Z$ on $\mathfrak{H}^0$**: for all
$w_1, w_2 \in \mathfrak{H}^0$, $Z(w_1 \mathbin{\mathrm{sh}} w_2) = Z(w_1)\,Z(w_2)$. -/
theorem evalZ_hoffmanShuffle {w₁ w₂ : HoffmanAlgebra} (hw₁ : w₁ ∈ hoffmanDescZero)
    (hw₂ : w₂ ∈ hoffmanDescZero) :
    evalZ (hoffmanShuffle w₁ w₂) = evalZ w₁ * evalZ w₂ := by
  rw [evalZ_def, evalZ_def, evalZ_def, wordRevLinearEquiv_hoffmanShuffle]
  exact hoffmanEval_mzv_shuffle
    (wordRevLinearEquiv_mem_hoffmanZero_iff.mpr hw₁)
    (wordRevLinearEquiv_mem_hoffmanZero_iff.mpr hw₂)

/-- Shuffle product formula for the restricted map `evalZZero` on $\mathfrak{H}^0$:
$Z(w_1 \mathbin{\mathrm{sh}} w_2) = Z(w_1)\,Z(w_2)$. -/
theorem evalZZero_hoffmanShuffle (w₁ w₂ : hoffmanDescZero) :
    evalZZero ⟨hoffmanShuffle w₁.1 w₂.1, hoffmanShuffle_mem_hoffmanDescZero w₁.2 w₂.2⟩ =
      evalZZero w₁ * evalZZero w₂ :=
  evalZ_hoffmanShuffle w₁.2 w₂.2

/-- Step identity for `MultipleZeta.hoffmanShuffle` on left-multiplied words:
$(a f) \mathbin{\mathrm{sh}} (b g) = a (f \mathbin{\mathrm{sh}} (b g)) +
b ((a f) \mathbin{\mathrm{sh}} g)$. -/
theorem hoffmanShuffle_letter_mul_letter_mul (a b : HoffmanLetter) (f g : HoffmanAlgebra) :
    hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a) 1 * f)
        (MonoidAlgebra.single (FreeMonoid.of b) 1 * g) =
      MonoidAlgebra.single (FreeMonoid.of a) 1 *
          hoffmanShuffle f (MonoidAlgebra.single (FreeMonoid.of b) 1 * g) +
        MonoidAlgebra.single (FreeMonoid.of b) 1 *
          hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a) 1 * f) g := by
  let L₁ : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
    (hoffmanShuffle.flip (MonoidAlgebra.single (FreeMonoid.of b) 1 * g)).comp
      (LinearMap.mulLeft ℚ (MonoidAlgebra.single (FreeMonoid.of a) 1))
  let L₂ : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
    (LinearMap.mulLeft ℚ (MonoidAlgebra.single (FreeMonoid.of a) 1)).comp
        (hoffmanShuffle.flip (MonoidAlgebra.single (FreeMonoid.of b) 1 * g)) +
      (LinearMap.mulLeft ℚ (MonoidAlgebra.single (FreeMonoid.of b) 1)).comp
        ((hoffmanShuffle.flip g).comp
          (LinearMap.mulLeft ℚ (MonoidAlgebra.single (FreeMonoid.of a) 1)))
  have hL : L₁ = L₂ := by
    ext u c
    congr 1
    dsimp only [L₁, L₂, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.flip_apply,
      LinearMap.mulLeft_apply]
    simp only [MonoidAlgebra.lsingle_apply]
    rw [MonoidAlgebra.single_mul_single, one_mul, hoffmanShuffle_of_mul_left]
  exact LinearMap.congr_fun hL f

/-- Left-product step identity for `hoffmanX * f` and `hoffmanX * g`. -/
theorem hoffmanShuffle_hoffmanX_mul_hoffmanX_mul (f g : HoffmanAlgebra) :
    hoffmanShuffle (hoffmanX * f) (hoffmanX * g) =
      hoffmanX * hoffmanShuffle f (hoffmanX * g) + hoffmanX * hoffmanShuffle (hoffmanX * f) g := by
  rw [hoffmanX_def]; exact hoffmanShuffle_letter_mul_letter_mul .x .x f g

/-- Left-product step identity for `hoffmanX * f` and `hoffmanY * g`. -/
theorem hoffmanShuffle_hoffmanX_mul_hoffmanY_mul (f g : HoffmanAlgebra) :
    hoffmanShuffle (hoffmanX * f) (hoffmanY * g) =
      hoffmanX * hoffmanShuffle f (hoffmanY * g) + hoffmanY * hoffmanShuffle (hoffmanX * f) g := by
  rw [hoffmanX_def, hoffmanY_def]; exact hoffmanShuffle_letter_mul_letter_mul .x .y f g

/-- Left-product step identity for `hoffmanY * f` and `hoffmanX * g`. -/
theorem hoffmanShuffle_hoffmanY_mul_hoffmanX_mul (f g : HoffmanAlgebra) :
    hoffmanShuffle (hoffmanY * f) (hoffmanX * g) =
      hoffmanY * hoffmanShuffle f (hoffmanX * g) + hoffmanX * hoffmanShuffle (hoffmanY * f) g := by
  rw [hoffmanY_def, hoffmanX_def]; exact hoffmanShuffle_letter_mul_letter_mul .y .x f g

/-- Left-product step identity for `hoffmanY * f` and `hoffmanY * g`. -/
theorem hoffmanShuffle_hoffmanY_mul_hoffmanY_mul (f g : HoffmanAlgebra) :
    hoffmanShuffle (hoffmanY * f) (hoffmanY * g) =
      hoffmanY * hoffmanShuffle f (hoffmanY * g) + hoffmanY * hoffmanShuffle (hoffmanY * f) g := by
  rw [hoffmanY_def]; exact hoffmanShuffle_letter_mul_letter_mul .y .y f g

end EvaluationAndShuffle

end Papers.arxiv_0802_4331
