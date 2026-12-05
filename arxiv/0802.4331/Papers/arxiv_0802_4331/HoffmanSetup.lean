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

public import Papers.arxiv_0802_4331.HoffmanDesc

/-!
# Word-Level $z$-Shuffle Product and Composition-Sum Bridge

This module formalizes the $z$-level shuffle product $\widetilde{\mathrm{sh}}$ on
$\mathfrak{H}^1 = \mathbb{Q}\langle z_1, z_2, \dots \rangle$ from Section 2 of Shuichi Muneta,
*A note on evaluations of multiple zeta values* (`main.tex`,
`arXiv:0802.4331v1`) under standard Lean axioms, together with the Section 1--2 algebraic and
evaluation bridge rewriting the Bowman--Bradley composition sum as
$Z(z_2^m \mathbin{\widetilde{\mathrm{sh}}} (z_3 z_1)^n)$.

## Main declarations

- `Papers.arxiv_0802_4331.indexShuffle`, `Papers.arxiv_0802_4331.descWordShuffle`,
  `Papers.arxiv_0802_4331.zShuffle`, `Papers.arxiv_0802_4331.zShuffleDescOne`:
  list-level and $\mathbb{Q}$-bilinear word-level shuffle product $\widetilde{\mathrm{sh}}$ on
  $\mathfrak{H}^1$, with commutativity, associativity, closure on $\mathfrak{H}^1$ and
  $\mathfrak{H}^0$, and Section 2 examples `zShuffle_zGen_zGen` and
  `zShuffle_zGen_zGen_mul_zGen`.
- `Papers.arxiv_0802_4331.weakCompositions`, `Papers.arxiv_0802_4331.interleaveTwos`,
  `Papers.arxiv_0802_4331.bowmanBradleyIndex`:
  weak compositions $j_0 + \cdots + j_{2n} = m$ and the interleaved index list
  $(\{2\}_{j_0}, 3, \{2\}_{j_1}, 1, \dots, 3, \{2\}_{j_{2n-1}}, 1, \{2\}_{j_{2n}})$.
- `Papers.arxiv_0802_4331.zShuffle_zGen_two_pow_zGen_three_one_pow`,
  `Papers.arxiv_0802_4331.evalZ_zShuffle_zGen_two_pow_zGen_three_one_pow`:
  algebraic and $Z$-evaluation bridge between $z_2^m \mathbin{\widetilde{\mathrm{sh}}} (z_3 z_1)^n$
  and the Bowman--Bradley composition sum in `MultipleZeta.multipleZeta`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:0802.4331v1`):
- Section 2 (`Algebraic setup`, lines 107--118): $z$-shuffle $\widetilde{\mathrm{sh}}$, examples
  $z_m \mathbin{\widetilde{\mathrm{sh}}} z_n$ and $z_m \mathbin{\widetilde{\mathrm{sh}}} z_n z_l$,
  and the composition-sum identity for Section 1 (Theorem 1, lines 59--66).
-/

public section

namespace Papers.arxiv_0802_4331

open MultipleZeta

/-! ### Word Shuffle $\widetilde{\mathrm{sh}}$ on $\mathbb{Q}\langle z_1, z_2, \dots \rangle$ -/

section ZShuffle

/-- List-level shuffle of positive integer index tuples, returning all interleaved lists with
multiplicities. -/
def indexShuffle : List ℕ+ → List ℕ+ → List (List ℕ+)
  | [], v => [v]
  | a :: u, [] => [a :: u]
  | a :: u, b :: v =>
      (indexShuffle u (b :: v)).map (a :: ·) ++
        (indexShuffle (a :: u) v).map (b :: ·)

@[simp]
lemma indexShuffle_nil_left (v : List ℕ+) : indexShuffle [] v = [v] := by
  cases v <;> rw [indexShuffle]

@[simp]
lemma indexShuffle_nil_right (u : List ℕ+) : indexShuffle u [] = [u] := by
  cases u <;> rw [indexShuffle]

@[simp]
lemma indexShuffle_cons_cons (a b : ℕ+) (u v : List ℕ+) :
    indexShuffle (a :: u) (b :: v) =
      (indexShuffle u (b :: v)).map (a :: ·) ++
        (indexShuffle (a :: u) v).map (b :: ·) := by
  conv_lhs => rw [indexShuffle]

private lemma indexShuffle_perm (u v : List ℕ+) :
    List.Perm (indexShuffle u v) (indexShuffle v u) := by
  induction u generalizing v with
  | nil => simp
  | cons a u ihu =>
    induction v with
    | nil => simp
    | cons b v ihv =>
      rw [indexShuffle_cons_cons, indexShuffle_cons_cons]
      exact (List.perm_append_comm).trans
        ((ihv.map (b :: ·)).append ((ihu (b :: v)).map (a :: ·)))

/-- Word-level $z$-shuffle list on descending words (empty if either word is outside
$\mathfrak{H}^1$). -/
def descWordShuffle (u v : HoffmanWord) : List HoffmanWord :=
  if hu : IsDescOneWord u then
    if hv : IsDescOneWord v then
      (indexShuffle (descPosIndexEquiv.symm ⟨u, hu⟩)
        (descPosIndexEquiv.symm ⟨v, hv⟩)).map fun ks ↦ (descPosIndexEquiv ks).1
    else []
  else []

lemma descWordShuffle_of_isDescOneWord {u v : HoffmanWord}
    (hu : IsDescOneWord u) (hv : IsDescOneWord v) :
    descWordShuffle u v =
      (indexShuffle (descPosIndexEquiv.symm ⟨u, hu⟩)
        (descPosIndexEquiv.symm ⟨v, hv⟩)).map fun ks ↦ (descPosIndexEquiv ks).1 := by
  rw [descWordShuffle, dite_eq_left hu, dite_eq_left hv]

/-- The $\mathbb{Q}$-bilinear $z$-level shuffle product $\widetilde{\mathrm{sh}} :
\mathfrak{H} \to \mathfrak{H} \to \mathfrak{H}$, acting on words in
$\mathfrak{H}^1 = \mathbb{Q}\langle z_1, z_2, \dots \rangle$ via `indexShuffle` and vanishing
outside $\mathfrak{H}^1$. -/
noncomputable def zShuffle : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  hoffmanBilinearLift fun u v ↦
    ((descWordShuffle u v).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum

lemma zShuffle_def :
    zShuffle = hoffmanBilinearLift fun u v ↦
      ((descWordShuffle u v).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum := by
  rw [zShuffle]

@[simp, grind =]
lemma zShuffle_single (u v : HoffmanWord) (c d : ℚ) :
    zShuffle (MonoidAlgebra.single u c) (MonoidAlgebra.single v d) =
      (c * d) • ((descWordShuffle u v).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum := by
  rw [zShuffle_def, hoffmanBilinearLift_single]

lemma zShuffle_posIndex_single (ks ls : List ℕ+) :
    zShuffle (MonoidAlgebra.single (descPosIndexEquiv ks).1 1)
        (MonoidAlgebra.single (descPosIndexEquiv ls).1 1) =
      ((indexShuffle ks ls).map fun ms ↦
        MonoidAlgebra.single (descPosIndexEquiv ms).1 (1 : ℚ)).sum := by
  rw [zShuffle_single, mul_one, one_smul, descWordShuffle_of_isDescOneWord
    (descPosIndexEquiv ks).2 (descPosIndexEquiv ls).2, List.map_map]
  simp only [Subtype.coe_eta, Equiv.symm_apply_apply, Function.comp_def]

/-- Commutativity of `zShuffle` on `MultipleZeta.HoffmanAlgebra`. -/
theorem zShuffle_comm (f g : HoffmanAlgebra) : zShuffle f g = zShuffle g f := by
  have hbil : zShuffle = zShuffle.flip := by
    refine MonoidAlgebra.lhom_ext' (R := ℚ) (M := HoffmanWord) fun u ↦ ?_
    refine LinearMap.ext_ring ?_
    change zShuffle (MonoidAlgebra.single u 1) = zShuffle.flip (MonoidAlgebra.single u 1)
    refine MonoidAlgebra.lhom_ext' (R := ℚ) (M := HoffmanWord) fun v ↦ ?_
    refine LinearMap.ext_ring ?_
    change zShuffle (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1) =
      zShuffle (MonoidAlgebra.single v 1) (MonoidAlgebra.single u 1)
    rw [zShuffle_single, zShuffle_single, mul_one, one_smul, one_smul]
    by_cases hu : IsDescOneWord u
    · by_cases hv : IsDescOneWord v
      · rw [descWordShuffle_of_isDescOneWord hu hv, descWordShuffle_of_isDescOneWord hv hu]
        exact (((indexShuffle_perm _ _).map fun ks ↦ (descPosIndexEquiv ks).1).map
          fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum_eq
      · rw [descWordShuffle, dite_eq_left hu, dite_eq_right hv, descWordShuffle, dite_eq_right hv]
    · by_cases hv : IsDescOneWord v
      · rw [descWordShuffle, dite_eq_right hu, descWordShuffle, dite_eq_left hv, dite_eq_right hu]
      · rw [descWordShuffle, dite_eq_right hu, descWordShuffle, dite_eq_right hv]
  exact LinearMap.congr_fun (LinearMap.congr_fun hbil f) g

@[simp]
lemma zShuffle_one_left {w : HoffmanAlgebra} (hw : w ∈ hoffmanDescOne) : zShuffle 1 w = w := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single w]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single w]
  change zShuffle (MonoidAlgebra.single 1 1) (w.coeff.sum MonoidAlgebra.single) = _
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hv1 := mem_hoffmanDescOne_iff.mp hw v (Finsupp.mem_support_iff.mp hv)
  rw [zShuffle_single, one_mul, descWordShuffle_of_isDescOneWord isDescOneWord_one hv1,
    descPosIndexEquiv_symm_one, indexShuffle_nil_left, List.map_singleton, List.map_singleton,
    List.sum_singleton, Equiv.apply_symm_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

@[simp]
lemma zShuffle_one_right {w : HoffmanAlgebra} (hw : w ∈ hoffmanDescOne) : zShuffle w 1 = w := by
  rw [zShuffle_comm, zShuffle_one_left hw]

private lemma submodule_list_sum_mem {M : Type*} [AddCommGroup M] [Module ℚ M]
    (S : Submodule ℚ M) {l : List M} (hl : ∀ z ∈ l, z ∈ S) : l.sum ∈ S := by
  induction l with
  | nil => exact S.zero_mem
  | cons z zs ih =>
    exact S.add_mem (hl z List.mem_cons_self) (ih fun w hw ↦ hl w (List.mem_cons_of_mem z hw))

private lemma list_mul_sum {R : Type*} [Semiring R] (r : R) (L : List R) :
    r * L.sum = (L.map (r * ·)).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [mul_add, ih]

/-- Closure of Muneta's $\mathfrak{H}^1$ under `zShuffle`. -/
theorem zShuffle_mem_hoffmanDescOne (f g : HoffmanAlgebra) :
    zShuffle f g ∈ hoffmanDescOne := by
  rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Subalgebra.sum_mem hoffmanDescOne fun v _ ↦ Subalgebra.sum_mem hoffmanDescOne fun u _ ↦ ?_
  rw [zShuffle_single]
  refine hoffmanDescOne.smul_mem
    (submodule_list_sum_mem hoffmanDescOne.toSubmodule fun z hz ↦ ?_) _
  rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
  by_cases hu : IsDescOneWord u
  · by_cases hv : IsDescOneWord v
    · rw [descWordShuffle_of_isDescOneWord hu hv, List.mem_map] at hw
      rcases hw with ⟨ks, _, rfl⟩
      exact single_mem_hoffmanDescOne (descPosIndexEquiv ks).2 1
    · rw [descWordShuffle, dite_eq_left hu, dite_eq_right hv] at hw; simp at hw
  · rw [descWordShuffle, dite_eq_right hu] at hw; simp at hw

/-- Restriction of `zShuffle` to Muneta's subalgebra $\mathfrak{H}^1$. -/
noncomputable def zShuffleDescOne :
    hoffmanDescOne →ₗ[ℚ] hoffmanDescOne →ₗ[ℚ] hoffmanDescOne where
  toFun f :=
    { toFun g := ⟨zShuffle f.1 g.1, zShuffle_mem_hoffmanDescOne f.1 g.1⟩
      map_add' g₁ g₂ := Subtype.ext (map_add (zShuffle f.1) g₁.1 g₂.1)
      map_smul' c g := Subtype.ext (map_smul (zShuffle f.1) c g.1) }
  map_add' f₁ f₂ := by ext g; simp [LinearMap.add_apply]
  map_smul' c f := by ext g; simp [LinearMap.smul_apply]

lemma zShuffleDescOne_def (f g : hoffmanDescOne) :
    zShuffleDescOne f g = ⟨zShuffle f.1 g.1, zShuffle_mem_hoffmanDescOne f.1 g.1⟩ := by
  rw [zShuffleDescOne]; rfl

@[simp, grind =]
lemma zShuffleDescOne_apply (f g : hoffmanDescOne) :
    (zShuffleDescOne f g : HoffmanAlgebra) = zShuffle f.1 g.1 := by
  rw [zShuffleDescOne_def]

private lemma zShuffle_of_not_one_left {u : HoffmanWord} (hu : ¬ IsDescOneWord u)
    (g : HoffmanAlgebra) : zShuffle (MonoidAlgebra.single u 1) g = 0 := by
  have h0 : zShuffle (MonoidAlgebra.single u 1) = 0 := by
    refine MonoidAlgebra.lhom_ext' (R := ℚ) (M := HoffmanWord) fun v ↦ ?_
    refine LinearMap.ext_ring ?_
    change zShuffle (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1) = 0
    rw [zShuffle_single, one_mul, one_smul, descWordShuffle, dite_eq_right hu, List.map_nil,
      List.sum_nil]
  exact LinearMap.congr_fun h0 g

private lemma zShuffle_of_not_one_right (f : HoffmanAlgebra) {v : HoffmanWord}
    (hv : ¬ IsDescOneWord v) : zShuffle f (MonoidAlgebra.single v 1) = 0 := by
  rw [zShuffle_comm, zShuffle_of_not_one_left hv]

private lemma single_descPosIndex_cons (a : ℕ+) (ks : List ℕ+) :
    MonoidAlgebra.single (descPosIndexEquiv (a :: ks)).1 (1 : ℚ) =
      zGen a.val * MonoidAlgebra.single (descPosIndexEquiv ks).1 1 := by
  have hxpow : hoffmanX ^ (a.val - 1) = MonoidAlgebra.single (FreeMonoid.of .x ^ (a.val - 1)) 1 :=
    by rw [hoffmanX_def, MonoidAlgebra.single_pow, one_pow]
  rw [descPosIndexEquiv_apply, List.map_cons, descWordOfIndex_cons, zGen_def,
    hxpow, hoffmanY_def, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    one_mul, one_mul, descPosIndexEquiv_apply]

private lemma zShuffle_cons_cons_single (a b : ℕ+) (u v : List ℕ+) :
    zShuffle (MonoidAlgebra.single (descPosIndexEquiv (a :: u)).1 1)
        (MonoidAlgebra.single (descPosIndexEquiv (b :: v)).1 1) =
      zGen a.val * zShuffle (MonoidAlgebra.single (descPosIndexEquiv u).1 1)
          (MonoidAlgebra.single (descPosIndexEquiv (b :: v)).1 1) +
        zGen b.val * zShuffle (MonoidAlgebra.single (descPosIndexEquiv (a :: u)).1 1)
          (MonoidAlgebra.single (descPosIndexEquiv v).1 1) := by
  simp only [zShuffle_posIndex_single, indexShuffle_cons_cons, List.map_append, List.sum_append]
  congr 1 <;>
    (rw [list_mul_sum, List.map_map, List.map_map]; congr 1
     exact List.map_congr_left fun ms _ ↦ single_descPosIndex_cons _ ms)

/-- Defining step identity for `zShuffle` on words starting with $z_{k_1}$ and $z_{k_2}$ ($k_1,
k_2 \ge 1$):
$(z_{k_1} w_1) \mathbin{\widetilde{\mathrm{sh}}} (z_{k_2} w_2) =
z_{k_1} (w_1 \mathbin{\widetilde{\mathrm{sh}}} z_{k_2} w_2) +
z_{k_2} (z_{k_1} w_1 \mathbin{\widetilde{\mathrm{sh}}} w_2)$. -/
theorem zShuffle_zGen_mul {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {w₁ w₂ : HoffmanAlgebra} (hw₁ : w₁ ∈ hoffmanDescOne) (hw₂ : w₂ ∈ hoffmanDescOne) :
    zShuffle (zGen k₁ * w₁) (zGen k₂ * w₂) =
      zGen k₁ * zShuffle w₁ (zGen k₂ * w₂) + zGen k₂ * zShuffle (zGen k₁ * w₁) w₂ := by
  let a : ℕ+ := ⟨k₁, hk₁⟩; let b : ℕ+ := ⟨k₂, hk₂⟩
  change zShuffle (zGen a.val * w₁) (zGen b.val * w₂) =
    zGen a.val * zShuffle w₁ (zGen b.val * w₂) + zGen b.val * zShuffle (zGen a.val * w₁) w₂
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single w₁, ← MonoidAlgebra.sum_coeff_single w₂]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single w₁, ← MonoidAlgebra.sum_coeff_single w₂]
  simp only [Finsupp.sum, Finset.mul_sum, map_sum, LinearMap.sum_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu1 := mem_hoffmanDescOne_iff.mp hw₁ u (Finsupp.mem_support_iff.mp hu)
  have hv1 := mem_hoffmanDescOne_iff.mp hw₂ v (Finsupp.mem_support_iff.mp hv)
  let ku := descPosIndexEquiv.symm ⟨u, hu1⟩
  let kv := descPosIndexEquiv.symm ⟨v, hv1⟩
  have hku : (descPosIndexEquiv ku).1 = u :=
    congrArg Subtype.val (descPosIndexEquiv.apply_symm_apply ⟨u, hu1⟩)
  have hkv : (descPosIndexEquiv kv).1 = v :=
    congrArg Subtype.val (descPosIndexEquiv.apply_symm_apply ⟨v, hv1⟩)
  have hsu : MonoidAlgebra.single u (w₁.coeff u) =
      w₁.coeff u • MonoidAlgebra.single (descPosIndexEquiv ku).1 1 := by
    rw [hku, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hsv : MonoidAlgebra.single v (w₂.coeff v) =
      w₂.coeff v • MonoidAlgebra.single (descPosIndexEquiv kv).1 1 := by
    rw [hkv, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsu, hsv, mul_smul_comm, mul_smul_comm, LinearMap.map_smul₂, map_smul,
    LinearMap.map_smul₂, map_smul, map_smul, map_smul, mul_smul_comm, mul_smul_comm,
    ← single_descPosIndex_cons, ← single_descPosIndex_cons, zShuffle_cons_cons_single, smul_add,
    smul_add, smul_comm (w₁.coeff u) (w₂.coeff v)]
  have hfix : ∀ x y : HoffmanAlgebra,
      zGen b.val * w₂.coeff v • ((w₁.coeff u • zShuffle x) y) =
        w₁.coeff u • w₂.coeff v • (zGen b.val * zShuffle x y) := fun x y ↦ by
    rw [LinearMap.smul_apply, smul_comm (w₂.coeff v) (w₁.coeff u), mul_smul_comm, mul_smul_comm]
  rw [hfix]

private lemma zShuffle_cons_left (a b : ℕ+) (u : List ℕ+) {g : HoffmanAlgebra}
    (hg : g ∈ hoffmanDescOne) :
    zShuffle (MonoidAlgebra.single (descPosIndexEquiv (a :: u)).1 1) (zGen b.val * g) =
      zGen a.val *
          zShuffle (MonoidAlgebra.single (descPosIndexEquiv u).1 1) (zGen b.val * g) +
        zGen b.val *
          zShuffle (MonoidAlgebra.single (descPosIndexEquiv (a :: u)).1 1) g := by
  rw [single_descPosIndex_cons]
  exact zShuffle_zGen_mul a.pos b.pos (single_mem_hoffmanDescOne (descPosIndexEquiv u).2 1) hg

private lemma zShuffle_cons_right (a b : ℕ+) {f : HoffmanAlgebra} (hf : f ∈ hoffmanDescOne)
    (v : List ℕ+) :
    zShuffle (zGen a.val * f) (MonoidAlgebra.single (descPosIndexEquiv (b :: v)).1 1) =
      zGen a.val *
          zShuffle f (MonoidAlgebra.single (descPosIndexEquiv (b :: v)).1 1) +
        zGen b.val *
          zShuffle (zGen a.val * f) (MonoidAlgebra.single (descPosIndexEquiv v).1 1) := by
  rw [single_descPosIndex_cons]
  exact zShuffle_zGen_mul a.pos b.pos hf (single_mem_hoffmanDescOne (descPosIndexEquiv v).2 1)

private lemma zShuffle_assoc_posIndex (u v w : List ℕ+) :
    zShuffle
        (zShuffle (MonoidAlgebra.single (descPosIndexEquiv u).1 1)
          (MonoidAlgebra.single (descPosIndexEquiv v).1 1))
        (MonoidAlgebra.single (descPosIndexEquiv w).1 1) =
      zShuffle (MonoidAlgebra.single (descPosIndexEquiv u).1 1)
        (zShuffle (MonoidAlgebra.single (descPosIndexEquiv v).1 1)
          (MonoidAlgebra.single (descPosIndexEquiv w).1 1)) := by
  let e (ks : List ℕ+) : HoffmanAlgebra := MonoidAlgebra.single (descPosIndexEquiv ks).1 1
  change zShuffle (zShuffle (e u) (e v)) (e w) = zShuffle (e u) (zShuffle (e v) (e w))
  have he_mem (ks : List ℕ+) : e ks ∈ hoffmanDescOne :=
    single_mem_hoffmanDescOne (descPosIndexEquiv ks).2 1
  have hz_mem {f g : HoffmanAlgebra} : zShuffle f g ∈ hoffmanDescOne :=
    zShuffle_mem_hoffmanDescOne f g
  induction u generalizing v w with
  | nil =>
    have h1 : e [] = 1 := by
      dsimp only [e]; rw [descPosIndexEquiv_apply, List.map_nil, descWordOfIndex_nil,
        MonoidAlgebra.one_def]
    rw [h1, zShuffle_one_left (he_mem v), zShuffle_one_left hz_mem]
  | cons a u ihu =>
    induction v generalizing w with
    | nil =>
      have h1 : e [] = 1 := by
        dsimp only [e]; rw [descPosIndexEquiv_apply, List.map_nil, descWordOfIndex_nil,
          MonoidAlgebra.one_def]
      rw [h1, zShuffle_one_right (he_mem (a :: u)), zShuffle_one_left (he_mem w)]
    | cons b v ihv =>
      induction w with
      | nil =>
        have h1 : e [] = 1 := by
          dsimp only [e]; rw [descPosIndexEquiv_apply, List.map_nil, descWordOfIndex_nil,
            MonoidAlgebra.one_def]
        rw [h1, zShuffle_one_right hz_mem, zShuffle_one_right (he_mem (b :: v))]
      | cons c w ihw =>
        have hcons_cons (x y : ℕ+) (xs ys : List ℕ+) :
            zShuffle (e (x :: xs)) (e (y :: ys)) =
              zGen x.val * zShuffle (e xs) (e (y :: ys)) +
                zGen y.val * zShuffle (e (x :: xs)) (e ys) :=
          zShuffle_cons_cons_single x y xs ys
        have hleft_step (x y : ℕ+) (xs : List ℕ+) {g : HoffmanAlgebra} (hg : g ∈ hoffmanDescOne) :
            zShuffle (e (x :: xs)) (zGen y.val * g) =
              zGen x.val * zShuffle (e xs) (zGen y.val * g) +
                zGen y.val * zShuffle (e (x :: xs)) g :=
          zShuffle_cons_left x y xs hg
        have hright_step (x y : ℕ+) {f : HoffmanAlgebra} (hf : f ∈ hoffmanDescOne) (ys : List ℕ+) :
            zShuffle (zGen x.val * f) (e (y :: ys)) =
              zGen x.val * zShuffle f (e (y :: ys)) +
                zGen y.val * zShuffle (zGen x.val * f) (e ys) :=
          zShuffle_cons_right x y hf ys
        have hau_mid :
            zShuffle (zShuffle (e u) (e (b :: v))) (e (c :: w)) =
              zShuffle (e u) (zGen b.val * zShuffle (e v) (e (c :: w))) +
                zShuffle (e u) (zGen c.val * zShuffle (e (b :: v)) (e w)) := by
          rw [ihu (b :: v) (c :: w), hcons_cons b c v w, map_add]
        have hbv :
            zGen b.val * zShuffle (zShuffle (e (a :: u)) (e v)) (e (c :: w)) =
              zGen b.val * zShuffle (e (a :: u)) (zShuffle (e v) (e (c :: w))) :=
          congrArg (zGen b.val * ·) (ihv (c :: w))
        have hcw :
            zGen c.val * zShuffle (zGen a.val * zShuffle (e u) (e (b :: v))) (e w) +
                zGen c.val * zShuffle (zGen b.val * zShuffle (e (a :: u)) (e v)) (e w) =
              zGen c.val * zShuffle (e (a :: u)) (zShuffle (e (b :: v)) (e w)) := by
          rw [← mul_add, ← LinearMap.map_add₂, ← hcons_cons a b u v, ihw]
        have hlhs :
            zShuffle (zShuffle (e (a :: u)) (e (b :: v))) (e (c :: w)) =
              zGen a.val *
                  (zShuffle (e u) (zGen b.val * zShuffle (e v) (e (c :: w))) +
                    zShuffle (e u) (zGen c.val * zShuffle (e (b :: v)) (e w))) +
                zGen b.val * zShuffle (e (a :: u)) (zShuffle (e v) (e (c :: w))) +
                zGen c.val * zShuffle (e (a :: u)) (zShuffle (e (b :: v)) (e w)) := by
          rw [hcons_cons a b u v, LinearMap.map_add₂, hright_step a c hz_mem w,
            hright_step b c hz_mem w, hau_mid]
          calc
            zGen a.val *
                  (zShuffle (e u) (zGen b.val * zShuffle (e v) (e (c :: w))) +
                    zShuffle (e u) (zGen c.val * zShuffle (e (b :: v)) (e w))) +
                zGen c.val * zShuffle (zGen a.val * zShuffle (e u) (e (b :: v))) (e w) +
                (zGen b.val * zShuffle (zShuffle (e (a :: u)) (e v)) (e (c :: w)) +
                  zGen c.val * zShuffle (zGen b.val * zShuffle (e (a :: u)) (e v)) (e w))
              = zGen a.val *
                    (zShuffle (e u) (zGen b.val * zShuffle (e v) (e (c :: w))) +
                      zShuffle (e u) (zGen c.val * zShuffle (e (b :: v)) (e w))) +
                  zGen b.val * zShuffle (zShuffle (e (a :: u)) (e v)) (e (c :: w)) +
                  (zGen c.val * zShuffle (zGen a.val * zShuffle (e u) (e (b :: v))) (e w) +
                    zGen c.val * zShuffle (zGen b.val * zShuffle (e (a :: u)) (e v)) (e w)) := by
                abel
            _ = _ := by rw [hbv, hcw]
        have hrhs :
            zShuffle (e (a :: u)) (zShuffle (e (b :: v)) (e (c :: w))) =
              zGen a.val *
                  (zShuffle (e u) (zGen b.val * zShuffle (e v) (e (c :: w))) +
                    zShuffle (e u) (zGen c.val * zShuffle (e (b :: v)) (e w))) +
                zGen b.val * zShuffle (e (a :: u)) (zShuffle (e v) (e (c :: w))) +
                zGen c.val * zShuffle (e (a :: u)) (zShuffle (e (b :: v)) (e w)) := by
          rw [hcons_cons b c v w, map_add, hleft_step a b u hz_mem, hleft_step a c u hz_mem,
            mul_add]
          abel
        exact hlhs.trans hrhs.symm

/-- Associativity of `zShuffle` on `MultipleZeta.HoffmanAlgebra`. -/
theorem zShuffle_assoc (f g h : HoffmanAlgebra) :
    zShuffle (zShuffle f g) h = zShuffle f (zShuffle g h) := by
  let L₁ : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
    { toFun u :=
        { toFun v :=
            { toFun w := zShuffle (zShuffle u v) w
              map_add' w₁ w₂ := map_add _ _ _
              map_smul' c w := by rw [map_smul, RingHom.id_apply] }
          map_add' v₁ v₂ := by ext w; simp [LinearMap.add_apply]
          map_smul' c v := by ext w; simp [LinearMap.smul_apply] }
      map_add' u₁ u₂ := by ext v w; simp [LinearMap.add_apply]
      map_smul' c u := by ext v w; simp [LinearMap.smul_apply] }
  let L₂ : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
    { toFun u :=
        { toFun v :=
            { toFun w := zShuffle u (zShuffle v w)
              map_add' w₁ w₂ := by rw [map_add, map_add]
              map_smul' c w := by rw [map_smul, map_smul, RingHom.id_apply] }
          map_add' v₁ v₂ := by ext w; simp [LinearMap.add_apply]
          map_smul' c v := by ext w; simp [LinearMap.smul_apply] }
      map_add' u₁ u₂ := by ext v w; simp [LinearMap.add_apply]
      map_smul' c u := by ext v w; simp [LinearMap.smul_apply] }
  have hL : L₁ = L₂ := by
    refine MonoidAlgebra.lhom_ext' (R := ℚ) (M := HoffmanWord) fun u ↦ ?_
    refine LinearMap.ext_ring ?_
    change L₁ (MonoidAlgebra.single u 1) = L₂ (MonoidAlgebra.single u 1)
    refine MonoidAlgebra.lhom_ext' (R := ℚ) (M := HoffmanWord) fun v ↦ ?_
    refine LinearMap.ext_ring ?_
    change L₁ (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1) =
      L₂ (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1)
    refine MonoidAlgebra.lhom_ext' (R := ℚ) (M := HoffmanWord) fun w ↦ ?_
    refine LinearMap.ext_ring ?_
    change zShuffle (zShuffle (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1))
        (MonoidAlgebra.single w 1) =
      zShuffle (MonoidAlgebra.single u 1)
        (zShuffle (MonoidAlgebra.single v 1) (MonoidAlgebra.single w 1))
    by_cases hu : IsDescOneWord u
    · by_cases hv : IsDescOneWord v
      · by_cases hw : IsDescOneWord w
        · let ku := descPosIndexEquiv.symm ⟨u, hu⟩
          let kv := descPosIndexEquiv.symm ⟨v, hv⟩
          let kw := descPosIndexEquiv.symm ⟨w, hw⟩
          have hku : (descPosIndexEquiv ku).1 = u :=
            congrArg Subtype.val (descPosIndexEquiv.apply_symm_apply ⟨u, hu⟩)
          have hkv : (descPosIndexEquiv kv).1 = v :=
            congrArg Subtype.val (descPosIndexEquiv.apply_symm_apply ⟨v, hv⟩)
          have hkw : (descPosIndexEquiv kw).1 = w :=
            congrArg Subtype.val (descPosIndexEquiv.apply_symm_apply ⟨w, hw⟩)
          rw [← hku, ← hkv, ← hkw]
          exact zShuffle_assoc_posIndex ku kv kw
        · rw [zShuffle_of_not_one_right _ hw, zShuffle_of_not_one_right _ hw, map_zero]
      · rw [zShuffle_of_not_one_right _ hv, zShuffle_of_not_one_left hv, map_zero,
          LinearMap.zero_apply, map_zero]
    · rw [zShuffle_of_not_one_left hu, zShuffle_of_not_one_left hu, map_zero, LinearMap.zero_apply]
  exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun hL f) g) h

private lemma isDescZeroWord_of_head_ge_two {ks : List ℕ+}
    (h : ∀ hne : ks ≠ [], 2 ≤ (ks.head hne).val) :
    IsDescZeroWord (descPosIndexEquiv ks).1 := by
  rw [descPosIndexEquiv_apply]
  refine isDescZeroWord_descWordOfIndex fun hne ↦ ?_
  have hks : ks ≠ [] := fun h0 ↦ hne (by simp [h0])
  obtain ⟨a, as, hk⟩ := List.exists_cons_of_ne_nil hks
  simp only [hk, List.map_cons, List.head_cons]
  have hhead := h hks
  simp only [hk, List.head_cons] at hhead
  exact hhead

private lemma head_ge_two_of_isDescZeroWord {w : HoffmanWord} (hw : IsDescZeroWord w) :
    ∀ hne : descPosIndexEquiv.symm ⟨w, isDescZeroWord_imp_one hw⟩ ≠ [],
      2 ≤ ((descPosIndexEquiv.symm ⟨w, isDescZeroWord_imp_one hw⟩).head hne).val := by
  intro hne
  let ks := descPosIndexEquiv.symm ⟨w, isDescZeroWord_imp_one hw⟩
  have hks_eq : descWordOfIndex (ks.map PNat.val) = w := by
    have h := congrArg Subtype.val
      (descPosIndexEquiv.apply_symm_apply ⟨w, isDescZeroWord_imp_one hw⟩)
    rwa [descPosIndexEquiv_apply] at h
  have hw' := hw; rw [isDescZeroWord_iff] at hw'
  rcases hw' with rfl | ⟨hx, _⟩
  · have hnil : ks = [] := descPosIndexEquiv_symm_one
    exact absurd hnil hne
  · obtain ⟨a, as, hk⟩ := List.exists_cons_of_ne_nil hne
    change 2 ≤ (ks.head hne).val
    have hk' : ks = a :: as := hk
    simp only [hk', List.head_cons]
    by_contra hlt
    have ha1 : a.val = 1 := by have := a.pos; omega
    have hword : w = FreeMonoid.of .y * descWordOfIndex (as.map PNat.val) := by
      rw [← hks_eq, hk', List.map_cons, descWordOfIndex_cons, ha1, Nat.sub_self, pow_zero,
        one_mul]
    rw [hword, FreeMonoid.toList_mul, FreeMonoid.toList_of] at hx; simp at hx

private lemma mem_indexShuffle_head_ge_two {u v w : List ℕ+} (hw : w ∈ indexShuffle u v)
    (hu : ∀ h : u ≠ [], 2 ≤ (u.head h).val) (hv : ∀ h : v ≠ [], 2 ≤ (v.head h).val) :
    ∀ h : w ≠ [], 2 ≤ (w.head h).val := by
  intro hne
  cases u with
  | nil => rw [indexShuffle_nil_left, List.mem_singleton] at hw; subst hw; exact hv hne
  | cons a us =>
    cases v with
    | nil => rw [indexShuffle_nil_right, List.mem_singleton] at hw; subst hw; exact hu hne
    | cons b vs =>
      simp only [indexShuffle_cons_cons, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · simpa using hu (List.cons_ne_nil a us)
      · simpa using hv (List.cons_ne_nil b vs)

/-- Closure of Muneta's $\mathfrak{H}^0$ under `zShuffle`. -/
theorem zShuffle_mem_hoffmanDescZero {f g : HoffmanAlgebra} (hf : f ∈ hoffmanDescZero)
    (hg : g ∈ hoffmanDescZero) : zShuffle f g ∈ hoffmanDescZero := by
  rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Subalgebra.sum_mem hoffmanDescZero fun v hv ↦
    Subalgebra.sum_mem hoffmanDescZero fun u hu ↦ ?_
  have hu0 := mem_hoffmanDescZero_iff.mp hf u (Finsupp.mem_support_iff.mp hu)
  have hv0 := mem_hoffmanDescZero_iff.mp hg v (Finsupp.mem_support_iff.mp hv)
  have hu1 := isDescZeroWord_imp_one hu0
  have hv1 := isDescZeroWord_imp_one hv0
  rw [zShuffle_single]
  refine hoffmanDescZero.smul_mem
    (submodule_list_sum_mem hoffmanDescZero.toSubmodule fun z hz ↦ ?_) _
  rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
  rw [descWordShuffle_of_isDescOneWord hu1 hv1, List.mem_map] at hw
  rcases hw with ⟨ks, hks, rfl⟩
  exact single_mem_hoffmanDescZero
    (isDescZeroWord_of_head_ge_two (mem_indexShuffle_head_ge_two hks
      (head_ge_two_of_isDescZeroWord hu0) (head_ge_two_of_isDescZeroWord hv0))) 1

/-- In particular, $z_2^m \mathbin{\widetilde{\mathrm{sh}}} (z_3 z_1)^n \in \mathfrak{H}^0$ for all
$m, n \in \mathbb{N}$. -/
theorem zShuffle_zGen_two_pow_zGen_three_one_pow_mem_hoffmanDescZero (m n : ℕ) :
    zShuffle (zGen 2 ^ m) ((zGen 3 * zGen 1) ^ n) ∈ hoffmanDescZero := by
  refine zShuffle_mem_hoffmanDescZero
    (hoffmanDescZero.pow_mem (zGen_mem_hoffmanDescZero le_rfl) m)
    (hoffmanDescZero.pow_mem ?_ n)
  have h31 : zGen 3 * zGen 1 = zWord [3, 1] := by simp [zWord_cons]
  rw [h31]; exact zWord_mem_hoffmanDescZero (by simp)

/-- Word shuffle of two single generators:
$z_m \mathbin{\widetilde{\mathrm{sh}}} z_n = z_m z_n + z_n z_m$ for $m, n \ge 1$. -/
theorem zShuffle_zGen_zGen {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    zShuffle (zGen m) (zGen n) = zGen m * zGen n + zGen n * zGen m := by
  have h := zShuffle_zGen_mul hm hn hoffmanDescOne.one_mem hoffmanDescOne.one_mem
  simpa [zShuffle_one_left (zGen_mem_hoffmanDescOne _),
    zShuffle_one_right (zGen_mem_hoffmanDescOne _)] using h

/-- Word shuffle of a generator with a product of two generators:
$z_m \mathbin{\widetilde{\mathrm{sh}}} z_n z_l = z_m z_n z_l + z_n z_m z_l + z_n z_l z_m$
for $m, n, l \ge 1$. -/
theorem zShuffle_zGen_zGen_mul_zGen {m n l : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hl : 1 ≤ l) :
    zShuffle (zGen m) (zGen n * zGen l) =
      zGen m * zGen n * zGen l + zGen n * zGen m * zGen l + zGen n * zGen l * zGen m := by
  have h := zShuffle_zGen_mul hm hn hoffmanDescOne.one_mem (zGen_mem_hoffmanDescOne l)
  rw [mul_one, zShuffle_one_left (hoffmanDescOne.mul_mem (zGen_mem_hoffmanDescOne n)
    (zGen_mem_hoffmanDescOne l)), zShuffle_zGen_zGen hm hl, mul_add] at h
  rw [h]; simp only [mul_assoc, add_assoc]

end ZShuffle

/-! ### Weak Compositions and Bowman--Bradley Composition-Sum Bridge -/

section CompositionBridge

/-- The finite set of weak compositions of $m$ into $k$ nonnegative integer parts:
$\{j : \mathrm{Fin}\, k \to \mathbb{N} \mid \sum_{i} j(i) = m\}$. -/
def weakCompositions (k m : ℕ) : Finset (Fin k → ℕ) :=
  ((Finset.univ : Finset (Fin k → Fin (m + 1))).filter
    (fun j ↦ ∑ i : Fin k, (j i : ℕ) = m)).map
    ⟨fun j i ↦ (j i).val, fun _ _ h ↦ funext fun i ↦ Fin.ext (congrFun h i)⟩

lemma weakCompositions_def (k m : ℕ) :
    weakCompositions k m =
      ((Finset.univ : Finset (Fin k → Fin (m + 1))).filter
        (fun j ↦ ∑ i : Fin k, (j i : ℕ) = m)).map
        ⟨fun j i ↦ (j i).val, fun _ _ h ↦ funext fun i ↦ Fin.ext (congrFun h i)⟩ := by
  rw [weakCompositions]

@[simp, grind =]
lemma mem_weakCompositions {k m : ℕ} {j : Fin k → ℕ} :
    j ∈ weakCompositions k m ↔ ∑ i : Fin k, j i = m := by
  rw [weakCompositions_def, Finset.mem_map]
  constructor
  · rintro ⟨j', hj', rfl⟩; exact (Finset.mem_filter.mp hj').2
  · intro hj
    refine ⟨fun i ↦ ⟨j i, Nat.lt_succ_of_le ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
    rw [← hj]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

private lemma weakCompositions_one_sum {M : Type*} [AddCommMonoid M]
    (m : ℕ) (F : (Fin 1 → ℕ) → M) :
    ∑ j ∈ weakCompositions 1 m, F j = F (fun _ ↦ m) := by
  have hsingle : weakCompositions 1 m = {fun _ ↦ m} := by
    ext j; rw [mem_weakCompositions, Finset.mem_singleton, Fin.sum_univ_one]
    exact ⟨fun hj ↦ funext fun i ↦ by rw [Fin.eq_zero i, hj], fun hj ↦ by rw [hj]⟩
  rw [hsingle, Finset.sum_singleton]

private lemma weakCompositions_zero_sum {M : Type*} [AddCommMonoid M]
    (k : ℕ) (F : (Fin k → ℕ) → M) :
    ∑ j ∈ weakCompositions k 0, F j = F 0 := by
  have hsingle : weakCompositions k 0 = {0} := by
    ext j; rw [mem_weakCompositions, Finset.mem_singleton, Finset.sum_eq_zero_iff]
    exact ⟨fun hj ↦ funext fun i ↦ hj i (Finset.mem_univ i), fun hj i _ ↦ by rw [hj]; rfl⟩
  rw [hsingle, Finset.sum_singleton]

private lemma weakCompositions_succ_sum {M : Type*} [AddCommMonoid M]
    (k m : ℕ) (F : (Fin (k + 1) → ℕ) → M) :
    ∑ j ∈ weakCompositions (k + 1) m, F j =
      ∑ a ∈ Finset.range (m + 1), ∑ t ∈ weakCompositions k (m - a), F (Fin.cons a t) := by
  let S : Finset (Σ _ : ℕ, Fin k → ℕ) :=
    (Finset.range (m + 1)).sigma fun a ↦ weakCompositions k (m - a)
  let emb : (Σ _ : ℕ, Fin k → ℕ) ↪ (Fin (k + 1) → ℕ) :=
    ⟨fun p ↦ Fin.cons p.1 p.2, fun p q h ↦ Sigma.ext (by simpa using congrFun h 0)
      (heq_of_eq (funext fun i ↦ by simpa using congrFun h i.succ))⟩
  have hmap : S.map emb = weakCompositions (k + 1) m := by
    ext j; rw [Finset.mem_map, mem_weakCompositions, Fin.sum_univ_succ]
    constructor
    · rintro ⟨⟨a, t⟩, hat, rfl⟩
      simp only [S, Finset.mem_sigma, Finset.mem_range, mem_weakCompositions] at hat
      change (Fin.cons a t : Fin (k + 1) → ℕ) 0 +
        ∑ i : Fin k, (Fin.cons a t : Fin (k + 1) → ℕ) i.succ = m
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega
    · intro hj
      refine ⟨⟨j 0, Fin.tail j⟩, ?_, Fin.cons_self_tail j⟩
      simp only [S, Finset.mem_sigma, Finset.mem_range, mem_weakCompositions, Fin.tail]
      exact ⟨by omega, by omega⟩
  rw [← hmap, Finset.sum_map, Finset.sum_sigma]; rfl

/-- Interleave $j_0$ copies of $2$ before $u_0$, $j_1$ copies of $2$ before $u_1$, and so on,
ending with $j_{|u|}$ copies of $2$, forming
$(\{2\}_{j_0}, u_0, \{2\}_{j_1}, \dots, u_{r-1}, \{2\}_{j_r})$. -/
def interleaveTwos : (u : List ℕ) → (Fin (u.length + 1) → ℕ) → List ℕ
  | [], j => List.replicate (j 0) 2
  | a :: u, j => List.replicate (j 0) 2 ++ a :: interleaveTwos u (Fin.tail j)

@[simp]
lemma interleaveTwos_nil (j : Fin 1 → ℕ) :
    interleaveTwos [] j = List.replicate (j 0) 2 := by rw [interleaveTwos]

@[simp]
lemma interleaveTwos_cons (a : ℕ) (u : List ℕ) (j : Fin ((a :: u).length + 1) → ℕ) :
    interleaveTwos (a :: u) j =
      List.replicate (j 0) 2 ++ a :: interleaveTwos u (Fin.tail j) := by
  conv_lhs => rw [interleaveTwos]

private lemma interleaveTwos_zero (u : List ℕ) : interleaveTwos u 0 = u := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [interleaveTwos_cons]
    change List.replicate 0 2 ++ a :: interleaveTwos u 0 = a :: u
    simp [ih]

private lemma zShuffle_zGen_two_pow_zWord (u : List ℕ) (hu : ∀ k ∈ u, 1 ≤ k) (m : ℕ) :
    zShuffle (zGen 2 ^ m) (zWord u) =
      ∑ j ∈ weakCompositions (u.length + 1) m, zWord (interleaveTwos u j) := by
  induction u generalizing m with
  | nil =>
    rw [zWord_nil, zShuffle_one_right (hoffmanDescOne.pow_mem (zGen_mem_hoffmanDescOne 2) m)]
    change zGen 2 ^ m = ∑ j ∈ weakCompositions 1 m, zWord (interleaveTwos [] j)
    rw [weakCompositions_one_sum, interleaveTwos_nil, zWord_replicate]
  | cons a u ihu =>
    have ha : 1 ≤ a := hu a List.mem_cons_self
    have hu' : ∀ k ∈ u, 1 ≤ k := fun k hk ↦ hu k (List.mem_cons_of_mem a hk)
    induction m with
    | zero =>
      rw [pow_zero, zShuffle_one_left (zWord_mem_hoffmanDescOne _),
        weakCompositions_zero_sum, interleaveTwos_zero]
    | succ m ihm =>
      rw [pow_succ', zWord_cons, zShuffle_zGen_mul (by omega) ha
        (hoffmanDescOne.pow_mem (zGen_mem_hoffmanDescOne 2) m) (zWord_mem_hoffmanDescOne _),
        ← pow_succ', ← zWord_cons, ihm, ihu hu' (m + 1)]
      have hterm1 :
          zGen 2 * ∑ j ∈ weakCompositions ((a :: u).length + 1) m,
              zWord (interleaveTwos (a :: u) j) =
            ∑ b ∈ Finset.range (m + 1), ∑ t ∈ weakCompositions (u.length + 1) (m - b),
              zWord (interleaveTwos (a :: u) (Fin.cons (b + 1) t)) := by
        change zGen 2 * ∑ j ∈ weakCompositions (u.length + 1 + 1) m,
            zWord (interleaveTwos (a :: u) j) = _
        rw [weakCompositions_succ_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← zWord_cons, interleaveTwos_cons, interleaveTwos_cons, Fin.cons_zero, Fin.cons_zero,
          Fin.tail_cons, Fin.tail_cons, List.replicate_succ, List.cons_append]
      have hterm2 :
          zGen a * ∑ t ∈ weakCompositions (u.length + 1) (m + 1), zWord (interleaveTwos u t) =
            ∑ t ∈ weakCompositions (u.length + 1) (m + 1),
              zWord (interleaveTwos (a :: u) (Fin.cons 0 t)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← zWord_cons, interleaveTwos_cons, Fin.cons_zero, Fin.tail_cons, List.replicate_zero,
          List.nil_append]
      rw [hterm1, hterm2]
      change _ = ∑ j ∈ weakCompositions (u.length + 1 + 1) (m + 1),
        zWord (interleaveTwos (a :: u) j)
      have hrhs_s :
          (∑ b ∈ Finset.range (m + 1), ∑ t ∈ weakCompositions (u.length + 1) (m - b),
              zWord (interleaveTwos (a :: u) (Fin.cons (b + 1) t))) =
            ∑ b ∈ Finset.range (m + 1),
              ∑ t ∈ weakCompositions (u.length + 1) (m + 1 - (b + 1)),
                zWord (interleaveTwos (a :: u) (Fin.cons (b + 1) t)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.succ_sub_succ]
      rw [hrhs_s, add_comm]
      have hsplit :
          ∑ a_1 ∈ Finset.range (m + 1 + 1),
              ∑ t ∈ weakCompositions (u.length + 1) (m + 1 - a_1),
                zWord (interleaveTwos (a :: u) (Fin.cons a_1 t)) =
            ∑ t ∈ weakCompositions (u.length + 1) (m + 1),
                zWord (interleaveTwos (a :: u) (Fin.cons 0 t)) +
              ∑ b ∈ Finset.range (m + 1),
                ∑ t ∈ weakCompositions (u.length + 1) (m + 1 - (b + 1)),
                  zWord (interleaveTwos (a :: u) (Fin.cons (b + 1) t)) := by
        rw [Finset.sum_range_succ', Nat.sub_zero, add_comm]
      rw [weakCompositions_succ_sum (u.length + 1) (m + 1), hsplit]

/-- The Bowman--Bradley interleaved index list
$(\{2\}_{j_0}, 3, \{2\}_{j_1}, 1, \{2\}_{j_2}, \dots, \{2\}_{j_{2n-2}}, 3, \{2\}_{j_{2n-1}}, 1,
\{2\}_{j_{2n}})$ for $n \in \mathbb{N}$ and $j : \mathrm{Fin}(2n + 1) \to \mathbb{N}$. -/
def bowmanBradleyIndex : (n : ℕ) → (Fin (2 * n + 1) → ℕ) → List ℕ
  | 0, j => List.replicate (j 0) 2
  | n + 1, j =>
      List.replicate (j 0) 2 ++ [3] ++ List.replicate (j 1) 2 ++ [1] ++
        bowmanBradleyIndex n (fun i ↦ j ⟨i.1 + 2, by omega⟩)

lemma bowmanBradleyIndex_def (n : ℕ) (j : Fin (2 * n + 1) → ℕ) :
    bowmanBradleyIndex n j =
      match n with
      | 0 => List.replicate (j 0) 2
      | k + 1 =>
          List.replicate (j 0) 2 ++ [3] ++ List.replicate (j 1) 2 ++ [1] ++
            bowmanBradleyIndex k (fun i ↦ j ⟨i.1 + 2, by omega⟩) := by
  cases n <;> rw [bowmanBradleyIndex]

@[simp]
lemma bowmanBradleyIndex_zero (j : Fin 1 → ℕ) :
    bowmanBradleyIndex 0 j = List.replicate (j 0) 2 := by rw [bowmanBradleyIndex]

@[simp]
lemma bowmanBradleyIndex_succ (n : ℕ) (j : Fin (2 * (n + 1) + 1) → ℕ) :
    bowmanBradleyIndex (n + 1) j =
      List.replicate (j 0) 2 ++ [3] ++ List.replicate (j 1) 2 ++ [1] ++
        bowmanBradleyIndex n (fun i ↦ j ⟨i.1 + 2, by omega⟩) := by
  conv_lhs => rw [bowmanBradleyIndex]

lemma bowmanBradleyIndex_one (j : Fin 3 → ℕ) :
    bowmanBradleyIndex 1 j =
      List.replicate (j 0) 2 ++ [3] ++ List.replicate (j 1) 2 ++ [1] ++
        List.replicate (j 2) 2 := by
  rw [bowmanBradleyIndex_succ, bowmanBradleyIndex_zero]; rfl

lemma one_le_mem_bowmanBradleyIndex (n : ℕ) (j : Fin (2 * n + 1) → ℕ) :
    ∀ k ∈ bowmanBradleyIndex n j, 1 ≤ k := by
  induction n with
  | zero => intro k hk; rw [bowmanBradleyIndex_zero, List.mem_replicate] at hk; omega
  | succ n ih =>
    intro k hk; rw [bowmanBradleyIndex_succ] at hk
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hk
    rcases hk with (((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | rfl) | hk'
    · omega
    · omega
    · omega
    · omega
    · exact ih _ k hk'

private def threeOneList : ℕ → List ℕ
  | 0 => []
  | n + 1 => 3 :: 1 :: threeOneList n

private lemma threeOneList_nil : threeOneList 0 = [] := rfl
private lemma threeOneList_succ (n : ℕ) : threeOneList (n + 1) = 3 :: 1 :: threeOneList n := rfl

private lemma threeOneList_length (n : ℕ) : (threeOneList n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [threeOneList_succ, List.length_cons, List.length_cons, ih]; omega

private lemma one_le_threeOneList (n : ℕ) : ∀ k ∈ threeOneList n, 1 ≤ k := by
  induction n with
  | zero => simp [threeOneList_nil]
  | succ n ih =>
    intro k hk; rw [threeOneList_succ] at hk
    rcases List.mem_cons.mp hk with rfl | hk1
    · omega
    · rcases List.mem_cons.mp hk1 with rfl | hk2
      · omega
      · exact ih k hk2

private lemma zWord_threeOneList (n : ℕ) : zWord (threeOneList n) = (zGen 3 * zGen 1) ^ n := by
  induction n with
  | zero => rw [threeOneList_nil, zWord_nil, pow_zero]
  | succ n ih => rw [threeOneList_succ, zWord_cons, zWord_cons, ih, pow_succ', mul_assoc]

private lemma bowmanBradleyIndex_eq_interleaveTwos (n : ℕ) (j : Fin (2 * n + 1) → ℕ)
    (hlen : (threeOneList n).length + 1 = 2 * n + 1) :
    bowmanBradleyIndex n j =
      interleaveTwos (threeOneList n) (fun i ↦ j (i.cast hlen)) := by
  induction n with
  | zero =>
    rw [bowmanBradleyIndex_zero]
    change List.replicate (j 0) 2 =
      interleaveTwos [] fun i : Fin ([].length + 1) ↦ j (i.cast rfl)
    rw [interleaveTwos_nil]; congr 2
  | succ n ih =>
    have hlen' : (threeOneList n).length + 1 = 2 * n + 1 := by simp [threeOneList_length]
    have hlenS : (3 :: 1 :: threeOneList n).length + 1 = 2 * (n + 1) + 1 := by
      rw [List.length_cons, List.length_cons, threeOneList_length]; omega
    rw [bowmanBradleyIndex_succ]
    change _ = interleaveTwos (3 :: 1 :: threeOneList n)
      (fun i : Fin ((3 :: 1 :: threeOneList n).length + 1) ↦ j (i.cast hlenS))
    rw [interleaveTwos_cons, interleaveTwos_cons]
    have hj0 : j (Fin.cast hlenS 0) = j 0 := rfl
    have hj1 :
        Fin.tail (fun i : Fin ((3 :: 1 :: threeOneList n).length + 1) ↦ j (i.cast hlenS)) 0 =
          j 1 :=
      congrArg j (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm)
    have htail' :
        Fin.tail (Fin.tail fun i : Fin ((3 :: 1 :: threeOneList n).length + 1) ↦
            j (i.cast hlenS)) =
          fun i : Fin ((threeOneList n).length + 1) ↦
            j ⟨(Fin.cast hlen' i).1 + 2, by omega⟩ := by
      funext i; apply congrArg j; apply Fin.ext; rfl
    rw [htail', ih (fun i ↦ j ⟨i.1 + 2, by omega⟩) hlen']
    change List.replicate (j 0) 2 ++ [3] ++ List.replicate (j 1) 2 ++ [1] ++ _ =
      List.replicate (j (Fin.cast hlenS 0)) 2 ++
        3 :: (List.replicate (Fin.tail (fun i ↦ j (i.cast hlenS)) 0) 2 ++ 1 :: _)
    rw [hj0, hj1]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- Algebraic restatement identity in `MultipleZeta.HoffmanAlgebra`:
$z_2^m \mathbin{\widetilde{\mathrm{sh}}} (z_3 z_1)^n =
\sum_{j_0 + \cdots + j_{2n} = m}
z_{\{2\}_{j_0}, 3, \{2\}_{j_1}, 1, \dots, 3, \{2\}_{j_{2n-1}}, 1, \{2\}_{j_{2n}}}$. -/
theorem zShuffle_zGen_two_pow_zGen_three_one_pow (m n : ℕ) :
    zShuffle (zGen 2 ^ m) ((zGen 3 * zGen 1) ^ n) =
      ∑ j ∈ weakCompositions (2 * n + 1) m, zWord (bowmanBradleyIndex n j) := by
  rw [← zWord_threeOneList n, zShuffle_zGen_two_pow_zWord _ (one_le_threeOneList n) m]
  have hlen : (threeOneList n).length + 1 = 2 * n + 1 := by rw [threeOneList_length]
  refine Finset.sum_bij (fun j _ i ↦ j (i.cast hlen.symm)) ?_ ?_ ?_ ?_
  · intro j hj; rw [mem_weakCompositions] at hj ⊢; rw [← hj]
    exact (Fintype.sum_equiv (finCongr hlen) (fun i ↦ j i) (fun i ↦ j (i.cast hlen.symm))
      fun _ ↦ rfl).symm
  · intro j₁ _ j₂ _ h; funext i; exact congrFun h (i.cast hlen)
  · intro j' hj'
    refine ⟨fun i ↦ j' (i.cast hlen), ?_, funext fun _ ↦ rfl⟩
    rw [mem_weakCompositions] at hj' ⊢; rw [← hj']
    exact (Fintype.sum_equiv (finCongr hlen.symm) (fun i ↦ j' i) (fun i ↦ j' (i.cast hlen))
      fun _ ↦ rfl).symm
  · intro j _
    congr 1
    exact (bowmanBradleyIndex_eq_interleaveTwos n (fun i ↦ j (i.cast hlen.symm)) hlen).symm

/-- Evaluation bridge for the Bowman--Bradley composition sum:
$Z(z_2^m \mathbin{\widetilde{\mathrm{sh}}} (z_3 z_1)^n) =
\sum_{j_0 + \cdots + j_{2n} = m}
\zeta(\{2\}_{j_0}, 3, \{2\}_{j_1}, 1, \dots, \{2\}_{j_{2n-1}}, 1, \{2\}_{j_{2n}})$. -/
theorem evalZ_zShuffle_zGen_two_pow_zGen_three_one_pow (m n : ℕ) :
    evalZ (zShuffle (zGen 2 ^ m) ((zGen 3 * zGen 1) ^ n)) =
      ∑ j ∈ weakCompositions (2 * n + 1) m, multipleZeta (bowmanBradleyIndex n j) := by
  rw [zShuffle_zGen_two_pow_zGen_three_one_pow, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact evalZ_zWord (one_le_mem_bowmanBradleyIndex n j)

end CompositionBridge

end Papers.arxiv_0802_4331
