module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Morrison, Emily Peters, Noah Snyder,
   "Skein theory for the D_{2n} planar algebras", arXiv:0808.0764 (v4),
   https://arxiv.org/abs/0808.0764. Original paper copyright (c) 2008 the authors, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0808_0764.QuantumNumbers
public import Papers.arxiv_0808_0764.SpinTLJonesWenzl
public import PaperLib.CategoryTheory.ModularTensorExtension.TemperleyLiebQuotient

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Special Temperley-Lieb Algebra at $f^{(4n-3)} = 0$

This module formalizes Section 2.2 (Definitions 2.2 and 2.3, Wenzl's relation Eq. (1), and the
partial trace relation Eq. (2)) and Section 2.3 (`sec:special-TL`: Lemmas 2.4, 2.5, and 2.6) of
Morrison, Peters, and Snyder, *Skein theory for the $D_{2n}$ planar algebras* (`arXiv:0808.0764v4`),
reusing `CategoryTheory.SpinTL`, `TauCeti.TemperleyLieb.jonesWenzl`, and
`TauCeti.MonoidalQuotient` from `PaperLib` and `TauCeti`. The properties of Jones-Wenzl
projections that hold at every Kauffman parameter are proved once in `SpinTLJonesWenzl`; this
module instantiates them at `d2nA n`.

## Main definitions

* Definition 2.2 (Temperley-Lieb pictures, non-crossing matchings of boundary points) is
  TauCeti's `TauCeti.PlanarMatching`, whose diagrams `TauCeti.TLDiagram` underlie the
  Temperley-Lieb algebra and category used here; it is not redefined.
* `Papers.arxiv_0808_0764.D2nSpinTL`, `Papers.arxiv_0808_0764.D2nTLQuot`: the spin-model
  Temperley-Lieb category at `d2nA n` (loop value `+[2]_q = 2 cos (π / (4n - 2))`) and its
  semisimplified quotient where `f^{(4n-3)} = 0`.
* `Papers.arxiv_0808_0764.jwD2n`, `Papers.arxiv_0808_0764.jwQuot`: Jones-Wenzl projections in
  `D2nSpinTL n` and `D2nTLQuot n`.
* `Papers.arxiv_0808_0764.planarTrace`, `Papers.arxiv_0808_0764.planarPartialTrace`: planar
  trace and one-strand right partial trace on `D2nSpinTL n`.

## Main results

* `wenzl_relation_d2n`, `planarTrace_jwD2n`, `partialTrace_jwD2n`: Fact (1)-(2) (Eqs. (1)-(2)).
* `jwQuot_top_eq_zero`: `f^{(4n-3)} = 0` in `D2nTLQuot n`.
* `jwQuot_top_reconnect`: Lemma 2.4 (`lem:2f`), reconnection of strands cabled by `f^{(4n-4)}`.
* `jwD2n_single_strand_twist`, `jwD2n_full_twist`: Lemma 2.5 (`lem:f-twist`).
* `jwQuot_top_overcrossing_eq_id`, `jwQuot_top_undercrossing_eq_id`: Lemma 2.6 (`lem:f-crossings`).
-/

public section

namespace Papers.arxiv_0808_0764

open CategoryTheory Category MonoidalCategory BraidedCategory
open TauCeti TauCeti.TemperleyLieb CategoryTheory.SpinTL
open scoped Matrix
open scoped PaperLib.CategoryTheory.MonoidalIdeal PaperLib.CategoryTheory.MonoidalQuotient

/-! ### Definition 2.3: Temperley-Lieb at `q = exp (π i / (4n - 2))` -/

/-- The Temperley-Lieb category at Kauffman parameter `d2nA n = i * q^{1/2}` (Definition 2.3).
Its loop value is `delta (d2nA n) = q + q⁻¹ = 2 cos (π / (4n - 2))`. -/
abbrev D2nSpinTL (n : ℕ) := CategoryTheory.SpinTL (d2nA n)

/-- The semisimplified quotient of Temperley-Lieb at `q = exp (π i / (4n - 2))` (Section 2.3),
where `f^{(4n-3)} = 0`. -/
abbrev D2nTLQuot (n : ℕ) :=
  TauCeti.MonoidalQuotient (SpinTL.negligibleIdeal (d2nA n))

/-- The canonical projection functor from `D2nSpinTL n` to `D2nTLQuot n`. -/
noncomputable abbrev toD2nQuot (n : ℕ) : D2nSpinTL n ⥤ D2nTLQuot n :=
  TauCeti.toMonoidalQuotient (SpinTL.negligibleIdeal (d2nA n))

/-- The loop parameter of `D2nSpinTL n` equals `d2nDelta n = 2 cos (π / (4n - 2))`. -/
theorem delta_d2nA (n : ℕ) : SpinTL.delta (d2nA n) = d2nDelta n := by
  rw [SpinTL.delta_eq_neg_A_sq]
  have hinv : (((d2nA n)⁻¹ : ℂˣ) : ℂ) ^ 2 = ((d2nA n : ℂ) ^ 2)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, inv_pow]
  rw [hinv, neg_d2nA_sq_add_inv]

/-- The Kauffman crossing in `D2nSpinTL n` matches Section 2.2 (`ResolvedCrossing`):
`i q^{1/2} • id - i q^{-1/2} • e`. -/
theorem braid11_d2nA (n : ℕ) :
    SpinTL.braid11 (d2nA n) =
      (Complex.I * d2nHalfQ n) • 𝟙 (SpinTL.of (d2nA n) 2) +
        (-Complex.I * (d2nHalfQ n)⁻¹) • SpinTL.gen2 (d2nA n) := by
  rw [SpinTL.braid11_def, d2nA_coe, d2nA_inv_coe]

/-- The `j`-th Jones-Wenzl projection `f^{(j)}` in `D2nSpinTL n`. -/
@[expose] noncomputable def jwD2n (n j : ℕ) : SpinTL.of (d2nA n) j ⟶ SpinTL.of (d2nA n) j :=
  jwSpin (d2nA n) j

lemma jwD2n_eq_jwSpin (n j : ℕ) : jwD2n n j = jwSpin (d2nA n) j := rfl

/-- The `j`-th Jones-Wenzl projection `f^{(j)}` in the quotient `D2nTLQuot n`. -/
noncomputable def jwQuot (n j : ℕ) :
    (toD2nQuot n).obj (SpinTL.of (d2nA n) j) ⟶ (toD2nQuot n).obj (SpinTL.of (d2nA n) j) :=
  (toD2nQuot n).map (jwD2n n j)

lemma jwQuot_def (n j : ℕ) : jwQuot n j = (toD2nQuot n).map (jwD2n n j) := by rfl

/-- Planar trace on `D2nSpinTL n`: agrees with `nestedCap ∘ (f ▷ X) ∘ nestedCup`, eliminating
the pseudoreal sign `(-1)^X.len` from `SpinTL`'s `PivotalCategory` instance. -/
noncomputable def planarTrace {n : ℕ} {X : D2nSpinTL n} (f : X ⟶ X) :
    𝟙_ (D2nSpinTL n) ⟶ 𝟙_ (D2nSpinTL n) :=
  ((-1 : ℂ) ^ X.len) • TauCeti.rightTrace f

lemma planarTrace_def {n : ℕ} {X : D2nSpinTL n} (f : X ⟶ X) :
    planarTrace f = ((-1 : ℂ) ^ X.len) • TauCeti.rightTrace f := by rfl

/-- Scalar value of the planar trace on `D2nSpinTL n`. -/
noncomputable def planarTraceVal {n : ℕ} {X : D2nSpinTL n} (f : X ⟶ X) : ℂ :=
  (planarTrace f).val Fin.elim0 Fin.elim0

/-- One-strand planar right partial trace `Tr_1 : Hom(X ⊗ 1, Y ⊗ 1) → Hom(X, Y)` on `D2nSpinTL n`,
without the pseudoreal sign `-1`. -/
noncomputable def planarPartialTrace {n : ℕ} {X Y : D2nSpinTL n}
    (h : X ⊗ SpinTL.of (d2nA n) 1 ⟶ Y ⊗ SpinTL.of (d2nA n) 1) : X ⟶ Y :=
  -SpinTL.rightPartialTrace h

lemma planarTrace_eq_smul_id {n : ℕ} {X : D2nSpinTL n} (f : X ⟶ X) :
    planarTrace f = planarTraceVal f • 𝟙 (𝟙_ (D2nSpinTL n)) :=
  SpinTL.hom_unit_eq_smul_id (planarTrace f)

lemma planarTrace_zero {n : ℕ} (X : D2nSpinTL n) :
    planarTrace (0 : X ⟶ X) = 0 := by
  simp [planarTrace, TauCeti.rightTrace_zero]

lemma planarTrace_add {n : ℕ} {X : D2nSpinTL n} (f g : X ⟶ X) :
    planarTrace (f + g) = planarTrace f + planarTrace g := by
  simp [planarTrace, TauCeti.rightTrace_add, smul_add]

lemma planarTrace_smul {n : ℕ} {X : D2nSpinTL n} (c : ℂ) (f : X ⟶ X) :
    planarTrace (c • f) = c • planarTrace f := by
  unfold planarTrace
  rw [TauCeti.rightTrace_smul, smul_comm]

lemma planarTrace_planarPartialTrace {n : ℕ} {X : D2nSpinTL n}
    (h : X ⊗ SpinTL.of (d2nA n) 1 ⟶ X ⊗ SpinTL.of (d2nA n) 1) :
    planarTrace (planarPartialTrace h) = planarTrace h := by
  unfold planarTrace planarPartialTrace
  rw [TauCeti.rightTrace_neg, smul_neg, SpinTL.rightTrace_rightPartialTrace]
  simp only [SpinTL.tensorObj_len, SpinTL.len_of, pow_succ]
  rw [mul_neg_one, neg_smul]

/-! ### Basic properties of `jwD2n` -/

lemma jwUnits_d2nA {n j : ℕ} (hj : j ≤ 4 * n - 3) : JWUnits (d2nA n) j := by
  rw [jwUnits_iff]
  intro m hm
  rw [delta_d2nA, ← qNum_def]
  exact isUnit_qNum_Icc hj m hm

lemma delta_d2nA_ne_zero {n : ℕ} (hn : 2 ≤ n) : SpinTL.delta (d2nA n) ≠ 0 := by
  rw [delta_d2nA, ← qNum_two]
  exact qNum_ne_zero (by omega) (by omega)

@[simp]
lemma jwD2n_zero (n : ℕ) : jwD2n n 0 = 𝟙 (SpinTL.of (d2nA n) 0) := jwSpin_zero _

@[simp]
lemma jwD2n_one (n : ℕ) : jwD2n n 1 = 𝟙 (SpinTL.of (d2nA n) 1) := jwSpin_one _

lemma jwD2n_idem {n j : ℕ} (hj : j ≤ 4 * n - 3) : jwD2n n j ≫ jwD2n n j = jwD2n n j :=
  jwSpin_idem (jwUnits_d2nA hj)

lemma genAt_comp_jwD2n {n j : ℕ} (hj : j ≤ 4 * n - 3) (i : Fin (j - 1)) :
    SpinTL.genAt (d2nA n) j i ≫ jwD2n n j = 0 :=
  genAt_comp_jwSpin (jwUnits_d2nA hj) i

lemma jwD2n_comp_genAt {n j : ℕ} (hj : j ≤ 4 * n - 3) (i : Fin (j - 1)) :
    jwD2n n j ≫ SpinTL.genAt (d2nA n) j i = 0 :=
  jwSpin_comp_genAt (jwUnits_d2nA hj) i

/-- `f^{(m)}` placed on the first `m` strands of `m + 1` strands. -/
@[expose] noncomputable def jwLeftD2n (n m : ℕ) :
    SpinTL.of (d2nA n) (m + 1) ⟶ SpinTL.of (d2nA n) (m + 1) :=
  jwLeft (d2nA n) m

lemma jwLeftD2n_def (n m : ℕ) :
    jwLeftD2n n m =
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) ≫
        (jwD2n n m ▷ SpinTL.of (d2nA n) 1) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) :=
  jwLeft_def _ _

lemma jwLeftD2n_comp_jwD2n {n m : ℕ} (hm : m + 1 ≤ 4 * n - 3) :
    jwLeftD2n n m ≫ jwD2n n (m + 1) = jwD2n n (m + 1) :=
  jwLeft_comp_jwSpin (jwUnits_d2nA hm)

lemma jwD2n_comp_jwLeftD2n {n m : ℕ} (hm : m + 1 ≤ 4 * n - 3) :
    jwD2n n (m + 1) ≫ jwLeftD2n n m = jwD2n n (m + 1) :=
  jwSpin_comp_jwLeft (jwUnits_d2nA hm)

/-! ### Fact (1): Wenzl's relation (Eq. (1)) and trace of `f^{(m)}` -/

/-- Fact (1), Wenzl's relation (Eq. (1)):
`[m + 1]_q • f^{(m + 1)} = [m + 1]_q • (f^{(m)} ▷ 1) - [m]_q • (f^{(m)} ▷ 1) e_{m-1} (f^{(m)} ▷ 1)`.
-/
theorem wenzl_relation_d2n {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 4 * n - 4) :
    qNum n (m + 1) • jwD2n n (m + 1) =
      qNum n (m + 1) • jwLeftD2n n m -
        qNum n m • (jwLeftD2n n m ≫ SpinTL.genAt (d2nA n) (m + 1) ⟨m - 1, by omega⟩ ≫
          jwLeftD2n n m) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hmap := jwSpin_add_two (d2nA n) r
  rw [delta_d2nA, ← qNum_def, ← qNum_def] at hmap
  have hne : qNum n (r + 2) ≠ 0 := qNum_ne_zero (by omega) (by omega)
  have hu : IsUnit (qNum n (r + 2)) := isUnit_iff_ne_zero.mpr hne
  have hscal := congrArg (qNum n (r + 2) • ·) hmap
  rw [smul_sub, smul_smul] at hscal
  have hcancel : qNum n (r + 2) * (qNum n (r + 1) * Ring.inverse (qNum n (r + 2))) =
      qNum n (r + 1) := by
    calc
      qNum n (r + 2) * (qNum n (r + 1) * Ring.inverse (qNum n (r + 2)))
          = qNum n (r + 1) * (qNum n (r + 2) * Ring.inverse (qNum n (r + 2))) := by ring
      _ = qNum n (r + 1) := by rw [Ring.mul_inverse_cancel _ hu, mul_one]
  rw [hcancel] at hscal
  exact hscal

/-- Fact (1), trace formula: `planarTrace (f^{(m)}) = [m + 1]_q • 𝟙 0`. -/
theorem planarTrace_jwD2n {n m : ℕ} (hm : m ≤ 4 * n - 3) :
    planarTrace (jwD2n n m) = qNum n (m + 1) • 𝟙 (𝟙_ (D2nSpinTL n)) := by
  rw [planarTrace_def, jwD2n_eq_jwSpin, rightTrace_jwSpin (jwUnits_d2nA hm), delta_d2nA,
    ← qNum_def, smul_smul, SpinTL.len_of, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-! ### Schur's lemma, orthogonality, and negligibility of `f^{(4n-3)}` -/

/-- Schur orthogonality in `D2nSpinTL n` for `j, m ≤ 4n - 3`. -/
theorem jwD2n_comp_hom_comp_jwD2n_eq_zero {n j m : ℕ} (hn : 2 ≤ n)
    (hj : j ≤ 4 * n - 3) (hm : m ≤ 4 * n - 3) (hjm : j ≠ m)
    (f : SpinTL.of (d2nA n) j ⟶ SpinTL.of (d2nA n) m) :
    jwD2n n j ≫ f ≫ jwD2n n m = 0 :=
  jwSpin_comp_hom_comp_jwSpin_eq_zero (delta_d2nA_ne_zero hn) (jwUnits_d2nA hj)
    (jwUnits_d2nA hm) hjm f

/-- Schur's lemma in `D2nSpinTL n` for `j ≤ 4n - 3`. -/
theorem jwD2n_comp_end_comp_jwD2n_eq_smul {n j : ℕ} (hn : 2 ≤ n) (hj : j ≤ 4 * n - 3)
    (f : SpinTL.of (d2nA n) j ⟶ SpinTL.of (d2nA n) j) :
    ∃ c : ℂ, jwD2n n j ≫ f ≫ jwD2n n j = c • jwD2n n j :=
  jwSpin_comp_end_comp_jwSpin_eq_smul (delta_d2nA_ne_zero hn) (jwUnits_d2nA hj) f

/-! ### Fact (2): Partial trace relation (Eq. (2)) -/

/-- Fact (2), partial trace relation (Eq. (2)):
`[r + 1]_q • Tr_1(f^{(r + 1)}) = [r + 2]_q • f^{(r)}` for `r + 1 ≤ 4n - 3`. -/
theorem partialTrace_jwD2n {n r : ℕ} (hn : 2 ≤ n) (hr : r + 1 ≤ 4 * n - 3) :
    qNum n (r + 1) • planarPartialTrace
        (eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) ≫
          jwD2n n (r + 1) ≫
          eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]))) =
      qNum n (r + 2) • jwD2n n r := by
  have heq_r1 : SpinTL.of (d2nA n) r ⊗ SpinTL.of (d2nA n) 1 = SpinTL.of (d2nA n) (r + 1) :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])
  let h : SpinTL.of (d2nA n) r ⊗ SpinTL.of (d2nA n) 1 ⟶
      SpinTL.of (d2nA n) r ⊗ SpinTL.of (d2nA n) 1 :=
    eqToHom heq_r1 ≫ jwD2n n (r + 1) ≫ eqToHom heq_r1.symm
  have habsL : (jwD2n n r ▷ SpinTL.of (d2nA n) 1) ≫ h = h := by
    have h1 := jwLeftD2n_comp_jwD2n (n := n) (m := r) hr
    rw [jwLeftD2n_def] at h1
    dsimp only [h]
    have h' := congrArg (fun x ↦ eqToHom heq_r1 ≫ x ≫ eqToHom heq_r1.symm) h1
    simpa [Category.assoc] using h'
  have habsR : h ≫ (jwD2n n r ▷ SpinTL.of (d2nA n) 1) = h := by
    have h1 := jwD2n_comp_jwLeftD2n (n := n) (m := r) hr
    rw [jwLeftD2n_def] at h1
    dsimp only [h]
    have h' := congrArg (fun x ↦ eqToHom heq_r1 ≫ x ≫ eqToHom heq_r1.symm) h1
    simpa [Category.assoc] using h'
  have hpt_abs : jwD2n n r ≫ planarPartialTrace h ≫ jwD2n n r = planarPartialTrace h := by
    unfold planarPartialTrace
    rw [Preadditive.neg_comp, Preadditive.comp_neg,
      ← SpinTL.rightPartialTrace_comp_whiskerRight,
      ← SpinTL.rightPartialTrace_whiskerRight_comp, habsR, habsL]
  obtain ⟨c, hc⟩ := jwD2n_comp_end_comp_jwD2n_eq_smul hn (by omega : r ≤ 4 * n - 3)
    (planarPartialTrace h)
  rw [hpt_abs] at hc
  have htr : planarTrace (planarPartialTrace h) = planarTrace h :=
    planarTrace_planarPartialTrace h
  have htr_h : planarTrace h = qNum n (r + 2) • 𝟙 (𝟙_ (D2nSpinTL n)) := by
    have htr1 : planarTrace h = planarTrace (jwD2n n (r + 1)) := by
      unfold planarTrace
      simp only [SpinTL.tensorObj_len, SpinTL.len_of]
      congr 1
      dsimp only [h]
      rw [TauCeti.rightTrace_comm]
      simp [Category.assoc]
    rw [htr1, planarTrace_jwD2n hr]
  have htr_rhs : planarTrace (planarPartialTrace h) =
      (c * qNum n (r + 1)) • 𝟙 (𝟙_ (D2nSpinTL n)) := by
    rw [hc, planarTrace_smul, planarTrace_jwD2n (by omega : r ≤ 4 * n - 3), smul_smul]
  have hcoeff : c * qNum n (r + 1) = qNum n (r + 2) := by
    have heq := htr_rhs.symm.trans (htr.trans htr_h)
    have hval := congrArg (fun f : 𝟙_ (D2nSpinTL n) ⟶ 𝟙_ (D2nSpinTL n) ↦
      f.val Fin.elim0 Fin.elim0) heq
    simpa [SpinTL.smul_val, SpinTL.id_val] using hval
  -- fold the conjugated `jwD2n n (r + 1)` in the statement into `h`
  change qNum n (r + 1) • planarPartialTrace h = qNum n (r + 2) • jwD2n n r
  rw [hc, smul_smul, mul_comm, hcoeff]

/-! ### Section 2.3: Quotient at `f^{(4n-3)} = 0` -/

/-- At `q = exp (π i / (4n - 2))`, the top Jones-Wenzl projection `f^{(4n-3)}` lies in the
negligible ideal. -/
theorem jwD2n_top_mem_negligible {n : ℕ} (hn : 2 ≤ n) :
    jwD2n n (4 * n - 3) ∈ (SpinTL.negligibleIdeal (d2nA n)).hom _ _ := by
  refine jwSpin_mem_negligible (delta_d2nA_ne_zero hn) (jwUnits_d2nA le_rfl) ?_
  rw [delta_d2nA, ← qNum_def, show 4 * n - 3 + 1 = 4 * n - 2 by omega, qNum_top_zero (by omega)]

/-- In `D2nTLQuot n`, `f^{(4n-3)} = 0` (Section 2.3). -/
theorem jwQuot_top_eq_zero {n : ℕ} (hn : 2 ≤ n) : jwQuot n (4 * n - 3) = 0 := by
  unfold jwQuot toD2nQuot
  exact ((SpinTL.negligibleIdeal (d2nA n)).toMorphismIdeal.quotientFunctor_map_eq_zero_iff).mpr
    (jwD2n_top_mem_negligible hn)

/-! ### Lemma 2.5 (`lem:f-twist`): Twists of `f^{(4n-4)}` -/

/-- The balanced twist on `of (d2nA n) j` acts on `jwD2n n j` by `A ^ (j * (j + 2))`. -/
theorem twist_comp_jwD2n_pow (n : ℕ) (j : ℕ) (hj : j ≤ 4 * n - 3) :
    (TauCeti.balancedOfBraidedPivotal (D2nSpinTL n)).twist.hom.app (SpinTL.of (d2nA n) j) ≫
        jwD2n n j =
      (d2nA n : ℂ) ^ (j * (j + 2)) • jwD2n n j :=
  twist_comp_jwSpin_pow (d2nA n) j (jwUnits_d2nA hj)

/-- Lemma 2.5 (`lem:f-twist`), first part: twisting a single strand with a positive kink (`-A^3`)
and passing across `4n - 5` strands into `f^{(4n-4)}` multiplies by `q^{2n-1} = i`. -/
theorem jwD2n_single_strand_twist {n : ℕ} (hn : 2 ≤ n)
    (h1 : SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) (4 * n - 5) = SpinTL.of (d2nA n) (4 * n - 4))
    (h2 : SpinTL.of (d2nA n) (4 * n - 5) ⊗ SpinTL.of (d2nA n) 1 = SpinTL.of (d2nA n) (4 * n - 4)) :
    ((TauCeti.drinfeldIso (SpinTL.of (d2nA n) 1)).inv ▷ SpinTL.of (d2nA n) (4 * n - 5)) ≫
      (β_ (SpinTL.of (d2nA n) 1) (SpinTL.of (d2nA n) (4 * n - 5))).hom ≫
      eqToHom h2 ≫ jwD2n n (4 * n - 4) =
    Complex.I • (eqToHom h1 ≫ jwD2n n (4 * n - 4)) := by
  rw [SpinTL.drinfeldIso_one_inv, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
  have h44 : (4 * n - 5) + 1 = 4 * n - 4 := by omega
  have h1' : SpinTL.of (d2nA n) (4 * n - 5) ⊗ SpinTL.of (d2nA n) 1 =
      SpinTL.of (d2nA n) ((4 * n - 5) + 1) :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])
  have h2' : SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) (4 * n - 5) =
      SpinTL.of (d2nA n) ((4 * n - 5) + 1) :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
  have hb := braid_one_left_comp_jwSpin (A := d2nA n) (j := 4 * n - 5)
    (jwUnits_d2nA (by omega)) h1' h2'
  simp only [← jwD2n_eq_jwSpin] at hb
  have hb' : (β_ (SpinTL.of (d2nA n) 1) (SpinTL.of (d2nA n) (4 * n - 5))).hom ≫
      eqToHom h2 ≫ jwD2n n (4 * n - 4) =
    (d2nA n : ℂ) ^ (4 * n - 5) • (eqToHom h1 ≫ jwD2n n (4 * n - 4)) := by
    have heq : SpinTL.of (d2nA n) ((4 * n - 5) + 1) = SpinTL.of (d2nA n) (4 * n - 4) :=
      congrArg (SpinTL.of (d2nA n)) h44
    have hjw_gen : ∀ {a b : ℕ} (hab : a = b),
        jwD2n n a ≫ eqToHom (congrArg (SpinTL.of (d2nA n)) hab) =
          eqToHom (congrArg (SpinTL.of (d2nA n)) hab) ≫ jwD2n n b := by
      rintro a _ rfl; simp
    have hc := congrArg (· ≫ eqToHom heq) hb
    simp only [Category.assoc, Linear.smul_comp] at hc
    rw [hjw_gen h44, eqToHom_trans_assoc, eqToHom_trans_assoc] at hc
    exact hc
  have hid : (𝟙 (SpinTL.of (d2nA n) 1) ▷ SpinTL.of (d2nA n) (4 * n - 5) :
      SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) (4 * n - 5) ⟶ _) = 𝟙 _ :=
    MonoidalCategory.id_whiskerRight _ _
  rw [hb', Linear.comp_smul, hid, smul_smul, d2nA_twist_over hn]
  -- `𝟙 _ ▷ _` is now `𝟙 (of 1 ⊗ of (4n-5))`, ready for `id_comp`
  change Complex.I • (𝟙 (SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) (4 * n - 5)) ≫
      eqToHom h1 ≫ jwD2n n (4 * n - 4)) = _
  rw [Category.id_comp]

/-- Lemma 2.5 (`lem:f-twist`), second part: the full ribbon twist of `f^{(4n-4)}` equals `1`. -/
theorem jwD2n_full_twist {n : ℕ} (hn : 2 ≤ n) :
    (TauCeti.balancedOfBraidedPivotal (D2nSpinTL n)).twist.hom.app
        (SpinTL.of (d2nA n) (4 * n - 4)) ≫ jwD2n n (4 * n - 4) =
      jwD2n n (4 * n - 4) := by
  rw [twist_comp_jwD2n_pow n (4 * n - 4) (by omega)]
  have hpow : (d2nA n : ℂ) ^ ((4 * n - 4) * (4 * n - 4 + 2)) = 1 := by
    have h42 : (4 * n - 4) * (4 * n - 4 + 2) = (4 * n - 2) * (4 * n - 4) := by
      have h1 : 4 * n - 4 + 2 = 4 * n - 2 := by omega
      rw [h1, mul_comm]
    rw [h42, pow_mul]
    have hbase : (d2nA n : ℂ) ^ (4 * n - 2) = -Complex.I := by
      have h := d2nA_twist_over hn
      have hexp : (d2nA n : ℂ) ^ 3 * (d2nA n : ℂ) ^ (4 * n - 5) = (d2nA n : ℂ) ^ (4 * n - 2) := by
        rw [← pow_add]; congr 1; omega
      rw [neg_mul, hexp] at h
      linear_combination -h
    rw [hbase]
    have heven : 4 * n - 4 = 4 * (n - 1) := by omega
    rw [heven, pow_mul]
    have hI4 : (-Complex.I : ℂ) ^ 4 = 1 := by
      calc (-Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
    rw [hI4, one_pow]
  rw [hpow, one_smul]


end Papers.arxiv_0808_0764
