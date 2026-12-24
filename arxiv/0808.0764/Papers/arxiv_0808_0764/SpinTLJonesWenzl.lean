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

public import Papers.arxiv_0808_0764.SpinTLQuotPA

import Mathlib.Tactic.Ring

/-!
# Jones-Wenzl projections in `SpinTL A`

The paper uses the Temperley-Lieb category at two Kauffman parameters: `d2nA n` for `D_{2n}`
(Sections 2 and 3) and `tnBosonA n` for the tadpole planar algebras (Appendix A). This module
proves the properties of Jones-Wenzl projections needed in both places once, for an arbitrary
`A : ℂˣ`. The hypothesis `JWUnits A j` says that the quantum integers `[1], ..., [j]` at the
loop value `SpinTL.delta A` are units, which is what TauCeti's `jonesWenzl` needs.

* `jwSpin A j`: the image of TauCeti's `jonesWenzl` in `SpinTL A`, with idempotence,
  absorption of the generators, and Wenzl's recursion (`jwSpin_add_two`).
* `rightTrace_jwSpin`: the trace is `(-1)^j [j + 1]`.
* `jwSpin_comp_hom_comp_jwSpin_eq_zero`, `jwSpin_comp_end_comp_jwSpin_eq_smul`: Schur
  orthogonality and Schur's lemma.
* `jwSpin_mem_negligible`: `f^{(j)}` is negligible when `[j + 1] = 0`.
* `braid_one_left_comp_jwSpin`, `braid_one_right_comp_jwSpin`, `doubleBraiding_one_comp_jwSpin`,
  `twist_comp_jwSpin_pow`: crossings and twists absorbed into `f^{(j)}`.
-/

public section

namespace Papers.arxiv_0808_0764

open CategoryTheory Category MonoidalCategory BraidedCategory
open TauCeti TauCeti.TemperleyLieb CategoryTheory.SpinTL
open scoped Matrix
open scoped PaperLib.CategoryTheory.MonoidalIdeal PaperLib.CategoryTheory.MonoidalQuotient

/-- The quantum integers `[1], ..., [j]` at the loop value of `SpinTL A` are units. -/
def JWUnits (A : ℂˣ) (j : ℕ) : Prop :=
  ∀ m ∈ Finset.Icc 1 j, IsUnit (TauCeti.qInt ℂ (SpinTL.delta A) m)

lemma jwUnits_iff {A : ℂˣ} {j : ℕ} :
    JWUnits A j ↔ ∀ m ∈ Finset.Icc 1 j, IsUnit (TauCeti.qInt ℂ (SpinTL.delta A) m) :=
  Iff.rfl

lemma JWUnits.mono {A : ℂˣ} {j k : ℕ} (h : JWUnits A j) (hkj : k ≤ j) : JWUnits A k :=
  fun m hm ↦ h m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).left,
    (Finset.mem_Icc.mp hm).right.trans hkj⟩)

/-- The `j`-th Jones-Wenzl projection `f^{(j)}` in `SpinTL A`. -/
noncomputable def jwSpin (A : ℂˣ) (j : ℕ) : SpinTL.of A j ⟶ SpinTL.of A j :=
  (SpinTL.tlToSpinTL A j (jonesWenzl (SpinTL.delta A) j)).asHom

/-- Underlying matrix of `jwSpin A j`. -/
noncomputable abbrev jwMat (A : ℂˣ) (j : ℕ) : Matrix (Fin j → Bool) (Fin j → Bool) ℂ :=
  spHomMat (jwSpin A j)

@[simp]
lemma jwSpin_zero (A : ℂˣ) : jwSpin A 0 = 𝟙 (SpinTL.of A 0) := by
  rw [jwSpin, jonesWenzl_zero, map_one]; rfl

@[simp]
lemma jwSpin_one (A : ℂˣ) : jwSpin A 1 = 𝟙 (SpinTL.of A 1) := by
  rw [jwSpin, jonesWenzl_one, map_one]; rfl

lemma jwSpin_idem {A : ℂˣ} {j : ℕ} (hj : JWUnits A j) : jwSpin A j ≫ jwSpin A j = jwSpin A j := by
  have h := isIdempotentElem_jonesWenzl (δ := SpinTL.delta A) (hj)
  have hmap := congrArg (fun x ↦ (SpinTL.tlToSpinTL A j x).asHom) h.eq
  simpa [jwSpin, map_mul] using hmap

lemma genAt_comp_jwSpin {A : ℂˣ} {j : ℕ} (hj : JWUnits A j) (i : Fin (j - 1)) :
    SpinTL.genAt A j i ≫ jwSpin A j = 0 := by
  have h := jonesWenzl_mul_e (δ := SpinTL.delta A) (hj) i
  have hmap := congrArg (fun x ↦ (SpinTL.tlToSpinTL A j x).asHom) h
  simpa [jwSpin, map_mul, map_zero, SpinTL.tlToSpinTL_e] using hmap

lemma jwSpin_comp_genAt {A : ℂˣ} {j : ℕ} (hj : JWUnits A j) (i : Fin (j - 1)) :
    jwSpin A j ≫ SpinTL.genAt A j i = 0 := by
  have h := e_mul_jonesWenzl (δ := SpinTL.delta A) (hj) i
  have hmap := congrArg (fun x ↦ (SpinTL.tlToSpinTL A j x).asHom) h
  simpa [jwSpin, map_mul, map_zero, SpinTL.tlToSpinTL_e] using hmap

/-- `f^{(m)}` placed on the first `m` strands of `m + 1` strands. -/
noncomputable def jwLeft (A : ℂˣ) (m : ℕ) :
    SpinTL.of A (m + 1) ⟶ SpinTL.of A (m + 1) :=
  eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) ≫
    (jwSpin A m ▷ SpinTL.of A 1) ≫
    eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]))

lemma jwLeft_def (A : ℂˣ) (m : ℕ) :
    jwLeft A m =
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) ≫
        (jwSpin A m ▷ SpinTL.of A 1) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) := by rfl

lemma homMat_jwLeft (A : ℂˣ) (m : ℕ) :
    spHomMat (jwLeft A m) =
      SpinTL.matTensor (jwMat A m) (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  have h1 : (jwLeft A m).val =
      (SpinTL.matCast (rfl : m + 1 = m + 1) * SpinTL.matTensor (jwMat A m) 1) *
        SpinTL.matCast (rfl : m + 1 = m + 1) := by
    unfold jwLeft
    rw [SpinTL.comp_val, SpinTL.comp_val, SpinTL.eqToHom_val, SpinTL.eqToHom_val,
      SpinTL.whiskerRight_val]
    rfl
  have h2 : (SpinTL.matCast (rfl : m + 1 = m + 1) * SpinTL.matTensor (jwMat A m) 1) *
      SpinTL.matCast (rfl : m + 1 = m + 1) = SpinTL.matTensor (jwMat A m) 1 := by
    rw [SpinTL.matCast_rfl, Matrix.one_mul, Matrix.mul_one]
  exact h1.trans h2

lemma jwLeft_eq_strandIncl (A : ℂˣ) (r : ℕ) :
    jwLeft A (r + 1) =
      (SpinTL.tlToSpinTL A (r + 2)
        (strandIncl (jonesWenzl (SpinTL.delta A) (r + 1)))).asHom := by
  ext : 1
  rw [SpinTL.tlToSpinTL_strandIncl]
  -- the `ext` goal on matrices, LHS as `spHomMat (jwLeft ..)`
  change spHomMat (jwLeft A (r + 1)) = _
  rw [homMat_jwLeft]
  rfl

lemma jwLeft_comp_jwSpin {A : ℂˣ} {m : ℕ} (hm : JWUnits A (m + 1)) :
    jwLeft A m ≫ jwSpin A (m + 1) = jwSpin A (m + 1) := by
  cases m with
  | zero =>
    ext : 1
    -- on matrices `≫` is reversed product and `jwSpin` is `jwMat`
    change jwMat A 1 * spHomMat (jwLeft A 0) = jwMat A 1
    rw [homMat_jwLeft]
    have h0 : jwMat A 0 = 1 := congrArg spHomMat (jwSpin_zero A)
    rw [h0, SpinTL.matTensor_one_one, Matrix.mul_one]
  | succ r =>
    rw [jwLeft_eq_strandIncl]
    have h := jonesWenzl_mul_strandIncl_jonesWenzl (δ := SpinTL.delta A)
      (hm.mono (k := r + 1) (by omega))
    have hmap := congrArg (fun x ↦ (SpinTL.tlToSpinTL A (r + 2) x).asHom) h
    simpa [jwSpin, map_mul] using hmap

lemma jwSpin_comp_jwLeft {A : ℂˣ} {m : ℕ} (hm : JWUnits A (m + 1)) :
    jwSpin A (m + 1) ≫ jwLeft A m = jwSpin A (m + 1) := by
  cases m with
  | zero =>
    ext : 1
    -- on matrices `≫` is reversed product and `jwSpin` is `jwMat`
    change spHomMat (jwLeft A 0) * jwMat A 1 = jwMat A 1
    rw [homMat_jwLeft]
    have h0 : jwMat A 0 = 1 := congrArg spHomMat (jwSpin_zero A)
    rw [h0, SpinTL.matTensor_one_one, Matrix.one_mul]
  | succ r =>
    rw [jwLeft_eq_strandIncl]
    have h := strandIncl_jonesWenzl_mul_jonesWenzl (δ := SpinTL.delta A)
      (hm.mono (k := r + 1) (by omega))
    have hmap := congrArg (fun x ↦ (SpinTL.tlToSpinTL A (r + 2) x).asHom) h
    simpa [jwSpin, map_mul] using hmap

/-- Wenzl's recursion for `jwSpin`:
`f^{(r + 2)} = (f^{(r + 1)} ▷ 1) - ([r + 1] / [r + 2]) (f^{(r + 1)} ▷ 1) e_r (f^{(r + 1)} ▷ 1)`,
with `Ring.inverse` for the division. -/
lemma jwSpin_add_two (A : ℂˣ) (r : ℕ) :
    jwSpin A (r + 2) =
      jwLeft A (r + 1) -
        (TauCeti.qInt ℂ (SpinTL.delta A) (r + 1) *
            Ring.inverse (TauCeti.qInt ℂ (SpinTL.delta A) (r + 2))) •
          (jwLeft A (r + 1) ≫ SpinTL.genAt A (r + 2) ⟨r, by omega⟩ ≫ jwLeft A (r + 1)) := by
  have hrec := jonesWenzl_add_two (R := ℂ) (δ := SpinTL.delta A) r
  have hm := congrArg (fun x ↦ (SpinTL.tlToSpinTL A (r + 2) x).asHom) hrec
  have he : (SpinTL.tlToSpinTL A (r + 2) (e (SpinTL.delta A) (Fin.last r))).asHom =
      SpinTL.genAt A (r + 2) ⟨r, by omega⟩ :=
    SpinTL.tlToSpinTL_e A (r + 2) (Fin.last r)
  have hL : (SpinTL.tlToSpinTL A (r + 2)
      (strandIncl (jonesWenzl (SpinTL.delta A) (r + 1)))).asHom = jwLeft A (r + 1) :=
    (jwLeft_eq_strandIncl A r).symm
  -- the left side of `hm` is `jwSpin A (r + 2)` by definition of `jwSpin`
  change jwSpin A (r + 2) = _ at hm
  rw [map_sub, map_smul, map_mul, map_mul] at hm
  -- `asHom` of a sum, scalar multiple and product is the sum, scalar multiple and composite
  change jwSpin A (r + 2) =
    (SpinTL.tlToSpinTL A (r + 2) (strandIncl (jonesWenzl (SpinTL.delta A) (r + 1)))).asHom -
      (TauCeti.qInt ℂ (SpinTL.delta A) (r + 1) *
        Ring.inverse (TauCeti.qInt ℂ (SpinTL.delta A) (r + 2))) •
      ((SpinTL.tlToSpinTL A (r + 2) (strandIncl (jonesWenzl (SpinTL.delta A) (r + 1)))).asHom ≫
        (SpinTL.tlToSpinTL A (r + 2) (e (SpinTL.delta A) (Fin.last r))).asHom ≫
        (SpinTL.tlToSpinTL A (r + 2)
          (strandIncl (jonesWenzl (SpinTL.delta A) (r + 1)))).asHom) at hm
  rw [hL, he] at hm
  exact hm

lemma capAt_mul_jwSpin_val {A : ℂˣ} {a b : ℕ} (hδ : SpinTL.delta A ≠ 0)
    (h : JWUnits A (a + 2 + b)) :
    SpinTL.capAt (A ^ 2) a b * jwMat A (a + 2 + b) = 0 := by
  have hgen :
      spHomMat (SpinTL.genAt A (a + 2 + b) ⟨a, by omega⟩) * jwMat A (a + 2 + b) = 0 := by
    simpa only [spHomMat_comp, spHomMat_zero] using
      congrArg spHomMat (jwSpin_comp_genAt h ⟨a, by omega⟩)
  rw [← cupAt_mul_capAt_eq_genAt_val] at hgen
  have hmul := congrArg (SpinTL.capAt (A ^ 2) a b * ·) hgen
  simp only [Matrix.mul_zero, ← Matrix.mul_assoc, SpinTL.capAt_mul_cupAt_same,
    ← SpinTL.delta_eq_spin, Matrix.smul_mul, Matrix.one_mul] at hmul
  exact (smul_eq_zero.mp hmul).resolve_left (hδ)

lemma jwSpin_val_mul_cupAt {A : ℂˣ} {a b : ℕ} (hδ : SpinTL.delta A ≠ 0)
    (h : JWUnits A (a + 2 + b)) :
    jwMat A (a + 2 + b) * SpinTL.cupAt (A ^ 2) a b = 0 := by
  have hgen :
      jwMat A (a + 2 + b) * spHomMat (SpinTL.genAt A (a + 2 + b) ⟨a, by omega⟩) = 0 := by
    simpa only [spHomMat_comp, spHomMat_zero] using
      congrArg spHomMat (genAt_comp_jwSpin h ⟨a, by omega⟩)
  rw [← cupAt_mul_capAt_eq_genAt_val] at hgen
  have hmul := congrArg (· * SpinTL.cupAt (A ^ 2) a b) hgen
  simp only [Matrix.zero_mul, Matrix.mul_assoc, SpinTL.capAt_mul_cupAt_same,
    ← SpinTL.delta_eq_spin, Matrix.mul_smul, Matrix.mul_one] at hmul
  exact (smul_eq_zero.mp hmul).resolve_left (hδ)

lemma goodMem_sandwich_spin {A : ℂˣ} (hδ : SpinTL.delta A ≠ 0) {j m : ℕ}
    {M : Matrix (Fin m → Bool) (Fin j → Bool) ℂ} (hM : SpinTL.GoodMem (A ^ 2) M) :
    (JWUnits A j → JWUnits A m → j ≠ m → jwMat A m * M * jwMat A j = 0) ∧
    (∀ hjm : j = m, JWUnits A j → ∃ c : ℂ,
      jwMat A m * M * jwMat A j = c • (SpinTL.matCast hjm * jwMat A j)) := by
  induction hM with
  | id r =>
    refine ⟨fun _ _ hne ↦ (hne rfl).elim, fun hjm hr ↦ ⟨1, ?_⟩⟩
    have hid : jwMat A r * jwMat A r = jwMat A r :=
      congrArg spHomMat (jwSpin_idem hr)
    simp only [Matrix.mul_one, SpinTL.matCast_rfl, Matrix.one_mul, one_smul, hid]
  | zero =>
    exact ⟨fun _ _ _ ↦ by simp, fun _ _ ↦ ⟨0, by simp⟩⟩
  | add _ _ ih1 ih2 =>
    refine ⟨fun hj hm hne ↦ by
      rw [Matrix.mul_add, Matrix.add_mul, ih1.left hj hm hne, ih2.left hj hm hne, add_zero],
      fun hjm hj ↦ ?_⟩
    obtain ⟨c1, hc1⟩ := ih1.right hjm hj
    obtain ⟨c2, hc2⟩ := ih2.right hjm hj
    exact ⟨c1 + c2, by rw [Matrix.mul_add, Matrix.add_mul, hc1, hc2, add_smul]⟩
  | smul c _ ih =>
    refine ⟨fun hj hm hne ↦ by
      rw [Matrix.mul_smul, Matrix.smul_mul, ih.left hj hm hne, smul_zero],
      fun hjm hj ↦ ?_⟩
    obtain ⟨c1, hc1⟩ := ih.right hjm hj
    exact ⟨c * c1, by rw [Matrix.mul_smul, Matrix.smul_mul, hc1, smul_smul]⟩
  | @capLeft a b m' h _ _ =>
    refine ⟨fun hj _ _ ↦ ?_, fun _ hj ↦ ⟨0, ?_⟩⟩
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, capAt_mul_jwSpin_val hδ hj, Matrix.mul_zero,
        Matrix.mul_zero]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, capAt_mul_jwSpin_val hδ hj, Matrix.mul_zero,
        Matrix.mul_zero, zero_smul]
  | @cupRight j' a b h _ _ =>
    refine ⟨fun _ hm _ ↦ ?_, fun hjm hj ↦ ⟨0, ?_⟩⟩
    · rw [← Matrix.mul_assoc, jwSpin_val_mul_cupAt hδ hm, Matrix.zero_mul, Matrix.zero_mul]
    · have hm : JWUnits A (a + 2 + b) := hjm ▸ hj
      rw [← Matrix.mul_assoc, jwSpin_val_mul_cupAt hδ hm, Matrix.zero_mul, Matrix.zero_mul,
        zero_smul]

/-- Schur orthogonality: `f^{(m)} f f^{(j)} = 0` for `j ≠ m`. -/
theorem jwSpin_comp_hom_comp_jwSpin_eq_zero {A : ℂˣ} {j m : ℕ} (hδ : SpinTL.delta A ≠ 0)
    (hj : JWUnits A j) (hm : JWUnits A m) (hjm : j ≠ m)
    (f : SpinTL.of A j ⟶ SpinTL.of A m) :
    jwSpin A j ≫ f ≫ jwSpin A m = 0 := by
  have hf : SpinTL.GoodMem (A ^ 2) (spHomMat f) := f.mem.toGoodMem
  ext : 1
  -- on matrices `≫` is reversed product and `jwSpin` is `jwMat`
  change jwMat A m * spHomMat f * jwMat A j = 0
  exact (goodMem_sandwich_spin hδ hf).left hj hm hjm

/-- Schur's lemma: `f^{(j)} f f^{(j)}` is a scalar multiple of `f^{(j)}`. -/
theorem jwSpin_comp_end_comp_jwSpin_eq_smul {A : ℂˣ} {j : ℕ} (hδ : SpinTL.delta A ≠ 0)
    (hj : JWUnits A j)
    (f : SpinTL.of A j ⟶ SpinTL.of A j) :
    ∃ c : ℂ, jwSpin A j ≫ f ≫ jwSpin A j = c • jwSpin A j := by
  have hf : SpinTL.GoodMem (A ^ 2) (spHomMat f) := f.mem.toGoodMem
  obtain ⟨c, hc⟩ := (goodMem_sandwich_spin hδ hf).right rfl hj
  refine ⟨c, ?_⟩
  ext : 1
  -- on matrices `≫` is reversed product and `jwSpin` is `jwMat`
  change jwMat A j * spHomMat f * jwMat A j = c • jwMat A j
  simpa only [SpinTL.matCast_rfl, Matrix.one_mul] using hc

/-- The right trace of `f^{(j)}` is `(-1)^j [j + 1]`. -/
lemma rightTrace_jwSpin {A : ℂˣ} {j : ℕ} (hj : JWUnits A j) :
    TauCeti.rightTrace (jwSpin A j) =
      ((-1 : ℂ) ^ j * TauCeti.qInt ℂ (SpinTL.delta A) (j + 1)) • 𝟙 (𝟙_ (SpinTL A)) := by
  rw [SpinTL.hom_unit_eq_smul_id (TauCeti.rightTrace (jwSpin A j)), jwSpin,
    SpinTL.rightTrace_tlToSpinTL_eq_markovTrace, markovTrace_jonesWenzl _ _ hj]

/-- If `[1], ..., [j]` are units and `[j + 1] = 0`, then `f^{(j)}` is negligible. -/
theorem jwSpin_mem_negligible {A : ℂˣ} {j : ℕ} (hδ : SpinTL.delta A ≠ 0) (hj : JWUnits A j)
    (h0 : TauCeti.qInt ℂ (SpinTL.delta A) (j + 1) = 0) :
    jwSpin A j ∈ (SpinTL.negligibleIdeal A).hom _ _ := by
  rw [SpinTL.mem_negligibleIdeal_hom]
  intro g
  obtain ⟨c, hc⟩ := jwSpin_comp_end_comp_jwSpin_eq_smul hδ hj g
  have htr : TauCeti.rightTrace (jwSpin A j ≫ g) = c • TauCeti.rightTrace (jwSpin A j) := by
    calc
      TauCeti.rightTrace (jwSpin A j ≫ g)
          = TauCeti.rightTrace ((jwSpin A j ≫ jwSpin A j) ≫ g) := by rw [jwSpin_idem hj]
      _ = TauCeti.rightTrace (jwSpin A j ≫ g ≫ jwSpin A j) := by
            rw [Category.assoc, TauCeti.rightTrace_comm, Category.assoc]
      _ = c • TauCeti.rightTrace (jwSpin A j) := by rw [hc, TauCeti.rightTrace_smul]
  rw [htr, rightTrace_jwSpin hj, h0, mul_zero, zero_smul, smul_zero]

lemma associator_hom_eq_spin {A : ℂˣ} (X Y Z : SpinTL A) :
    (α_ X Y Z).hom = eqToHom (SpinTL.ext (Nat.add_assoc X.len Y.len Z.len)) := rfl

lemma associator_inv_eq_spin {A : ℂˣ} (X Y Z : SpinTL A) :
    (α_ X Y Z).inv = eqToHom (SpinTL.ext (Nat.add_assoc X.len Y.len Z.len).symm) := rfl

lemma leftUnitor_hom_eq_spin {A : ℂˣ} (X : SpinTL A) :
    (λ_ X).hom = eqToHom (SpinTL.ext (Nat.zero_add X.len)) := rfl

lemma leftUnitor_inv_eq_spin {A : ℂˣ} (X : SpinTL A) :
    (λ_ X).inv = eqToHom (SpinTL.ext (Nat.zero_add X.len).symm) := rfl

lemma rightUnitor_hom_eq_spin {A : ℂˣ} (X : SpinTL A) :
    (ρ_ X).hom = eqToHom (SpinTL.ext (Nat.add_zero X.len)) := rfl

lemma rightUnitor_inv_eq_spin {A : ℂˣ} (X : SpinTL A) :
    (ρ_ X).inv = eqToHom (SpinTL.ext (Nat.add_zero X.len).symm) := rfl

lemma whiskerRight_eq_of_eq_spin {A : ℂˣ} {X Y Z W : SpinTL A} (f : X ⟶ Y) (h : Z = W) :
    f ▷ Z = eqToHom (congrArg (X ⊗ ·) h) ≫ (f ▷ W) ≫ eqToHom (congrArg (Y ⊗ ·) h.symm) := by
  subst h; simp

lemma whiskerLeft_eq_of_eq_spin {A : ℂˣ} {X Y Z W : SpinTL A} (h : X = Y) (f : Z ⟶ W) :
    X ◁ f = eqToHom (congrArg (· ⊗ Z) h) ≫ (Y ◁ f) ≫ eqToHom (congrArg (· ⊗ W) h.symm) := by
  subst h; simp

lemma braiding_hom_eq_of_eq_spin {A : ℂˣ} {X₁ X₂ Y₁ Y₂ : SpinTL A}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) :
    (β_ X₁ Y₁).hom = eqToHom (congrArg₂ (· ⊗ ·) hX hY) ≫ (β_ X₂ Y₂).hom ≫
      eqToHom (congrArg₂ (· ⊗ ·) hY.symm hX.symm) := by
  subst hX; subst hY; simp

lemma whisker_reassoc_right_spin {A : ℂˣ} (a b : ℕ) {X Y : SpinTL A} (f : X ⟶ Y)
    (hL : (SpinTL.of A a ⊗ (X ⊗ SpinTL.of A 1)) ⊗ SpinTL.of A b =
      (SpinTL.of A a ⊗ X) ⊗ SpinTL.of A (1 + b))
    (hR : (SpinTL.of A a ⊗ Y) ⊗ SpinTL.of A (1 + b) =
      (SpinTL.of A a ⊗ (Y ⊗ SpinTL.of A 1)) ⊗ SpinTL.of A b) :
    (SpinTL.of A a ◁ (f ▷ SpinTL.of A 1)) ▷ SpinTL.of A b =
      eqToHom hL ≫ ((SpinTL.of A a ◁ f) ▷ SpinTL.of A (1 + b)) ≫ eqToHom hR := by
  have h1b : SpinTL.of A (1 + b) = SpinTL.of A 1 ⊗ SpinTL.of A b :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])
  have h1 : (SpinTL.of A a ◁ f) ▷ (SpinTL.of A 1 ⊗ SpinTL.of A b) =
      (α_ (SpinTL.of A a ⊗ X) (SpinTL.of A 1) (SpinTL.of A b)).inv ≫
        (((SpinTL.of A a ◁ f) ▷ SpinTL.of A 1) ▷ SpinTL.of A b) ≫
        (α_ (SpinTL.of A a ⊗ Y) (SpinTL.of A 1) (SpinTL.of A b)).hom := by
    rw [← Category.assoc, ← Iso.comp_inv_eq]
    exact MonoidalCategory.associator_inv_naturality_left (SpinTL.of A a ◁ f) _ _
  have h2 : (SpinTL.of A a ◁ f) ▷ SpinTL.of A 1 =
      (α_ (SpinTL.of A a) X (SpinTL.of A 1)).hom ≫ (SpinTL.of A a ◁ (f ▷ SpinTL.of A 1)) ≫
        (α_ (SpinTL.of A a) Y (SpinTL.of A 1)).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact MonoidalCategory.associator_naturality_middle (SpinTL.of A a) f (SpinTL.of A 1)
  rw [whiskerRight_eq_of_eq_spin _ h1b, h1, h2]
  simp only [MonoidalCategory.comp_whiskerRight, associator_hom_eq_spin, associator_inv_eq_spin,
    MonoidalCategory.eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp, Category.comp_id]

lemma whisker_reassoc_left_spin {A : ℂˣ} (a m b : ℕ) {X Y : SpinTL A} (f : X ⟶ Y)
    (hL : (SpinTL.of A a ⊗ (SpinTL.of A m ⊗ X)) ⊗ SpinTL.of A b =
      (SpinTL.of A (a + m) ⊗ X) ⊗ SpinTL.of A b)
    (hR : (SpinTL.of A (a + m) ⊗ Y) ⊗ SpinTL.of A b =
      (SpinTL.of A a ⊗ (SpinTL.of A m ⊗ Y)) ⊗ SpinTL.of A b) :
    (SpinTL.of A a ◁ (SpinTL.of A m ◁ f)) ▷ SpinTL.of A b =
      eqToHom hL ≫ ((SpinTL.of A (a + m) ◁ f) ▷ SpinTL.of A b) ≫ eqToHom hR := by
  have ham : SpinTL.of A (a + m) = SpinTL.of A a ⊗ SpinTL.of A m :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])
  have h1 : (SpinTL.of A a ⊗ SpinTL.of A m) ◁ f =
      (α_ (SpinTL.of A a) (SpinTL.of A m) X).hom ≫
        (SpinTL.of A a ◁ (SpinTL.of A m ◁ f)) ≫
        (α_ (SpinTL.of A a) (SpinTL.of A m) Y).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact MonoidalCategory.associator_naturality_right (SpinTL.of A a) (SpinTL.of A m) f
  rw [whiskerLeft_eq_of_eq_spin ham f, h1]
  simp only [MonoidalCategory.comp_whiskerRight, associator_hom_eq_spin, associator_inv_eq_spin,
    MonoidalCategory.eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp, Category.comp_id]

lemma whisker_braid11_comp_jwSpin {A : ℂˣ} {j a b : ℕ} (hj : JWUnits A j)
    (h : (SpinTL.of A a ⊗ (SpinTL.of A 1 ⊗ SpinTL.of A 1)) ⊗
      SpinTL.of A b = SpinTL.of A j) :
    ((SpinTL.of A a ◁
      (β_ (SpinTL.of A 1) (SpinTL.of A 1)).hom) ▷ SpinTL.of A b) ≫
        eqToHom h ≫ jwSpin A j =
      (A : ℂ) • (eqToHom h ≫ jwSpin A j) := by
  have hab : a + 2 + b = j := by
    simpa only [SpinTL.tensorObj_len, SpinTL.len_of] using congrArg SpinTL.len h
  rw [SpinTL.braiding_one_one, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_eqToHom,
    MonoidalCategory.whiskerLeft_eqToHom, MonoidalCategory.eqToHom_whiskerRight,
    MonoidalCategory.eqToHom_whiskerRight, SpinTL.braid11_def]
  simp only [MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, whiskerLeft_id,
    id_whiskerRight, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, Category.assoc, Category.id_comp, eqToHom_trans_assoc]
  have hgen : ((SpinTL.of A a ◁ SpinTL.gen2 A) ▷ SpinTL.of A b) ≫
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
        jwSpin A j = 0 := by
    have hkill : jwMat A j * spHomMat (SpinTL.genAt A j ⟨a, by omega⟩) = 0 := by
      simpa only [spHomMat_comp, spHomMat_zero] using
        congrArg spHomMat (genAt_comp_jwSpin hj ⟨a, by omega⟩)
    have hgen_cast :
        spHomMat (SpinTL.genAt A j ⟨a, by omega⟩) =
          SpinTL.matCast hab *
            (SpinTL.cupAt (A ^ 2) a b * SpinTL.capAt (A ^ 2) a b) *
            SpinTL.matCast hab.symm := by
      rw [cupAt_mul_capAt_eq_genAt_val]
      subst hab
      simp only [SpinTL.matCast_rfl, Matrix.one_mul, Matrix.mul_one]
    let M : Matrix (Fin (a + 2 + b) → Bool) (Fin (a + 2 + b) → Bool) ℂ :=
      ((SpinTL.of A a ◁ SpinTL.gen2 A) ▷ SpinTL.of A b).val
    have hval : M = SpinTL.cupAt (A ^ 2) a b * SpinTL.capAt (A ^ 2) a b := by
      dsimp only [M]
      rw [SpinTL.whiskerRight_val, SpinTL.whiskerLeft_val, SpinTL.gen2_def, SpinTL.comp_val,
        SpinTL.cup_val, SpinTL.cap_val, SpinTL.cupAt_def, SpinTL.capAt_def, SpinTL.matTensor_mul,
        SpinTL.matTensor_mul, Matrix.one_mul, Matrix.one_mul]
      rfl
    ext : 1
    simp only [SpinTL.comp_val, SpinTL.eqToHom_val, SpinTL.zero_val]
    -- the matrix goal, with `jwMat` for `jwSpin` and `M` for the whisker
    change jwMat A j * SpinTL.matCast hab * M = 0
    rw [hval]
    have hmul := congrArg (· * SpinTL.matCast hab) hkill
    rw [hgen_cast, Matrix.zero_mul] at hmul
    simpa only [Matrix.mul_assoc, SpinTL.matCast_mul_matCast, SpinTL.matCast_rfl,
      Matrix.mul_one] using hmul
  rw [hgen, Limits.comp_zero, smul_zero, add_zero]

lemma whisker_braid_one_right_comp_jwSpin {A : ℂˣ} {j : ℕ} (hj : JWUnits A j) :
    ∀ (m a b : ℕ)
      (h : (SpinTL.of A a ⊗ (SpinTL.of A 1 ⊗ SpinTL.of A m)) ⊗
        SpinTL.of A b = SpinTL.of A j)
      (h' : (SpinTL.of A a ⊗ (SpinTL.of A m ⊗ SpinTL.of A 1)) ⊗
        SpinTL.of A b = SpinTL.of A j),
      ((SpinTL.of A a ◁
        (β_ (SpinTL.of A m) (SpinTL.of A 1)).hom) ▷ SpinTL.of A b) ≫
          eqToHom h ≫ jwSpin A j =
        (A : ℂ) ^ m • (eqToHom h' ≫ jwSpin A j)
  | 0, a, b, h, h' => by
    have h0 : SpinTL.of A 0 = 𝟙_ (SpinTL A) := rfl
    have h01 : SpinTL.of A 0 ⊗ SpinTL.of A 1 =
        SpinTL.of A 1 ⊗ SpinTL.of A 0 :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])
    have hβ : (β_ (SpinTL.of A 0) (SpinTL.of A 1)).hom = eqToHom h01 := by
      rw [braiding_hom_eq_of_eq_spin h0 rfl, braiding_tensorUnit_left, leftUnitor_hom_eq_spin,
        rightUnitor_inv_eq_spin]
      simp only [eqToHom_trans]
    rw [hβ, MonoidalCategory.whiskerLeft_eqToHom, MonoidalCategory.eqToHom_whiskerRight,
      pow_zero, one_smul, eqToHom_trans_assoc]
  | m + 1, a, b, h, h' => by
    have hlen : a + (1 + (m + 1)) + b = j := by
      simpa only [SpinTL.tensorObj_len, SpinTL.len_of] using congrArg SpinTL.len h
    have hm1 : SpinTL.of A (m + 1) = SpinTL.of A m ⊗ SpinTL.of A 1 :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])
    have hhex : (β_ (SpinTL.of A m ⊗ SpinTL.of A 1) (SpinTL.of A 1)).hom =
        (α_ _ _ _).hom ≫
          (SpinTL.of A m ◁ (β_ (SpinTL.of A 1) (SpinTL.of A 1)).hom) ≫
          (α_ _ _ _).inv ≫
          ((β_ (SpinTL.of A m) (SpinTL.of A 1)).hom ▷ SpinTL.of A 1) ≫
          (α_ _ _ _).hom := by
      have hhe := BraidedCategory.hexagon_reverse (SpinTL.of A m)
        (SpinTL.of A 1) (SpinTL.of A 1)
      have h1 := congrArg ((α_ (SpinTL.of A m) (SpinTL.of A 1)
        (SpinTL.of A 1)).hom ≫ ·) hhe
      have h2 := congrArg (· ≫ (α_ (SpinTL.of A 1) (SpinTL.of A m)
        (SpinTL.of A 1)).hom) h1
      simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] using h2
    rw [braiding_hom_eq_of_eq_spin hm1 rfl, hhex]
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
      associator_hom_eq_spin, associator_inv_eq_spin, MonoidalCategory.whiskerLeft_eqToHom,
      MonoidalCategory.eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc]
    have hlL : (SpinTL.of A a ⊗ (SpinTL.of A m ⊗
        (SpinTL.of A 1 ⊗ SpinTL.of A 1))) ⊗ SpinTL.of A b =
        (SpinTL.of A (a + m) ⊗ (SpinTL.of A 1 ⊗ SpinTL.of A 1)) ⊗
          SpinTL.of A b :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
    have hrL : (SpinTL.of A a ⊗ ((SpinTL.of A m ⊗ SpinTL.of A 1) ⊗
        SpinTL.of A 1)) ⊗ SpinTL.of A b =
        (SpinTL.of A a ⊗ (SpinTL.of A m ⊗ SpinTL.of A 1)) ⊗
          SpinTL.of A (1 + b) :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
    have hrR : (SpinTL.of A a ⊗ (SpinTL.of A 1 ⊗ SpinTL.of A m)) ⊗
        SpinTL.of A (1 + b) =
        (SpinTL.of A a ⊗ ((SpinTL.of A 1 ⊗ SpinTL.of A m) ⊗
          SpinTL.of A 1)) ⊗ SpinTL.of A b :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
    rw [whisker_reassoc_left_spin a m b _ hlL hlL.symm,
      whisker_reassoc_right_spin a b _ hrL hrR]
    simp only [Category.assoc, eqToHom_trans_assoc]
    have h1 : (SpinTL.of A a ⊗ (SpinTL.of A 1 ⊗ SpinTL.of A m)) ⊗
        SpinTL.of A (1 + b) = SpinTL.of A j :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
    have h1' : (SpinTL.of A a ⊗ (SpinTL.of A m ⊗ SpinTL.of A 1)) ⊗
        SpinTL.of A (1 + b) = SpinTL.of A j :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
    have hstep1 := whisker_braid_one_right_comp_jwSpin hj m a (1 + b) h1 h1'
    rw [hstep1, Linear.comp_smul, Linear.comp_smul, eqToHom_trans_assoc]
    have h2 : (SpinTL.of A (a + m) ⊗ (SpinTL.of A 1 ⊗ SpinTL.of A 1)) ⊗
        SpinTL.of A b = SpinTL.of A j :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
    have hstep2 := whisker_braid11_comp_jwSpin hj (a := a + m) (b := b) h2
    rw [hstep2, smul_smul, Linear.comp_smul, eqToHom_trans_assoc, pow_succ]

lemma whisker_braid_one_left_comp_jwSpin {A : ℂˣ} {j : ℕ} (hj : JWUnits A j) :
    ∀ (m a b : ℕ)
      (h : (SpinTL.of A a ⊗ (SpinTL.of A m ⊗ SpinTL.of A 1)) ⊗
        SpinTL.of A b = SpinTL.of A j)
      (h' : (SpinTL.of A a ⊗ (SpinTL.of A 1 ⊗ SpinTL.of A m)) ⊗
        SpinTL.of A b = SpinTL.of A j),
      ((SpinTL.of A a ◁
        (β_ (SpinTL.of A 1) (SpinTL.of A m)).hom) ▷ SpinTL.of A b) ≫
          eqToHom h ≫ jwSpin A j =
        (A : ℂ) ^ m • (eqToHom h' ≫ jwSpin A j)
  | 0, a, b, h, h' => by
    have h0 : SpinTL.of A 0 = 𝟙_ (SpinTL A) := rfl
    have h10 : SpinTL.of A 1 ⊗ SpinTL.of A 0 =
        SpinTL.of A 0 ⊗ SpinTL.of A 1 :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])
    have hβ : (β_ (SpinTL.of A 1) (SpinTL.of A 0)).hom = eqToHom h10 := by
      rw [braiding_hom_eq_of_eq_spin rfl h0, braiding_tensorUnit_right, rightUnitor_hom_eq_spin,
        leftUnitor_inv_eq_spin]
      simp only [eqToHom_trans]
    rw [hβ, MonoidalCategory.whiskerLeft_eqToHom, MonoidalCategory.eqToHom_whiskerRight,
      pow_zero, one_smul, eqToHom_trans_assoc]
  | m + 1, a, b, h, h' => by
    have hlen : a + (m + 1 + 1) + b = j := by
      simpa only [SpinTL.tensorObj_len, SpinTL.len_of] using congrArg SpinTL.len h
    have hm1 : SpinTL.of A (m + 1) = SpinTL.of A m ⊗ SpinTL.of A 1 :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])
    have hhex : (β_ (SpinTL.of A 1) (SpinTL.of A m ⊗ SpinTL.of A 1)).hom =
        (α_ _ _ _).inv ≫
          ((β_ (SpinTL.of A 1) (SpinTL.of A m)).hom ▷ SpinTL.of A 1) ≫
          (α_ _ _ _).hom ≫
          (SpinTL.of A m ◁ (β_ (SpinTL.of A 1) (SpinTL.of A 1)).hom) ≫
          (α_ _ _ _).inv := by
      have hhe := BraidedCategory.hexagon_forward (SpinTL.of A 1)
        (SpinTL.of A m) (SpinTL.of A 1)
      have h1 := congrArg ((α_ (SpinTL.of A 1) (SpinTL.of A m)
        (SpinTL.of A 1)).inv ≫ ·) hhe
      have h2 := congrArg (· ≫ (α_ (SpinTL.of A m) (SpinTL.of A 1)
        (SpinTL.of A 1)).inv) h1
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using h2
    rw [braiding_hom_eq_of_eq_spin rfl hm1, hhex]
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
      associator_hom_eq_spin, associator_inv_eq_spin, MonoidalCategory.whiskerLeft_eqToHom,
      MonoidalCategory.eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc]
    have hlL : (SpinTL.of A a ⊗ (SpinTL.of A m ⊗
        (SpinTL.of A 1 ⊗ SpinTL.of A 1))) ⊗ SpinTL.of A b =
        (SpinTL.of A (a + m) ⊗ (SpinTL.of A 1 ⊗ SpinTL.of A 1)) ⊗
          SpinTL.of A b :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
    have hrL : (SpinTL.of A a ⊗ ((SpinTL.of A 1 ⊗ SpinTL.of A m) ⊗
        SpinTL.of A 1)) ⊗ SpinTL.of A b =
        (SpinTL.of A a ⊗ (SpinTL.of A 1 ⊗ SpinTL.of A m)) ⊗
          SpinTL.of A (1 + b) :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
    have hrR : (SpinTL.of A a ⊗ (SpinTL.of A m ⊗ SpinTL.of A 1)) ⊗
        SpinTL.of A (1 + b) =
        (SpinTL.of A a ⊗ ((SpinTL.of A m ⊗ SpinTL.of A 1) ⊗
          SpinTL.of A 1)) ⊗ SpinTL.of A b :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
    rw [whisker_reassoc_left_spin a m b _ hlL hlL.symm,
      whisker_reassoc_right_spin a b _ hrL hrR]
    simp only [Category.assoc, eqToHom_trans_assoc]
    have h2 : (SpinTL.of A (a + m) ⊗ (SpinTL.of A 1 ⊗ SpinTL.of A 1)) ⊗
        SpinTL.of A b = SpinTL.of A j :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
    have hstep2 := whisker_braid11_comp_jwSpin hj (a := a + m) (b := b) h2
    rw [hstep2, Linear.comp_smul, Linear.comp_smul, eqToHom_trans_assoc]
    have h1 : (SpinTL.of A a ⊗ (SpinTL.of A m ⊗ SpinTL.of A 1)) ⊗
        SpinTL.of A (1 + b) = SpinTL.of A j :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
    have h1' : (SpinTL.of A a ⊗ (SpinTL.of A 1 ⊗ SpinTL.of A m)) ⊗
        SpinTL.of A (1 + b) = SpinTL.of A j :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
    have hstep1 := whisker_braid_one_left_comp_jwSpin hj m a (1 + b) h1 h1'
    rw [hstep1, smul_smul, Linear.comp_smul, eqToHom_trans_assoc, pow_succ']

lemma unwhisker_zero_spin {A : ℂˣ} {X Y : SpinTL A} (f : X ⟶ Y)
    (hX : (SpinTL.of A 0 ⊗ X) ⊗ SpinTL.of A 0 = X)
    (hY : Y = (SpinTL.of A 0 ⊗ Y) ⊗ SpinTL.of A 0) :
    (SpinTL.of A 0 ◁ f) ▷ SpinTL.of A 0 = eqToHom hX ≫ f ≫ eqToHom hY := by
  have h0 : SpinTL.of A 0 = 𝟙_ (SpinTL A) := rfl
  have h1 : ((𝟙_ (SpinTL A)) ◁ f) ▷ 𝟙_ (SpinTL A) =
      (ρ_ (𝟙_ (SpinTL A) ⊗ X)).hom ≫ ((𝟙_ (SpinTL A)) ◁ f) ≫
        (ρ_ (𝟙_ (SpinTL A) ⊗ Y)).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact MonoidalCategory.rightUnitor_naturality (𝟙_ (SpinTL A) ◁ f)
  have h2 : (𝟙_ (SpinTL A)) ◁ f = (λ_ X).hom ≫ f ≫ (λ_ Y).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact MonoidalCategory.leftUnitor_naturality f
  rw [whiskerRight_eq_of_eq_spin _ h0, whiskerLeft_eq_of_eq_spin h0 f,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight,
    eqToHom_whiskerRight, eqToHom_whiskerRight, h1, h2,
    rightUnitor_hom_eq_spin, leftUnitor_hom_eq_spin, leftUnitor_inv_eq_spin,
    rightUnitor_inv_eq_spin]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Passing a single strand over `j` strands into `jwSpin A (j + 1)` multiplies by `A ^ j`. -/
lemma braid_one_left_comp_jwSpin {A : ℂˣ} {j : ℕ} (hj : JWUnits A (j + 1))
    (h1j : SpinTL.of A j ⊗ SpinTL.of A 1 = SpinTL.of A (j + 1))
    (hj1 : SpinTL.of A 1 ⊗ SpinTL.of A j = SpinTL.of A (j + 1)) :
    (β_ (SpinTL.of A 1) (SpinTL.of A j)).hom ≫ eqToHom h1j ≫ jwSpin A (j + 1) =
      (A : ℂ) ^ j • (eqToHom hj1 ≫ jwSpin A (j + 1)) := by
  have heL : (SpinTL.of A 0 ⊗ (SpinTL.of A j ⊗ SpinTL.of A 1)) ⊗
      SpinTL.of A 0 = SpinTL.of A (j + 1) :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
  have heR : (SpinTL.of A 0 ⊗ (SpinTL.of A 1 ⊗ SpinTL.of A j)) ⊗
      SpinTL.of A 0 = SpinTL.of A (j + 1) :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
  have hX1 : (SpinTL.of A 0 ⊗ (SpinTL.of A 1 ⊗ SpinTL.of A j)) ⊗
      SpinTL.of A 0 = SpinTL.of A 1 ⊗ SpinTL.of A j :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
  have hY1 : SpinTL.of A j ⊗ SpinTL.of A 1 =
      (SpinTL.of A 0 ⊗ (SpinTL.of A j ⊗ SpinTL.of A 1)) ⊗
        SpinTL.of A 0 :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
  have h1 := whisker_braid_one_left_comp_jwSpin hj j 0 0 heL heR
  rw [unwhisker_zero_spin _ hX1 hY1] at h1
  have hc := congrArg (eqToHom hX1.symm ≫ ·) h1
  simpa only [Category.assoc, Linear.comp_smul, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp] using hc

/-- Passing `j` strands over a single strand into `jwSpin A (j + 1)` multiplies by `A ^ j`. -/
lemma braid_one_right_comp_jwSpin {A : ℂˣ} {j : ℕ} (hj : JWUnits A (j + 1))
    (h1j : SpinTL.of A j ⊗ SpinTL.of A 1 = SpinTL.of A (j + 1))
    (hj1 : SpinTL.of A 1 ⊗ SpinTL.of A j = SpinTL.of A (j + 1)) :
    (β_ (SpinTL.of A j) (SpinTL.of A 1)).hom ≫ eqToHom hj1 ≫ jwSpin A (j + 1) =
      (A : ℂ) ^ j • (eqToHom h1j ≫ jwSpin A (j + 1)) := by
  have heL : (SpinTL.of A 0 ⊗ (SpinTL.of A j ⊗ SpinTL.of A 1)) ⊗
      SpinTL.of A 0 = SpinTL.of A (j + 1) :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
  have heR : (SpinTL.of A 0 ⊗ (SpinTL.of A 1 ⊗ SpinTL.of A j)) ⊗
      SpinTL.of A 0 = SpinTL.of A (j + 1) :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
  have hX1 : (SpinTL.of A 0 ⊗ (SpinTL.of A j ⊗ SpinTL.of A 1)) ⊗
      SpinTL.of A 0 = SpinTL.of A j ⊗ SpinTL.of A 1 :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
  have hY1 : SpinTL.of A 1 ⊗ SpinTL.of A j =
      (SpinTL.of A 0 ⊗ (SpinTL.of A 1 ⊗ SpinTL.of A j)) ⊗
        SpinTL.of A 0 :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
  have h1 := whisker_braid_one_right_comp_jwSpin hj j 0 0 heR heL
  rw [unwhisker_zero_spin _ hX1 hY1] at h1
  have hc := congrArg (eqToHom hX1.symm ≫ ·) h1
  simpa only [Category.assoc, Linear.comp_smul, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp] using hc

/-- Double braiding of `j` strands and `1` strand into `jwSpin A (j + 1)` multiplies by
`A ^ (2 * j)`. -/
lemma doubleBraiding_one_comp_jwSpin {A : ℂˣ} {j : ℕ} (hj : JWUnits A (j + 1)) :
    eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) ≫
      (β_ (SpinTL.of A j) (SpinTL.of A 1)).hom ≫
      (β_ (SpinTL.of A 1) (SpinTL.of A j)).hom ≫
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) ≫
        jwSpin A (j + 1) =
    (A : ℂ) ^ (2 * j) • jwSpin A (j + 1) := by
  have h1j : SpinTL.of A j ⊗ SpinTL.of A 1 = SpinTL.of A (j + 1) :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])
  have hj1 : SpinTL.of A 1 ⊗ SpinTL.of A j = SpinTL.of A (j + 1) :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
  rw [braid_one_left_comp_jwSpin hj h1j hj1, Linear.comp_smul, Linear.comp_smul,
    braid_one_right_comp_jwSpin hj h1j hj1, Linear.comp_smul, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, smul_smul, ← pow_add, two_mul]

/-- The balanced twist on `of A j` acts on `jwSpin A j` by `A ^ (j * (j + 2))`. -/
theorem twist_comp_jwSpin_pow (A : ℂˣ) :
    ∀ j : ℕ, JWUnits A j →
      (TauCeti.balancedOfBraidedPivotal (SpinTL A)).twist.hom.app (SpinTL.of A j) ≫
          jwSpin A j =
        (A : ℂ) ^ (j * (j + 2)) • jwSpin A j
  | 0, _ => by
    let _ : BalancedCategory (SpinTL A) := TauCeti.balancedOfBraidedPivotal (SpinTL A)
    have hu : BalancedCategory.twist.hom.app (SpinTL.of A 0) = 𝟙 (SpinTL.of A 0) :=
      BalancedCategory.twist_hom_app_unit
    dsimp only [Functor.id_obj] at hu ⊢
    rw [hu, Category.id_comp]
    simp
  | j + 1, hj => by
    let _ : BalancedCategory (SpinTL A) := TauCeti.balancedOfBraidedPivotal (SpinTL A)
    let θ (m : ℕ) : SpinTL.of A m ⟶ SpinTL.of A m :=
      BalancedCategory.twist.hom.app (SpinTL.of A m)
    have heq : SpinTL.of A (j + 1) = SpinTL.of A j ⊗ SpinTL.of A 1 :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])
    have htw : θ (j + 1) =
        eqToHom heq ≫ (θ j ⊗ₘ θ 1) ≫
          (β_ (SpinTL.of A j) (SpinTL.of A 1)).hom ≫
          (β_ (SpinTL.of A 1) (SpinTL.of A j)).hom ≫ eqToHom heq.symm := by
      have hnat := BalancedCategory.twist.hom.naturality (eqToHom heq)
      simp only [Functor.id_obj, Functor.id_map] at hnat
      have h' := congrArg (· ≫ eqToHom heq.symm) hnat.symm
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
      -- `θ (j + 1)` is the twist component at `of A (j + 1)`
      change BalancedCategory.twist.hom.app (SpinTL.of A (j + 1)) = _
      rw [h']
      have ht := BalancedCategory.twist_tensor (SpinTL.of A j) (SpinTL.of A 1)
      -- `twist_tensor` at `of A j ⊗ of A 1`, written with `θ`
      change BalancedCategory.twist.hom.app (SpinTL.of A j ⊗ SpinTL.of A 1) =
        (θ j ⊗ₘ θ 1) ≫ (β_ (SpinTL.of A j) (SpinTL.of A 1)).hom ≫
          (β_ (SpinTL.of A 1) (SpinTL.of A j)).hom at ht
      rw [ht]
      simp only [Category.assoc]
    have hconj : eqToHom heq ≫ (θ j ⊗ₘ θ 1) ≫ eqToHom heq.symm ≫ jwSpin A (j + 1) =
        ((A : ℂ) ^ (j * (j + 2)) * (A : ℂ) ^ 3) • jwSpin A (j + 1) := by
      have hθ1 : θ 1 = (A : ℂ) ^ 3 • 𝟙 (SpinTL.of A 1) :=
        SpinTL.balancedOfBraidedPivotal_twist_one A
      rw [hθ1, tensorHom_def, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
        Linear.comp_smul, Category.comp_id, Linear.smul_comp, Linear.comp_smul]
      have hstep : eqToHom heq ≫ (θ j ▷ SpinTL.of A 1) ≫ eqToHom heq.symm ≫
          jwSpin A (j + 1) = (A : ℂ) ^ (j * (j + 2)) • jwSpin A (j + 1) := by
        rw [← jwLeft_comp_jwSpin hj]
        unfold jwLeft
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc (θ j ▷ SpinTL.of A 1), ← MonoidalCategory.comp_whiskerRight,
          twist_comp_jwSpin_pow A j (hj.mono (by omega)), MonoidalLinear.smul_whiskerRight,
          Linear.smul_comp, Linear.comp_smul]
      rw [hstep, smul_smul, mul_comm]
    -- the twist component at `of A (j + 1)`, written with `θ`
    change θ (j + 1) ≫ jwSpin A (j + 1) = _
    rw [htw]
    simp only [Category.assoc]
    have hdb : (β_ (SpinTL.of A j) (SpinTL.of A 1)).hom ≫
        (β_ (SpinTL.of A 1) (SpinTL.of A j)).hom ≫
        eqToHom heq.symm ≫ jwSpin A (j + 1) =
        (A : ℂ) ^ (2 * j) • (eqToHom heq.symm ≫ jwSpin A (j + 1)) := by
      have hc := congrArg (eqToHom heq.symm ≫ ·) (doubleBraiding_one_comp_jwSpin hj)
      simpa only [Category.assoc, Linear.comp_smul, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp] using hc
    rw [hdb, Linear.comp_smul, Linear.comp_smul, hconj, smul_smul, ← pow_add, ← pow_add]
    congr 2
    ring

end Papers.arxiv_0808_0764
