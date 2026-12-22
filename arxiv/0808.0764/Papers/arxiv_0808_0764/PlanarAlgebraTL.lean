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

public import Papers.arxiv_0808_0764.PlanarAlgebra
public import Papers.arxiv_0808_0764.QuantumNumbers
public import TauCeti.Algebra.TemperleyLieb.JonesWenzl

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Temperley-Lieb, Jones-Wenzl Projections, and Crossings in Planar Algebras (Section 2.2)

This module equips every `UnshadedPlanarAlgebra` `P` with:

* `EndPA P m`: the associative `ℂ`-algebra structure on `P.Hom m m`.
* `eAt P m i hi` and `tlMap`: the canonical `ℂ`-algebra map `TemperleyLieb ℂ δ m →ₐ[ℂ] EndPA P m`.
* `jwq P δ m`: the Jones-Wenzl projection at loop value `δ`, the image of TauCeti's
  `TauCeti.TemperleyLieb.jonesWenzl δ m` under `tlMap` (`jwq_eq_tlMap`). Idempotence and
  absorption of generators are transported from TauCeti; cap/cup annihilation, the `r`-fold
  partial trace (`nestedPartialTrace_jwq`), the trace (`rightTrace_jwq`) and self-adjointness
  (`adj_jwq`) follow.
* `jwPA P n m := jwq P (d2nDelta n) m`, the `m`-th Jones-Wenzl idempotent `f^{(m)}` at
  `q = e^{i π / (4n - 2)}`, with the same properties specialised to `m ≤ 4n - 3`.
* Kauffman crossings `overCrossing` / `underCrossing` (`ResolvedCrossing.tex`), Reidemeister I
  and II, and multi-strand over/under pass maps `passOverRight` / `passUnderRight`.
-/

public section

namespace Papers.arxiv_0808_0764

open UnshadedPlanarAlgebra

namespace UnshadedPlanarAlgebra

variable {P : UnshadedPlanarAlgebra}

/-! ### Endomorphism Algebra `EndPA` -/

/-- Type synonym for `P.Hom m m` equipped with its associative `ℂ`-algebra structure
(multiplication given by vertical stacking `P.comp`). -/
structure EndPA (P : UnshadedPlanarAlgebra) (m : ℕ) where
  /-- Underlying endomorphism in `P.Hom m m`. -/
  val : P.Hom m m

namespace EndPA

/-- Convert `P.Hom m m` to `EndPA P m`. -/
def of {m : ℕ} (f : P.Hom m m) : EndPA P m := ⟨f⟩

@[ext] lemma ext {m : ℕ} {f g : EndPA P m} (h : f.val = g.val) : f = g := by
  cases f; cases g; simp_all

instance (m : ℕ) : AddCommGroup (EndPA P m) where
  add f g := ⟨f.val + g.val⟩
  zero := ⟨0⟩
  neg f := ⟨-f.val⟩
  sub f g := ⟨f.val - g.val⟩
  nsmul n f := ⟨n • f.val⟩
  zsmul z f := ⟨z • f.val⟩
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm _ _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _
  nsmul_zero a := by ext; exact zero_nsmul _
  nsmul_succ n a := by ext; exact succ_nsmul _ _
  zsmul_zero' a := by ext; exact SubNegMonoid.zsmul_zero' a.val
  zsmul_succ' n a := by ext; exact SubNegMonoid.zsmul_succ' n a.val
  zsmul_neg' n a := by ext; exact SubNegMonoid.zsmul_neg' n a.val

instance (m : ℕ) : Module ℂ (EndPA P m) where
  smul c f := ⟨c • f.val⟩
  one_smul f := by ext; exact one_smul ℂ _
  mul_smul c d f := by ext; exact mul_smul c d _
  smul_zero c := by ext; exact smul_zero c
  smul_add c f g := by ext; exact smul_add c _ _
  add_smul c d f := by ext; exact add_smul c d _
  zero_smul f := by ext; exact zero_smul ℂ _

instance (m : ℕ) : Ring (EndPA P m) where
  mul f g := ⟨P.comp f.val g.val⟩
  one := ⟨P.id m⟩
  mul_assoc f g h := by ext; exact P.comp_assoc _ _ _
  one_mul f := by ext; exact P.id_comp _
  mul_one f := by ext; exact P.comp_id _
  left_distrib f g h := by ext; exact P.comp_add_right _ _ _
  right_distrib f g h := by ext; exact P.comp_add_left _ _ _
  zero_mul f := by ext; exact P.comp_zero_left _
  mul_zero f := by ext; exact P.comp_zero_right _

instance (m : ℕ) : Algebra ℂ (EndPA P m) where
  algebraMap :=
    { toFun := fun c ↦ ⟨c • P.id m⟩
      map_one' := by ext; exact one_smul ℂ _
      map_mul' := fun c d ↦ by
        ext; change (c * d) • P.id m = P.comp (c • P.id m) (d • P.id m)
        rw [P.comp_smul_left, P.comp_smul_right, P.id_comp, mul_smul]
      map_zero' := by ext; exact zero_smul ℂ _
      map_add' := fun c d ↦ by ext; exact add_smul c d _ }
  commutes' c f := by
    ext; change P.comp (c • P.id m) f.val = P.comp f.val (c • P.id m)
    rw [P.comp_smul_left, P.id_comp, P.comp_smul_right, P.comp_id]
  smul_def' c f := by
    ext; change c • f.val = P.comp (c • P.id m) f.val
    rw [P.comp_smul_left, P.id_comp]

end EndPA

/-! ### Temperley-Lieb Generators and Embedding -/

/-- The Temperley-Lieb generator `e_i` on `m` strands (for `i + 1 < m`):
cap then cup on strands `i` and `i + 1`. -/
def eAt (P : UnshadedPlanarAlgebra) (m i : ℕ) (hi : i + 1 < m) : P.Hom m m :=
  P.atPos i (P.comp P.cap P.cup) (m - i - 2) (by omega) (by omega)

lemma eAt_def (m i : ℕ) (hi : i + 1 < m) :
    P.eAt m i hi = P.atPos i (P.comp P.cap P.cup) (m - i - 2) (by omega) (by omega) := by rfl

lemma eAt_eq_comp_cap_cup (m i : ℕ) (hi : i + 1 < m) :
    P.eAt m i hi =
      P.comp (P.atPos i P.cap (m - i - 2) (by omega) (by omega : i + 0 + (m - i - 2) = m - 2))
        (P.atPos i P.cup (m - i - 2) (by omega) (by omega)) := by
  unfold eAt
  exact (P.atPos_comp i P.cap P.cup (m - i - 2) (by omega)
    (by omega : i + 0 + (m - i - 2) = m - 2) (by omega)).symm

lemma eAt_eq_comp_cap_cup_add (k i : ℕ) (hi : i + 1 < k + 2) :
    P.eAt (k + 2) i hi =
      P.comp (P.atPos i P.cap (k + 2 - i - 2) (by omega) (by omega : i + 0 + (k + 2 - i - 2) = k))
        (P.atPos i P.cup (k + 2 - i - 2) (by omega) (by omega)) := by
  unfold eAt
  exact (P.atPos_comp i P.cap P.cup (k + 2 - i - 2) (by omega)
    (by omega : i + 0 + (k + 2 - i - 2) = k) (by omega)).symm

lemma eAt_sq {δ : ℂ} (hδ : P.comp P.cup P.cap = δ • P.id 0) (m i : ℕ) (hi : i + 1 < m) :
    P.comp (P.eAt m i hi) (P.eAt m i hi) = δ • P.eAt m i hi := by
  unfold eAt
  rw [P.atPos_comp, P.comp_assoc, ← P.comp_assoc P.cup P.cap P.cup, hδ,
    P.comp_smul_left, P.id_comp, P.comp_smul_right, P.atPos_smul]

lemma eAt_braid_right (m i : ℕ) (hi : i + 2 < m) :
    P.comp (P.eAt m i (by omega)) (P.comp (P.eAt m (i + 1) (by omega)) (P.eAt m i (by omega))) =
      P.eAt m i (by omega) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [P.eAt_eq_comp_cap_cup_add k i (by omega), P.eAt_eq_comp_cap_cup_add k (i + 1) (by omega)]
  have hcap : P.atPos (i + 1) P.cap (k + 2 - (i + 1) - 2) (by omega : i + 1 + 2 + _ = k + 2)
        (by omega : i + 1 + 0 + _ = k) =
      P.atPos (i + 1) P.cap (k - i - 1) (by omega : i + 1 + 2 + _ = k + 2)
        (by omega : i + 1 + 0 + _ = k) := P.atPos_congr_lr rfl (by omega) _ _ _
  have hcup : P.atPos (i + 1) P.cup (k + 2 - (i + 1) - 2) (by omega : i + 1 + 0 + _ = k)
        (by omega : i + 1 + 2 + _ = k + 2) =
      P.atPos (i + 1) P.cup (k - i - 1) (by omega : i + 1 + 0 + _ = k)
        (by omega : i + 1 + 2 + _ = k + 2) := P.atPos_congr_lr rfl (by omega) _ _ _
  have hcup0 : P.atPos i P.cup (k + 2 - i - 2) (by omega : i + 0 + _ = k)
        (by omega : i + 2 + _ = k + 2) =
      P.atPos i P.cup ((k - i - 1) + 1) (by omega : i + 0 + _ = k)
        (by omega : i + 2 + _ = k + 2) := P.atPos_congr_lr rfl (by omega) _ _ _
  have hcap0 : P.atPos i P.cap (k + 2 - i - 2) (by omega : i + 2 + _ = k + 2)
        (by omega : i + 0 + _ = k) =
      P.atPos i P.cap ((k - i - 1) + 1) (by omega : i + 2 + _ = k + 2)
        (by omega : i + 0 + _ = k) := P.atPos_congr_lr rfl (by omega) _ _ _
  rw [hcap, hcup, P.comp_assoc, P.comp_assoc, ← P.comp_assoc (P.atPos i P.cup _ _ _),
    hcup0, P.atPos_zig_left i (k - i - 1) k (by omega), P.id_comp,
    ← P.comp_assoc (P.atPos (i + 1) P.cup _ _ _),
    hcap0, P.atPos_zig_right i (k - i - 1) k (by omega), P.id_comp, ← hcup0, ← hcap0]

lemma eAt_braid_left (m i : ℕ) (hi : i + 2 < m) :
    P.comp (P.eAt m (i + 1) (by omega))
        (P.comp (P.eAt m i (by omega)) (P.eAt m (i + 1) (by omega))) =
      P.eAt m (i + 1) (by omega) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [P.eAt_eq_comp_cap_cup_add k i (by omega), P.eAt_eq_comp_cap_cup_add k (i + 1) (by omega)]
  have hcap : P.atPos (i + 1) P.cap (k + 2 - (i + 1) - 2) (by omega : i + 1 + 2 + _ = k + 2)
        (by omega : i + 1 + 0 + _ = k) =
      P.atPos (i + 1) P.cap (k - i - 1) (by omega : i + 1 + 2 + _ = k + 2)
        (by omega : i + 1 + 0 + _ = k) := P.atPos_congr_lr rfl (by omega) _ _ _
  have hcup : P.atPos (i + 1) P.cup (k + 2 - (i + 1) - 2) (by omega : i + 1 + 0 + _ = k)
        (by omega : i + 1 + 2 + _ = k + 2) =
      P.atPos (i + 1) P.cup (k - i - 1) (by omega : i + 1 + 0 + _ = k)
        (by omega : i + 1 + 2 + _ = k + 2) := P.atPos_congr_lr rfl (by omega) _ _ _
  have hcup0 : P.atPos i P.cup (k + 2 - i - 2) (by omega : i + 0 + _ = k)
        (by omega : i + 2 + _ = k + 2) =
      P.atPos i P.cup ((k - i - 1) + 1) (by omega : i + 0 + _ = k)
        (by omega : i + 2 + _ = k + 2) := P.atPos_congr_lr rfl (by omega) _ _ _
  have hcap0 : P.atPos i P.cap (k + 2 - i - 2) (by omega : i + 2 + _ = k + 2)
        (by omega : i + 0 + _ = k) =
      P.atPos i P.cap ((k - i - 1) + 1) (by omega : i + 2 + _ = k + 2)
        (by omega : i + 0 + _ = k) := P.atPos_congr_lr rfl (by omega) _ _ _
  rw [hcap, hcup, P.comp_assoc, P.comp_assoc, ← P.comp_assoc (P.atPos (i + 1) P.cup _ _ _),
    hcap0, P.atPos_zig_right i (k - i - 1) k (by omega), P.id_comp,
    ← P.comp_assoc (P.atPos i P.cup _ _ _),
    hcup0, P.atPos_zig_left i (k - i - 1) k (by omega), P.id_comp]

lemma eAt_comm (m i j : ℕ) (hi : i + 1 < m) (hj : j + 1 < m) (hij : i + 2 ≤ j) :
    P.comp (P.eAt m i hi) (P.eAt m j hj) = P.comp (P.eAt m j hj) (P.eAt m i hi) := by
  unfold eAt
  have h := P.atPos_comm i (P.comp P.cap P.cup) (j - i - 2) (P.comp P.cap P.cup) (m - j - 2)
    (by omega : i + 2 + (j - i - 2 + 2 + (m - j - 2)) = m)
    (by omega : i + 2 + (j - i - 2 + 2 + (m - j - 2)) = m)
    (by omega : i + 2 + (j - i - 2) + 2 + (m - j - 2) = m)
    (by omega : i + 2 + (j - i - 2) + 2 + (m - j - 2) = m)
  simpa only [show i + 2 + (j - i - 2) = j by omega,
    -- the right padding `j - i - 2 + 2 + (m - j - 2)` is `m - i - 2`
    show j - i - 2 + 2 + (m - j - 2) = m - i - 2 by omega] using h

/-- Canonical `ℂ`-algebra homomorphism from `TemperleyLieb ℂ δ m` to `EndPA P m` whenever
the closed loop in `P` evaluates to `δ`. -/
noncomputable def tlMap {δ : ℂ} (hδ : P.comp P.cup P.cap = δ • P.id 0) (m : ℕ) :
    TauCeti.TemperleyLieb ℂ δ m →ₐ[ℂ] EndPA P m :=
  TauCeti.TemperleyLieb.lift
    (fun i : Fin (m - 1) ↦ EndPA.of (P.eAt m i.val (by omega)))
    (fun i ↦ by ext; exact P.eAt_sq hδ m i.val (by omega))
    (fun {i j} hij ↦ by
      ext
      rcases hij with h1 | h2
      · -- TL relation `e_i e_j e_i = e_i` as composites in `P`
        change P.comp (P.comp (P.eAt m i.val (by omega)) (P.eAt m j.val (by omega)))
          (P.eAt m i.val (by omega)) = P.eAt m i.val (by omega)
        have hj : j.val = i.val + 1 := h1.symm
        rw [P.comp_assoc]; simp only [hj]; exact P.eAt_braid_right m i.val (by omega)
      · -- TL relation `e_i e_j e_i = e_i` as composites in `P`
        change P.comp (P.comp (P.eAt m i.val (by omega)) (P.eAt m j.val (by omega)))
          (P.eAt m i.val (by omega)) = P.eAt m i.val (by omega)
        have hi : i.val = j.val + 1 := h2.symm
        rw [P.comp_assoc]; simp only [hi]; exact P.eAt_braid_left m j.val (by omega))
    (fun {i j} hij ↦ by
      ext
      rcases hij with h1 | h2
      · exact P.eAt_comm m i.val j.val (by omega) (by omega) (by omega)
      · exact (P.eAt_comm m j.val i.val (by omega) (by omega) (by omega)).symm)

/-! ### Jones-Wenzl Projections from TauCeti

The Jones-Wenzl projections of a planar algebra are the images under `tlMap` of TauCeti's
`TauCeti.TemperleyLieb.jonesWenzl`. We write them by the same Wenzl recursion (`jwq`), prove
that this is the image of `jonesWenzl` (`jwq_eq_tlMap`), and transport idempotence,
absorption by generators, and hence cap and cup annihilation, from TauCeti. Only the partial
trace formula, which is not a statement inside the Temperley-Lieb algebra, is proved here. -/

@[simp] lemma EndPA.val_sub {m : ℕ} (f g : EndPA P m) : (f - g).val = f.val - g.val := by rfl
@[simp] lemma EndPA.val_smul {m : ℕ} (c : ℂ) (f : EndPA P m) : (c • f).val = c • f.val := by rfl
@[simp] lemma EndPA.val_mul {m : ℕ} (f g : EndPA P m) :
    (f * g).val = P.comp f.val g.val := by rfl
@[simp] lemma EndPA.val_one {m : ℕ} : (1 : EndPA P m).val = P.id m := by rfl
@[simp] lemma EndPA.val_zero {m : ℕ} : (0 : EndPA P m).val = 0 := by rfl
@[simp] lemma EndPA.val_of {m : ℕ} (f : P.Hom m m) : (EndPA.of f).val = f := by rfl

/-- `tlMap` sends the generator `e i` to `eAt m i`. -/
lemma tlMap_e {δ : ℂ} (hδ : P.comp P.cup P.cap = δ • P.id 0) (m : ℕ) (i : Fin (m - 1)) :
    (tlMap hδ m (TauCeti.TemperleyLieb.e δ i)).val = P.eAt m i.val (by omega) := by
  rw [tlMap, TauCeti.TemperleyLieb.lift_e, EndPA.val_of]

/-- Adding a straight strand on the right, `f ↦ f ⊗ id_1`, as an algebra map. -/
noncomputable def EndPA.inclRight (m : ℕ) : EndPA P m →ₐ[ℂ] EndPA P (m + 1) where
  toFun f := EndPA.of (P.atPos 0 f.val 1 (by omega) (by omega))
  map_one' := by ext; simp
  map_mul' f g := by
    ext; simp only [EndPA.val_of, EndPA.val_mul]; rw [P.atPos_comp]
  map_zero' := by ext; simp
  map_add' f g := by
    ext; change P.atPos 0 (f.val + g.val) 1 _ _ = P.atPos 0 f.val 1 _ _ + P.atPos 0 g.val 1 _ _
    rw [P.atPos_add]
  commutes' c := by
    ext; change P.atPos 0 (c • P.id m) 1 _ _ = c • P.id (m + 1)
    rw [P.atPos_smul, P.atPos_id]

lemma EndPA.inclRight_val (m : ℕ) (f : EndPA P m) :
    (EndPA.inclRight m f).val = P.atPos 0 f.val 1 (by omega) (by omega) := by rfl

/-- `tlMap` intertwines TauCeti's strand inclusion with `EndPA.inclRight`. -/
lemma tlMap_strandIncl {δ : ℂ} (hδ : P.comp P.cup P.cap = δ • P.id 0) (m : ℕ)
    (x : TauCeti.TemperleyLieb ℂ δ (m + 1)) :
    (tlMap hδ (m + 2) (TauCeti.TemperleyLieb.strandIncl x)).val =
      P.atPos 0 (tlMap hδ (m + 1) x).val 1 (by omega) (by omega) := by
  have h : (tlMap hδ (m + 2)).comp TauCeti.TemperleyLieb.strandIncl =
      (EndPA.inclRight (m + 1)).comp (tlMap hδ (m + 1)) := by
    refine TauCeti.TemperleyLieb.hom_ext fun i ↦ ?_
    ext
    rw [AlgHom.comp_apply, AlgHom.comp_apply, TauCeti.TemperleyLieb.strandIncl_e,
      EndPA.inclRight_val, tlMap_e, tlMap_e, eAt_def, eAt_def, P.atPos_atPos]
    exact P.atPos_congr_lr (by simp) (by simp only [Fin.val_castSucc]; omega) _ _ _
  exact congrArg EndPA.val (DFunLike.congr_fun h x)

/-- The Wenzl recursion with loop value `δ`, written in a planar algebra:
`f_{m+2} = f_{m+1} ⊗ 1 - ([m+1]/[m+2]) (f_{m+1} ⊗ 1) e_m (f_{m+1} ⊗ 1)`, where `[k]` is the
quantum integer `TauCeti.qInt ℂ δ k`. By `jwq_eq_tlMap` this is the image of TauCeti's
`jonesWenzl δ m` whenever the loop value of `P` is `δ`. -/
noncomputable def jwq (P : UnshadedPlanarAlgebra) (δ : ℂ) : ∀ m : ℕ, P.Hom m m
  | 0 => P.id 0
  | 1 => P.id 1
  | m + 2 =>
    let fm := P.atPos 0 (P.jwq δ (m + 1)) 1 (by omega) (by omega)
    fm - (TauCeti.qInt ℂ δ (m + 1) * Ring.inverse (TauCeti.qInt ℂ δ (m + 2))) •
      P.comp fm (P.comp (P.eAt (m + 2) m (by omega)) fm)

@[simp] lemma jwq_zero (δ : ℂ) : P.jwq δ 0 = P.id 0 := by rfl
@[simp] lemma jwq_one (δ : ℂ) : P.jwq δ 1 = P.id 1 := by rfl

lemma jwq_succ_succ (δ : ℂ) (m : ℕ) :
    P.jwq δ (m + 2) =
      P.atPos 0 (P.jwq δ (m + 1)) 1 (by omega) (by omega) -
        (TauCeti.qInt ℂ δ (m + 1) * Ring.inverse (TauCeti.qInt ℂ δ (m + 2))) •
          P.comp (P.atPos 0 (P.jwq δ (m + 1)) 1 (by omega) (by omega))
            (P.comp (P.eAt (m + 2) m (by omega))
              (P.atPos 0 (P.jwq δ (m + 1)) 1 (by omega) (by omega))) := by rfl

/-- **Link with TauCeti.** The planar-algebra Jones-Wenzl projection is the image of TauCeti's
`jonesWenzl δ m` under the canonical map `tlMap` from the Temperley-Lieb algebra. -/
theorem jwq_eq_tlMap {δ : ℂ} (hδ : P.comp P.cup P.cap = δ • P.id 0) :
    ∀ m : ℕ, P.jwq δ m = (tlMap hδ m (TauCeti.TemperleyLieb.jonesWenzl δ m)).val
  | 0 => by rw [TauCeti.TemperleyLieb.jonesWenzl_zero, map_one, EndPA.val_one, jwq_zero]
  | 1 => by rw [TauCeti.TemperleyLieb.jonesWenzl_one, map_one, EndPA.val_one, jwq_one]
  | m + 2 => by
    rw [TauCeti.TemperleyLieb.jonesWenzl_add_two, map_sub, map_smul, map_mul, map_mul,
      EndPA.val_sub, EndPA.val_smul, EndPA.val_mul, EndPA.val_mul, tlMap_strandIncl,
      ← jwq_eq_tlMap hδ (m + 1), tlMap_e, jwq_succ_succ, P.comp_assoc]
    rfl


lemma PAHom.map_eAt {P Q : UnshadedPlanarAlgebra} (φ : PAHom P Q) (m i : ℕ) (hi : i + 1 < m) :
    φ.toFun (P.eAt m i hi) = Q.eAt m i hi := by
  unfold eAt
  rw [φ.map_atPos, φ.map_comp, φ.map_cap, φ.map_cup]

/-- Right partial trace of `atPos 0 f 1` multiplies `f` by the loop value `δ`. -/
lemma rightPartialTrace_atPos_one {δ : ℂ} (hδ : P.comp P.cup P.cap = δ • P.id 0)
    {a b : ℕ} (f : P.Hom a b) :
    P.rightPartialTrace a b 1 (P.atPos 0 f 1 (by omega) (by omega)) = δ • f := by
  rw [P.rightPartialTrace_def, P.nestedCup_one, P.nestedCap_one, P.atPos_atPos,
    P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : 1 + 1 = 2)]
  have hc := P.atPos_comm 0 f 0 P.cup 0
    (by omega : 0 + a + (0 + 0 + 0) = a)
    (by omega : 0 + b + (0 + 0 + 0) = b)
    (by omega : 0 + a + 0 + 2 + 0 = a + 2)
    (by omega : 0 + b + 0 + 2 + 0 = b + 2)
  simp only [Nat.zero_add, Nat.add_zero, P.atPos_zero_zero] at hc
  have h1 : P.comp (P.atPos a P.cup 0 (by omega : a + 0 + 0 = a) (by omega : a + 2 + 0 = a + 2))
      (P.atPos 0 f 2 (by omega) (by omega : 0 + b + 2 = b + 2)) =
      P.comp f (P.atPos b P.cup 0 (by omega) (by omega : b + 2 + 0 = b + 2)) := hc.symm
  rw [← P.comp_assoc, h1, P.comp_assoc, P.atPos_cup_cap hδ b 0 b rfl, P.comp_smul_right,
    P.comp_id]

/-- Right partial trace of `f ∘ e_{m} ∘ g` on `m + 2` strands is `f' ∘ g'` when `f = f' ▷ 1` and
`g = g' ▷ 1`. -/
lemma rightPartialTrace_comp_eAt_last (m : ℕ) (f g : P.Hom (m + 1) (m + 1)) :
    P.rightPartialTrace (m + 1) (m + 1) 1
      (P.comp (P.atPos 0 f 1 (by omega) (by omega))
        (P.comp (P.eAt (m + 2) m (by omega))
          (P.atPos 0 g 1 (by omega) (by omega)))) =
      P.comp f g := by
  rw [P.rightPartialTrace_def, P.nestedCup_one, P.nestedCap_one,
    P.eAt_eq_comp_cap_cup (m + 2) m (by omega),
    ← P.atPos_comp 0 _ _ 1 (by omega) (by omega : 0 + (m + 2) + 1 = m + 3) (by omega),
    ← P.atPos_comp 0 _ _ 1 (by omega) (by omega : 0 + (m + 2) + 1 = m + 3) (by omega),
    ← P.atPos_comp 0 _ _ 1 (by omega) (by omega : 0 + m + 1 = m + 1) (by omega),
    P.atPos_atPos, P.atPos_atPos, P.atPos_atPos, P.atPos_atPos]
  rw [P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : 1 + 1 = 2) f,
    P.atPos_congr_lr (by omega : 0 + m = m) (by omega : m + 2 - m - 2 + 1 = 1) P.cap,
    P.atPos_congr_lr (by omega : 0 + m = m) (by omega : m + 2 - m - 2 + 1 = 1) P.cup,
    P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : 1 + 1 = 2) g]
  have hc1 := (P.atPos_comm 0 f 0 P.cup 0
    (by omega : 0 + (m + 1) + (0 + 0 + 0) = m + 1)
    (by omega : 0 + (m + 1) + (0 + 0 + 0) = m + 1)
    (by omega : 0 + (m + 1) + 0 + 2 + 0 = m + 3)
    (by omega : 0 + (m + 1) + 0 + 2 + 0 = m + 3)).symm
  simp only [Nat.zero_add, Nat.add_zero, P.atPos_zero_zero] at hc1
  have hc2 := P.atPos_comm 0 g 0 P.cap 0
    (by omega : 0 + (m + 1) + (0 + 2 + 0) = m + 3)
    (by omega : 0 + (m + 1) + (0 + 2 + 0) = m + 3)
    (by omega : 0 + (m + 1) + 0 + 0 + 0 = m + 1)
    (by omega : 0 + (m + 1) + 0 + 0 + 0 = m + 1)
  simp only [Nat.zero_add, Nat.add_zero, P.atPos_zero_zero] at hc2
  have hzR : P.comp (P.atPos (m + 1) P.cup 0 (by omega) (by omega : m + 1 + 2 + 0 = m + 3))
      (P.atPos m P.cap 1 (by omega) (by omega)) = P.id (m + 1) :=
    P.atPos_zig_right m 0 (m + 1) (by omega)
  have hzL : P.comp (P.atPos m P.cup 1 (by omega) (by omega : m + 2 + 1 = m + 3))
      (P.atPos (m + 1) P.cap 0 (by omega) (by omega)) = P.id (m + 1) :=
    P.atPos_zig_left m 0 (m + 1) (by omega)
  rw [← P.comp_assoc (P.atPos (m + 1) P.cup 0 _ _),
    ← P.comp_assoc (P.atPos (m + 1) P.cup 0 _ _) (P.atPos 0 f 2 _ _), hc1,
    P.comp_assoc f, P.comp_assoc (P.atPos m P.cap 1 _ _),
    ← P.comp_assoc (P.atPos (m + 1) P.cup 0 _ _) (P.atPos m P.cap 1 _ _),
    hzR, P.id_comp, P.comp_assoc f, P.comp_assoc (P.atPos m P.cup 1 _ _), hc2,
    ← P.comp_assoc (P.atPos m P.cup 1 _ _) (P.atPos (m + 1) P.cap 0 _ _),
    hzL, P.id_comp]

/-- `atPos m cup 0 ∘ (f ▷ 1) ∘ atPos m cap 0 = rightPartialTrace m m 1 f` on `m` strands. -/
lemma atPos_cup_comp_atPos_comp_cap (m : ℕ) (f : P.Hom (m + 1) (m + 1)) :
    P.comp (P.atPos m P.cup 0 (by omega) (by omega : m + 2 + 0 = m + 2))
      (P.comp (P.atPos 0 f 1 (by omega) (by omega : 0 + (m + 1) + 1 = m + 2))
        (P.atPos m P.cap 0 (by omega) (by omega))) =
      P.rightPartialTrace m m 1 f := by
  rw [P.rightPartialTrace_def, P.nestedCup_one, P.nestedCap_one]

lemma PAHom.map_jwq {P Q : UnshadedPlanarAlgebra} (φ : PAHom P Q) (δ : ℂ) :
    ∀ m : ℕ, φ.toFun (P.jwq δ m) = Q.jwq δ m
  | 0 => φ.map_id 0
  | 1 => φ.map_id 1
  | m + 2 => by
    rw [P.jwq_succ_succ, Q.jwq_succ_succ, map_sub, map_smul, φ.map_comp, φ.map_comp,
      φ.map_atPos, φ.map_eAt, φ.map_jwq δ (m + 1)]

lemma castHom_jwq (δ : ℂ) {a b : ℕ} (h : a = b) :
    P.castHom h h (P.jwq δ a) = P.jwq δ b := by
  subst h; simp

section JonesWenzlProperties

variable {δ : ℂ}

private lemma isUnit_qInt_of_ne_zero {m : ℕ}
    (hq : ∀ k, 1 ≤ k → k ≤ m → TauCeti.qInt ℂ δ k ≠ 0) :
    ∀ k ∈ Finset.Icc 1 m, IsUnit (TauCeti.qInt ℂ δ k) := fun k hk ↦
  (hq k (Finset.mem_Icc.mp hk).left (Finset.mem_Icc.mp hk).right).isUnit

/-- `jwq δ m` is idempotent when `[1], ..., [m]` are nonzero (transported from TauCeti). -/
theorem jwq_idem (hδ : P.comp P.cup P.cap = δ • P.id 0) {m : ℕ}
    (hq : ∀ k, 1 ≤ k → k ≤ m → TauCeti.qInt ℂ δ k ≠ 0) :
    P.comp (P.jwq δ m) (P.jwq δ m) = P.jwq δ m := by
  have h := congrArg (fun x ↦ (tlMap hδ m x).val)
    (TauCeti.TemperleyLieb.isIdempotentElem_jonesWenzl (isUnit_qInt_of_ne_zero hq)).eq
  simp only [map_mul, EndPA.val_mul] at h
  rw [P.jwq_eq_tlMap hδ]
  exact h

/-- `jwq δ m` kills every generator `e_i` on the right (transported from TauCeti). -/
theorem jwq_comp_eAt (hδ : P.comp P.cup P.cap = δ • P.id 0) {m i : ℕ}
    (hq : ∀ k, 1 ≤ k → k ≤ m → TauCeti.qInt ℂ δ k ≠ 0) (hi : i + 1 < m) :
    P.comp (P.jwq δ m) (P.eAt m i hi) = 0 := by
  have h := congrArg (fun x ↦ (tlMap hδ m x).val)
    (TauCeti.TemperleyLieb.jonesWenzl_mul_e (isUnit_qInt_of_ne_zero hq) ⟨i, by omega⟩)
  simp only [map_mul, map_zero, EndPA.val_mul, EndPA.val_zero, tlMap_e] at h
  rw [P.jwq_eq_tlMap hδ]
  exact h

/-- `jwq δ m` kills every generator `e_i` on the left (transported from TauCeti). -/
theorem eAt_comp_jwq (hδ : P.comp P.cup P.cap = δ • P.id 0) {m i : ℕ}
    (hq : ∀ k, 1 ≤ k → k ≤ m → TauCeti.qInt ℂ δ k ≠ 0) (hi : i + 1 < m) :
    P.comp (P.eAt m i hi) (P.jwq δ m) = 0 := by
  have h := congrArg (fun x ↦ (tlMap hδ m x).val)
    (TauCeti.TemperleyLieb.e_mul_jonesWenzl (isUnit_qInt_of_ne_zero hq) ⟨i, by omega⟩)
  simp only [map_mul, map_zero, EndPA.val_mul, EndPA.val_zero, tlMap_e] at h
  rw [P.jwq_eq_tlMap hδ]
  exact h

private lemma ne_zero_of_qInt {m : ℕ} (hq : ∀ k, 1 ≤ k → k ≤ m → TauCeti.qInt ℂ δ k ≠ 0)
    (hm : 2 ≤ m) : δ ≠ 0 := by
  have h := hq 2 (by omega) hm
  rwa [TauCeti.qInt_two] at h

/-- `jwq δ m` kills every cap on top: `f ; cap_i = δ⁻¹ f ; e_i ; cap_i = 0`. -/
theorem jwq_comp_atPos_cap (hδ : P.comp P.cup P.cap = δ • P.id 0) {m i : ℕ}
    (hq : ∀ k, 1 ≤ k → k ≤ m → TauCeti.qInt ℂ δ k ≠ 0) (hi : i + 1 < m) :
    P.comp (P.jwq δ m) (P.atPos i P.cap (m - i - 2) (by omega)
      (by omega : i + 0 + (m - i - 2) = m - 2)) = 0 := by
  have hδ0 := ne_zero_of_qInt hq (by omega)
  have hkey : P.comp (P.eAt m i hi) (P.atPos i P.cap (m - i - 2) (by omega)
      (by omega : i + 0 + (m - i - 2) = m - 2)) =
      δ • P.atPos i P.cap (m - i - 2) (by omega) (by omega : i + 0 + (m - i - 2) = m - 2) := by
    rw [P.eAt_eq_comp_cap_cup, P.comp_assoc, P.atPos_comp, hδ, P.atPos_smul, P.atPos_id,
      P.comp_smul_right, P.comp_id]
  have h : P.comp (P.jwq δ m) (P.atPos i P.cap (m - i - 2) (by omega)
      (by omega : i + 0 + (m - i - 2) = m - 2)) =
      δ⁻¹ • P.comp (P.comp (P.jwq δ m) (P.eAt m i hi))
        (P.atPos i P.cap (m - i - 2) (by omega) (by omega : i + 0 + (m - i - 2) = m - 2)) := by
    rw [P.comp_assoc, hkey, P.comp_smul_right, smul_smul, inv_mul_cancel₀ hδ0, one_smul]
  rw [h, P.jwq_comp_eAt hδ hq hi, P.comp_zero_left, smul_zero]

/-- `jwq δ m` kills every cup on the bottom. -/
theorem atPos_cup_comp_jwq (hδ : P.comp P.cup P.cap = δ • P.id 0) {m i : ℕ}
    (hq : ∀ k, 1 ≤ k → k ≤ m → TauCeti.qInt ℂ δ k ≠ 0) (hi : i + 1 < m) :
    P.comp (P.atPos i P.cup (m - i - 2) (by omega : i + 0 + (m - i - 2) = m - 2) (by omega))
      (P.jwq δ m) = 0 := by
  have hδ0 := ne_zero_of_qInt hq (by omega)
  have hkey : P.comp (P.atPos i P.cup (m - i - 2) (by omega : i + 0 + (m - i - 2) = m - 2)
      (by omega)) (P.eAt m i hi) =
      δ • P.atPos i P.cup (m - i - 2) (by omega : i + 0 + (m - i - 2) = m - 2) (by omega) := by
    rw [P.eAt_eq_comp_cap_cup, ← P.comp_assoc, P.atPos_comp, hδ, P.atPos_smul, P.atPos_id,
      P.comp_smul_left, P.id_comp]
  have h : P.comp (P.atPos i P.cup (m - i - 2) (by omega : i + 0 + (m - i - 2) = m - 2)
      (by omega)) (P.jwq δ m) =
      δ⁻¹ • P.comp (P.atPos i P.cup (m - i - 2) (by omega : i + 0 + (m - i - 2) = m - 2)
        (by omega)) (P.comp (P.eAt m i hi) (P.jwq δ m)) := by
    rw [← P.comp_assoc, hkey, P.comp_smul_left, smul_smul, inv_mul_cancel₀ hδ0, one_smul]
  rw [h, P.eAt_comp_jwq hδ hq hi, P.comp_zero_right, smul_zero]

/-- One-strand right partial trace: `ptr (f_{k+1}) = ([k+2]/[k+1]) f_k`. -/
theorem rightPartialTrace_jwq (hδ : P.comp P.cup P.cap = δ • P.id 0) {k : ℕ}
    (hq : ∀ j, 1 ≤ j → j ≤ k + 1 → TauCeti.qInt ℂ δ j ≠ 0) :
    P.rightPartialTrace k k 1 (P.jwq δ (k + 1)) =
      (TauCeti.qInt ℂ δ (k + 2) * Ring.inverse (TauCeti.qInt ℂ δ (k + 1))) • P.jwq δ k := by
  cases k with
  | zero =>
    have h1 : P.id 1 = P.atPos 0 (P.id 0) 1 (by omega) (by omega) :=
      (P.atPos_id 0 0 1 1 rfl rfl).symm
    rw [jwq_one, jwq_zero, h1, P.rightPartialTrace_atPos_one hδ, TauCeti.qInt_one,
      TauCeti.qInt_two, Ring.inverse_one, mul_one]
  | succ m =>
    have h_idem := P.jwq_idem hδ (m := m + 1) fun j h1 h2 ↦ hq j h1 (by omega)
    have hu : IsUnit (TauCeti.qInt ℂ δ (m + 2)) := (hq (m + 2) (by omega) le_rfl).isUnit
    rw [jwq_succ_succ, P.rightPartialTrace_sub, P.rightPartialTrace_smul,
      P.rightPartialTrace_atPos_one hδ,
      P.rightPartialTrace_comp_eAt_last m (P.jwq δ (m + 1)) (P.jwq δ (m + 1)), h_idem,
      ← sub_smul, TauCeti.qInt_add_two_mul_inverse δ (m + 1) hu]

/-- `r`-fold right partial trace: `ptr^r (f_{a+r}) = ([a+r+1]/[a+1]) f_a`. -/
theorem nestedPartialTrace_jwq (P : UnshadedPlanarAlgebra) (hδ : P.comp P.cup P.cap = δ • P.id 0)
    (a : ℕ) :
    ∀ (r : ℕ), TauCeti.qInt ℂ δ (a + 1) ≠ 0 →
      (∀ j, 1 ≤ j → j ≤ a + r → TauCeti.qInt ℂ δ j ≠ 0) →
      P.rightPartialTrace a a r (P.jwq δ (a + r)) =
        (TauCeti.qInt ℂ δ (a + r + 1) * Ring.inverse (TauCeti.qInt ℂ δ (a + 1))) • P.jwq δ a
  | 0, ha, _ => by
    rw [P.rightPartialTrace_zero, P.castHom_jwq δ (Nat.add_zero a), Nat.add_zero,
      Ring.inverse_eq_inv', mul_inv_cancel₀ ha, one_smul]
  | 1, _, hq => P.rightPartialTrace_jwq hδ hq
  | r + 2, ha, hq => by
    have ha2 : TauCeti.qInt ℂ δ (a + 2) ≠ 0 := hq (a + 2) (by omega) (by omega)
    rw [P.rightPartialTrace_succ, P.castHom_jwq δ (by omega : a + (r + 2) = a + 1 + (r + 1)),
      P.nestedPartialTrace_jwq hδ (a + 1) (r + 1) ha2 (fun j h1 h2 ↦ hq j h1 (by omega)),
      P.rightPartialTrace_smul, P.rightPartialTrace_jwq hδ (fun j h1 h2 ↦ hq j h1 (by omega)),
      smul_smul]
    congr 1
    simp only [Ring.inverse_eq_inv', show a + 1 + 1 = a + 2 by omega,
      -- reassociate the strand counts so the `jwq_succ_succ` shapes match
      show a + 1 + (r + 1) + 1 = a + (r + 2) + 1 by omega]
    field_simp

/-- Trace: `tr (f_m) = [m + 1]`. -/
theorem rightTrace_jwq (hδ : P.comp P.cup P.cap = δ • P.id 0) {m : ℕ}
    (hq : ∀ j, 1 ≤ j → j ≤ m → TauCeti.qInt ℂ δ j ≠ 0) :
    P.rightTrace (P.jwq δ m) = TauCeti.qInt ℂ δ (m + 1) • P.id 0 := by
  rw [P.rightTrace_eq_rightPartialTrace, P.castHom_jwq δ (Nat.zero_add m).symm,
    P.nestedPartialTrace_jwq hδ 0 m (by simp) (by simpa using hq), jwq_zero, Nat.zero_add,
    TauCeti.qInt_one, Ring.inverse_one, mul_one]

/-- For a real loop value, `jwq δ m` is self-adjoint in any star planar algebra. -/
theorem adj_jwq [StarPlanarAlgebra P] (hreal : starRingEnd ℂ δ = δ) :
    ∀ m : ℕ, StarPlanarAlgebra.adj (P.jwq δ m) = P.jwq δ m
  | 0 => StarPlanarAlgebra.adj_id 0
  | 1 => StarPlanarAlgebra.adj_id 1
  | m + 2 => by
    have hadj_e : StarPlanarAlgebra.adj (P.eAt (m + 2) m (by omega)) =
        P.eAt (m + 2) m (by omega) := by
      unfold eAt
      rw [StarPlanarAlgebra.adj_atPos, StarPlanarAlgebra.adj_comp, StarPlanarAlgebra.adj_cup,
        StarPlanarAlgebra.adj_cap]
    have hconj : starRingEnd ℂ (TauCeti.qInt ℂ δ (m + 1) *
        Ring.inverse (TauCeti.qInt ℂ δ (m + 2))) =
        TauCeti.qInt ℂ δ (m + 1) * Ring.inverse (TauCeti.qInt ℂ δ (m + 2)) := by
      rw [map_mul, Ring.inverse_eq_inv', map_inv₀, RingHom.map_qInt, RingHom.map_qInt, hreal]
    rw [P.jwq_succ_succ, StarPlanarAlgebra.adj_sub, StarPlanarAlgebra.adj_smul, hconj,
      StarPlanarAlgebra.adj_comp, StarPlanarAlgebra.adj_comp, StarPlanarAlgebra.adj_atPos,
      hadj_e, adj_jwq hreal (m + 1), P.comp_assoc]

end JonesWenzlProperties

/-! ### Jones-Wenzl Projections at `q = e^{i π / (4n - 2)}` -/

/-- The `m`-th Jones-Wenzl idempotent `f^{(m)}` in `P.Hom m m` at `q = e^{i π / (4n - 2)}`:
`jwq` at the loop value `d2nDelta n`, the image of TauCeti's `jonesWenzl (d2nDelta n) m`. -/
noncomputable def jwPA (P : UnshadedPlanarAlgebra) (n m : ℕ) : P.Hom m m :=
  P.jwq (d2nDelta n) m

lemma jwPA_def (n m : ℕ) : P.jwPA n m = P.jwq (d2nDelta n) m := by rfl

@[simp] lemma jwPA_zero (n : ℕ) : P.jwPA n 0 = P.id 0 := by rfl
@[simp] lemma jwPA_one (n : ℕ) : P.jwPA n 1 = P.id 1 := by rfl

lemma jwPA_succ_succ (n m : ℕ) :
    P.jwPA n (m + 2) =
      P.atPos 0 (P.jwPA n (m + 1)) 1 (by omega) (by omega) -
        (qNum n (m + 1) * Ring.inverse (qNum n (m + 2))) •
          P.comp (P.atPos 0 (P.jwPA n (m + 1)) 1 (by omega) (by omega))
            (P.comp (P.eAt (m + 2) m (by omega))
              (P.atPos 0 (P.jwPA n (m + 1)) 1 (by omega) (by omega))) := by
  rw [jwPA_def, jwPA_def, jwq_succ_succ, qNum_def, qNum_def]

/-- `jwPA n m` is the image of TauCeti's `jonesWenzl (d2nDelta n) m`. -/
theorem jwPA_eq_tlMap {n : ℕ} (hδ : P.comp P.cup P.cap = d2nDelta n • P.id 0) (m : ℕ) :
    P.jwPA n m = (tlMap hδ m (TauCeti.TemperleyLieb.jonesWenzl (d2nDelta n) m)).val :=
  P.jwq_eq_tlMap hδ m

lemma PAHom.map_jwPA {P Q : UnshadedPlanarAlgebra} (φ : PAHom P Q) (n m : ℕ) :
    φ.toFun (P.jwPA n m) = Q.jwPA n m :=
  φ.map_jwq _ m

lemma castHom_jwPA (n : ℕ) {a b : ℕ} (h : a = b) :
    P.castHom h h (P.jwPA n a) = P.jwPA n b :=
  P.castHom_jwq _ h

private lemma qInt_d2nDelta_ne_zero {n m : ℕ} (hm : m ≤ 4 * n - 3) :
    ∀ k, 1 ≤ k → k ≤ m → TauCeti.qInt ℂ (d2nDelta n) k ≠ 0 := fun k h1 h2 ↦ by
  rw [← qNum_def]; exact qNum_ne_zero h1 (by omega)

/-- `jwPA n m` is idempotent for `m ≤ 4n - 3`. -/
theorem jwPA_idem {n : ℕ} (hδ : P.comp P.cup P.cap = d2nDelta n • P.id 0)
    {m : ℕ} (hm : m ≤ 4 * n - 3) :
    P.comp (P.jwPA n m) (P.jwPA n m) = P.jwPA n m :=
  P.jwq_idem hδ (qInt_d2nDelta_ne_zero hm)

/-- `jwPA n m` kills any cap on top for `m ≤ 4n - 3`. -/
theorem jwPA_comp_atPos_cap {n : ℕ} (hδ : P.comp P.cup P.cap = d2nDelta n • P.id 0)
    {m i : ℕ} (hm : m ≤ 4 * n - 3) (hi : i + 1 < m) :
    P.comp (P.jwPA n m) (P.atPos i P.cap (m - i - 2) (by omega)
      (by omega : i + 0 + (m - i - 2) = m - 2)) = 0 :=
  P.jwq_comp_atPos_cap hδ (qInt_d2nDelta_ne_zero hm) hi

/-- `jwPA n m` kills any cup on bottom for `m ≤ 4n - 3`. -/
theorem atPos_cup_comp_jwPA {n : ℕ} (hδ : P.comp P.cup P.cap = d2nDelta n • P.id 0)
    {m i : ℕ} (hm : m ≤ 4 * n - 3) (hi : i + 1 < m) :
    P.comp (P.atPos i P.cup (m - i - 2) (by omega : i + 0 + (m - i - 2) = m - 2) (by omega))
      (P.jwPA n m) = 0 :=
  P.atPos_cup_comp_jwq hδ (qInt_d2nDelta_ne_zero hm) hi

/-- `jwPA n m` kills every Temperley-Lieb generator `e_i` on the right. -/
theorem jwPA_comp_eAt {n : ℕ} (hδ : P.comp P.cup P.cap = d2nDelta n • P.id 0)
    {m i : ℕ} (hm : m ≤ 4 * n - 3) (hi : i + 1 < m) :
    P.comp (P.jwPA n m) (P.eAt m i hi) = 0 :=
  P.jwq_comp_eAt hδ (qInt_d2nDelta_ne_zero hm) hi

/-- `jwPA n m` kills every Temperley-Lieb generator `e_i` on the left. -/
theorem eAt_comp_jwPA {n : ℕ} (hδ : P.comp P.cup P.cap = d2nDelta n • P.id 0)
    {m i : ℕ} (hm : m ≤ 4 * n - 3) (hi : i + 1 < m) :
    P.comp (P.eAt m i hi) (P.jwPA n m) = 0 :=
  P.eAt_comp_jwq hδ (qInt_d2nDelta_ne_zero hm) hi

/-- One-strand right partial trace of `jwPA n (k + 1)` (`eq:PartialTraceRelation`). -/
theorem rightPartialTrace_jwPA {n : ℕ}
    (hδ : P.comp P.cup P.cap = d2nDelta n • P.id 0)
    {k : ℕ} (hk : k + 1 ≤ 4 * n - 3) :
    P.rightPartialTrace k k 1 (P.jwPA n (k + 1)) =
      (qNum n (k + 2) * Ring.inverse (qNum n (k + 1))) • P.jwPA n k := by
  simpa only [jwPA_def, qNum_def] using P.rightPartialTrace_jwq hδ (qInt_d2nDelta_ne_zero hk)

/-- `r`-fold right partial trace of `jwPA n (a + r)` is `([a + r + 1]_q / [a + 1]_q) • jwPA n a`
whenever `a ≤ 4n - 4` and `a + r ≤ 4n - 3`. -/
theorem nestedPartialTrace_jwPA (P : UnshadedPlanarAlgebra) {n : ℕ} (hn : 2 ≤ n)
    (hδ : P.comp P.cup P.cap = d2nDelta n • P.id 0) (a r : ℕ) (ha : a ≤ 4 * n - 4)
    (har : a + r ≤ 4 * n - 3) :
    P.rightPartialTrace a a r (P.jwPA n (a + r)) =
      (qNum n (a + r + 1) * Ring.inverse (qNum n (a + 1))) • P.jwPA n a := by
  simpa only [jwPA_def, qNum_def] using P.nestedPartialTrace_jwq hδ a r
    (qInt_d2nDelta_ne_zero (m := a + 1) (by omega) (a + 1) (by omega) le_rfl)
    (qInt_d2nDelta_ne_zero har)

/-- Trace of `jwPA n m` is `[m + 1]_q • id 0`. -/
theorem rightTrace_jwPA {n : ℕ}
    (hδ : P.comp P.cup P.cap = d2nDelta n • P.id 0)
    {m : ℕ} (hm : m ≤ 4 * n - 3) :
    P.rightTrace (P.jwPA n m) = qNum n (m + 1) • P.id 0 := by
  simpa only [jwPA_def, qNum_def] using P.rightTrace_jwq hδ (qInt_d2nDelta_ne_zero hm)

/-- In any `StarPlanarAlgebra`, `jwPA n m` is self-adjoint (the loop value is real). -/
theorem adj_jwPA (P : UnshadedPlanarAlgebra) [StarPlanarAlgebra P] (n m : ℕ) :
    StarPlanarAlgebra.adj (P.jwPA n m) = P.jwPA n m :=
  P.adj_jwq (by rw [← qNum_two, qNum_eq_ofReal, Complex.conj_ofReal]) m

/-! ### Kauffman Bracket Crossings and Reidemeister Moves -/

/-- Over-crossing in `P.Hom 2 2` (bottom-left to top-right over bottom-right to top-left):
`A • id 2 + A⁻¹ • (cap ∘ cup)`, matching `ResolvedCrossing.tex` for `A = i q^{1/2}`. -/
noncomputable def overCrossing (A : ℂ) : P.Hom 2 2 :=
  A • P.id 2 + A⁻¹ • P.comp P.cap P.cup

/-- Under-crossing in `P.Hom 2 2` (inverse of `overCrossing A`):
`A⁻¹ • id 2 + A • (cap ∘ cup)`. -/
noncomputable def underCrossing (A : ℂ) : P.Hom 2 2 :=
  A⁻¹ • P.id 2 + A • P.comp P.cap P.cup

/-- Reidemeister II: `overCrossing A ∘ underCrossing A = id 2` when `δ = -(A^2 + A^{-2})`. -/
lemma overCrossing_comp_underCrossing {A : ℂ} (hA : A ≠ 0)
    (hδ : P.comp P.cup P.cap = (-(A ^ 2 + A⁻¹ ^ 2)) • P.id 0) :
    P.comp (P.overCrossing A) (P.underCrossing A) = P.id 2 := by
  unfold overCrossing underCrossing
  rw [P.comp_add_left, P.comp_add_right, P.comp_add_right,
    P.comp_smul_left, P.comp_smul_right, P.comp_smul_left, P.comp_smul_right,
    P.comp_smul_left, P.comp_smul_right, P.comp_smul_left, P.comp_smul_right,
    P.id_comp, P.id_comp, P.comp_id]
  have he2 : P.comp (P.comp P.cap P.cup) (P.comp P.cap P.cup) =
      (-(A ^ 2 + A⁻¹ ^ 2)) • P.comp P.cap P.cup := by
    rw [P.comp_assoc, ← P.comp_assoc P.cup P.cap P.cup, hδ, P.comp_smul_left, P.id_comp,
      P.comp_smul_right]
  rw [he2, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  have h1 : A * A⁻¹ = 1 := mul_inv_cancel₀ hA
  have h2 : A * A + (A⁻¹ * A⁻¹ + A⁻¹ * A * -(A ^ 2 + A⁻¹ ^ 2)) = 0 := by
    rw [inv_mul_cancel₀ hA]; ring
  rw [h1, one_smul, add_assoc, ← add_smul, ← add_smul, h2, zero_smul, add_zero]

/-- Reidemeister II (reversed order): `underCrossing A ∘ overCrossing A = id 2`. -/
lemma underCrossing_comp_overCrossing {A : ℂ} (hA : A ≠ 0)
    (hδ : P.comp P.cup P.cap = (-(A ^ 2 + A⁻¹ ^ 2)) • P.id 0) :
    P.comp (P.underCrossing A) (P.overCrossing A) = P.id 2 := by
  have h := P.overCrossing_comp_underCrossing (inv_ne_zero hA)
    (by simpa only [inv_inv, add_comm] using hδ)
  simpa only [overCrossing, underCrossing, inv_inv] using h

/-- Reidemeister I (positive kink): right partial trace of `overCrossing A` is `(-A^3) • id 1`. -/
lemma rightPartialTrace_overCrossing {A : ℂ} (hA : A ≠ 0)
    (hδ : P.comp P.cup P.cap = (-(A ^ 2 + A⁻¹ ^ 2)) • P.id 0) :
    P.rightPartialTrace 1 1 1 (P.overCrossing A) = (-A ^ 3) • P.id 1 := by
  rw [P.rightPartialTrace_def]; unfold overCrossing
  rw [P.nestedCup_one, P.nestedCap_one, P.atPos_add, P.atPos_smul, P.atPos_smul, P.atPos_id,
    P.comp_add_left, P.comp_add_right, P.comp_smul_left, P.comp_smul_right,
    P.comp_smul_left, P.comp_smul_right, P.id_comp,
    P.atPos_cup_cap hδ 1 0 1 rfl,
    ← P.atPos_comp 0 P.cap P.cup 1 (by omega) (by omega : 0 + 0 + 1 = 1) (by omega),
    ← P.comp_assoc (P.atPos 1 P.cup 0 _ _), ← P.comp_assoc (P.atPos 1 P.cup 0 _ _),
    P.atPos_zig_right 0 0 1 rfl, P.id_comp, P.atPos_zig_left 0 0 1 rfl, smul_smul, ← add_smul]
  congr 1; field_simp; ring

/-- Reidemeister I (negative kink): right partial trace of `underCrossing A` is
`(-A^{-3}) • id 1`. -/
lemma rightPartialTrace_underCrossing {A : ℂ} (hA : A ≠ 0)
    (hδ : P.comp P.cup P.cap = (-(A ^ 2 + A⁻¹ ^ 2)) • P.id 0) :
    P.rightPartialTrace 1 1 1 (P.underCrossing A) = (-A⁻¹ ^ 3) • P.id 1 := by
  have h := P.rightPartialTrace_overCrossing (inv_ne_zero hA)
    (by simpa only [inv_inv, add_comm] using hδ)
  simpa only [overCrossing, underCrossing, inv_inv] using h

/-- Pass 1 strand from bottom-left over `k` strands to top-right (`1 + k → k + 1`). -/
noncomputable def passOverRight (P : UnshadedPlanarAlgebra) (A : ℂ) :
    ∀ k : ℕ, P.Hom (1 + k) (k + 1)
  | 0 => P.id 1
  | k + 1 =>
    P.comp (P.atPos 0 (P.passOverRight A k) 1 (by omega) (by omega : 0 + (k + 1) + 1 = k + 2))
      (P.atPos k (P.overCrossing A) 0 (by omega) (by omega))

/-- Pass 1 strand from bottom-left under `k` strands to top-right (`1 + k → k + 1`). -/
noncomputable def passUnderRight (P : UnshadedPlanarAlgebra) (A : ℂ) :
    ∀ k : ℕ, P.Hom (1 + k) (k + 1)
  | 0 => P.id 1
  | k + 1 =>
    P.comp (P.atPos 0 (P.passUnderRight A k) 1 (by omega) (by omega : 0 + (k + 1) + 1 = k + 2))
      (P.atPos k (P.underCrossing A) 0 (by omega) (by omega))

/-- The inverse of `passOverRight A k` (`k + 1 → 1 + k`): one strand from bottom-right to
top-left, passing *over* the `k` strands (the inverse of a crossing keeps the same strand on
top). -/
noncomputable def passOverRightInv (P : UnshadedPlanarAlgebra) (A : ℂ) :
    ∀ k : ℕ, P.Hom (k + 1) (1 + k)
  | 0 => P.id 1
  | k + 1 =>
    P.comp (P.atPos k (P.underCrossing A) 0 (by omega) (by omega : k + 2 + 0 = k + 2))
      (P.atPos 0 (P.passOverRightInv A k) 1 (by omega) (by omega))

lemma passOverRightInv_zero (P : UnshadedPlanarAlgebra) (A : ℂ) :
    P.passOverRightInv A 0 = P.id 1 := by rfl

lemma passOverRightInv_succ (P : UnshadedPlanarAlgebra) (A : ℂ) (k : ℕ) :
    P.passOverRightInv A (k + 1) =
      P.comp (P.atPos k (P.underCrossing A) 0 (by omega) (by omega : k + 2 + 0 = k + 2))
        (P.atPos 0 (P.passOverRightInv A k) 1 (by omega) (by omega)) := by rfl

/-- The inverse of `passUnderRight A k` (`k + 1 → 1 + k`): one strand from bottom-right to
top-left, passing *under* the `k` strands. -/
noncomputable def passUnderRightInv (P : UnshadedPlanarAlgebra) (A : ℂ) :
    ∀ k : ℕ, P.Hom (k + 1) (1 + k)
  | 0 => P.id 1
  | k + 1 =>
    P.comp (P.atPos k (P.overCrossing A) 0 (by omega) (by omega : k + 2 + 0 = k + 2))
      (P.atPos 0 (P.passUnderRightInv A k) 1 (by omega) (by omega))

/-- `passOverRight A k ∘ passOverRightInv A k = id (1 + k)`. -/
lemma passOverRight_comp_passOverRightInv (P : UnshadedPlanarAlgebra) {A : ℂ} (hA : A ≠ 0)
    (hδ : P.comp P.cup P.cap = (-(A ^ 2 + A⁻¹ ^ 2)) • P.id 0) :
    ∀ k : ℕ, P.comp (P.passOverRight A k) (P.passOverRightInv A k) = P.id (1 + k)
  | 0 => P.id_comp (P.id 1)
  | k + 1 => by
    -- one step of the `passOverRight` and `passOverRightInv` recursions
    change P.comp (P.comp _ (P.atPos k (P.overCrossing A) 0 _ _))
      (P.comp (P.atPos k (P.underCrossing A) 0 _ _) _) = _
    rw [P.comp_assoc, ← P.comp_assoc (P.atPos k (P.overCrossing A) 0 _ _),
      P.atPos_comp, P.overCrossing_comp_underCrossing hA hδ, P.atPos_id, P.id_comp,
      P.atPos_comp, P.passOverRight_comp_passOverRightInv hA hδ k, P.atPos_id]

/-- `passUnderRight A k ∘ passUnderRightInv A k = id (1 + k)`. -/
lemma passUnderRight_comp_passUnderRightInv (P : UnshadedPlanarAlgebra) {A : ℂ} (hA : A ≠ 0)
    (hδ : P.comp P.cup P.cap = (-(A ^ 2 + A⁻¹ ^ 2)) • P.id 0) :
    ∀ k : ℕ, P.comp (P.passUnderRight A k) (P.passUnderRightInv A k) = P.id (1 + k)
  | 0 => P.id_comp (P.id 1)
  | k + 1 => by
    -- one step of the `passUnderRight` and `passUnderRightInv` recursions
    change P.comp (P.comp _ (P.atPos k (P.underCrossing A) 0 _ _))
      (P.comp (P.atPos k (P.overCrossing A) 0 _ _) _) = _
    rw [P.comp_assoc, ← P.comp_assoc (P.atPos k (P.underCrossing A) 0 _ _),
      P.atPos_comp, P.underCrossing_comp_overCrossing hA hδ, P.atPos_id, P.id_comp,
      P.atPos_comp, P.passUnderRight_comp_passUnderRightInv hA hδ k, P.atPos_id]

lemma overCrossing_def (A : ℂ) :
    P.overCrossing A = A • P.id 2 + A⁻¹ • P.comp P.cap P.cup := by rfl

lemma underCrossing_eq_overCrossing_inv (A : ℂ) :
    P.underCrossing A = P.overCrossing A⁻¹ := by
  simp [overCrossing, underCrossing]

lemma passOverRight_zero (A : ℂ) : P.passOverRight A 0 = P.id 1 := by rfl

lemma passOverRight_succ (A : ℂ) (k : ℕ) :
    P.passOverRight A (k + 1) =
      P.comp (P.atPos 0 (P.passOverRight A k) 1 (by omega) (by omega : 0 + (k + 1) + 1 = k + 2))
        (P.atPos k (P.overCrossing A) 0 (by omega) (by omega)) := by rfl

lemma passUnderRight_eq_passOverRight_inv (A : ℂ) :
    ∀ k : ℕ, P.passUnderRight A k = P.passOverRight A⁻¹ k
  | 0 => rfl
  | k + 1 => by
    -- one step of the `passUnderRight` recursion
    change P.comp (P.atPos 0 (P.passUnderRight A k) 1 _ _)
      (P.atPos k (P.underCrossing A) 0 _ _) = _
    rw [passUnderRight_eq_passOverRight_inv A k, P.underCrossing_eq_overCrossing_inv,
      P.passOverRight_succ]

lemma passUnderRightInv_eq_passOverRightInv_inv (A : ℂ) :
    ∀ k : ℕ, P.passUnderRightInv A k = P.passOverRightInv A⁻¹ k
  | 0 => rfl
  | k + 1 => by
    -- one step of the `passUnderRightInv` recursion
    change P.comp (P.atPos k (P.overCrossing A) 0 _ _)
      (P.atPos 0 (P.passUnderRightInv A k) 1 _ _) = _
    rw [passUnderRightInv_eq_passOverRightInv_inv A k,
      -- `overCrossing A` is `underCrossing A⁻¹` by definition
      show P.overCrossing A = P.underCrossing A⁻¹ by simp [overCrossing, underCrossing]]
    rfl

lemma rightMate_castHom {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (f : P.Hom a b) :
    P.rightMate (P.castHom ha hb f) = P.castHom hb ha (P.rightMate f) := by
  subst ha; subst hb; simp only [P.castHom_rfl]

/-- Left kink of `overCrossing A`: `cup` on `(0, 1)`, `overCrossing A` on `(1, 2)`, `cap` on
`(0, 1)` evaluates to `(-A^3) • id 1`. -/
lemma leftKink_overCrossing {A : ℂ} (hA : A ≠ 0)
    (hδ : P.comp P.cup P.cap = (-(A ^ 2 + A⁻¹ ^ 2)) • P.id 0) :
    P.comp (P.atPos 0 P.cup 1 (by omega) (by omega : 0 + 2 + 1 = 3))
      (P.comp (P.atPos 1 (P.overCrossing A) 0 (by omega) (by omega : 1 + 2 + 0 = 3))
        (P.atPos 0 P.cap 1 (by omega) (by omega))) =
      (-A ^ 3) • P.id 1 := by
  rw [P.overCrossing_def, P.atPos_add, P.atPos_smul, P.atPos_smul, P.atPos_id,
    P.comp_add_left, P.comp_add_right, P.comp_smul_left, P.comp_smul_right,
    P.comp_smul_left, P.comp_smul_right, P.id_comp,
    P.atPos_cup_cap hδ 0 1 1 rfl,
    ← P.atPos_comp 1 P.cap P.cup 0 (by omega : 1 + 2 + 0 = 3)
      (by omega : 1 + 0 + 0 = 1) (by omega : 1 + 2 + 0 = 3),
    ← P.comp_assoc (P.atPos 0 P.cup 1 _ _), ← P.comp_assoc (P.atPos 0 P.cup 1 _ _),
    P.atPos_zig_left 0 0 1 rfl, P.id_comp, P.atPos_zig_right 0 0 1 rfl,
    smul_smul, ← add_smul]
  congr 1; field_simp; ring

/-- Reidemeister II cap-slide under `overCrossing A`: capping two strands after a strand crosses
over both equals capping them before the strand crosses. -/
lemma overCrossing_two_comp_cap {A : ℂ} (hA : A ≠ 0)
    (hδ : P.comp P.cup P.cap = (-(A ^ 2 + A⁻¹ ^ 2)) • P.id 0) :
    P.comp (P.atPos 0 (P.overCrossing A) 1 (by omega : 0 + 2 + 1 = 3) (by omega : 0 + 2 + 1 = 3))
      (P.comp (P.atPos 1 (P.overCrossing A) 0 (by omega) (by omega : 1 + 2 + 0 = 3))
        (P.atPos 0 P.cap 1 (by omega) (by omega : 0 + 0 + 1 = 1))) =
      P.atPos 1 P.cap 0 (by omega) (by omega) := by
  rw [P.overCrossing_def, P.atPos_add, P.atPos_add, P.atPos_smul, P.atPos_smul,
    P.atPos_smul, P.atPos_smul, P.atPos_id, P.atPos_id]
  simp only [P.comp_add_left, P.comp_add_right, P.comp_smul_left, P.comp_smul_right,
    P.id_comp, smul_smul]
  have ht2 : P.comp (P.atPos 1 (P.comp P.cap P.cup) 0 (by omega : 1 + 2 + 0 = 3)
        (by omega : 1 + 2 + 0 = 3))
      (P.atPos 0 P.cap 1 (by omega) (by omega : 0 + 0 + 1 = 1)) =
      P.atPos 1 P.cap 0 (by omega) (by omega) := by
    rw [← P.atPos_comp 1 P.cap P.cup 0 (by omega : 1 + 2 + 0 = 3)
        (by omega : 1 + 0 + 0 = 1) (by omega : 1 + 2 + 0 = 3),
      P.comp_assoc, P.atPos_zig_right 0 0 1 rfl, P.comp_id]
  have ht3 : P.comp (P.atPos 0 (P.comp P.cap P.cup) 1 (by omega : 0 + 2 + 1 = 3)
        (by omega : 0 + 2 + 1 = 3))
      (P.atPos 0 P.cap 1 (by omega) (by omega : 0 + 0 + 1 = 1)) =
      (-(A ^ 2 + A⁻¹ ^ 2)) • P.atPos 0 P.cap 1 (by omega) (by omega) := by
    rw [← P.atPos_comp 0 P.cap P.cup 1 (by omega : 0 + 2 + 1 = 3)
        (by omega : 0 + 0 + 1 = 1) (by omega : 0 + 2 + 1 = 3),
      P.comp_assoc, P.atPos_cup_cap hδ 0 1 1 rfl, P.comp_smul_right, P.comp_id]
  have ht4 : P.comp (P.atPos 0 (P.comp P.cap P.cup) 1 (by omega : 0 + 2 + 1 = 3)
        (by omega : 0 + 2 + 1 = 3))
      (P.comp (P.atPos 1 (P.comp P.cap P.cup) 0 (by omega) (by omega : 1 + 2 + 0 = 3))
        (P.atPos 0 P.cap 1 (by omega) (by omega : 0 + 0 + 1 = 1))) =
      P.atPos 0 P.cap 1 (by omega) (by omega) := by
    rw [ht2, ← P.atPos_comp 0 P.cap P.cup 1 (by omega : 0 + 2 + 1 = 3)
        (by omega : 0 + 0 + 1 = 1) (by omega : 0 + 2 + 1 = 3),
      P.comp_assoc, P.atPos_zig_left 0 0 1 rfl, P.comp_id]
  rw [ht4, ht2, ht3, smul_smul]
  have hc0 : A * A + (A⁻¹ * A * -(A ^ 2 + A⁻¹ ^ 2) + A⁻¹ * A⁻¹) = 0 := by
    rw [inv_mul_cancel₀ hA]; ring
  have hc1 : A * A⁻¹ = 1 := mul_inv_cancel₀ hA
  rw [hc1, one_smul]
  calc
    (A * A) • P.atPos 0 P.cap 1 (by omega) (by omega) +
        P.atPos 1 P.cap 0 (by omega) (by omega) +
        ((A⁻¹ * A * -(A ^ 2 + A⁻¹ ^ 2)) • P.atPos 0 P.cap 1 (by omega) (by omega) +
          (A⁻¹ * A⁻¹) • P.atPos 0 P.cap 1 (by omega) (by omega))
        = (A * A + (A⁻¹ * A * -(A ^ 2 + A⁻¹ ^ 2) + A⁻¹ * A⁻¹)) •
            P.atPos 0 P.cap 1 (by omega) (by omega) +
          P.atPos 1 P.cap 0 (by omega) (by omega) := by module
    _ = P.atPos 1 P.cap 0 (by omega) (by omega) := by rw [hc0, zero_smul, zero_add]

/-- Splitting `passOverRight A (k + 1)` at the leftmost crossing. -/
lemma passOverRight_succ_left (A : ℂ) :
    ∀ k : ℕ, P.passOverRight A (k + 1) =
      P.comp (P.atPos 0 (P.overCrossing A) k (by omega) (by omega : 0 + 2 + k = 1 + (1 + k)))
        (P.atPos 1 (P.passOverRight A k) 0 (by omega) (by omega))
  | 0 => by
    rw [P.passOverRight_succ, P.passOverRight_zero, P.atPos_id, P.id_comp, P.atPos_id,
      P.comp_id, P.atPos_zero_zero]
  | k + 1 => by
    rw [P.passOverRight_succ A (k + 1)]
    nth_rw 1 [passOverRight_succ_left A k]
    rw [← P.atPos_comp 0 _ _ 1 (by omega)
        (by omega : 0 + (1 + (1 + k)) + 1 = 1 + (1 + k) + 1) (by omega),
      P.atPos_atPos, P.atPos_atPos, P.comp_assoc, P.passOverRight_succ A k,
      ← P.atPos_comp 1 _ _ 0 (by omega) (by omega : 1 + (k + 2) + 0 = k + 3) (by omega),
      P.atPos_atPos, P.atPos_atPos,
      P.atPos_congr_lr (by omega : 0 + 1 = 1 + 0) (by omega : 0 + 1 = 1 + 0),
      P.atPos_congr_lr (by omega : 1 + k = k + 1) (by omega : 0 + 0 = 0)]

/-- Splitting `passOverRight A (a + b)` into passing over `a` strands then `b` strands. -/
lemma passOverRight_add (A : ℂ) (a : ℕ) :
    ∀ b : ℕ, P.passOverRight A (a + b) =
      P.comp (P.atPos 0 (P.passOverRight A a) b (by omega)
          (by omega : 0 + (a + 1) + b = a + (1 + b)))
        (P.atPos a (P.passOverRight A b) 0 (by omega) (by omega))
  | 0 => by
    rw [P.passOverRight_zero, P.atPos_id, P.comp_id, P.atPos_zero_zero]; rfl
  | b + 1 => by
    have hstep : P.passOverRight A (a + (b + 1)) =
        P.comp (P.atPos 0 (P.passOverRight A (a + b)) 1 (by omega)
            (by omega : 0 + (a + b + 1) + 1 = a + b + 2))
          (P.atPos (a + b) (P.overCrossing A) 0 (by omega) (by omega)) :=
      P.passOverRight_succ A (a + b)
    rw [hstep, passOverRight_add A a b,
      ← P.atPos_comp 0 _ _ 1 (by omega)
        (by omega : 0 + (a + (1 + b)) + 1 = a + (1 + b) + 1) (by omega),
      P.atPos_atPos, P.atPos_atPos, P.comp_assoc, P.passOverRight_succ A b,
      ← P.atPos_comp a _ _ 0 (by omega) (by omega : a + (b + 2) + 0 = a + b + 2) (by omega),
      P.atPos_atPos, P.atPos_atPos,
      P.atPos_congr_lr (by omega : 0 + a = a + 0) (by omega : 0 + 1 = 1 + 0),
      P.atPos_congr_lr (by omega : a + b = a + b) (by omega : 0 + 0 = 0)]

/-- If all cappings of `f : 0 → m` vanish, passing strand 0 over `r` strands multiplies by `A^r`. -/
lemma comp_passOverRight_of_capAt_eq_zero (A : ℂ) {m : ℕ} (f : P.Hom 0 m)
    (hcap : ∀ (j : ℕ) (hj : j + 2 ≤ m), P.capAt m j hj f = 0) :
    ∀ (r : ℕ) (hr : r + 1 ≤ m),
      P.comp f (P.atPos 0 (P.passOverRight A r) (m - (1 + r)) (by omega) (by omega)) =
        A ^ r • f
  | 0, _ => by
    rw [P.passOverRight_zero, P.atPos_id, P.comp_id, pow_zero, one_smul]
  | r + 1, hr => by
    rw [P.passOverRight_succ A r,
      ← P.atPos_comp 0 _ _ (m - (1 + (r + 1))) (by omega)
        (by omega : 0 + (r + 2) + (m - (1 + (r + 1))) = m) (by omega),
      P.atPos_atPos, P.atPos_atPos, ← P.comp_assoc,
      P.atPos_congr_lr rfl (by omega : 1 + (m - (1 + (r + 1))) = m - (1 + r)),
      comp_passOverRight_of_capAt_eq_zero A f hcap r (by omega),
      P.comp_smul_left, P.overCrossing_def, P.atPos_add, P.atPos_smul, P.atPos_smul,
      P.atPos_id, P.comp_add_right, P.comp_smul_right, P.comp_smul_right, P.comp_id,
      ← P.atPos_comp (0 + r) P.cap P.cup (0 + (m - (1 + (r + 1))))
        (by omega : 0 + r + 2 + (0 + (m - (1 + (r + 1)))) = m)
        (by omega : 0 + r + 0 + (0 + (m - (1 + (r + 1)))) = m - 2)
        (by omega : 0 + r + 2 + (0 + (m - (1 + (r + 1)))) = m),
      ← P.comp_assoc,
      P.atPos_congr_lr (by omega : 0 + r = r)
        (by omega : 0 + (m - (1 + (r + 1))) = m - r - 2)]
    have h0 : P.comp f (P.atPos r P.cap (m - r - 2) (by omega)
        (by omega : r + 0 + (m - r - 2) = m - 2)) = 0 := by
      have hc := hcap r (by omega)
      rwa [P.capAt_def] at hc
    rw [h0, P.comp_zero_left, smul_zero, add_zero, smul_smul, pow_succ, mul_comm]

/-- Capping adjacent strands `(j, j + 1)` after `passOverRight A k` (`j + 2 ≤ k`) slides the cap
before `passOverRight A (k - 2)` onto strands `(j + 1, j + 2)`. -/
lemma passOverRight_comp_cap {A : ℂ} (hA : A ≠ 0)
    (hδ : P.comp P.cup P.cap = (-(A ^ 2 + A⁻¹ ^ 2)) • P.id 0)
    {k j : ℕ} (hj : j + 2 ≤ k) :
    P.comp (P.passOverRight A k) (P.atPos j P.cap (k + 1 - j - 2) (by omega) (by omega)) =
      P.comp (P.atPos (j + 1) P.cap (k - j - 2) (by omega)
          (by omega : j + 1 + 0 + (k - j - 2) = 1 + (k - 2)))
        (P.passOverRight A (k - 2)) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = j + 2 + r := ⟨k - j - 2, by omega⟩
  have hsplit : P.passOverRight A (j + 2 + r) =
      P.comp (P.atPos 0 (P.passOverRight A j) (2 + r) (by omega)
          (by omega : 0 + (j + 1) + (2 + r) = j + (1 + (2 + r))))
        (P.comp (P.atPos j (P.passOverRight A 2) r (by omega)
            (by omega : j + (2 + 1) + r = (j + 2) + (1 + r)))
          (P.atPos (j + 2) (P.passOverRight A r) 0 (by omega) (by omega))) := by
    rw [P.passOverRight_add A (j + 2) r, P.passOverRight_add A j 2,
      ← P.atPos_comp 0 _ _ r (by omega)
        (by omega : 0 + (j + (1 + 2)) + r = j + (1 + (2 + r))) (by omega),
      P.atPos_atPos, P.atPos_atPos, P.comp_assoc,
      P.atPos_congr_lr rfl (by omega : 2 + r = 2 + r),
      P.atPos_congr_lr (by omega : 0 + j = j) (by omega : 0 + r = r)]
  rw [hsplit, P.comp_assoc, P.comp_assoc]
  have hcomm_r : P.comp (P.atPos (j + 2) (P.passOverRight A r) 0
        (by omega : j + 2 + (1 + r) + 0 = j + 2 + (1 + r))
        (by omega : j + 2 + (r + 1) + 0 = j + 2 + r + 1))
      (P.atPos j P.cap (j + 2 + r + 1 - j - 2) (by omega)
        (by omega : j + 0 + (j + 2 + r + 1 - j - 2) = j + 2 + r - 2 + 1)) =
      P.comp (P.atPos j P.cap (1 + r) (by omega) (by omega : j + 0 + (1 + r) = j + (1 + r)))
        (P.atPos j (P.passOverRight A r) 0 (by omega) (by omega)) := by
    have hc := P.atPos_comm j P.cap 0 (P.passOverRight A r) 0
      (by omega : j + 2 + (0 + (1 + r) + 0) = j + 2 + (1 + r))
      (by omega : j + 0 + (0 + (1 + r) + 0) = j + (1 + r))
      (by omega : j + 2 + 0 + (r + 1) + 0 = j + 2 + r + 1)
      (by omega : j + 0 + 0 + (r + 1) + 0 = j + 2 + r - 2 + 1)
    rw [P.atPos_congr_lr rfl (by omega : 0 + (1 + r) + 0 = 1 + r),
      P.atPos_congr_lr (by omega : j + 0 + 0 = j) rfl,
      P.atPos_congr_lr (by omega : j + 2 + 0 = j + 2) rfl,
      P.atPos_congr_lr rfl (by omega : 0 + (r + 1) + 0 = j + 2 + r + 1 - j - 2)] at hc
    exact hc.symm
  rw [hcomm_r, ← P.comp_assoc (P.atPos j (P.passOverRight A 2) r _ _)]
  have h2 : P.comp (P.passOverRight A 2) (P.atPos 0 P.cap 1 (by omega) (by omega : 0 + 0 + 1 = 1)) =
      P.atPos 1 P.cap 0 (by omega) (by omega) := by
    rw [P.passOverRight_succ A 1, P.passOverRight_succ A 0, P.passOverRight_zero,
      P.atPos_id, P.id_comp, P.atPos_zero_zero, P.comp_assoc]
    exact P.overCrossing_two_comp_cap hA hδ
  have hmid : P.comp (P.atPos j (P.passOverRight A 2) r
        (by omega : j + (1 + 2) + r = j + (1 + (2 + r)))
        (by omega : j + (2 + 1) + r = (j + 2) + (1 + r)))
      (P.atPos j P.cap (1 + r) (by omega) (by omega : j + 0 + (1 + r) = j + (1 + r))) =
      P.atPos (j + 1) P.cap r (by omega) (by omega) := by
    rw [show P.atPos j P.cap (1 + r) (by omega) (by omega : j + 0 + (1 + r) = j + (1 + r)) =
        P.atPos j (P.atPos 0 P.cap 1 (by omega : 0 + 2 + 1 = 3) (by omega : 0 + 0 + 1 = 1)) r
          (by omega) (by omega) from by
      rw [P.atPos_atPos, P.atPos_congr_lr (by omega : j + 0 = j) (by omega : 1 + r = 1 + r)],
      P.atPos_comp, h2, P.atPos_atPos,
      P.atPos_congr_lr (by omega : j + 1 = j + 1) (by omega : 0 + r = r)]
  rw [hmid, ← P.comp_assoc]
  have hcomm_l : P.comp (P.atPos 0 (P.passOverRight A j) (2 + r)
        (by omega : 0 + (1 + j) + (2 + r) = 1 + (j + 2 + r))
        (by omega : 0 + (j + 1) + (2 + r) = j + (1 + (2 + r))))
      (P.atPos (j + 1) P.cap r (by omega) (by omega : j + 1 + 0 + r = j + (1 + r))) =
      P.comp (P.atPos (j + 1) P.cap r (by omega) (by omega : j + 1 + 0 + r = 1 + (j + r)))
        (P.atPos 0 (P.passOverRight A j) r (by omega : 0 + (1 + j) + r = 1 + (j + r))
          (by omega : 0 + (j + 1) + r = j + (1 + r))) := by
    have hc := P.atPos_comm 0 (P.passOverRight A j) 0 P.cap r
      (by omega : 0 + (1 + j) + (0 + 2 + r) = 1 + (j + 2 + r))
      (by omega : 0 + (j + 1) + (0 + 2 + r) = j + (1 + (2 + r)))
      (by omega : 0 + (1 + j) + 0 + 0 + r = 1 + (j + r))
      (by omega : 0 + (j + 1) + 0 + 0 + r = j + (1 + r))
    rw [P.atPos_congr_lr rfl (by omega : 0 + 2 + r = 2 + r),
      P.atPos_congr_lr (by omega : 0 + (j + 1) + 0 = j + 1) rfl,
      P.atPos_congr_lr (by omega : 0 + (1 + j) + 0 = j + 1) rfl,
      P.atPos_congr_lr rfl (by omega : 0 + 0 + r = r)] at hc
    exact hc
  rw [hcomm_l, P.comp_assoc]
  have hadd : P.comp (P.atPos 0 (P.passOverRight A j) r
        (by omega : 0 + (1 + j) + r = 1 + (j + r))
        (by omega : 0 + (j + 1) + r = j + (1 + r)))
      (P.atPos j (P.passOverRight A r) 0 (by omega)
        (by omega : j + (r + 1) + 0 = j + 2 + r - 2 + 1)) =
      P.castHom rfl (by omega : j + r + 1 = j + 2 + r - 2 + 1) (P.passOverRight A (j + r)) := by
    rw [P.passOverRight_add A j r, ← P.castHom_comp_right, P.castHom_atPos]
  rw [hadd]
  have hr_sub : j + 2 + r - j - 2 = r := by omega
  have hr_eq : j + r = j + 2 + r - 2 := by omega
  have hcp : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂),
      P.castHom (congrArg (1 + ·) hm) (congrArg (· + 1) hm) (P.passOverRight A m₁) =
        P.passOverRight A m₂ := by
    intro _ _ hm; subst hm; exact P.castHom_rfl _
  rw [P.atPos_congr_lr rfl hr_sub.symm, ← hcp hr_eq,
    ← P.castHom_trans (congrArg (1 + ·) hr_eq) rfl rfl (congrArg (· + 1) hr_eq),
    P.castHom_comp_right (congrArg (· + 1) hr_eq),
    P.castHom_comp_right (congrArg (· + 1) hr_eq)]
  congr 1
  rw [← P.castHom_comp_mid (congrArg (1 + ·) hr_eq).symm, P.castHom_atPos]

/-! ### Pulling a strand across a box -/

private lemma pullBox_tensor_cup {k : ℕ} (S : P.Hom 0 (k + 1)) :
    P.castHom (by omega : 0 + 0 = 0) (by omega : 2 + (k + 1) = k + 3)
      (P.tensor P.cup (S)) =
    P.comp (S) (P.atPos 0 P.cup (k + 1) (by omega) (by omega)) := by
  rw [P.atPos_zero_left,
    ← P.castHom_trans (by omega : 0 + (k + 1) = k + 1) rfl rfl
      (by omega : 2 + (k + 1) = k + 3),
    P.castHom_comp_right, ← P.castHom_comp_mid (by omega : k + 1 = 0 + (k + 1))]
  have h1 : P.comp (P.castHom rfl (by omega : k + 1 = 0 + (k + 1)) (S))
      (P.tensor P.cup (P.id (k + 1))) =
      P.castHom (by omega : 0 + 0 = 0) rfl (P.tensor P.cup (S)) := by
    have ht := P.tensor_comp (P.id 0) P.cup (S) (P.id (k + 1))
    rw [P.id_comp, P.comp_id] at ht
    calc P.comp (P.castHom rfl (by omega : k + 1 = 0 + (k + 1)) (S))
          (P.tensor P.cup (P.id (k + 1)))
        = P.comp (P.castHom (by omega : 0 + 0 = 0) rfl (P.tensor (P.id 0) (S)))
            (P.tensor P.cup (P.id (k + 1))) := by
          congr 1
          have ht0 := P.tensor_id_left_castHom (S)
          exact (congrArg (P.castHom rfl (by omega : k + 1 = 0 + (k + 1)))
            ht0).symm.trans (P.castHom_trans _ _ _ _ _)
      _ = P.castHom (by omega : 0 + 0 = 0) rfl
            (P.comp (P.tensor (P.id 0) (S)) (P.tensor P.cup (P.id (k + 1)))) :=
          P.castHom_comp_left _ _ _
      _ = P.castHom (by omega : 0 + 0 = 0) rfl (P.tensor P.cup (S)) := by rw [ht]
  rw [h1, P.castHom_trans]

private lemma pullBox_cap_zero {k : ℕ} (S : P.Hom 0 (k + 1))
    (hcaps : ∀ (j : ℕ) (hj : j + 2 ≤ k + 1), P.capAt (k + 1) j hj S = 0)
    {A s ω : ℂ} (hA : A ≠ 0) (hδA : P.comp P.cup P.cap = (-(A ^ 2 + A⁻¹ ^ 2)) • P.id 0)
    (htwist : s * ((-A ^ 3) * A ^ k) = ω) :
    P.capAt (k + 3) 0 (by omega)
      (s • P.comp
          (P.castHom (by omega : 0 + 0 = 0) (by omega : 2 + (k + 1) = k + 3)
            (P.tensor P.cup (S)))
        (P.atPos 1 (P.passOverRight A (k + 1)) 0 (by omega)
          (by omega : 1 + (k + 1 + 1) + 0 = k + 3))) = ω • S := by
  rw [P.capAt_smul, P.capAt_def, P.comp_assoc]
  have hsplit : P.atPos 1 (P.passOverRight A (k + 1)) 0
        (by omega : 1 + (1 + (k + 1)) + 0 = k + 3)
        (by omega : 1 + (k + 1 + 1) + 0 = k + 3) =
      P.comp (P.atPos 1 (P.overCrossing A) (k)
          (by omega : 1 + 2 + k = k + 3)
          (by omega : 1 + 2 + k = k + 3))
        (P.atPos 2 (P.passOverRight A (k)) 0
          (by omega : 2 + (1 + k) + 0 = k + 3)
          (by omega : 2 + (k + 1) + 0 = k + 3)) := by
    rw [P.passOverRight_succ_left A (k),
      ← P.atPos_comp 1 _ _ 0 (by omega)
        (by omega : 1 + (1 + (1 + k)) + 0 = k + 3) (by omega),
      P.atPos_atPos, P.atPos_atPos,
      P.atPos_congr_lr (by omega : 1 + 0 = 1) (by omega : k + 0 = k),
      P.atPos_congr_lr (by omega : 1 + 1 = 2) (by omega : 0 + 0 = 0)]
  rw [hsplit, P.comp_assoc]
  have hcomm : P.comp (P.atPos 2 (P.passOverRight A (k)) 0
        (by omega : 2 + (1 + k) + 0 = k + 3)
        (by omega : 2 + (k + 1) + 0 = k + 3))
      (P.atPos 0 P.cap (k + 3 - 0 - 2)
        (by omega : 0 + 2 + (k + 3 - 0 - 2) = k + 3)
        (by omega : 0 + 0 + (k + 3 - 0 - 2) = k + 3 - 2)) =
      P.comp (P.atPos 0 P.cap (k + 1) (by omega : 0 + 2 + (k + 1) = k + 3)
          (by omega : 0 + 0 + (k + 1) = k + 1))
        (P.atPos 0 (P.passOverRight A (k)) 0
          (by omega : 0 + (1 + k) + 0 = k + 1)
          (by omega : 0 + (k + 1) + 0 = k + 3 - 2)) := by
    have hc := P.atPos_comm 0 P.cap 0 (P.passOverRight A (k)) 0
      (by omega : 0 + 2 + (0 + (1 + k) + 0) = k + 3)
      (by omega : 0 + 0 + (0 + (1 + k) + 0) = k + 1)
      (by omega : 0 + 2 + 0 + (k + 1) + 0 = k + 3)
      (by omega : 0 + 0 + 0 + (k + 1) + 0 = k + 3 - 2)
    rw [P.atPos_congr_lr rfl (by omega : 0 + (1 + k) + 0 = k + 1),
      P.atPos_congr_lr (by omega : 0 + 0 + 0 = 0) rfl,
      P.atPos_congr_lr (by omega : 0 + 2 + 0 = 2) rfl,
      P.atPos_congr_lr rfl (by omega : 0 + (k + 1) + 0 = k + 3 - 0 - 2)] at hc
    exact hc.symm
  rw [hcomm, ← P.comp_assoc, ← P.comp_assoc, pullBox_tensor_cup S,
    P.comp_assoc (S), P.comp_assoc (S)]
  have hkink : P.comp (P.atPos 0 P.cup (k + 1) (by omega)
        (by omega : 0 + 2 + (k + 1) = k + 3))
      (P.comp (P.atPos 1 (P.overCrossing A) (k) (by omega)
          (by omega : 1 + 2 + k = k + 3))
        (P.atPos 0 P.cap (k + 1) (by omega)
          (by omega : 0 + 0 + (k + 1) = k + 1))) =
      (-A ^ 3) • P.id (k + 1) := by
    have h := congrArg (fun x ↦ P.atPos 0 x (k)
        (by omega : 0 + 1 + k = k + 1)
        (by omega : 0 + 1 + k = k + 1))
      (P.leftKink_overCrossing hA hδA)
    rw [P.atPos_smul, P.atPos_id,
      ← P.atPos_comp 0 _ _ (k) (by omega)
        (by omega : 0 + 3 + k = k + 3) (by omega),
      ← P.atPos_comp 0 _ _ (k) (by omega)
        (by omega : 0 + 3 + k = k + 3) (by omega),
      P.atPos_atPos, P.atPos_atPos, P.atPos_atPos,
      P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : 1 + k = k + 1),
      P.atPos_congr_lr (by omega : 0 + 1 = 1) (by omega : 0 + k = k),
      P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : 1 + k = k + 1)] at h
    exact h
  rw [P.comp_assoc (P.atPos 0 P.cup (k + 1) _ _), hkink,
    P.comp_smul_right, P.comp_id, P.comp_smul_left,
    P.atPos_congr_lr rfl (by omega : 0 = k + 1 - (1 + k)),
    P.comp_passOverRight_of_capAt_eq_zero A (S) (hcaps)
      (k) (by omega),
    smul_smul, smul_smul, mul_assoc, htwist]

private lemma pullBox_cap_succ {k : ℕ} (S : P.Hom 0 (k + 1))
    (hcaps : ∀ (j : ℕ) (hj : j + 2 ≤ k + 1), P.capAt (k + 1) j hj S = 0)
    (j : ℕ) (hj : j + 1 + 2 ≤ k + 2) {A : ℂ} (s : ℂ) (hA : A ≠ 0)
    (hδA : P.comp P.cup P.cap = (-(A ^ 2 + A⁻¹ ^ 2)) • P.id 0) :
    P.capAt (k + 3) (j + 1) (by omega)
      (s • P.comp
          (P.castHom (by omega : 0 + 0 = 0) (by omega : 2 + (k + 1) = k + 3)
            (P.tensor P.cup (S)))
        (P.atPos 1 (P.passOverRight A (k + 1)) 0 (by omega)
          (by omega : 1 + (k + 1 + 1) + 0 = k + 3))) = 0 := by
  rw [P.capAt_smul, P.capAt_def, P.comp_assoc,
    -- view the cap at `j + 1` as a cap at `j` shifted past the first strand
    show P.atPos (j + 1) P.cap (k + 3 - (j + 1) - 2) (by omega) (by omega) =
      P.atPos 1 (P.atPos j P.cap (k + 1 + 1 - j - 2)
        (by omega : j + 2 + (k + 1 + 1 - j - 2) = k + 1 + 1)
        (by omega : j + 0 + (k + 1 + 1 - j - 2) = k + 1 - 2 + 1)) 0
        (by omega) (by omega) from by
      rw [P.atPos_atPos, P.atPos_congr_lr (by omega : 1 + j = j + 1)
        (by omega : k + 1 + 1 - j - 2 + 0 = k + 3 - (j + 1) - 2)],
    P.atPos_comp, P.passOverRight_comp_cap hA hδA (by omega),
    ← P.atPos_comp 1 _ _ 0 (by omega)
      (by omega : 1 + (1 + (k + 1 - 2)) + 0 = k + 1) (by omega),
    P.atPos_atPos, ← P.comp_assoc]
  have hcap0 : P.comp (P.castHom (by omega : 0 + 0 = 0)
        (by omega : 2 + (k + 1) = k + 3) (P.tensor P.cup (S)))
      (P.atPos (1 + (j + 1)) P.cap (k + 1 - j - 2 + 0) (by omega)
        (by omega : 1 + (j + 1) + 0 + (k + 1 - j - 2 + 0) = k + 1)) = 0 := by
    have hact : P.comp (P.tensor P.cup (S))
        (P.tensor (P.id 2) (P.atPos j P.cap (k + 1 - j - 2) (by omega)
          (by omega : j + 0 + (k + 1 - j - 2) = k + 1 - 2))) = 0 := by
      rw [P.tensor_comp, P.comp_id,
        -- the cap at `j` on `S` vanishes
        show P.comp (S) (P.atPos j P.cap (k + 1 - j - 2) (by omega)
            (by omega : j + 0 + (k + 1 - j - 2) = k + 1 - 2)) = 0 from by
          have hc := hcaps j (by omega); rwa [P.capAt_def] at hc,
        P.tensor_zero_right]
    have heq : P.atPos (1 + (j + 1)) P.cap (k + 1 - j - 2 + 0) (by omega)
        (by omega : 1 + (j + 1) + 0 + (k + 1 - j - 2 + 0) = k + 1) =
        P.castHom (by omega : 2 + (k + 1) = k + 3)
          (by omega : 2 + (k + 1 - 2) = k + 1)
          (P.tensor (P.id 2) (P.atPos j P.cap (k + 1 - j - 2) (by omega)
            (by omega : j + 0 + (k + 1 - j - 2) = k + 1 - 2))) := by
      rw [P.atPos_def, P.atPos_def, P.castHom_tensor_right, P.castHom_trans,
        ← P.tensor_assoc_castHom (P.id 2) (P.tensor (P.id j) P.cap), P.castHom_trans,
        ← P.tensor_assoc_castHom (P.id 2) (P.id j) P.cap,
        P.castHom_tensor_left, P.castHom_trans, P.tensor_id]
      have hgen : ∀ k₁ k₂ (hk₁ : k₁ = 2 + j) (hk₂ : k₂ = k + 1 - j - 2),
          P.castHom (by omega : k₁ + 2 + k₂ = k + 3) (by omega : k₁ + 0 + k₂ = k + 1)
            (P.tensor (P.tensor (P.id k₁) P.cap) (P.id k₂)) =
          P.castHom (by omega : 2 + j + 2 + (k + 1 - j - 2) = k + 3)
            (by omega : 2 + j + 0 + (k + 1 - j - 2) = k + 1)
            (P.tensor (P.tensor (P.id (2 + j)) P.cap) (P.id (k + 1 - j - 2))) := by
        intro k₁ k₂ hk₁ hk₂; subst hk₁; subst hk₂; rfl
      exact hgen (1 + (j + 1)) (k + 1 - j - 2 + 0) (by omega) (by omega)
    rw [heq,
      ← P.castHom_trans rfl (by omega : 2 + (k + 1) = k + 3) (by omega : 0 + 0 = 0) rfl,
      P.castHom_comp_left,
      ← P.castHom_trans (by omega : 2 + (k + 1) = k + 3) rfl rfl
        (by omega : 2 + (k + 1 - 2) = k + 1),
      P.castHom_comp_right, P.castHom_trans,
      P.castHom_comp_mid (by omega : 2 + (k + 1) = k + 3),
      P.castHom_trans, P.castHom_rfl, hact, P.castHom_zero]
  rw [hcap0, P.comp_zero_left, smul_zero]

/-- Pulling a strand across a box. Let `S : P.Hom 0 m` with `m = k + 1` be a box all of whose
caps vanish, let the loop value be `-(A ^ 2 + A⁻¹ ^ 2)`, and suppose that elements of
`P.Hom 0 M` with `M = k + 3` are determined by their `k + 2` consecutive cappings (as happens
when the Jones-Wenzl projection `f^{(k + 2)}` vanishes). If capping the strand bent around `S`
at the first position (the rotation of `S`) returns `ω • S` and
`s * (-A ^ 3) * A ^ k = ω`, then the strand bent around `S` equals `s` times the strand passed
over all of `S` with the Kauffman crossing at `A`. -/
theorem pull_across_box {m M k : ℕ} (hm : m = k + 1) (hM : M = k + 3) (S : P.Hom 0 m)
    (hcaps : ∀ (j : ℕ) (hj : j + 2 ≤ m), P.capAt m j hj S = 0)
    (henough : ∀ T T' : P.Hom 0 M,
      (∀ (j : ℕ) (hj : j + 2 ≤ M - 1), P.capAt M j (by omega) T = P.capAt M j (by omega) T') →
        T = T')
    {A s ω : ℂ} (hA : A ≠ 0) (hδA : P.comp P.cup P.cap = (-(A ^ 2 + A⁻¹ ^ 2)) • P.id 0)
    (hrot : P.comp (P.comp P.cup (P.atPos 1 S 1 (by omega) (by omega : 1 + m + 1 = M)))
      (P.atPos 0 P.cap m (by omega : 0 + 2 + m = M) (by omega : 0 + 0 + m = m)) = ω • S)
    (htwist : s * ((-A ^ 3) * A ^ k) = ω) :
    P.comp P.cup (P.atPos 1 S 1 (by omega) (by omega : 1 + m + 1 = M)) =
      s • P.comp (P.castHom (by omega : 0 + 0 = 0) (by omega : 2 + m = M) (P.tensor P.cup S))
        (P.atPos 1 (P.passOverRight A m) 0 (by omega) (by omega : 1 + (m + 1) + 0 = M)) := by
  subst hm
  subst hM
  apply henough
  intro j hj
  rcases j with _ | j
  · have h0 : P.capAt (k + 3) 0 (by omega)
        (P.comp P.cup (P.atPos 1 S 1 (by omega) (by omega : 1 + (k + 1) + 1 = k + 3))) =
        ω • S := by
      rw [P.capAt_def, P.atPos_congr_lr rfl (by omega : k + 3 - 0 - 2 = k + 1)]
      exact hrot
    exact h0.trans (pullBox_cap_zero S hcaps hA hδA htwist).symm
  · have hlhs : P.capAt (k + 3) (j + 1) (by omega)
        (P.comp P.cup (P.atPos 1 S 1 (by omega)
          (by omega : 1 + (k + 1) + 1 = k + 3))) = 0 := by
      rw [P.capAt_def, P.comp_assoc,
        -- split the cap at `j + 1` as a cap at `j` inside the window `atPos 1 _ 1`
        show P.atPos (j + 1) P.cap (k + 3 - (j + 1) - 2) (by omega) (by omega) =
          P.atPos 1 (P.atPos j P.cap (k + 1 - j - 2)
            (by omega : j + 2 + (k + 1 - j - 2) = k + 1)
            (by omega : j + 0 + (k + 1 - j - 2) = k + 1 - 2)) 1
            (by omega) (by omega) from by
          rw [P.atPos_atPos, P.atPos_congr_lr (by omega : 1 + j = j + 1)
            (by omega : k + 1 - j - 2 + 1 = k + 3 - (j + 1) - 2)],
        P.atPos_comp,
        -- the cap at `j` on `S` vanishes
        show P.comp S (P.atPos j P.cap (k + 1 - j - 2) (by omega)
            (by omega : j + 0 + (k + 1 - j - 2) = k + 1 - 2)) = 0 from by
          have hc := hcaps j (by omega); rwa [P.capAt_def] at hc,
        P.atPos_zero, P.comp_zero_right]
    exact hlhs.trans (pullBox_cap_succ S hcaps j (by omega) s hA hδA).symm

end UnshadedPlanarAlgebra
end Papers.arxiv_0808_0764
