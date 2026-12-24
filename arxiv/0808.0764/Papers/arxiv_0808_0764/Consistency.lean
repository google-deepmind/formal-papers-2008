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

public import Papers.arxiv_0808_0764.SkeinCorollaries
public import Papers.arxiv_0808_0764.EvalModel

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Section 3.3: Consistency (`id 0 ≠ 0`)

This module formalizes Section 3.3 (`sec:consistency`) of Morrison, Peters, and Snyder,
*Skein theory for the $D_{2n}$ planar algebras* (`arXiv:0808.0764v4`):

* `sModel n hn`: the odd generator `S : 0 → 4n - 4` in `D2nEvalModel n hn`, satisfying all four
  defining relations of Definition 1.1 (`d2nEvalModel_delta`, `d2nEvalModel_rotS`,
  `d2nEvalModel_capS`, `d2nEvalModel_twoS`).
* `d2nEvalModelHom n hn`: the planar algebra homomorphism `PAHom (D2nPA n hn) (D2nEvalModel n hn)`
  constructed via `D2nPA.lift`.
* **Theorem 3.6 (`thm:consistency`)**: `d2nPA_id_zero_ne_zero` (`(D2nPA n hn).id 0 ≠ 0`), together
  with the canonical linear isomorphism `d2nEvalClosed : (D2nPA n hn).Hom 0 0 ≃ₗ[ℂ] ℂ` and
  `d2nPA_finrank_zero : Module.finrank ℂ ((D2nPA n hn).Hom 0 0) = 1`.
* `d2nEvalClosed_rightTrace_twoS`: the closed trace of Relation 4 is `[2n - 1]_q`.

The evaluation algorithm itself (Definition 3.7, Theorem 3.8) is formalized in
`Papers.arxiv_0808_0764.EvalAlgorithm`.
-/

public section

namespace Papers.arxiv_0808_0764

open CategoryTheory CategoryTheory.SpinTL TauCeti.TemperleyLieb UnshadedPlanarAlgebra

/-! ### Part 1: The odd generator `sModel` and the four relations of Definition 1.1 -/

private lemma evalHom_ext' {n : ℕ} (hn : 2 ≤ n) {a b : ℕ}
    {x y : (D2nEvalModel n hn).Hom a b} (h1 : x.fst = y.fst) (h2 : x.snd.val = y.snd.val) : x = y :=
  Prod.ext h1 (Subtype.ext h2)

/-- The image of `S : 0 → 4n - 4` in `D2nEvalModel n hn`: purely odd with value `qP n`. -/
noncomputable def sModel (n : ℕ) (hn : 2 ≤ n) :
    (D2nEvalModel n hn).Hom 0 (4 * n - 4) :=
  (0, ⟨(tlQuotPA n).castHom (Nat.add_zero (4 * n - 4)).symm rfl (qP n),
    mem_oddHom_iff.mpr (by
      simpa only [(tlQuotPA n).atPos_zero_zero, (tlQuotPA n).castHom_rfl] using qP_idem hn)⟩)

lemma sModel_fst (n : ℕ) (hn : 2 ≤ n) : (sModel n hn).fst = 0 := by rfl

lemma d2nEvalModel_delta (n : ℕ) (hn : 2 ≤ n) :
    (D2nEvalModel n hn).comp (D2nEvalModel n hn).cup (D2nEvalModel n hn).cap =
      d2nDelta n • (D2nEvalModel n hn).id 0 := by
  rw [← (tlQuotToEvalModel n hn).map_cup, ← (tlQuotToEvalModel n hn).map_cap,
    ← (tlQuotToEvalModel n hn).map_comp, tlQuotPA_delta n, LinearMap.map_smul,
    (tlQuotToEvalModel n hn).map_id]

lemma d2nEvalModel_capS (n : ℕ) (hn : 2 ≤ n) :
    (D2nEvalModel n hn).capAt (4 * n - 4) 0 (by omega) (sModel n hn) = 0 := by
  rw [UnshadedPlanarAlgebra.capAt_def]
  apply evalHom_ext' hn
  · rw [d2nEvalModel_comp_fst, d2nEvalModel_atPos_fst, d2nEvalModel_atPos_snd]
    simp only [d2nEvalModel_cap_fst, d2nEvalModel_cap_snd, sModel, (tlQuotPA n).atPos_zero,
      (tlQuotPA n).comp_zero_left, (tlQuotPA n).comp_zero_right, smul_zero, add_zero]
    rfl
  · rw [d2nEvalModel_comp_snd, d2nEvalModel_atPos_fst, d2nEvalModel_atPos_snd]
    simp only [d2nEvalModel_cap_fst, d2nEvalModel_cap_snd, sModel, (tlQuotPA n).atPos_zero,
      (tlQuotPA n).comp_zero_left, (tlQuotPA n).comp_zero_right, zero_add]
    rw [(tlQuotPA n).castHom_rfl, qP_def,
      ← tlQuotPA_jwPA_eq_jwQuot hn (4 * n - 4) (by omega)]
    exact (tlQuotPA n).jwPA_comp_atPos_cap (tlQuotPA_delta n) (by omega) (by omega)

lemma d2nEvalModel_rotS (n : ℕ) (hn : 2 ≤ n) :
    (D2nEvalModel n hn).rot
        ((D2nEvalModel n hn).castHom rfl (by omega : 4 * n - 4 = 4 * n - 5 + 1) (sModel n hn)) =
      Complex.I •
        ((D2nEvalModel n hn).castHom rfl (by omega : 4 * n - 4 = 4 * n - 5 + 1) (sModel n hn)) := by
  rw [(D2nEvalModel n hn).rot_def]
  have hsc1 : ((D2nEvalModel n hn).castHom rfl
      (by omega : 4 * n - 4 = 4 * n - 5 + 1) (sModel n hn)).fst = 0 := by
    rw [d2nEvalModel_castHom_fst]; exact (tlQuotPA n).castHom_zero _ _
  have hsc2 : ((D2nEvalModel n hn).castHom rfl
      (by omega : 4 * n - 4 = 4 * n - 5 + 1) (sModel n hn)).snd.val =
      (tlQuotPA n).castHom (Nat.add_zero (4 * n - 4)).symm
        (by omega : 4 * n - 4 = 4 * n - 5 + 1) (qP n) := by
    rw [d2nEvalModel_castHom_snd]; dsimp only [sModel]; rw [(tlQuotPA n).castHom_trans]
  have hcap1 : ((D2nEvalModel n hn).atPos 0 (D2nEvalModel n hn).cap (4 * n - 5 + 1)
      (by omega : 0 + 2 + (4 * n - 5 + 1) = 4 * n - 5 + 3)
      (by omega : 0 + 0 + (4 * n - 5 + 1) = 4 * n - 5 + 1)).fst =
      (tlQuotPA n).atPos 0 (tlQuotPA n).cap (4 * n - 5 + 1) (by omega) (by omega) := by
    rw [d2nEvalModel_atPos_fst, d2nEvalModel_cap_fst]
  have hcap2 : ((D2nEvalModel n hn).atPos 0 (D2nEvalModel n hn).cap (4 * n - 5 + 1)
      (by omega : 0 + 2 + (4 * n - 5 + 1) = 4 * n - 5 + 3)
      (by omega : 0 + 0 + (4 * n - 5 + 1) = 4 * n - 5 + 1)).snd.val = 0 := by
    rw [d2nEvalModel_atPos_snd, d2nEvalModel_cap_snd, (tlQuotPA n).atPos_zero,
      (tlQuotPA n).comp_zero_right]
  apply evalHom_ext' hn
  · rw [d2nEvalModel_comp_fst, d2nEvalModel_comp_fst, d2nEvalModel_atPos_fst, hsc1, hcap1, hcap2,
      d2nEvalModel_cup_snd]
    simp only [(tlQuotPA n).atPos_zero, (tlQuotPA n).comp_zero_left,
      (tlQuotPA n).comp_zero_right, smul_zero, add_zero]
    -- the left side is the zero morphism of `tlQuotPA n`
    change (0 : (tlQuotPA n).Hom _ _) = Complex.I • _
    rw [hsc1, smul_zero]
  · rw [d2nEvalModel_comp_snd, d2nEvalModel_comp_snd, d2nEvalModel_atPos_fst,
      hcap2, d2nEvalModel_atPos_snd, hsc1, hsc2, hcap1,
      d2nEvalModel_cup_fst, d2nEvalModel_cup_snd]
    simp only [(tlQuotPA n).atPos_zero, (tlQuotPA n).comp_zero_left,
      zero_add, add_zero, (tlQuotPA n).comp_assoc, (tlQuotPA n).atPos_castHom]
    have htw := congrArg ((tlQuotPA n).castHom (Nat.add_zero (4 * n - 4)).symm
        (by omega : 4 * n - 4 = 4 * n - 5 + 1))
      (qUnder_one_rot_twist hn)
    rw [(tlQuotPA n).castHom_smul,
      ← (tlQuotPA n).castHom_comp
        (hb := (by omega : (4 * n - 4 + 1) + 1 = (4 * n - 4 + 1) + 1)),
      ← (tlQuotPA n).castHom_comp
        (hb := (by omega : 1 + (4 * n - 4) + 1 = 1 + (4 * n - 4) + 1)),
      ← (tlQuotPA n).castHom_comp
        (hb := (by omega : 2 + (4 * n - 4) = 4 * n - 5 + 3)),
      (tlQuotPA n).castHom_atPos, (tlQuotPA n).castHom_atPos,
      (tlQuotPA n).castHom_atPos, (tlQuotPA n).castHom_atPos,
      (tlQuotPA n).atPos_congr_lr rfl (by omega : 4 * n - 4 = 4 * n - 5 + 1)] at htw
    change _ = Complex.I • _ -- goal as `_ = Complex.I • _`, matching `htw`
    rw [hsc2]
    exact htw

lemma d2nEvalModel_twoS (n : ℕ) (hn : 2 ≤ n) :
    (D2nEvalModel n hn).comp ((D2nEvalModel n hn).rightMate (sModel n hn)) (sModel n hn) =
      qNum n (2 * n - 1) • (D2nEvalModel n hn).jwPA n (4 * n - 4) := by
  have hnk : (D2nEvalModel n hn).nestedCap (4 * n - 4) =
      (tlQuotToEvalModel n hn).toFun ((tlQuotPA n).nestedCap (4 * n - 4)) :=
    ((tlQuotToEvalModel n hn).map_nestedCap (4 * n - 4)).symm
  have hrm1 : ((D2nEvalModel n hn).rightMate (sModel n hn)).fst = 0 := by
    rw [(D2nEvalModel n hn).rightMate_def, (D2nEvalModel n hn).nestedCup_zero,
      (D2nEvalModel n hn).atPos_id, (D2nEvalModel n hn).id_comp,
      (D2nEvalModel n hn).atPos_zero_zero, d2nEvalModel_comp_fst, d2nEvalModel_atPos_fst,
      hnk, tlQuotToEvalModel_snd]
    have hs1 : (sModel n hn).fst = 0 := rfl
    rw [hs1]
    simp only [(tlQuotPA n).atPos_zero, (tlQuotPA n).comp_zero_left,
      (tlQuotPA n).comp_zero_right, smul_zero, add_zero]
  have hrm2 : ((D2nEvalModel n hn).rightMate (sModel n hn)).snd.val = qBosonCap n := by
    rw [(D2nEvalModel n hn).rightMate_def, (D2nEvalModel n hn).nestedCup_zero,
      (D2nEvalModel n hn).atPos_id, (D2nEvalModel n hn).id_comp,
      (D2nEvalModel n hn).atPos_zero_zero, d2nEvalModel_comp_snd, d2nEvalModel_atPos_snd,
      hnk, tlQuotToEvalModel_fst, tlQuotToEvalModel_snd]
    have hs2 : (sModel n hn).snd.val =
        (tlQuotPA n).castHom (Nat.add_zero (4 * n - 4)).symm rfl (qP n) := rfl
    rw [hs2, (tlQuotPA n).comp_zero_right, zero_add, (tlQuotPA n).atPos_zero_zero,
      (tlQuotPA n).atPos_castHom, (tlQuotPA n).comp_assoc]
    have hcap_one : (tlQuotPA n).comp
        ((tlQuotPA n).atPos (4 * n - 4) (qP n) 0
          (by omega : (4 * n - 4) + (4 * n - 4) + 0 = (4 * n - 4) + (4 * n - 4))
          (by omega : (4 * n - 4) + (4 * n - 4) + 0 = (4 * n - 4) + (4 * n - 4)))
        ((tlQuotPA n).nestedCap (4 * n - 4)) = qBosonCap n := by
      rw [qBosonCap_def]
      have hs := (tlQuotPA n).rightMate_slide_cap_right (qP n)
      rw [qP_rightMate hn] at hs
      rw [(tlQuotPA n).tensor_eq_comp_atPos (qP n) (qP n), (tlQuotPA n).comp_assoc, ← hs.symm,
        ← (tlQuotPA n).comp_assoc, (tlQuotPA n).atPos_comp, qP_idem hn, hs.symm]
    rw [hcap_one, qUnder_self_comp_qBosonCap hn]
  have hjw : (D2nEvalModel n hn).jwPA n (4 * n - 4) =
      (tlQuotToEvalModel n hn).toFun (qP n) := by
    rw [← (tlQuotToEvalModel n hn).map_jwPA n (4 * n - 4),
      tlQuotPA_jwPA_eq_jwQuot hn (4 * n - 4) (by omega), qP_def]
  rw [hjw]
  apply evalHom_ext' hn
  · rw [d2nEvalModel_comp_fst, hrm1, hrm2]
    -- first components: `0 ∘ 0` plus the boson cup-cap term
    change (tlQuotPA n).comp 0 0 + qNum n (2 * n - 1) •
        (tlQuotPA n).comp ((tlQuotPA n).atPos 0 (qBosonCup n) (4 * n - 4) _ _)
          ((tlQuotPA n).comp ((tlQuotPA n).atPos (4 * n - 4) (qBosonCap n) 0 _ _)
            ((tlQuotPA n).castHom _ _ (qP n))) =
      qNum n (2 * n - 1) • ((tlQuotToEvalModel n hn).toFun (qP n)).fst
    rw [tlQuotToEvalModel_fst, (tlQuotPA n).comp_zero_left, zero_add]
    congr 1
    rw [← (tlQuotPA n).comp_assoc, qBoson_zig_left hn, (tlQuotPA n).castHom_rfl, qP_idem hn]
  · rw [d2nEvalModel_comp_snd, hrm1]
    -- second components: two composites with a zero factor
    change (tlQuotPA n).comp ((tlQuotPA n).atPos (4 * n - 4) 0 0 _ _) _ +
        (tlQuotPA n).comp _ 0 =
      qNum n (2 * n - 1) • ((tlQuotToEvalModel n hn).toFun (qP n)).snd.val
    rw [tlQuotToEvalModel_snd]
    simp only [(tlQuotPA n).atPos_zero, (tlQuotPA n).comp_zero_left,
      (tlQuotPA n).comp_zero_right, add_zero, smul_zero]

/-! ### Part 2: Theorem 3.6 (`thm:consistency`) and `d2nEvalClosed` -/

/-- The canonical planar algebra homomorphism from `D2nPA n hn` into `D2nEvalModel n hn`. -/
noncomputable def d2nEvalModelHom (n : ℕ) (hn : 2 ≤ n) :
    PAHom (D2nPA n hn) (D2nEvalModel n hn) :=
  D2nPA.lift hn (D2nEvalModel n hn) (sModel n hn)
    (d2nEvalModel_delta n hn) (d2nEvalModel_rotS n hn)
    (d2nEvalModel_capS n hn) (d2nEvalModel_twoS n hn)

lemma d2nEvalModelHom_genS (n : ℕ) (hn : 2 ≤ n) :
    (d2nEvalModelHom n hn).toFun (genS n hn) = sModel n hn :=
  D2nPA.lift_genS hn _ _ _ _ _ _

/-- **Theorem 3.6 (`thm:consistency`)**: In `D2nPA n hn`, the empty diagram `id 0` is non-zero. -/
theorem d2nPA_id_zero_ne_zero (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).id 0 ≠ 0 := by
  intro h
  have h1 := congrArg (fun x ↦ ((d2nEvalModelHom n hn).toFun x).fst) h
  rw [(d2nEvalModelHom n hn).map_id 0, LinearMap.map_zero, d2nEvalModel_id_fst] at h1
  exact tlQuotPA_id_zero_ne_zero n h1

/-- Extract the unique scalar `c : ℂ` of a closed diagram `x : (D2nPA n hn).Hom 0 0`. -/
noncomputable def d2nEvalClosedFun (n : ℕ) (hn : 2 ≤ n) (x : (D2nPA n hn).Hom 0 0) : ℂ :=
  Classical.choose (d2nPA_closed_eq_smul n hn x)

lemma d2nEvalClosedFun_spec (n : ℕ) (hn : 2 ≤ n) (x : (D2nPA n hn).Hom 0 0) :
    x = d2nEvalClosedFun n hn x • (D2nPA n hn).id 0 :=
  Classical.choose_spec (d2nPA_closed_eq_smul n hn x)

lemma d2nPA_smul_id_zero_injective (n : ℕ) (hn : 2 ≤ n) {c₁ c₂ : ℂ}
    (h : c₁ • (D2nPA n hn).id 0 = c₂ • (D2nPA n hn).id 0) : c₁ = c₂ := by
  have hsub : (c₁ - c₂) • (D2nPA n hn).id 0 = 0 := by
    rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp hsub with hc | hid
  · exact sub_eq_zero.mp hc
  · exact absurd hid (d2nPA_id_zero_ne_zero n hn)

/-- The canonical linear isomorphism `(D2nPA n hn).Hom 0 0 ≃ₗ[ℂ] ℂ` sending `id 0` to `1`. -/
noncomputable def d2nEvalClosed (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).Hom 0 0 ≃ₗ[ℂ] ℂ where
  toFun := d2nEvalClosedFun n hn
  map_add' x y := d2nPA_smul_id_zero_injective n hn (by
    rw [← d2nEvalClosedFun_spec n hn (x + y), add_smul,
      ← d2nEvalClosedFun_spec n hn x, ← d2nEvalClosedFun_spec n hn y])
  map_smul' c x := d2nPA_smul_id_zero_injective n hn (by
    rw [RingHom.id_apply, ← d2nEvalClosedFun_spec n hn (c • x), smul_eq_mul, mul_smul,
      ← d2nEvalClosedFun_spec n hn x])
  invFun c := c • (D2nPA n hn).id 0
  left_inv x := (d2nEvalClosedFun_spec n hn x).symm
  right_inv c := d2nPA_smul_id_zero_injective n hn (d2nEvalClosedFun_spec n hn _).symm

@[simp] lemma d2nEvalClosed_id_zero (n : ℕ) (hn : 2 ≤ n) :
    d2nEvalClosed n hn ((D2nPA n hn).id 0) = 1 :=
  d2nPA_smul_id_zero_injective n hn (by
    rw [one_smul]; exact (d2nEvalClosedFun_spec n hn ((D2nPA n hn).id 0)).symm)

lemma d2nEvalClosed_smul_id (n : ℕ) (hn : 2 ≤ n) (c : ℂ) :
    d2nEvalClosed n hn (c • (D2nPA n hn).id 0) = c := by
  rw [LinearEquiv.map_smul, d2nEvalClosed_id_zero, smul_eq_mul, mul_one]

lemma d2nEvalClosed_symm_apply (n : ℕ) (hn : 2 ≤ n) (c : ℂ) :
    (d2nEvalClosed n hn).symm c = c • (D2nPA n hn).id 0 :=
  (d2nEvalClosed n hn).injective (by simp)

lemma d2nPA_eq_evalClosed_smul (n : ℕ) (hn : 2 ≤ n) (x : (D2nPA n hn).Hom 0 0) :
    x = d2nEvalClosed n hn x • (D2nPA n hn).id 0 :=
  d2nEvalClosedFun_spec n hn x

/-- The closed box space `(D2nPA n hn).Hom 0 0` is 1-dimensional over `ℂ`. -/
theorem d2nPA_finrank_zero (n : ℕ) (hn : 2 ≤ n) :
    Module.finrank ℂ ((D2nPA n hn).Hom 0 0) = 1 := by
  rw [(d2nEvalClosed n hn).finrank_eq, Module.finrank_self]

/-- The evaluation model agrees with `d2nEvalClosed` on every closed diagram. -/
lemma d2nEvalModelHom_closed (n : ℕ) (hn : 2 ≤ n) (x : (D2nPA n hn).Hom 0 0) :
    ((d2nEvalModelHom n hn).toFun x).fst = d2nEvalClosed n hn x • (tlQuotPA n).id 0 := by
  conv_lhs => rw [d2nPA_eq_evalClosed_smul n hn x]
  rw [LinearMap.map_smul, (d2nEvalModelHom n hn).map_id 0]
  exact congrArg (d2nEvalClosed n hn x • ·) (d2nEvalModel_id_fst hn 0)

/-! ### Part 3: The closed trace of Relation 4 -/

/-- The closed trace of Relation 4 (`twoS`: `S' ∘ S = [2n - 1]_q • f^{(4n-4)}`) evaluates to
`[2n - 1]_q` (since `tr(f^{(4n-4)}) = [4n - 3]_q = 1`). -/
theorem d2nEvalClosed_rightTrace_twoS (n : ℕ) (hn : 2 ≤ n) :
    d2nEvalClosed n hn
        ((D2nPA n hn).rightTrace ((D2nPA n hn).comp (genSDown n hn) (genS n hn))) =
      qNum n (2 * n - 1) := by
  have hinj : ∀ {c₁ c₂ : ℂ},
      c₁ • (tlQuotPA n).id 0 = c₂ • (tlQuotPA n).id 0 → c₁ = c₂ := by
    intro c₁ c₂ heq
    have hsub : (c₁ - c₂) • (tlQuotPA n).id 0 = 0 := by rw [sub_smul, heq, sub_self]
    rcases smul_eq_zero.mp hsub with hc | hid
    · exact sub_eq_zero.mp hc
    · exact absurd hid (tlQuotPA_id_zero_ne_zero n)
  apply hinj
  rw [← d2nEvalModelHom_closed n hn, d2nPA_twoS n hn, UnshadedPlanarAlgebra.rightTrace_smul,
    LinearMap.map_smul, (d2nEvalModelHom n hn).map_rightTrace, (d2nEvalModelHom n hn).map_jwPA]
  have htr : ((D2nEvalModel n hn).rightTrace ((D2nEvalModel n hn).jwPA n (4 * n - 4))).fst =
      (tlQuotPA n).id 0 := by
    let T := tlQuotPA n
    set k := 4 * n - 4
    have h1 : (D2nEvalModel n hn).jwPA n k = (tlQuotToEvalModel n hn).toFun (qP n) := by
      rw [← (tlQuotToEvalModel n hn).map_jwPA n k,
        tlQuotPA_jwPA_eq_jwQuot hn k (by omega : k ≤ 4 * n - 3), qP_def]
    rw [h1, ← (tlQuotToEvalModel n hn).map_rightTrace, tlQuotToEvalModel_fst]
    rw [T.rightTrace_def]
    have hcup_p : qBosonCup n =
        T.comp (T.nestedCup k) (T.atPos 0 (qP n) k (by omega) (by omega)) := by
      rw [qBosonCup_def]
      have hs := T.rightMate_slide_cup_left (qP n)
      rw [qP_rightMate hn] at hs
      rw [T.tensor_eq_comp_atPos (qP n) (qP n), ← T.comp_assoc, hs, T.comp_assoc,
        T.atPos_comp, qP_idem hn, ← hs]
    have hcap_p : T.comp (qBosonCup n) (T.nestedCap k) = T.comp (qBosonCup n) (qBosonCap n) := by
      rw [qBosonCap_def]
      rw [← T.comp_assoc, T.tensor_eq_comp_atPos (qP n) (qP n), ← T.comp_assoc,
        qBosonCup_abs_left hn, qBosonCup_abs_right hn]
    rw [← T.comp_assoc, ← hcup_p, hcap_p, qBosonCup_comp_qBosonCap hn]
  -- even part of the boson-extension trace, scalar pulled out
  change qNum n (2 * n - 1) • ((D2nEvalModel n hn).rightTrace _).fst = _
  rw [htr]

end Papers.arxiv_0808_0764
