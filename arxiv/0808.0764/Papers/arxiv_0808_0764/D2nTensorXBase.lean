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

public import Papers.arxiv_0808_0764.D2nProjections

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Section 4.1 (Part 2a): Wenzl Tensor Decompositions by `X` (Lemmas 4.11 and 4.12)

This module proves Lemmas 4.11 and 4.12 (`LemmasB1`, `LemmasB2`) from Section 4.1 (`sec:category`)
of
Morrison, Peters, and Snyder, *Skein theory for the $D_{2n}$ planar algebras*
(`arXiv:0808.0764v4`):

* **Lemma 4.11 (`LemmasB1`)**: `f^{(k)} ⊗ f^{(1)} ≅ f^{(k - 1)} ⊕ f^{(k + 1)}` for
  `1 ≤ k ≤ 2n - 4` (`matIsoJwTensorX`, proved via `matIsoJwTensorXGeneral`).
* **Lemma 4.12 (`LemmasB2`)**: `f^{(2n - 3)} ⊗ f^{(1)} ≅ f^{(2n - 4)} ⊕ P ⊕ Q`
  (`matIsoJwLastTensorX`).
* General partial-trace bending lemma (`rightPartialTrace_comp_rightMate_gen`) used in Lemma 4.13.
-/

public section

namespace Papers.arxiv_0808_0764

open UnshadedPlanarAlgebra

/-! ### Part 1: Lemmas 4.11 and 4.12 (Wenzl Decomposition of `f^{(k)} ⊗ f^{(1)}`) -/

private lemma d2nTensorXBase_atPos_zero_one_eq_tensor (P : UnshadedPlanarAlgebra) {a b : ℕ}
    (f : P.Hom a b) :
    P.atPos 0 f 1 (by omega : 0 + a + 1 = a + 1) (by omega : 0 + b + 1 = b + 1) =
      P.tensor f (P.id 1) := by
  rw [P.atPos_zero_left, P.castHom_rfl]

private lemma d2nTensorXBase_atPos_cup_comp_atPos_comp_cap_cast (P : UnshadedPlanarAlgebra)
    {k m : ℕ} (hm : k = m + 1) (f : P.Hom k k) :
    P.comp (P.atPos m P.cup 0 (by omega : m + 0 + 0 = m) (by omega : m + 2 + 0 = k + 1))
      (P.comp (P.atPos 0 f 1 (by omega : 0 + k + 1 = k + 1) (by omega : 0 + k + 1 = k + 1))
        (P.atPos m P.cap 0 (by omega : m + 2 + 0 = k + 1) (by omega : m + 0 + 0 = m))) =
      P.rightPartialTrace m m 1 (P.castHom hm hm f) := by
  subst hm
  simpa only [P.castHom_rfl] using P.atPos_cup_comp_atPos_comp_cap m f

private lemma d2nTensorXBase_jwPA_tensor_comp_succ (P : UnshadedPlanarAlgebra) {n : ℕ}
    (hn : 2 ≤ n) (hδ : P.comp P.cup P.cap = d2nDelta n • P.id 0) {k : ℕ}
    (hk2 : k ≤ 4 * n - 4) :
    P.comp (P.tensor (P.jwPA n k) (P.id 1)) (P.jwPA n (k + 1)) = P.jwPA n (k + 1) := by
  have h := atPos_jwPA_comp_of_cup_eq_zero P n (k := 0) (m := k) (M := k + 1) (by omega)
    (P.jwPA n (k + 1)) (fun j hj ↦ by
      have h0 := P.atPos_cup_comp_jwPA hδ (m := k + 1) (i := j) (by omega) (by omega)
      simpa only [Nat.zero_add] using h0)
  have h1 : P.atPos 0 (P.jwPA n k) (k + 1 - 0 - k) (by omega) (by omega) =
      P.tensor (P.jwPA n k) (P.id 1) := by
    rw [P.atPos_congr_lr rfl (by omega : k + 1 - 0 - k = 1),
      d2nTensorXBase_atPos_zero_one_eq_tensor]
  rw [h1] at h
  exact h

private lemma d2nTensorXBase_jwPA_succ_comp_tensor (P : UnshadedPlanarAlgebra) {n : ℕ}
    (hn : 2 ≤ n) (hδ : P.comp P.cup P.cap = d2nDelta n • P.id 0) {k : ℕ}
    (hk2 : k ≤ 4 * n - 4) :
    P.comp (P.jwPA n (k + 1)) (P.tensor (P.jwPA n k) (P.id 1)) = P.jwPA n (k + 1) := by
  have h := comp_atPos_jwPA_of_cap_eq_zero P n (k := 0) (m := k) (M := k + 1) (by omega)
    (P.jwPA n (k + 1)) (fun j hj ↦ by
      have h0 := P.jwPA_comp_atPos_cap hδ (m := k + 1) (i := j) (by omega) (by omega)
      simpa only [Nat.zero_add] using h0)
  have h1 : P.atPos 0 (P.jwPA n k) (k + 1 - 0 - k) (by omega) (by omega) =
      P.tensor (P.jwPA n k) (P.id 1) := by
    rw [P.atPos_congr_lr rfl (by omega : k + 1 - 0 - k = 1),
      d2nTensorXBase_atPos_zero_one_eq_tensor]
  rw [h1] at h
  exact h

private lemma d2nTensorXBase_jwPA_tensor_cap_abs (P : UnshadedPlanarAlgebra) {n : ℕ}
    (hn : 2 ≤ n) (hδ : P.comp P.cup P.cap = d2nDelta n • P.id 0) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 4 * n - 4) :
    P.comp (P.tensor (P.jwPA n k) (P.id 1))
        (P.atPos (k - 1) P.cap 0 (by omega) (by omega)) =
      P.comp (P.tensor (P.jwPA n k) (P.id 1))
        (P.comp (P.atPos (k - 1) P.cap 0 (by omega) (by omega)) (P.jwPA n (k - 1))) := by
  have h := comp_atPos_jwPA_of_cap_eq_zero P n (k := 0) (m := k - 1) (M := k - 1) (by omega)
    (P.comp (P.tensor (P.jwPA n k) (P.id 1)) (P.atPos (k - 1) P.cap 0 (by omega) (by omega)))
    (fun j hj ↦ by
      rw [P.comp_assoc]
      have hpos : P.atPos (0 + j) P.cap (k - 1 - (0 + j) - 2)
          (by omega : 0 + j + 2 + (k - 1 - (0 + j) - 2) = k - 1)
          (by omega : 0 + j + 0 + (k - 1 - (0 + j) - 2) = k - 1 - 2) =
          P.atPos j P.cap (k - 1 - j - 2)
            (by omega : j + 2 + (k - 1 - j - 2) = k - 1)
            (by omega : j + 0 + (k - 1 - j - 2) = k - 1 - 2) :=
        P.atPos_congr_lr (Nat.zero_add j) (by omega) _ _ _
      rw [hpos]
      have hcomm := P.atPos_comm j P.cap (k - 1 - j - 2) P.cap 0
        (by omega : j + 2 + ((k - 1 - j - 2) + 2 + 0) = k + 1)
        (by omega : j + 0 + ((k - 1 - j - 2) + 2 + 0) = k - 1)
        (by omega : j + 2 + (k - 1 - j - 2) + 0 + 0 = k - 1)
        (by omega : j + 0 + (k - 1 - j - 2) + 0 + 0 = k - 1 - 2)
      rw [P.atPos_congr_lr rfl (by omega : k - 1 - j - 2 + 2 + 0 = k - j - 1),
        P.atPos_congr_lr (by omega : j + 2 + (k - 1 - j - 2) = k - 1) rfl,
        P.atPos_congr_lr rfl (by omega : k - 1 - j - 2 + 0 + 0 = k - 1 - j - 2),
        P.atPos_congr_lr (by omega : j + 0 + (k - 1 - j - 2) = k - 3) rfl] at hcomm
      rw [← hcomm, ← P.comp_assoc]
      have hcomp := P.atPos_comp 0 (P.jwPA n k)
        (P.atPos j P.cap (k - j - 2) (by omega : j + 2 + (k - j - 2) = k)
          (by omega : j + 0 + (k - j - 2) = k - 2)) 1
        (by omega : 0 + k + 1 = k + 1) (by omega : 0 + k + 1 = k + 1)
        (by omega : 0 + (k - 2) + 1 = k - 1)
      rw [P.atPos_atPos, d2nTensorXBase_atPos_zero_one_eq_tensor,
        P.atPos_congr_lr (by omega : 0 + j = j) (by omega : k - j - 2 + 1 = k - j - 1)] at hcomp
      rw [hcomp, P.jwPA_comp_atPos_cap hδ (by omega) (by omega), P.atPos_zero,
        P.comp_zero_left])
  have h0 : P.atPos 0 (P.jwPA n (k - 1)) (k - 1 - 0 - (k - 1)) (by omega) (by omega) =
      P.jwPA n (k - 1) := by
    rw [P.atPos_congr_lr rfl (by omega : k - 1 - 0 - (k - 1) = 0), P.atPos_zero_zero]
  rw [h0, P.comp_assoc] at h
  exact h.symm

private lemma d2nTensorXBase_cup_jwPA_tensor_abs (P : UnshadedPlanarAlgebra) {n : ℕ}
    (hn : 2 ≤ n) (hδ : P.comp P.cup P.cap = d2nDelta n • P.id 0) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 4 * n - 4) :
    P.comp (P.atPos (k - 1) P.cup 0 (by omega) (by omega))
        (P.tensor (P.jwPA n k) (P.id 1)) =
      P.comp (P.jwPA n (k - 1))
        (P.comp (P.atPos (k - 1) P.cup 0 (by omega) (by omega))
          (P.tensor (P.jwPA n k) (P.id 1))) := by
  have h := atPos_jwPA_comp_of_cup_eq_zero P n (k := 0) (m := k - 1) (M := k - 1) (by omega)
    (P.comp (P.atPos (k - 1) P.cup 0 (by omega) (by omega)) (P.tensor (P.jwPA n k) (P.id 1)))
    (fun j hj ↦ by
      rw [← P.comp_assoc]
      have hpos : P.atPos (0 + j) P.cup (k - 1 - (0 + j) - 2)
          (by omega : 0 + j + 0 + (k - 1 - (0 + j) - 2) = k - 1 - 2)
          (by omega : 0 + j + 2 + (k - 1 - (0 + j) - 2) = k - 1) =
          P.atPos j P.cup (k - 1 - j - 2)
            (by omega : j + 0 + (k - 1 - j - 2) = k - 1 - 2)
            (by omega : j + 2 + (k - 1 - j - 2) = k - 1) :=
        P.atPos_congr_lr (Nat.zero_add j) (by omega) _ _ _
      rw [hpos]
      have hcomm := P.atPos_comm j P.cup (k - 1 - j - 2) P.cup 0
        (by omega : j + 0 + ((k - 1 - j - 2) + 0 + 0) = k - 1 - 2)
        (by omega : j + 2 + ((k - 1 - j - 2) + 0 + 0) = k - 1)
        (by omega : j + 0 + (k - 1 - j - 2) + 2 + 0 = k - 1)
        (by omega : j + 2 + (k - 1 - j - 2) + 2 + 0 = k + 1)
      rw [P.atPos_congr_lr rfl (by omega : k - 1 - j - 2 + 0 + 0 = k - 1 - j - 2),
        P.atPos_congr_lr (by omega : j + 2 + (k - 1 - j - 2) = k - 1) rfl,
        P.atPos_congr_lr (by omega : j + 0 + (k - 1 - j - 2) = k - 3) rfl,
        P.atPos_congr_lr rfl (by omega : k - 1 - j - 2 + 2 + 0 = k - j - 1)] at hcomm
      rw [hcomm, P.comp_assoc]
      have hcomp := P.atPos_comp 0
        (P.atPos j P.cup (k - j - 2) (by omega : j + 0 + (k - j - 2) = k - 2)
          (by omega : j + 2 + (k - j - 2) = k))
        (P.jwPA n k) 1 (by omega : 0 + (k - 2) + 1 = k - 1)
        (by omega : 0 + k + 1 = k + 1) (by omega : 0 + k + 1 = k + 1)
      rw [P.atPos_atPos, d2nTensorXBase_atPos_zero_one_eq_tensor,
        P.atPos_congr_lr (by omega : 0 + j = j) (by omega : k - j - 2 + 1 = k - j - 1)] at hcomp
      rw [hcomp, P.atPos_cup_comp_jwPA hδ (by omega) (by omega), P.atPos_zero,
        P.comp_zero_right])
  have h0 : P.atPos 0 (P.jwPA n (k - 1)) (k - 1 - 0 - (k - 1)) (by omega) (by omega) =
      P.jwPA n (k - 1) := by
    rw [P.atPos_congr_lr rfl (by omega : k - 1 - 0 - (k - 1) = 0), P.atPos_zero_zero]
  rw [h0] at h
  exact h.symm

private lemma d2nTensorXBase_wenzl_g1_f1 (P : UnshadedPlanarAlgebra) {n : ℕ}
    (hn : 2 ≤ n) (hδ : P.comp P.cup P.cap = d2nDelta n • P.id 0) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 4 * n - 4) :
    P.comp
        (P.comp (P.atPos (k - 1) P.cup 0 (by omega : (k - 1) + 0 + 0 = k - 1)
            (by omega : (k - 1) + 2 + 0 = k + 1))
          (P.tensor (P.jwPA n k) (P.id 1)))
        ((qNum n k * Ring.inverse (qNum n (k + 1))) •
          P.comp (P.tensor (P.jwPA n k) (P.id 1))
            (P.atPos (k - 1) P.cap 0 (by omega : (k - 1) + 2 + 0 = k + 1)
              (by omega : (k - 1) + 0 + 0 = k - 1))) =
      P.jwPA n (k - 1) := by
  set m := k - 1
  have hm : k = m + 1 := by omega
  rw [P.comp_smul_right, P.comp_assoc, ← P.comp_assoc (P.tensor (P.jwPA n k) (P.id 1)),
    P.tensor_comp, P.jwPA_idem hδ (by omega), P.id_comp,
    ← d2nTensorXBase_atPos_zero_one_eq_tensor,
    d2nTensorXBase_atPos_cup_comp_atPos_comp_cap_cast P hm (P.jwPA n k), P.castHom_jwPA n hm,
    P.rightPartialTrace_jwPA hδ (by omega), smul_smul]
  have hmul : (qNum n k * Ring.inverse (qNum n (k + 1))) *
      (qNum n (m + 2) * Ring.inverse (qNum n (m + 1))) = 1 := by
    rw [congrArg (qNum n) hm.symm, congrArg (qNum n) (by omega : m + 2 = k + 1),
      mul_assoc, ← mul_assoc (Ring.inverse (qNum n (k + 1))),
      Ring.inverse_mul_cancel _ (isUnit_qNum (by omega) (by omega)), one_mul,
      Ring.mul_inverse_cancel _ (isUnit_qNum (by omega) (by omega))]
  rw [hmul, one_smul]

private lemma d2nTensorXBase_wenzl_sum (P : UnshadedPlanarAlgebra) {n : ℕ}
    (hn : 2 ≤ n) (hδ : P.comp P.cup P.cap = d2nDelta n • P.id 0) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 4 * n - 4) :
    P.comp
        ((qNum n k * Ring.inverse (qNum n (k + 1))) •
          P.comp (P.tensor (P.jwPA n k) (P.id 1))
            (P.atPos (k - 1) P.cap 0 (by omega : (k - 1) + 2 + 0 = k + 1)
              (by omega : (k - 1) + 0 + 0 = k - 1)))
        (P.comp (P.atPos (k - 1) P.cup 0 (by omega : (k - 1) + 0 + 0 = k - 1)
            (by omega : (k - 1) + 2 + 0 = k + 1))
          (P.tensor (P.jwPA n k) (P.id 1))) +
      P.comp (P.jwPA n (k + 1)) (P.jwPA n (k + 1)) =
      P.tensor (P.jwPA n k) (P.id 1) := by
  set m := k - 1
  have hm : k = m + 1 := by omega
  rw [P.jwPA_idem hδ (by omega), P.comp_smul_left, P.comp_assoc,
    ← P.comp_assoc (P.atPos (k - 1) P.cap 0 _ _)]
  have he : P.comp (P.atPos (k - 1) P.cap 0 (by omega : (k - 1) + 2 + 0 = k + 1)
        (by omega : (k - 1) + 0 + 0 = k - 1))
      (P.atPos (k - 1) P.cup 0 (by omega : (k - 1) + 0 + 0 = k - 1)
        (by omega : (k - 1) + 2 + 0 = k + 1)) = P.eAt (k + 1) (k - 1) (by omega) := by
    rw [P.eAt_eq_comp_cap_cup]
    congr 1 <;> exact P.atPos_congr_lr rfl (by omega) _ _ _
  rw [he]
  have hsucc : P.jwPA n (k + 1) =
      P.tensor (P.jwPA n k) (P.id 1) -
        (qNum n k * Ring.inverse (qNum n (k + 1))) •
          P.comp (P.tensor (P.jwPA n k) (P.id 1))
            (P.comp (P.eAt (k + 1) (k - 1) (by omega)) (P.tensor (P.jwPA n k) (P.id 1))) := by
    have hw := P.jwPA_succ_succ n m
    have haux : ∀ (x : ℕ) (hx : m + 1 = x),
        P.jwPA n (x + 1) = P.tensor (P.jwPA n x) (P.id 1) -
          (qNum n x * Ring.inverse (qNum n (x + 1))) •
            P.comp (P.tensor (P.jwPA n x) (P.id 1))
              (P.comp (P.eAt (x + 1) (x - 1) (by omega)) (P.tensor (P.jwPA n x) (P.id 1))) := by
      intro x hx; subst hx
      simpa only [d2nTensorXBase_atPos_zero_one_eq_tensor, Nat.add_sub_cancel] using hw
    exact haux k hm.symm
  rw [hsucc, add_sub_cancel]

/-- General Wenzl decomposition in `Mat(C_P)`: for any `1 ≤ k ≤ 4n - 4` in an unshaded planar
algebra `P` with loop value `d2nDelta n`,
`[f^{(k)} ⊗ X] ≅ [f^{(k - 1)}, f^{(k + 1)}]`. -/
noncomputable def matIsoJwTensorXGeneral (P : UnshadedPlanarAlgebra) {n : ℕ} (hn : 2 ≤ n)
    (hδ : P.comp P.cup P.cap = d2nDelta n • P.id 0) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 4 * n - 4) :
    MatIso
      [ProjObj.tensor ⟨k, P.jwPA n k, P.jwPA_idem hδ (by omega)⟩ (ProjObj.X P)]
      [⟨k - 1, P.jwPA n (k - 1), P.jwPA_idem hδ (by omega)⟩,
       ⟨k + 1, P.jwPA n (k + 1), P.jwPA_idem hδ (by omega)⟩] :=
  let πk : ProjObj P := ⟨k, P.jwPA n k, P.jwPA_idem hδ (by omega)⟩
  let πkX : ProjObj P := πk.tensor (ProjObj.X P)
  let πm : ProjObj P := ⟨k - 1, P.jwPA n (k - 1), P.jwPA_idem hδ (by omega)⟩
  let πp : ProjObj P := ⟨k + 1, P.jwPA n (k + 1), P.jwPA_idem hδ (by omega)⟩
  let c : ℂ := qNum n k * Ring.inverse (qNum n (k + 1))
  have habsL := d2nTensorXBase_jwPA_tensor_comp_succ P hn hδ hk2
  have habsR := d2nTensorXBase_jwPA_succ_comp_tensor P hn hδ hk2
  have hcap_f := d2nTensorXBase_jwPA_tensor_cap_abs P hn hδ hk1 hk2
  have hcup_g := d2nTensorXBase_cup_jwPA_tensor_abs P hn hδ hk1 hk2
  have hjwp : P.comp (P.jwPA n (k + 1)) (P.jwPA n (k + 1)) = P.jwPA n (k + 1) :=
    P.jwPA_idem hδ (by omega)
  let f₁v : P.Hom (k + 1) (k - 1) :=
    c • P.comp (P.tensor (P.jwPA n k) (P.id 1))
      (P.atPos (k - 1) P.cap 0 (by omega : (k - 1) + 2 + 0 = k + 1)
        (by omega : (k - 1) + 0 + 0 = k - 1))
  let f₂v : P.Hom (k + 1) (k + 1) := P.jwPA n (k + 1)
  let g₁v : P.Hom (k - 1) (k + 1) :=
    P.comp (P.atPos (k - 1) P.cup 0 (by omega : (k - 1) + 0 + 0 = k - 1)
      (by omega : (k - 1) + 2 + 0 = k + 1)) (P.tensor (P.jwPA n k) (P.id 1))
  let g₂v : P.Hom (k + 1) (k + 1) := P.jwPA n (k + 1)
  let f₁ : ProjHom πkX πm := ⟨f₁v, ProjHom.mem_iff.mpr
    ⟨by change P.comp (P.tensor (P.jwPA n k) (P.id 1)) f₁v = f₁v -- source projection fixes `f₁v`
        dsimp only [f₁v]; rw [P.comp_smul_right, ← P.comp_assoc, P.tensor_comp,
          P.jwPA_idem hδ (by omega), P.id_comp],
     by change P.comp f₁v (P.jwPA n (k - 1)) = f₁v -- target projection fixes `f₁v`
        dsimp only [f₁v]; rw [P.comp_smul_left, P.comp_assoc, ← hcap_f]⟩⟩
  let f₂ : ProjHom πkX πp := ⟨f₂v, ProjHom.mem_iff.mpr ⟨habsL, hjwp⟩⟩
  let g₁ : ProjHom πm πkX := ⟨g₁v, ProjHom.mem_iff.mpr
    -- target projection fixes `g₁v`
    ⟨hcup_g.symm, by change P.comp g₁v (P.tensor (P.jwPA n k) (P.id 1)) = g₁v
                     dsimp only [g₁v]; rw [P.comp_assoc, P.tensor_comp,
                       P.jwPA_idem hδ (by omega), P.id_comp]⟩⟩
  let g₂ : ProjHom πp πkX := ⟨g₂v, ProjHom.mem_iff.mpr ⟨hjwp, habsR⟩⟩
  have h12 : P.comp g₁v f₂v = 0 := by
    dsimp only [g₁v, f₂v]; rw [P.comp_assoc, habsL,
      P.atPos_congr_lr rfl (by omega : 0 = k + 1 - (k - 1) - 2) _ _ _,
      P.atPos_cup_comp_jwPA hδ (m := k + 1) (by omega) (by omega)]
  have h21 : P.comp g₂v f₁v = 0 := by
    dsimp only [g₂v, f₁v]; rw [P.comp_smul_right, ← P.comp_assoc, habsR,
      P.atPos_congr_lr rfl (by omega : 0 = k + 1 - (k - 1) - 2) _ _ _,
      P.jwPA_comp_atPos_cap hδ (m := k + 1) (by omega) (by omega), smul_zero]
  { hom := fun i j ↦ match i, j with | ⟨0, _⟩, ⟨0, _⟩ => f₁ | ⟨0, _⟩, ⟨1, _⟩ => f₂
    inv := fun i j ↦ match i, j with | ⟨0, _⟩, ⟨0, _⟩ => g₁ | ⟨1, _⟩, ⟨0, _⟩ => g₂
    hom_inv := by
      funext i j; rcases i with ⟨_ | i, hi⟩
      · rcases j with ⟨_ | j, hj⟩
        · rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_left rfl]
          -- composite entry as a sum over `Fin 2`
          change (∑ r : Fin 2, _) = _; rw [Fin.sum_univ_two]
          apply ProjHom.ext
          rw [Submodule.coe_add, ProjHom.comp_val, ProjHom.comp_val, ProjHom.eqCast_rfl,
            ProjHom.id_val]
          exact d2nTensorXBase_wenzl_sum P hn hδ hk1 hk2
        · simp only [List.length_cons, List.length_nil] at hj; omega
      · simp only [List.length_cons, List.length_nil] at hi; omega
    inv_hom := by
      funext i j; rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩
      · rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_left rfl]
        change (∑ r : Fin 1, _) = _; rw [Fin.sum_univ_one] -- composite entry as a sum over `Fin 1`
        exact ProjHom.ext (by
          rw [ProjHom.comp_val, ProjHom.eqCast_rfl, ProjHom.id_val]
          exact d2nTensorXBase_wenzl_g1_f1 P hn hδ hk1 hk2)
      · rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_right (by intro h; simp at h)]
        change (∑ r : Fin 1, _) = _; rw [Fin.sum_univ_one] -- composite entry as a sum over `Fin 1`
        exact ProjHom.ext (by rw [ProjHom.comp_val, ZeroMemClass.coe_zero]; exact h12)
      · simp only [List.length_cons, List.length_nil] at hj; omega
      · rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_right (by intro h; simp at h)]
        change (∑ r : Fin 1, _) = _; rw [Fin.sum_univ_one] -- composite entry as a sum over `Fin 1`
        exact ProjHom.ext (by rw [ProjHom.comp_val, ZeroMemClass.coe_zero]; exact h21)
      · rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_left rfl]
        change (∑ r : Fin 1, _) = _; rw [Fin.sum_univ_one] -- composite entry as a sum over `Fin 1`
        exact ProjHom.ext (by rw [ProjHom.comp_val, ProjHom.eqCast_rfl, ProjHom.id_val]; exact hjwp)
      · simp only [List.length_cons, List.length_nil] at hj; omega
      all_goals (simp only [List.length_cons, List.length_nil] at hi; omega) }

/-- **Lemma 4.11 (`LemmasB1`)**: For `1 ≤ k ≤ 2n - 4`,
`f^{(k)} ⊗ f^{(1)} ≅ f^{(k - 1)} ⊕ f^{(k + 1)}` in `Mat(C_{D_{2n}})`. -/
noncomputable def matIsoJwTensorX (n : ℕ) (hn : 2 ≤ n) (k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n - 4) :
    MatIso
      [(d2nObj n hn (.jw ⟨k, by omega⟩)).tensor (ProjObj.X (D2nPA n hn))]
      [d2nObj n hn (.jw ⟨k - 1, by omega⟩), d2nObj n hn (.jw ⟨k + 1, by omega⟩)] :=
  matIsoJwTensorXGeneral (D2nPA n hn) hn (d2nPA_delta n hn) hk1 (by omega)

lemma matIso_jw_tensor_X_general_hom_eq_adj (P : UnshadedPlanarAlgebra) [StarPlanarAlgebra P]
    {n : ℕ} (hn : 2 ≤ n) (hδ : P.comp P.cup P.cap = d2nDelta n • P.id 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 4 * n - 4) :
    let e := matIsoJwTensorXGeneral P hn hδ hk1 hk2
    ((e.hom ⟨0, by simp⟩ ⟨0, by simp⟩).val =
      (qNum n k * Ring.inverse (qNum n (k + 1))) •
        StarPlanarAlgebra.adj (e.inv ⟨0, by simp⟩ ⟨0, by simp⟩).val) ∧
    ((e.hom ⟨0, by simp⟩ ⟨1, by simp⟩).val =
      StarPlanarAlgebra.adj (e.inv ⟨1, by simp⟩ ⟨0, by simp⟩).val) := by
  refine ⟨?_, ?_⟩
  -- the entries `f₁`, `g₁` of the iso written out
  · change (qNum n k * Ring.inverse (qNum n (k + 1))) •
        P.comp (P.tensor (P.jwPA n k) (P.id 1))
          (P.atPos (k - 1) P.cap 0 (by omega) (by omega)) =
      (qNum n k * Ring.inverse (qNum n (k + 1))) •
        StarPlanarAlgebra.adj
          (P.comp (P.atPos (k - 1) P.cup 0 (by omega) (by omega))
            (P.tensor (P.jwPA n k) (P.id 1)))
    congr 1
    rw [StarPlanarAlgebra.adj_comp, StarPlanarAlgebra.adj_tensor, P.adj_jwPA,
      StarPlanarAlgebra.adj_id, StarPlanarAlgebra.adj_atPos, StarPlanarAlgebra.adj_cup]
  · change P.jwPA n (k + 1) = StarPlanarAlgebra.adj (P.jwPA n (k + 1)) -- unfold star involution
    exact (P.adj_jwPA n (k + 1)).symm

lemma matIso_jw_tensor_X_hom_eq_adj (n : ℕ) (hn : 2 ≤ n) (k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n - 4) :
    let e := matIsoJwTensorX n hn k hk1 hk2
    ((e.hom ⟨0, by simp⟩ ⟨0, by simp⟩).val =
      (qNum n k * Ring.inverse (qNum n (k + 1))) •
        StarPlanarAlgebra.adj (e.inv ⟨0, by simp⟩ ⟨0, by simp⟩).val) ∧
    ((e.hom ⟨0, by simp⟩ ⟨1, by simp⟩).val =
      StarPlanarAlgebra.adj (e.inv ⟨1, by simp⟩ ⟨0, by simp⟩).val) :=
  matIso_jw_tensor_X_general_hom_eq_adj (D2nPA n hn) hn (d2nPA_delta n hn) hk1 (by omega)

private lemma d2nTensorXBase_projP_jwPA_abs (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp (projP n hn) ((D2nPA n hn).jwPA n (2 * n - 2)) = projP n hn ∧
    (D2nPA n hn).comp ((D2nPA n hn).jwPA n (2 * n - 2)) (projP n hn) = projP n hn :=
  ⟨by rw [projP_eq, (D2nPA n hn).comp_smul_left, (D2nPA n hn).comp_add_left,
        (D2nPA n hn).jwPA_idem (d2nPA_delta n hn) (by omega), genSSquare_comp_jwPA n hn],
   by rw [projP_eq, (D2nPA n hn).comp_smul_right, (D2nPA n hn).comp_add_right,
        (D2nPA n hn).jwPA_idem (d2nPA_delta n hn) (by omega), jwPA_comp_genSSquare n hn]⟩

private lemma d2nTensorXBase_projQ_jwPA_abs (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp (projQ n hn) ((D2nPA n hn).jwPA n (2 * n - 2)) = projQ n hn ∧
    (D2nPA n hn).comp ((D2nPA n hn).jwPA n (2 * n - 2)) (projQ n hn) = projQ n hn :=
  ⟨by rw [projQ_eq, (D2nPA n hn).comp_smul_left, (D2nPA n hn).comp_sub_left,
        (D2nPA n hn).jwPA_idem (d2nPA_delta n hn) (by omega), genSSquare_comp_jwPA n hn],
   by rw [projQ_eq, (D2nPA n hn).comp_smul_right, (D2nPA n hn).comp_sub_right,
        (D2nPA n hn).jwPA_idem (d2nPA_delta n hn) (by omega), jwPA_comp_genSSquare n hn]⟩

private lemma d2nTensorXBase_jwLast_abs_cast (n : ℕ) (hn : 2 ≤ n)
    (q : (D2nPA n hn).Hom (2 * n - 2) (2 * n - 2))
    (hqr : (D2nPA n hn).comp q ((D2nPA n hn).jwPA n (2 * n - 2)) = q)
    (hql : (D2nPA n hn).comp ((D2nPA n hn).jwPA n (2 * n - 2)) q = q) :
    (D2nPA n hn).comp ((D2nPA n hn).tensor ((D2nPA n hn).jwPA n (2 * n - 3)) ((D2nPA n hn).id 1))
        ((D2nPA n hn).castHom (by omega : 2 * n - 2 = 2 * n - 3 + 1) rfl q) =
      (D2nPA n hn).castHom (by omega : 2 * n - 2 = 2 * n - 3 + 1) rfl q ∧
    (D2nPA n hn).comp ((D2nPA n hn).castHom rfl (by omega : 2 * n - 2 = 2 * n - 3 + 1) q)
        ((D2nPA n hn).tensor ((D2nPA n hn).jwPA n (2 * n - 3)) ((D2nPA n hn).id 1)) =
      (D2nPA n hn).castHom rfl (by omega : 2 * n - 2 = 2 * n - 3 + 1) q := by
  have hkm : 2 * n - 2 = 2 * n - 3 + 1 := by omega
  have hcast_l : (D2nPA n hn).comp ((D2nPA n hn).jwPA n (2 * n - 3 + 1))
      ((D2nPA n hn).castHom hkm rfl q) = (D2nPA n hn).castHom hkm rfl q := by
    rw [← (D2nPA n hn).castHom_jwPA n hkm, (D2nPA n hn).castHom_comp hkm hkm rfl, hql]
  have hcast_r : (D2nPA n hn).comp ((D2nPA n hn).castHom rfl hkm q)
      ((D2nPA n hn).jwPA n (2 * n - 3 + 1)) = (D2nPA n hn).castHom rfl hkm q := by
    rw [← (D2nPA n hn).castHom_jwPA n hkm, (D2nPA n hn).castHom_comp rfl hkm hkm, hqr]
  have hL := d2nTensorXBase_jwPA_tensor_comp_succ (D2nPA n hn) hn (d2nPA_delta n hn)
    (k := 2 * n - 3) (by omega)
  have hR := d2nTensorXBase_jwPA_succ_comp_tensor (D2nPA n hn) hn (d2nPA_delta n hn)
    (k := 2 * n - 3) (by omega)
  exact ⟨by rw [← hcast_l, ← (D2nPA n hn).comp_assoc, hL, hcast_l],
    by rw [← hcast_r, (D2nPA n hn).comp_assoc, hR, hcast_r]⟩

private lemma d2nTensorXBase_jwLast_e1_rels (n : ℕ) (hn : 2 ≤ n) :
    let P := D2nPA n hn
    let k := 2 * n - 3
    have hkm1 : k - 1 = 2 * n - 4 := by omega
    let e1 := matIsoJwTensorXGeneral P hn (d2nPA_delta n hn) (k := k) (by omega) (by omega)
    let f1v : P.Hom (k + 1) (k - 1) := (e1.hom ⟨0, by simp⟩ ⟨0, by simp⟩).val
    let g1v : P.Hom (k - 1) (k + 1) := (e1.inv ⟨0, by simp⟩ ⟨0, by simp⟩).val
    P.comp (P.castHom hkm1 rfl g1v) (P.castHom rfl hkm1 f1v) = P.jwPA n (2 * n - 4) ∧
    P.comp (P.castHom hkm1 rfl g1v) (P.jwPA n (k + 1)) = 0 ∧
    P.comp (P.jwPA n (k + 1)) (P.castHom rfl hkm1 f1v) = 0 ∧
    P.comp (P.castHom rfl hkm1 f1v) (P.castHom hkm1 rfl g1v) + P.jwPA n (k + 1) =
      P.tensor (P.jwPA n k) (P.id 1) := by
  dsimp only
  set P := D2nPA n hn
  set k := 2 * n - 3
  have hkm1 : k - 1 = 2 * n - 4 := by omega
  let e1 := matIsoJwTensorXGeneral P hn (d2nPA_delta n hn) (k := k) (by omega) (by omega)
  let f1v : P.Hom (k + 1) (k - 1) := (e1.hom ⟨0, by simp⟩ ⟨0, by simp⟩).val
  let g1v : P.Hom (k - 1) (k + 1) := (e1.inv ⟨0, by simp⟩ ⟨0, by simp⟩).val
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congrFun (congrFun e1.inv_hom ⟨0, by simp⟩) ⟨0, by simp⟩
    rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_left rfl] at h
    -- entry of `h` as a sum over `Fin 1`
    change (∑ r : Fin 1, _) = _ at h; rw [Fin.sum_univ_one] at h
    have hv := congrArg Subtype.val h
    rw [ProjHom.comp_val, ProjHom.eqCast_rfl, ProjHom.id_val] at hv
    exact (P.castHom_comp hkm1 rfl hkm1 g1v f1v).trans
      ((congrArg _ hv).trans (P.castHom_jwPA n hkm1))
  · have h := congrFun (congrFun e1.inv_hom ⟨0, by simp⟩) ⟨1, by simp⟩
    rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_right (by intro hc; simp at hc)] at h
    -- entry of `h` as a sum over `Fin 1`
    change (∑ r : Fin 1, _) = _ at h; rw [Fin.sum_univ_one] at h
    have hv := congrArg Subtype.val h
    rw [ProjHom.comp_val, ZeroMemClass.coe_zero] at hv
    exact (P.castHom_comp_left hkm1 g1v (P.jwPA n (k + 1))).trans
      ((congrArg _ hv).trans (P.castHom_zero ..))
  · have h := congrFun (congrFun e1.inv_hom ⟨1, by simp⟩) ⟨0, by simp⟩
    rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_right (by intro hc; simp at hc)] at h
    -- entry of `h` as a sum over `Fin 1`
    change (∑ r : Fin 1, _) = _ at h; rw [Fin.sum_univ_one] at h
    have hv := congrArg Subtype.val h
    rw [ProjHom.comp_val, ZeroMemClass.coe_zero] at hv
    exact (P.castHom_comp_right hkm1 (P.jwPA n (k + 1)) f1v).trans
      ((congrArg _ hv).trans (P.castHom_zero ..))
  · have h := congrFun (congrFun e1.hom_inv ⟨0, by simp⟩) ⟨0, by simp⟩
    rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_left rfl] at h
    -- entry of `h` as a sum over `Fin 2`
    change (∑ r : Fin 2, _) = _ at h; rw [Fin.sum_univ_two] at h
    have hv := congrArg Subtype.val h
    rw [Submodule.coe_add, ProjHom.comp_val, ProjHom.comp_val, ProjHom.eqCast_rfl,
      ProjHom.id_val] at hv
    -- restate with the identity entry as `jwPA n (k + 1)` and the composite as `P.comp`
    change P.comp (P.castHom rfl hkm1 f1v) (P.castHom hkm1 rfl g1v) + P.jwPA n (k + 1) = _
    rw [P.castHom_comp_mid hkm1, P.castHom_trans, P.castHom_rfl,
      ← P.jwPA_idem (d2nPA_delta n hn) (by omega : k + 1 ≤ 4 * n - 3)]
    exact hv

private lemma d2nTensorXBase_matIso3_inv_hom {P : UnshadedPlanarAlgebra}
    {πX π₁ π₂ π₃ : ProjObj P}
    (f : MatHom [πX] [π₁, π₂, π₃]) (g : MatHom [π₁, π₂, π₃] [πX])
    (h11 : ProjHom.comp (g ⟨0, by simp⟩ ⟨0, by simp⟩) (f ⟨0, by simp⟩ ⟨0, by simp⟩) = ProjHom.id π₁)
    (h12 : ProjHom.comp (g ⟨0, by simp⟩ ⟨0, by simp⟩) (f ⟨0, by simp⟩ ⟨1, by simp⟩) = 0)
    (h13 : ProjHom.comp (g ⟨0, by simp⟩ ⟨0, by simp⟩) (f ⟨0, by simp⟩ ⟨2, by simp⟩) = 0)
    (h21 : ProjHom.comp (g ⟨1, by simp⟩ ⟨0, by simp⟩) (f ⟨0, by simp⟩ ⟨0, by simp⟩) = 0)
    (h22 : ProjHom.comp (g ⟨1, by simp⟩ ⟨0, by simp⟩) (f ⟨0, by simp⟩ ⟨1, by simp⟩) = ProjHom.id π₂)
    (h23 : ProjHom.comp (g ⟨1, by simp⟩ ⟨0, by simp⟩) (f ⟨0, by simp⟩ ⟨2, by simp⟩) = 0)
    (h31 : ProjHom.comp (g ⟨2, by simp⟩ ⟨0, by simp⟩) (f ⟨0, by simp⟩ ⟨0, by simp⟩) = 0)
    (h32 : ProjHom.comp (g ⟨2, by simp⟩ ⟨0, by simp⟩) (f ⟨0, by simp⟩ ⟨1, by simp⟩) = 0)
    (h33 : ProjHom.comp (g ⟨2, by simp⟩ ⟨0, by simp⟩) (f ⟨0, by simp⟩ ⟨2, by simp⟩) =
      ProjHom.id π₃) :
    MatHom.comp g f = MatHom.id [π₁, π₂, π₃] := by
  funext i j
  have h0 : ∀ (a b : Fin 3), a ≠ b →
      (MatHom.id _ : MatHom [π₁, π₂, π₃] [π₁, π₂, π₃]) a b = 0 := fun _ _ hne ↦ by
    rw [MatHom.id_apply, dite_eq_right hne]
  rcases i with ⟨_ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | j, hj⟩
  · rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_left rfl]
    change (∑ r : Fin 1, _) = _; rw [Fin.sum_univ_one, ProjHom.eqCast_rfl]; exact h11 -- sum over 1
  · rw [MatHom.comp_apply, h0 _ _ (by intro hc; simp at hc)]
    change (∑ r : Fin 1, _) = _; rw [Fin.sum_univ_one]; exact h12 -- sum over 1
  · rw [MatHom.comp_apply, h0 _ _ (by intro hc; simp at hc)]
    change (∑ r : Fin 1, _) = _; rw [Fin.sum_univ_one]; exact h13 -- sum over 1
  · simp only [List.length_cons, List.length_nil] at hj; omega
  · rw [MatHom.comp_apply, h0 _ _ (by intro hc; simp at hc)]
    change (∑ r : Fin 1, _) = _; rw [Fin.sum_univ_one]; exact h21 -- sum over 1
  · rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_left rfl]
    change (∑ r : Fin 1, _) = _; rw [Fin.sum_univ_one, ProjHom.eqCast_rfl]; exact h22 -- sum over 1
  · rw [MatHom.comp_apply, h0 _ _ (by intro hc; simp at hc)]
    change (∑ r : Fin 1, _) = _; rw [Fin.sum_univ_one]; exact h23 -- sum over 1
  · simp only [List.length_cons, List.length_nil] at hj; omega
  · rw [MatHom.comp_apply, h0 _ _ (by intro hc; simp at hc)]
    change (∑ r : Fin 1, _) = _; rw [Fin.sum_univ_one]; exact h31 -- sum over 1
  · rw [MatHom.comp_apply, h0 _ _ (by intro hc; simp at hc)]
    change (∑ r : Fin 1, _) = _; rw [Fin.sum_univ_one]; exact h32 -- sum over 1
  · rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_left rfl]
    change (∑ r : Fin 1, _) = _; rw [Fin.sum_univ_one, ProjHom.eqCast_rfl]; exact h33 -- sum over 1
  · simp only [List.length_cons, List.length_nil] at hj; omega
  all_goals (simp only [List.length_cons, List.length_nil] at hi; omega)

/-- **Lemma 4.12 (`LemmasB2`)**: `f^{(2n - 3)} ⊗ f^{(1)} ≅ f^{(2n - 4)} ⊕ P ⊕ Q`
in `Mat(C_{D_{2n}})`. -/
noncomputable def matIsoJwLastTensorX (n : ℕ) (hn : 2 ≤ n) :
    MatIso
      [(d2nObj n hn (.jw ⟨2 * n - 3, by omega⟩)).tensor (ProjObj.X (D2nPA n hn))]
      [d2nObj n hn (.jw ⟨2 * n - 4, by omega⟩), d2nObj n hn .P, d2nObj n hn .Q] :=
  let P := D2nPA n hn
  let k := 2 * n - 3
  let m := 2 * n - 2
  have hkm : k + 1 = m := by omega
  have hkm1 : k - 1 = 2 * n - 4 := by omega
  let e1 := matIsoJwTensorXGeneral P hn (d2nPA_delta n hn) (k := k) (by omega) (by omega)
  let πkX : ProjObj P := (d2nObj n hn (.jw ⟨k, by omega⟩)).tensor (ProjObj.X P)
  let πm : ProjObj P := d2nObj n hn (.jw ⟨2 * n - 4, by omega⟩)
  let πP : ProjObj P := d2nObj n hn .P
  let πQ : ProjObj P := d2nObj n hn .Q
  let f1v : P.Hom (k + 1) (k - 1) := (e1.hom ⟨0, by simp⟩ ⟨0, by simp⟩).val
  let g1v : P.Hom (k - 1) (k + 1) := (e1.inv ⟨0, by simp⟩ ⟨0, by simp⟩).val
  let f₁ : ProjHom πkX πm := ⟨P.castHom rfl hkm1 f1v, ProjHom.mem_iff.mpr
    ⟨by dsimp only [πkX, πm, ProjObj.tensor, ProjObj.X, d2nObj]; rw [P.castHom_comp_right]
        exact congrArg (P.castHom rfl hkm1)
          (ProjHom.mem_iff.mp (e1.hom ⟨0, by simp⟩ ⟨0, by simp⟩).property).left,
     by dsimp only [πkX, πm, ProjObj.tensor, ProjObj.X, d2nObj]
        rw [← P.castHom_jwPA n hkm1, P.castHom_comp rfl hkm1 hkm1]
        exact congrArg (P.castHom rfl hkm1)
          (ProjHom.mem_iff.mp (e1.hom ⟨0, by simp⟩ ⟨0, by simp⟩).property).right⟩⟩
  let g₁ : ProjHom πm πkX := ⟨P.castHom hkm1 rfl g1v, ProjHom.mem_iff.mpr
    ⟨by dsimp only [πkX, πm, ProjObj.tensor, ProjObj.X, d2nObj]
        rw [← P.castHom_jwPA n hkm1, P.castHom_comp hkm1 hkm1 rfl]
        exact congrArg (P.castHom hkm1 rfl)
          (ProjHom.mem_iff.mp (e1.inv ⟨0, by simp⟩ ⟨0, by simp⟩).property).left,
     by dsimp only [πkX, πm, ProjObj.tensor, ProjObj.X, d2nObj]; rw [P.castHom_comp_left]
        exact congrArg (P.castHom hkm1 rfl)
          (ProjHom.mem_iff.mp (e1.inv ⟨0, by simp⟩ ⟨0, by simp⟩).property).right⟩⟩
  have hP := d2nTensorXBase_projP_jwPA_abs n hn
  have hQ := d2nTensorXBase_projQ_jwPA_abs n hn
  have habsP := d2nTensorXBase_jwLast_abs_cast n hn (projP n hn) hP.left hP.right
  have habsQ := d2nTensorXBase_jwLast_abs_cast n hn (projQ n hn) hQ.left hQ.right
  let fP : ProjHom πkX πP := ⟨P.castHom hkm.symm rfl (projP n hn), ProjHom.mem_iff.mpr
    ⟨habsP.left, (P.castHom_comp_left hkm.symm (projP n hn) (projP n hn)).trans
      (congrArg _ (projP_idem n hn))⟩⟩
  let gP : ProjHom πP πkX := ⟨P.castHom rfl hkm.symm (projP n hn), ProjHom.mem_iff.mpr
    ⟨(P.castHom_comp_right hkm.symm (projP n hn) (projP n hn)).trans
      (congrArg _ (projP_idem n hn)), habsP.right⟩⟩
  let fQ : ProjHom πkX πQ := ⟨P.castHom hkm.symm rfl (projQ n hn), ProjHom.mem_iff.mpr
    ⟨habsQ.left, (P.castHom_comp_left hkm.symm (projQ n hn) (projQ n hn)).trans
      (congrArg _ (projQ_idem n hn))⟩⟩
  let gQ : ProjHom πQ πkX := ⟨P.castHom rfl hkm.symm (projQ n hn), ProjHom.mem_iff.mpr
    ⟨(P.castHom_comp_right hkm.symm (projQ n hn) (projQ n hn)).trans
      (congrArg _ (projQ_idem n hn)), habsQ.right⟩⟩
  have hrels := d2nTensorXBase_jwLast_e1_rels n hn
  have h1_pq : ∀ (q : P.Hom m m), P.comp (P.jwPA n m) q = q →
      P.comp (P.castHom hkm1 rfl g1v) (P.castHom hkm.symm rfl q) = 0 := fun q hq ↦ by
    have hc : P.comp (P.jwPA n (k + 1)) (P.castHom hkm.symm rfl q) = P.castHom hkm.symm rfl q := by
      rw [← P.castHom_jwPA n hkm.symm, P.castHom_comp hkm.symm hkm.symm rfl, hq]
    rw [← hc, ← P.comp_assoc, hrels.right.left, P.comp_zero_left]
  have hpq_1 : ∀ (q : P.Hom m m), P.comp q (P.jwPA n m) = q →
      P.comp (P.castHom rfl hkm.symm q) (P.castHom rfl hkm1 f1v) = 0 := fun q hq ↦ by
    have hc : P.comp (P.castHom rfl hkm.symm q) (P.jwPA n (k + 1)) = P.castHom rfl hkm.symm q := by
      rw [← P.castHom_jwPA n hkm.symm, P.castHom_comp rfl hkm.symm hkm.symm, hq]
    rw [← hc, P.comp_assoc, hrels.right.right.left, P.comp_zero_right]
  { hom := fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => f₁ | ⟨0, _⟩, ⟨1, _⟩ => fP | ⟨0, _⟩, ⟨2, _⟩ => fQ
    inv := fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => g₁ | ⟨1, _⟩, ⟨0, _⟩ => gP | ⟨2, _⟩, ⟨0, _⟩ => gQ
    hom_inv := by
      funext i j; rcases i with ⟨_ | i, hi⟩
      · rcases j with ⟨_ | j, hj⟩
        · rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_left rfl]
          change (∑ r : Fin 3, _) = _; rw [Fin.sum_univ_three]; apply ProjHom.ext -- sum over 3
          rw [Submodule.coe_add, Submodule.coe_add, ProjHom.comp_val, ProjHom.comp_val,
            ProjHom.comp_val, ProjHom.eqCast_rfl, ProjHom.id_val]
          have hpq : P.comp (P.castHom hkm.symm rfl (projP n hn))
                (P.castHom rfl hkm.symm (projP n hn)) +
              P.comp (P.castHom hkm.symm rfl (projQ n hn))
                (P.castHom rfl hkm.symm (projQ n hn)) = P.jwPA n (k + 1) := by
            rw [P.castHom_comp hkm.symm rfl hkm.symm, P.castHom_comp hkm.symm rfl hkm.symm,
              projP_idem n hn, projQ_idem n hn, ← P.castHom_add, projP_add_projQ n hn,
              P.castHom_jwPA n hkm.symm]
          -- the `Fin 3` sum with the entries `f₁`, `fP`, `fQ`, `g₁`, `gP`, `gQ` written out
          change (P.comp (P.castHom rfl hkm1 f1v) (P.castHom hkm1 rfl g1v) +
              P.comp (P.castHom hkm.symm rfl (projP n hn)) (P.castHom rfl hkm.symm (projP n hn))) +
            P.comp (P.castHom hkm.symm rfl (projQ n hn)) (P.castHom rfl hkm.symm (projQ n hn)) =
            P.tensor (P.jwPA n k) (P.id 1)
          rw [add_assoc, hpq]; exact hrels.right.right.right
        · simp only [List.length_cons, List.length_nil] at hj; omega
      · simp only [List.length_cons, List.length_nil] at hi; omega
    inv_hom := by
      exact d2nTensorXBase_matIso3_inv_hom _ _
        (ProjHom.ext (by rw [ProjHom.comp_val, ProjHom.id_val]; exact hrels.left))
        (ProjHom.ext (by rw [ProjHom.comp_val, ZeroMemClass.coe_zero]; exact h1_pq _ hP.right))
        (ProjHom.ext (by rw [ProjHom.comp_val, ZeroMemClass.coe_zero]; exact h1_pq _ hQ.right))
        (ProjHom.ext (by rw [ProjHom.comp_val, ZeroMemClass.coe_zero]; exact hpq_1 _ hP.left))
        (ProjHom.ext (by
          rw [ProjHom.comp_val, ProjHom.id_val]
          change P.comp (P.castHom rfl hkm.symm (projP n hn)) -- `gP`, `fP` are casts of `projP`
            (P.castHom hkm.symm rfl (projP n hn)) = projP n hn
          rw [P.castHom_comp_mid hkm.symm, P.castHom_trans, P.castHom_rfl, projP_idem n hn]))
        (ProjHom.ext (by
          rw [ProjHom.comp_val, ZeroMemClass.coe_zero]
          -- `gP`, `fQ` are casts of `projP`, `projQ`
          change P.comp (P.castHom rfl hkm.symm (projP n hn))
            (P.castHom hkm.symm rfl (projQ n hn)) = 0
          rw [P.castHom_comp_mid hkm.symm, P.castHom_trans, P.castHom_rfl, projP_comp_projQ n hn]))
        (ProjHom.ext (by rw [ProjHom.comp_val, ZeroMemClass.coe_zero]; exact hpq_1 _ hQ.left))
        (ProjHom.ext (by
          rw [ProjHom.comp_val, ZeroMemClass.coe_zero]
          -- `gQ`, `fP` are casts of `projQ`, `projP`
          change P.comp (P.castHom rfl hkm.symm (projQ n hn))
            (P.castHom hkm.symm rfl (projP n hn)) = 0
          rw [P.castHom_comp_mid hkm.symm, P.castHom_trans, P.castHom_rfl, projQ_comp_projP n hn]))
        (ProjHom.ext (by
          rw [ProjHom.comp_val, ProjHom.id_val]
          change P.comp (P.castHom rfl hkm.symm (projQ n hn)) -- `gQ`, `fQ` are casts of `projQ`
            (P.castHom hkm.symm rfl (projQ n hn)) = projQ n hn
          rw [P.castHom_comp_mid hkm.symm, P.castHom_trans, P.castHom_rfl, projQ_idem n hn])) }

lemma matIso_jw_last_tensor_X_hom_eq_adj (n : ℕ) (hn : 2 ≤ n) :
    let e := matIsoJwLastTensorX n hn
    ((e.hom ⟨0, by simp⟩ ⟨0, by simp⟩).val =
      (qNum n (2 * n - 3) * Ring.inverse (qNum n (2 * n - 2))) •
        StarPlanarAlgebra.adj (e.inv ⟨0, by simp⟩ ⟨0, by simp⟩).val) ∧
    ((e.hom ⟨0, by simp⟩ ⟨1, by simp⟩).val =
      StarPlanarAlgebra.adj (e.inv ⟨1, by simp⟩ ⟨0, by simp⟩).val) ∧
    ((e.hom ⟨0, by simp⟩ ⟨2, by simp⟩).val =
      StarPlanarAlgebra.adj (e.inv ⟨2, by simp⟩ ⟨0, by simp⟩).val) := by
  have hkm : 2 * n - 3 + 1 = 2 * n - 2 := by omega
  have hkm1 : 2 * n - 3 - 1 = 2 * n - 4 := by omega
  refine ⟨?_, ?_, ?_⟩
  · have h := (matIso_jw_tensor_X_general_hom_eq_adj (D2nPA n hn) hn (d2nPA_delta n hn)
      (k := 2 * n - 3) (by omega) (by omega)).left
    let e1 := matIsoJwTensorXGeneral (D2nPA n hn) hn (d2nPA_delta n hn)
      (k := 2 * n - 3) (by omega) (by omega)
    let f1v : (D2nPA n hn).Hom (2 * n - 3 + 1) (2 * n - 3 - 1) :=
      (e1.hom ⟨0, by simp⟩ ⟨0, by simp⟩).val
    let g1v : (D2nPA n hn).Hom (2 * n - 3 - 1) (2 * n - 3 + 1) :=
      (e1.inv ⟨0, by simp⟩ ⟨0, by simp⟩).val
    change (D2nPA n hn).castHom rfl hkm1 f1v = -- entries of `e` are casts of entries of `e1`
      (qNum n (2 * n - 3) * Ring.inverse (qNum n (2 * n - 2))) •
        StarPlanarAlgebra.adj ((D2nPA n hn).castHom hkm1 rfl g1v)
    rw [StarPlanarAlgebra.adj_castHom, ← (D2nPA n hn).castHom_smul, ← hkm]
    exact congrArg ((D2nPA n hn).castHom rfl hkm1) h
  -- the `P` entries of `e` are casts of `projP`
  · change (D2nPA n hn).castHom hkm.symm rfl (projP n hn) =
      StarPlanarAlgebra.adj ((D2nPA n hn).castHom rfl hkm.symm (projP n hn))
    rw [StarPlanarAlgebra.adj_castHom]; exact congrArg _ (adj_d2nObj n hn .P).symm
  -- the `Q` entries of `e` are casts of `projQ`
  · change (D2nPA n hn).castHom hkm.symm rfl (projQ n hn) =
      StarPlanarAlgebra.adj ((D2nPA n hn).castHom rfl hkm.symm (projQ n hn))
    rw [StarPlanarAlgebra.adj_castHom]; exact congrArg _ (adj_d2nObj n hn .Q).symm

/-- Generalization of `rightPartialTrace_comp_rightMate`: for any `S : 0 → a + b`,
`rightPartialTrace a a b (rightMate S ∘ S) = bendRight b a S ∘ bendRight a b S`. -/
lemma rightPartialTrace_comp_rightMate_gen (P : UnshadedPlanarAlgebra) (a b : ℕ)
    (S : P.Hom 0 (a + b)) :
    P.rightPartialTrace a a b (P.comp (P.rightMate S) S) =
      P.comp (P.bendRight b a (P.castHom rfl (Nat.add_comm a b) S)) (P.bendRight a b S) := by
  rw [P.rightPartialTrace_def, P.bendRight_def, P.bendRight_def,
    ← P.atPos_comp 0 (P.rightMate S) S b (by omega) (by omega : 0 + 0 + b = b) (by omega),
    P.comp_assoc (P.atPos 0 (P.rightMate S) b _ _), ← P.comp_assoc]
  congr 1
  have hmate : P.rightMate S = P.comp (P.atPos 0 S (a + b) (by omega) (by omega))
      (P.nestedCap (a + b)) := by
    have h := P.bendRight_zero_left (a + b) (P.castHom rfl (Nat.zero_add (a + b)).symm S)
    rw [P.castHom_trans, P.castHom_rfl] at h
    rw [← h, P.bendRight_def, P.atPos_zero_zero_cast,
      P.atPos_castHom 0 rfl (Nat.zero_add (a + b)).symm S (a + b)
        (by omega : 0 + 0 + (a + b) = a + b)
        (by omega : 0 + (0 + (a + b)) + (a + b) = 0 + (a + b + (a + b))),
      ← P.castHom_atPos 0 S (a + b) (by omega : 0 + 0 + (a + b) = a + b)
        (by omega : 0 + (a + b) + (a + b) = a + b + (a + b)) rfl
        (Nat.zero_add (a + b + (a + b))).symm,
      P.castHom_comp_mid (Nat.zero_add _).symm, P.castHom_trans, P.castHom_rfl]
  rw [hmate, ← P.atPos_comp 0 (P.atPos 0 S (a + b) (by omega) (by omega)) (P.nestedCap (a + b)) b
      _ (by omega : 0 + (a + b + (a + b)) + b = a + b + (a + b) + b) _,
    P.atPos_atPos,
    P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : a + b + b = a + b + b),
    ← P.comp_assoc]
  have hcomm := P.atPos_comm 0 S a (P.nestedCup b) 0
    (by omega : 0 + 0 + (a + 0 + 0) = a)
    (by omega : 0 + (a + b) + (a + 0 + 0) = a + b + a)
    (by omega : 0 + 0 + a + (b + b) + 0 = a + b + b)
    (by omega : 0 + (a + b) + a + (b + b) + 0 = a + b + (a + b) + b)
  rw [P.atPos_congr_lr rfl (by omega : a + 0 + 0 = a),
    P.atPos_congr_lr (by omega : 0 + (a + b) + a = a + b + a) rfl,
    P.atPos_congr_lr (by omega : 0 + 0 + a = a) rfl,
    P.atPos_congr_lr rfl (by omega : a + (b + b) + 0 = a + b + b)] at hcomm
  rw [← hcomm, P.comp_assoc]
  have hsplit : P.nestedCap (a + b) =
      P.castHom (by omega : b + a + (b + a) = a + b + (a + b)) rfl
        (P.comp (P.atPos b (P.nestedCap a) b (by omega) (by omega)) (P.nestedCap b)) := by
    have h := P.nestedCap_add b a
    have haux : ∀ (x y : ℕ) (hxy : x = y),
        P.castHom (by omega : x + x = y + y) rfl (P.nestedCap x) = P.nestedCap y := by
      intro x y hxy; subst hxy; exact P.castHom_rfl _
    rw [← haux (b + a) (a + b) (Nat.add_comm b a), h]
  rw [hsplit, P.atPos_castHom 0 (by omega : b + a + (b + a) = a + b + (a + b)) rfl _ b
      (by omega : 0 + (a + b + (a + b)) + b = a + b + (a + b) + b) (by omega : 0 + 0 + b = b),
    ← P.atPos_comp 0 (P.atPos b (P.nestedCap a) b (by omega : b + (a + a) + b = b + a + (b + a))
        (by omega : b + 0 + b = b + b)) (P.nestedCap b) b
      (by omega : 0 + (b + a + (b + a)) + b = a + b + (a + b) + b)
      (by omega : 0 + (b + b) + b = b + (b + b)) (by omega : 0 + 0 + b = b),
    P.atPos_atPos, P.atPos_congr_lr (by omega : 0 + b = b) (by omega : b + b = b + b),
    ← P.comp_assoc]
  have hc2 := P.atPos_comm b (P.nestedCap a) 0 (P.nestedCup b) 0
    (by omega : b + (a + a) + (0 + 0 + 0) = a + b + a)
    (by omega : b + 0 + (0 + 0 + 0) = b)
    (by omega : b + (a + a) + 0 + (b + b) + 0 = a + b + (a + b) + b)
    (by omega : b + 0 + 0 + (b + b) + 0 = b + (b + b))
  rw [P.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0),
    P.atPos_congr_lr (by omega : b + (a + a) + 0 = a + b + a) rfl,
    P.atPos_congr_lr rfl (by omega : 0 + (b + b) + 0 = b + b),
    P.atPos_congr_lr (by omega : b + 0 + 0 = b) rfl] at hc2
  rw [P.comp_assoc, ← P.comp_assoc (P.atPos (a + b + a) (P.nestedCup b) 0 _ _), ← hc2,
    P.comp_assoc]
  have hzig : P.comp (P.atPos b (P.nestedCup b) 0 (by omega)
        (by omega : b + (b + b) + 0 = b + (b + b)))
      (P.atPos 0 (P.nestedCap b) b (by omega : 0 + (b + b) + b = b + (b + b)) (by omega)) =
      P.id b := by
    have haux : ∀ (x : ℕ) (hx : b + b + b = x),
        P.comp (P.atPos b (P.nestedCup b) 0 (by omega) (by omega : b + (b + b) + 0 = x))
          (P.atPos 0 (P.nestedCap b) b (by omega : 0 + (b + b) + b = x) (by omega)) = P.id b := by
      intro x hx; subst hx; exact P.nested_zig_right b
    exact haux (b + (b + b)) (by omega)
  rw [hzig, P.comp_id]
  have hS : P.atPos 0 (P.castHom rfl (Nat.add_comm a b) S) a
      (by omega : 0 + 0 + a = a) (by omega : 0 + (b + a) + a = b + (a + a)) =
      P.castHom rfl (by omega : a + b + a = b + (a + a))
        (P.atPos 0 S a (by omega : 0 + 0 + a = a) (by omega : 0 + (a + b) + a = a + b + a)) := by
    rw [P.atPos_castHom, P.castHom_atPos]
  rw [hS, P.castHom_comp_mid (by omega : a + b + a = b + (a + a)), P.castHom_atPos]

lemma unbendRight_capAt_top (P : UnshadedPlanarAlgebra) {a i : ℕ}
    (hi : i + 1 < a) (f : P.Hom a a) :
    P.capAt (a + a) i (by omega) (P.unbendRight a a f) =
      P.castHom rfl (by omega : a - 2 + a = a + a - 2)
        (P.unbendRight (a - 2) a
          (P.comp f (P.atPos i P.cap (a - i - 2) (by omega)
            (by omega : i + 0 + (a - i - 2) = a - 2)))) := by
  rw [P.capAt_def, P.unbendRight_def, P.unbendRight_def, ← P.castHom_comp_right, P.comp_assoc]
  congr 1
  rw [P.castHom_atPos]
  have hcomp := P.atPos_comp 0 f
    (P.atPos i P.cap (a - i - 2) (by omega) (by omega : i + 0 + (a - i - 2) = a - 2)) a
    (by omega : 0 + a + a = a + a) (by omega : 0 + a + a = a + a)
    (by omega : 0 + (a - 2) + a = a + a - 2)
  rw [P.atPos_atPos,
    P.atPos_congr_lr (by omega : 0 + i = i) (by omega : a - i - 2 + a = a + a - i - 2)] at hcomp
  exact hcomp

lemma unbendRight_capAt_mid (P : UnshadedPlanarAlgebra) {m a : ℕ}
    (ha : a = m + 1) (f : P.Hom a a) :
    P.capAt (a + a) m (by omega) (P.unbendRight a a f) =
      P.castHom rfl (by omega : m + m = a + a - 2)
        (P.unbendRight m m (P.rightPartialTrace m m 1 (P.castHom ha ha f))) := by
  rw [P.capAt_def, P.unbendRight_def, P.unbendRight_def, P.rightPartialTrace_def,
    P.nestedCup_one, P.nestedCap_one, ← P.castHom_comp_right]
  have hnc : P.nestedCup a =
      P.castHom rfl (by omega : m + 1 + (m + 1) = a + a)
        (P.comp (P.nestedCup m) (P.atPos m P.cup m (by omega) (by omega))) := by
    have h := P.nestedCup_succ m
    have haux : ∀ (x y : ℕ) (hxy : x = y),
        P.nestedCup x = P.castHom rfl (by omega : y + y = x + x) (P.nestedCup y) := by
      intro x y hxy; subst hxy; exact (P.castHom_rfl _).symm
    rw [haux a (m + 1) ha, h]
  rw [hnc, P.castHom_comp_mid (by omega : m + 1 + (m + 1) = a + a), P.comp_assoc, P.comp_assoc]
  congr 1
  rw [P.castHom_atPos,
    ← P.atPos_comp 0 (P.atPos m P.cup 0 (by omega) (by omega : m + 2 + 0 = m + 2))
      (P.comp (P.atPos 0 (P.castHom ha ha f) 1
          (by omega) (by omega : 0 + (m + 1) + 1 = m + 2))
        (P.atPos m P.cap 0 (by omega) (by omega))) m
      (by omega) (by omega : 0 + (m + 2) + m = m + 1 + (m + 1)) (by omega),
    ← P.atPos_comp 0 (P.atPos 0 (P.castHom ha ha f) 1
        (by omega) (by omega : 0 + (m + 1) + 1 = m + 2))
      (P.atPos m P.cap 0 (by omega) (by omega)) m
      (by omega : 0 + (m + 2) + m = m + 1 + (m + 1))
      (by omega : 0 + (m + 2) + m = m + 1 + (m + 1)) (by omega),
    P.atPos_atPos, P.atPos_atPos, P.atPos_atPos,
    P.atPos_congr_lr (by omega : 0 + m = m) (by omega : 0 + m = m),
    P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : 1 + m = a),
    P.atPos_congr_lr (by omega : 0 + m = m) (by omega : 0 + m = a + a - m - 2),
    ← P.castHom_comp_right, ← P.castHom_comp_right, P.castHom_atPos,
    P.atPos_castHom 0 ha ha f a (by omega) (by omega)]
  have haux : ∀ (x₁ x₂ y₁ y₂ : ℕ) (hx₁ : x₁ = a + a) (hx₂ : x₂ = a + a)
      (hy₁ : y₁ = a + a) (hy₂ : y₂ = a + a),
      P.comp (P.atPos m P.cup m (by omega : m + 0 + m = m + m) (by omega : m + 2 + m = x₁))
        (P.comp (P.atPos 0 f a (by omega : 0 + a + a = x₁) (by omega : 0 + a + a = x₂))
          (P.atPos m P.cap (a + a - m - 2) (by omega : m + 2 + (a + a - m - 2) = x₂)
            (by omega : m + 0 + (a + a - m - 2) = a + a - 2))) =
      P.comp (P.atPos m P.cup m (by omega : m + 0 + m = m + m) (by omega : m + 2 + m = y₁))
        (P.comp (P.atPos 0 f a (by omega : 0 + a + a = y₁) (by omega : 0 + a + a = y₂))
          (P.atPos m P.cap (a + a - m - 2) (by omega : m + 2 + (a + a - m - 2) = y₂)
            (by omega : m + 0 + (a + a - m - 2) = a + a - 2))) := by
    intro x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂; subst hx₁; subst hx₂; subst hy₁; subst hy₂; rfl
  exact haux _ _ _ _ (by omega) (by omega) (by omega) (by omega)

lemma unbendRight_capAt_bot (P : UnshadedPlanarAlgebra) {a j' : ℕ}
    (hj' : a ≤ j') (hj'2 : j' + 2 ≤ a + a) (f : P.Hom a a) :
    P.capAt (a + a) j' hj'2 (P.unbendRight a a f) =
      P.castHom rfl (by omega : a + (a - 2) = a + a - 2)
        (P.unbendRight a (a - 2)
          (P.comp (P.atPos (a - 2 - (j' - a)) P.cup (j' - a) (by omega) (by omega)) f)) := by
  set i := j' - a
  rw [P.capAt_def, P.unbendRight_def, P.unbendRight_def, ← P.castHom_comp_right]
  have hcomm := P.atPos_comm 0 f i P.cap (a - i - 2)
    (by omega : 0 + a + (i + 2 + (a - i - 2)) = a + a)
    (by omega : 0 + a + (i + 2 + (a - i - 2)) = a + a)
    (by omega : 0 + a + i + 0 + (a - i - 2) = a + a - 2)
    (by omega : 0 + a + i + 0 + (a - i - 2) = a + a - 2)
  rw [P.atPos_congr_lr rfl (by omega : i + 2 + (a - i - 2) = a),
    P.atPos_congr_lr (by omega : 0 + a + i = j')
      (by omega : a - i - 2 = a + a - j' - 2),
    P.atPos_congr_lr rfl (by omega : i + 0 + (a - i - 2) = a - 2)] at hcomm
  rw [P.comp_assoc, hcomm, ← P.comp_assoc]
  have hslide2 : P.comp (P.nestedCup a)
      (P.atPos j' P.cap (a + a - j' - 2) (by omega : j' + 2 + (a + a - j' - 2) = a + a)
        (by omega : j' + 0 + (a + a - j' - 2) = a + a - 2)) =
    P.comp (P.nestedCup (a - 2))
      (P.atPos 0 (P.atPos (a - 2 - i) P.cup i (by omega : (a - 2 - i) + 0 + i = a - 2)
          (by omega : (a - 2 - i) + 2 + i = a)) (a - 2)
        (by omega) (by omega : 0 + a + (a - 2) = a + a - 2)) := by
    have hs := congrArg (P.castHom rfl (by omega : a + (a - 2) = a + a - 2))
      (P.rightMate_slide_cup_right
        (P.atPos (a - 2 - i) P.cup i (by omega : (a - 2 - i) + 0 + i = a - 2)
          (by omega : (a - 2 - i) + 2 + i = a)))
    rw [P.rightMate_atPos, P.rightMate_cup, P.atPos_atPos,
      P.atPos_congr_lr (by omega : a + i = j')
        (by omega : a - 2 - i + 0 = a + a - j' - 2),
      ← P.castHom_comp_right, ← P.castHom_comp_right, P.castHom_atPos, P.castHom_atPos] at hs
    exact hs
  rw [hslide2, P.comp_assoc]
  congr 1
  rw [P.castHom_atPos, P.atPos_comp 0
    (P.atPos (a - 2 - i) P.cup i (by omega : (a - 2 - i) + 0 + i = a - 2)
      (by omega : (a - 2 - i) + 2 + i = a)) f (a - 2)
    (by omega) (by omega : 0 + a + (a - 2) = a + a - 2)
    (by omega : 0 + a + (a - 2) = a + a - 2)]

end Papers.arxiv_0808_0764
