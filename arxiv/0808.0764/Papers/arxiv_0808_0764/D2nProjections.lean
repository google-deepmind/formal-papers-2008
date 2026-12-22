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

public import Papers.arxiv_0808_0764.ProjectionCategory
public import Papers.arxiv_0808_0764.Consistency

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Section 4.1 (Part 1): Minimal Projections, Duality, and Orthogonality in $D_{2n}$

This module constructs the `2n` minimal projections `{f^{(0)}, ..., f^{(2n - 3)}, P, Q}` of
`D2nPA n hn` and proves the Remark after Theorem 4.7 and Lemmas 4.8-4.10 of Morrison, Peters, and
Snyder,
*Skein theory for the $D_{2n}$ planar algebras* (`arXiv:0808.0764v4`):

* `D2nLabel n`, `d2nAdj n`: the `2n` vertices and edges of the Dynkin diagram `D_{2n}`.
* `projPQ n hn ε`, `projP n hn`, `projQ n hn`, and
  `d2nObj n hn : D2nLabel n → ProjObj (D2nPA n hn)`.
* **the Remark after Theorem 4.7**: self-adjointness (`adj_d2nObj`) and duality (`dual_d2nObj_jw`,
  `dual_d2nObj_P`,
  `dual_d2nObj_Q`) via `rightMate_genSSquare`.
* **Lemma 4.8 (`LemmasA1`)**: minimality of `f^{(k)}` for `0 ≤ k ≤ 2n - 3` (`isMinimalProj_jw`).
* **Lemma 4.9 (`LemmasA2`)**: minimality of `P` and `Q` (`isMinimalProj_P`, `isMinimalProj_Q`).
* **Lemma 4.10 (`lem:no-homs`)**: orthogonality `Hom(A, B) = 0` for distinct minimal projections
  (`d2nObj_orthogonal`).
-/

public section

namespace Papers.arxiv_0808_0764

open UnshadedPlanarAlgebra

/-! ### Part 1: Minimal Projection Labels and Dynkin Diagram `D_{2n}` -/

/-- The `2n` minimal projection labels of `D2nPA n hn`:
`jw k` for `0 ≤ k ≤ 2n - 3`, together with the two split projections `P` and `Q`. -/
inductive D2nLabel (n : ℕ) where
  /-- Jones-Wenzl projection `f^{(k)}` for `0 ≤ k ≤ 2n - 3`. -/
  | jw (k : Fin (2 * n - 2))
  /-- Split projection `P = (f^{(2n - 2)} + S) / 2`. -/
  | P
  /-- Split projection `Q = (f^{(2n - 2)} - S) / 2`. -/
  | Q
  deriving DecidableEq

/-- Equivalence between `D2nLabel n` and `Fin (2 * n - 2) ⊕ Bool`. -/
def d2nLabelEquiv (n : ℕ) : D2nLabel n ≃ Fin (2 * n - 2) ⊕ Bool where
  toFun
    | .jw k => Sum.inl k
    | .P => Sum.inr true
    | .Q => Sum.inr false
  invFun
    | Sum.inl k => .jw k
    | Sum.inr true => .P
    | Sum.inr false => .Q
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with k | (_ | _) <;> rfl

instance (n : ℕ) : Fintype (D2nLabel n) :=
  Fintype.ofEquiv _ (d2nLabelEquiv n).symm

lemma card_d2nLabel {n : ℕ} (hn : 2 ≤ n) : Fintype.card (D2nLabel n) = 2 * n := by
  rw [Fintype.card_congr (d2nLabelEquiv n), Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  omega

/-- Adjacency relation of the Dynkin diagram `D_{2n}` on `D2nLabel n`:
a path `0 - 1 - ... - (2n - 3)` with both `P` and `Q` attached to `2n - 3`. -/
@[expose] def d2nAdj (n : ℕ) : D2nLabel n → D2nLabel n → Prop
  | .jw i, .jw j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .jw i, .P => i.val = 2 * n - 3
  | .jw i, .Q => i.val = 2 * n - 3
  | .P, .jw j => j.val = 2 * n - 3
  | .Q, .jw j => j.val = 2 * n - 3
  | _, _ => False

instance (n : ℕ) : DecidableRel (d2nAdj n) := fun a b ↦ by
  cases a <;> cases b <;> dsimp only [d2nAdj] <;> infer_instance

lemma d2nAdj_symm {n : ℕ} {a b : D2nLabel n} : d2nAdj n a b ↔ d2nAdj n b a := by
  cases a <;> cases b <;> simp only [d2nAdj, or_comm]

/-! ### Part 2: Algebraic Properties of `genSSquare`, `projP`, and `projQ` -/

/-- `genSSquare n hn` kills every top adjacent cap. -/
lemma genSSquare_comp_atPos_cap (n : ℕ) (hn : 2 ≤ n) (i : ℕ) (hi : i + 1 < 2 * n - 2) :
    (D2nPA n hn).comp (genSSquare n hn)
      ((D2nPA n hn).atPos i (D2nPA n hn).cap (2 * n - 2 - i - 2) (by omega)
        (by omega : i + 0 + (2 * n - 2 - i - 2) = 2 * n - 2 - 2)) = 0 := by
  rw [genSSquare_def]
  set P := D2nPA n hn
  set m := 2 * n - 2
  have hm : 4 * n - 4 = m + m := by omega
  rw [P.bendRight_def, P.comp_assoc]
  have hcomm := P.atPos_comm i P.cap (m - i - 2) (P.nestedCap m) 0
    (by omega : i + 2 + ((m - i - 2) + (m + m) + 0) = m + (m + m))
    (by omega : i + 0 + ((m - i - 2) + (m + m) + 0) = (m - 2) + (m + m))
    (by omega : i + 2 + (m - i - 2) + 0 + 0 = m)
    (by omega : i + 0 + (m - i - 2) + 0 + 0 = m - 2)
  rw [P.atPos_congr_lr rfl (by omega : m - i - 2 + (m + m) + 0 = (m - i - 2) + (m + m)),
    P.atPos_congr_lr (by omega : i + 2 + (m - i - 2) = m) rfl,
    P.atPos_congr_lr rfl (by omega : m - i - 2 + 0 + 0 = m - i - 2),
    P.atPos_congr_lr (by omega : i + 0 + (m - i - 2) = m - 2) rfl] at hcomm
  rw [← hcomm, ← P.comp_assoc]
  have hleft : P.comp (P.atPos 0 (P.castHom rfl hm (genS n hn)) m (by omega)
      (by omega : 0 + (m + m) + m = m + (m + m)))
      (P.atPos i P.cap (m - i - 2 + (m + m))
        (by omega : i + 2 + (m - i - 2 + (m + m)) = m + (m + m))
        (by omega : i + 0 + (m - i - 2 + (m + m)) = m - 2 + (m + m))) =
      P.atPos 0 (P.comp (P.castHom rfl hm (genS n hn))
        (P.atPos i P.cap (m + m - i - 2) (by omega : i + 2 + (m + m - i - 2) = m + m)
          (by omega : i + 0 + (m + m - i - 2) = m + m - 2))) m
        (by omega : 0 + 0 + m = m) (by omega : 0 + (m + m - 2) + m = m - 2 + (m + m)) := by
    have hcomp := P.atPos_comp 0 (P.castHom rfl hm (genS n hn))
      (P.atPos i P.cap (m + m - i - 2) (by omega : i + 2 + (m + m - i - 2) = m + m)
        (by omega : i + 0 + (m + m - i - 2) = m + m - 2)) m
      (by omega : 0 + 0 + m = m) (by omega : 0 + (m + m) + m = m + (m + m))
      (by omega : 0 + (m + m - 2) + m = m - 2 + (m + m))
    rw [P.atPos_atPos,
      P.atPos_congr_lr (by omega : 0 + i = i)
        (by omega : (m + m - i - 2) + m = m - i - 2 + (m + m))] at hcomp
    exact hcomp
  rw [hleft]
  have hcap : P.comp (P.castHom rfl hm (genS n hn))
      (P.atPos i P.cap (m + m - i - 2) (by omega : i + 2 + (m + m - i - 2) = m + m)
        (by omega : i + 0 + (m + m - i - 2) = m + m - 2)) = 0 := by
    have h0 := d2nPA_otherScaps n hn i (by omega)
    rw [P.capAt_def] at h0
    have h1 := congrArg (P.castHom rfl (by omega : 4 * n - 4 - 2 = m + m - 2)) h0
    rw [P.castHom_zero, ← P.castHom_comp_right, P.castHom_atPos] at h1
    rw [← h1, P.castHom_comp_mid hm (genS n hn)
      (P.atPos i P.cap (m + m - i - 2) (by omega : i + 2 + (m + m - i - 2) = m + m)
        (by omega : i + 0 + (m + m - i - 2) = m + m - 2))]
    congr 1
    rw [P.castHom_atPos]
    exact P.atPos_congr_lr rfl (by omega) _ _ _
  rw [hcap, P.atPos_zero, P.comp_zero_left]

/-- `genSSquare n hn` kills every bottom adjacent cup. -/
lemma atPos_cup_comp_genSSquare (n : ℕ) (hn : 2 ≤ n) (i : ℕ) (hi : i + 1 < 2 * n - 2) :
    (D2nPA n hn).comp
      ((D2nPA n hn).atPos i (D2nPA n hn).cup (2 * n - 2 - i - 2)
        (by omega : i + 0 + (2 * n - 2 - i - 2) = 2 * n - 2 - 2) (by omega))
      (genSSquare n hn) = 0 := by
  have h := congrArg StarPlanarAlgebra.adj (genSSquare_comp_atPos_cap n hn i hi)
  rw [StarPlanarAlgebra.adj_comp, StarPlanarAlgebra.adj_zero, adj_genSSquare,
    StarPlanarAlgebra.adj_atPos, StarPlanarAlgebra.adj_cap] at h
  exact h

/-- `genSSquare ∘ f^{(2n - 2)} = genSSquare`. -/
lemma genSSquare_comp_jwPA (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp (genSSquare n hn) ((D2nPA n hn).jwPA n (2 * n - 2)) =
      genSSquare n hn := by
  have h := comp_atPos_jwPA_of_cap_eq_zero (D2nPA n hn) n
    (k := 0) (m := 2 * n - 2) (by omega) (genSSquare n hn) (fun j hj ↦ by
      simpa only [Nat.zero_add] using genSSquare_comp_atPos_cap n hn j (by omega))
  simpa only [Nat.sub_zero, Nat.sub_self, (D2nPA n hn).atPos_zero_zero] using h

/-- `f^{(2n - 2)} ∘ genSSquare = genSSquare`. -/
lemma jwPA_comp_genSSquare (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp ((D2nPA n hn).jwPA n (2 * n - 2)) (genSSquare n hn) =
      genSSquare n hn := by
  have h := congrArg StarPlanarAlgebra.adj (genSSquare_comp_jwPA n hn)
  rw [StarPlanarAlgebra.adj_comp, adj_jwPA, adj_genSSquare] at h
  exact h

/-- `genSSquare ∘ (f^{(2n - 3)} ▷ 1) = genSSquare`. -/
lemma genSSquare_comp_jwPA_prev (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp (genSSquare n hn)
      ((D2nPA n hn).atPos 0 ((D2nPA n hn).jwPA n (2 * n - 3)) 1 (by omega) (by omega)) =
      genSSquare n hn := by
  have h := comp_atPos_jwPA_of_cap_eq_zero (D2nPA n hn) n
    (k := 0) (m := 2 * n - 3) (by omega) (genSSquare n hn) (fun j hj ↦ by
      simpa only [Nat.zero_add] using genSSquare_comp_atPos_cap n hn j (by omega))
  simpa only [Nat.sub_zero, (D2nPA n hn).atPos_congr_lr rfl
    (by omega : 2 * n - 2 - (2 * n - 3) = 1)] using h

/-- `(f^{(2n - 3)} ▷ 1) ∘ genSSquare = genSSquare`. -/
lemma jwPA_prev_comp_genSSquare (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp
      ((D2nPA n hn).atPos 0 ((D2nPA n hn).jwPA n (2 * n - 3)) 1 (by omega) (by omega))
      (genSSquare n hn) = genSSquare n hn := by
  have h := congrArg StarPlanarAlgebra.adj (genSSquare_comp_jwPA_prev n hn)
  rw [StarPlanarAlgebra.adj_comp, StarPlanarAlgebra.adj_atPos, adj_jwPA, adj_genSSquare] at h
  exact h

/-- Parameterized split projection `P_ε = (f^{(2n - 2)} + ε • S) / 2` (`ε = 1` gives `P`,
`ε = -1` gives `Q`). -/
noncomputable def projPQ (n : ℕ) (hn : 2 ≤ n) (ε : ℂ) :
    (D2nPA n hn).Hom (2 * n - 2) (2 * n - 2) :=
  (2 : ℂ)⁻¹ • ((D2nPA n hn).jwPA n (2 * n - 2) + ε • genSSquare n hn)

/-- The minimal projection `P = (f^{(2n - 2)} + S) / 2` from Theorem 4.7. -/
noncomputable def projP (n : ℕ) (hn : 2 ≤ n) : (D2nPA n hn).Hom (2 * n - 2) (2 * n - 2) :=
  projPQ n hn 1

/-- The minimal projection `Q = (f^{(2n - 2)} - S) / 2` from Theorem 4.7. -/
noncomputable def projQ (n : ℕ) (hn : 2 ≤ n) : (D2nPA n hn).Hom (2 * n - 2) (2 * n - 2) :=
  projPQ n hn (-1)

lemma projPQ_def (n : ℕ) (hn : 2 ≤ n) (ε : ℂ) :
    projPQ n hn ε = (2 : ℂ)⁻¹ • ((D2nPA n hn).jwPA n (2 * n - 2) + ε • genSSquare n hn) := by rfl

lemma projP_eq (n : ℕ) (hn : 2 ≤ n) :
    projP n hn = (2 : ℂ)⁻¹ • ((D2nPA n hn).jwPA n (2 * n - 2) + genSSquare n hn) := by
  simp only [projP, projPQ, one_smul]

lemma projQ_eq (n : ℕ) (hn : 2 ≤ n) :
    projQ n hn = (2 : ℂ)⁻¹ • ((D2nPA n hn).jwPA n (2 * n - 2) - genSSquare n hn) := by
  simp only [projQ, projPQ, neg_smul, one_smul, sub_eq_add_neg]

lemma projPQ_idem (n : ℕ) (hn : 2 ≤ n) {ε : ℂ} (hε : ε ^ 2 = 1) :
    (D2nPA n hn).comp (projPQ n hn ε) (projPQ n hn ε) = projPQ n hn ε := by
  set P := D2nPA n hn
  have hjw := P.jwPA_idem (d2nPA_delta n hn) (m := 2 * n - 2) (by omega)
  have hSS := d2nPA_StimesS n hn
  have hJS := jwPA_comp_genSSquare n hn
  have hSJ := genSSquare_comp_jwPA n hn
  unfold projPQ
  rw [P.comp_smul_left, P.comp_smul_right, P.comp_add_left, P.comp_add_right, P.comp_add_right,
    P.comp_smul_right, P.comp_smul_left, P.comp_smul_left, P.comp_smul_right,
    hjw, hJS, hSJ, hSS, smul_smul, smul_smul]
  have hsq : ε * ε = 1 := by linear_combination hε
  rw [hsq, one_smul]
  module

lemma projP_idem (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp (projP n hn) (projP n hn) = projP n hn :=
  projPQ_idem n hn (by norm_num)

lemma projQ_idem (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp (projQ n hn) (projQ n hn) = projQ n hn :=
  projPQ_idem n hn (by norm_num)

lemma projP_comp_projQ (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp (projP n hn) (projQ n hn) = 0 := by
  set P := D2nPA n hn
  have hjw := P.jwPA_idem (d2nPA_delta n hn) (m := 2 * n - 2) (by omega)
  have hSS := d2nPA_StimesS n hn
  have hJS := jwPA_comp_genSSquare n hn
  have hSJ := genSSquare_comp_jwPA n hn
  rw [projP_eq, projQ_eq, P.comp_smul_left, P.comp_smul_right, P.comp_add_left,
    P.comp_sub_right, P.comp_sub_right, hjw, hJS, hSJ, hSS]
  module

lemma projQ_comp_projP (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp (projQ n hn) (projP n hn) = 0 := by
  set P := D2nPA n hn
  have hjw := P.jwPA_idem (d2nPA_delta n hn) (m := 2 * n - 2) (by omega)
  have hSS := d2nPA_StimesS n hn
  have hJS := jwPA_comp_genSSquare n hn
  have hSJ := genSSquare_comp_jwPA n hn
  rw [projP_eq, projQ_eq, P.comp_smul_left, P.comp_smul_right, P.comp_sub_left,
    P.comp_add_right, P.comp_add_right, hjw, hJS, hSJ, hSS]
  module

lemma projP_add_projQ (n : ℕ) (hn : 2 ≤ n) :
    projP n hn + projQ n hn = (D2nPA n hn).jwPA n (2 * n - 2) := by
  rw [projP_eq, projQ_eq]
  module

lemma projPQ_comp_genSSquare (n : ℕ) (hn : 2 ≤ n) {ε : ℂ} (hε : ε ^ 2 = 1) :
    (D2nPA n hn).comp (projPQ n hn ε) (genSSquare n hn) = ε • projPQ n hn ε := by
  set P := D2nPA n hn
  unfold projPQ
  rw [P.comp_smul_left, P.comp_add_left, P.comp_smul_left,
    jwPA_comp_genSSquare n hn, d2nPA_StimesS n hn, smul_add, smul_smul, smul_smul, smul_add,
    smul_smul]
  have h1 : (2 : ℂ)⁻¹ * ε = ε * (2 : ℂ)⁻¹ := mul_comm _ _
  have h2 : ε * (2 : ℂ)⁻¹ * ε = (2 : ℂ)⁻¹ := by
    calc ε * (2 : ℂ)⁻¹ * ε = (2 : ℂ)⁻¹ * ε ^ 2 := by ring
      _ = (2 : ℂ)⁻¹ := by rw [hε, mul_one]
  rw [h2, h1, add_comm]

lemma genSSquare_comp_projPQ (n : ℕ) (hn : 2 ≤ n) {ε : ℂ} (hε : ε ^ 2 = 1) :
    (D2nPA n hn).comp (genSSquare n hn) (projPQ n hn ε) = ε • projPQ n hn ε := by
  set P := D2nPA n hn
  unfold projPQ
  rw [P.comp_smul_right, P.comp_add_right, P.comp_smul_right,
    genSSquare_comp_jwPA n hn, d2nPA_StimesS n hn, smul_add, smul_smul, smul_smul, smul_add,
    smul_smul]
  have h1 : (2 : ℂ)⁻¹ * ε = ε * (2 : ℂ)⁻¹ := mul_comm _ _
  have h2 : ε * (2 : ℂ)⁻¹ * ε = (2 : ℂ)⁻¹ := by
    calc ε * (2 : ℂ)⁻¹ * ε = (2 : ℂ)⁻¹ * ε ^ 2 := by ring
      _ = (2 : ℂ)⁻¹ := by rw [hε, mul_one]
  rw [h2, h1, add_comm]

lemma projPQ_comp_atPos_cap (n : ℕ) (hn : 2 ≤ n) (ε : ℂ) (i : ℕ) (hi : i + 1 < 2 * n - 2) :
    (D2nPA n hn).comp (projPQ n hn ε)
      ((D2nPA n hn).atPos i (D2nPA n hn).cap (2 * n - 2 - i - 2) (by omega)
        (by omega : i + 0 + (2 * n - 2 - i - 2) = 2 * n - 2 - 2)) = 0 := by
  set P := D2nPA n hn
  unfold projPQ
  rw [P.comp_smul_left, P.comp_add_left, P.comp_smul_left,
    P.jwPA_comp_atPos_cap (d2nPA_delta n hn) (by omega) hi,
    genSSquare_comp_atPos_cap n hn i hi, smul_zero, add_zero, smul_zero]

lemma atPos_cup_comp_projPQ (n : ℕ) (hn : 2 ≤ n) (ε : ℂ) (i : ℕ) (hi : i + 1 < 2 * n - 2) :
    (D2nPA n hn).comp
      ((D2nPA n hn).atPos i (D2nPA n hn).cup (2 * n - 2 - i - 2)
        (by omega : i + 0 + (2 * n - 2 - i - 2) = 2 * n - 2 - 2) (by omega))
      (projPQ n hn ε) = 0 := by
  set P := D2nPA n hn
  unfold projPQ
  rw [P.comp_smul_right, P.comp_add_right, P.comp_smul_right,
    P.atPos_cup_comp_jwPA (d2nPA_delta n hn) (by omega) hi,
    atPos_cup_comp_genSSquare n hn i hi, smul_zero, add_zero, smul_zero]

lemma projPQ_comp_jwPA (n : ℕ) (hn : 2 ≤ n) (ε : ℂ) :
    (D2nPA n hn).comp (projPQ n hn ε) ((D2nPA n hn).jwPA n (2 * n - 2)) = projPQ n hn ε := by
  set P := D2nPA n hn
  unfold projPQ
  rw [P.comp_smul_left, P.comp_add_left, P.comp_smul_left,
    P.jwPA_idem (d2nPA_delta n hn) (by omega), genSSquare_comp_jwPA n hn]

lemma jwPA_comp_projPQ (n : ℕ) (hn : 2 ≤ n) (ε : ℂ) :
    (D2nPA n hn).comp ((D2nPA n hn).jwPA n (2 * n - 2)) (projPQ n hn ε) = projPQ n hn ε := by
  set P := D2nPA n hn
  unfold projPQ
  rw [P.comp_smul_right, P.comp_add_right, P.comp_smul_right,
    P.jwPA_idem (d2nPA_delta n hn) (by omega), jwPA_comp_genSSquare n hn]

lemma projPQ_comp_jwPA_prev (n : ℕ) (hn : 2 ≤ n) (ε : ℂ) :
    (D2nPA n hn).comp (projPQ n hn ε)
      ((D2nPA n hn).atPos 0 ((D2nPA n hn).jwPA n (2 * n - 3)) 1 (by omega) (by omega)) =
      projPQ n hn ε := by
  have h := comp_atPos_jwPA_of_cap_eq_zero (D2nPA n hn) n
    (k := 0) (m := 2 * n - 3) (by omega) (projPQ n hn ε) (fun j hj ↦ by
      simpa only [Nat.zero_add] using projPQ_comp_atPos_cap n hn ε j (by omega))
  simpa only [Nat.sub_zero, (D2nPA n hn).atPos_congr_lr rfl
    (by omega : 2 * n - 2 - (2 * n - 3) = 1)] using h

lemma jwPA_prev_comp_projPQ (n : ℕ) (hn : 2 ≤ n) (ε : ℂ) :
    (D2nPA n hn).comp
      ((D2nPA n hn).atPos 0 ((D2nPA n hn).jwPA n (2 * n - 3)) 1 (by omega) (by omega))
      (projPQ n hn ε) = projPQ n hn ε := by
  have h := atPos_jwPA_comp_of_cup_eq_zero (D2nPA n hn) n
    (k := 0) (m := 2 * n - 3) (by omega) (projPQ n hn ε) (fun j hj ↦ by
      simpa only [Nat.zero_add] using atPos_cup_comp_projPQ n hn ε j (by omega))
  simpa only [Nat.sub_zero, (D2nPA n hn).atPos_congr_lr rfl
    (by omega : 2 * n - 2 - (2 * n - 3) = 1)] using h

/-- Right partial trace of `genSSquare n hn` on its rightmost strand vanishes (it caps two
adjacent strands of `S`). -/
lemma rightPartialTrace_genSSquare_one (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).rightPartialTrace (2 * n - 3) (2 * n - 3) 1
      ((D2nPA n hn).castHom (by omega : 2 * n - 2 = (2 * n - 3) + 1)
        (by omega : 2 * n - 2 = (2 * n - 3) + 1) (genSSquare n hn)) = 0 := by
  set P := D2nPA n hn
  set k := 2 * n - 3
  set m := 2 * n - 2
  have hm : m = k + 1 := by omega
  have h4 : 4 * n - 4 = m + m := by omega
  rw [P.rightPartialTrace_def, P.nestedCup_one, P.nestedCap_one]
  have hsq : P.castHom hm hm (genSSquare n hn) =
      P.comp (P.atPos 0 (P.castHom rfl h4 (genS n hn)) (k + 1) (by omega)
          (by omega : 0 + (m + m) + (k + 1) = (k + 1) + ((k + 1) + (k + 1))))
        (P.atPos (k + 1) (P.nestedCap (k + 1)) 0 (by omega) (by omega)) := by
    have hdef : genSSquare n hn =
        P.comp (P.atPos 0 (P.castHom rfl h4 (genS n hn)) m (by omega)
            (by omega : 0 + (m + m) + m = m + (m + m)))
          (P.atPos m (P.nestedCap m) 0 (by omega) (by omega)) := by
      rw [genSSquare_def, P.bendRight_def]
    rw [hdef, ← P.castHom_comp hm (by omega : m + (m + m) = (k + 1) + ((k + 1) + (k + 1))) hm]
    congr 1
    · rw [P.castHom_atPos]
      exact P.atPos_congr_lr rfl hm _ _ _
    · rw [P.castHom_atPos]
      have hnc : ∀ (a b : ℕ) (hab : a = b),
          P.castHom (by omega : a + a = b + b) rfl (P.nestedCap a) = P.nestedCap b := by
        intro a b hab; subst hab; exact P.castHom_rfl _
      rw [← hnc m (k + 1) hm, P.atPos_castHom (k + 1) (by omega : m + m = (k + 1) + (k + 1)) rfl,
        P.atPos_congr_lr hm rfl]
  rw [hsq, ← P.atPos_comp 0 _ _ 1 (by omega)
      (by omega : 0 + ((k + 1) + ((k + 1) + (k + 1))) + 1 = (k + 1) + ((k + 1) + (k + 1) + 1))
      (by omega),
    P.atPos_atPos, P.atPos_atPos,
    P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : (k + 1) + 1 = k + 2),
    P.atPos_congr_lr (by omega : 0 + (k + 1) = k + 1) (by omega : 0 + 1 = 1)]
  have hcomm := P.atPos_comm 0 (P.castHom rfl h4 (genS n hn)) k P.cup 0
    (by omega : 0 + 0 + (k + 0 + 0) = k)
    (by omega : 0 + (m + m) + (k + 0 + 0) = (m + m) + k)
    (by omega : 0 + 0 + k + 2 + 0 = k + 2)
    (by omega : 0 + (m + m) + k + 2 + 0 = (k + 1) + ((k + 1) + (k + 1) + 1))
  rw [P.atPos_congr_lr rfl (by omega : k + 0 + 0 = k),
    P.atPos_congr_lr (by omega : 0 + (m + m) + k = m + m + k) rfl,
    P.atPos_congr_lr (by omega : 0 + 0 + k = k) rfl,
    P.atPos_congr_lr rfl (by omega : k + 2 + 0 = k + 2)] at hcomm
  rw [← P.comp_assoc (P.atPos k P.cup 0 _ _), ← P.comp_assoc (P.atPos k P.cup 0 _ _),
    ← hcomm, P.comp_assoc, P.comp_assoc]
  have hmid :
      P.comp (P.atPos (m + m + k) P.cup 0 (by omega : (m + m + k) + 0 + 0 = m + m + k)
          (by omega : (m + m + k) + 2 + 0 = (k + 1) + ((k + 1) + (k + 1) + 1)))
        (P.comp (P.atPos (k + 1) (P.nestedCap (k + 1)) 1
            (by omega : (k + 1) + ((k + 1) + (k + 1)) + 1 = (k + 1) + ((k + 1) + (k + 1) + 1))
            (by omega : (k + 1) + 0 + 1 = k + 2))
          (P.atPos k P.cap 0 (by omega : k + 2 + 0 = k + 2) (by omega : k + 0 + 0 = k))) =
      P.comp (P.atPos k P.cap (k + k) (by omega : k + 2 + (k + k) = (m + m) + k)
          (by omega : k + 0 + (k + k) = k + (k + k)))
        (P.atPos k (P.nestedCap k) 0 (by omega : k + (k + k) + 0 = k + (k + k))
          (by omega : k + 0 + 0 = k)) := by
    rw [P.nestedCap_succ_outer k,
      ← P.atPos_comp (k + 1) (P.atPos 1 (P.nestedCap k) 1 (by omega) (by omega)) P.cap 1
        (by omega : (k + 1) + (k + 1 + (k + 1)) + 1 = (k + 1) + ((k + 1) + (k + 1) + 1))
        (by omega : (k + 1) + 2 + 1 = k + 4) (by omega),
      P.atPos_atPos,
      P.atPos_congr_lr (by omega : (k + 1) + 1 = k + 2) (by omega : 1 + 1 = 2)]
    have hc1 := P.atPos_comm (k + 2) (P.nestedCap k) 0 P.cup 0
      (by omega : (k + 2) + (k + k) + (0 + 0 + 0) = m + m + k)
      (by omega : (k + 2) + 0 + (0 + 0 + 0) = k + 2)
      (by omega : (k + 2) + (k + k) + 0 + 2 + 0 = (k + 1) + ((k + 1) + (k + 1) + 1))
      (by omega : (k + 2) + 0 + 0 + 2 + 0 = k + 4)
    rw [P.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0),
      P.atPos_congr_lr (by omega : k + 2 + (k + k) + 0 = m + m + k) rfl,
      P.atPos_congr_lr rfl (by omega : 0 + 2 + 0 = 2),
      P.atPos_congr_lr (by omega : k + 2 + 0 + 0 = k + 2) rfl] at hc1
    rw [← P.comp_assoc, ← P.comp_assoc, ← hc1, P.comp_assoc, P.comp_assoc]
    have hzig : P.comp (P.atPos (k + 2) P.cup 0 (by omega : (k + 2) + 0 + 0 = k + 2)
          (by omega : (k + 2) + 2 + 0 = k + 4))
        (P.atPos (k + 1) P.cap 1 (by omega : (k + 1) + 2 + 1 = k + 4)
          (by omega : (k + 1) + 0 + 1 = k + 2)) = P.id (k + 2) :=
      P.atPos_zig_right (k + 1) 0 (k + 2) (by omega)
    rw [← P.comp_assoc (P.atPos (k + 2) P.cup 0 _ _), hzig, P.id_comp]
    have hc2 := P.atPos_comm k P.cap 0 (P.nestedCap k) 0
      (by omega : k + 2 + (0 + (k + k) + 0) = m + m + k)
      (by omega : k + 0 + (0 + (k + k) + 0) = k + (k + k))
      (by omega : k + 2 + 0 + 0 + 0 = k + 2)
      (by omega : k + 0 + 0 + 0 + 0 = k)
    rw [P.atPos_congr_lr rfl (by omega : 0 + (k + k) + 0 = k + k),
      P.atPos_congr_lr (by omega : k + 2 + 0 = k + 2) rfl,
      P.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0),
      P.atPos_congr_lr (by omega : k + 0 + 0 = k) rfl] at hc2
    exact hc2.symm
  rw [hmid, ← P.comp_assoc]
  have hcapK : P.comp (P.atPos 0 (P.castHom rfl h4 (genS n hn)) k (by omega : 0 + 0 + k = k)
        (by omega : 0 + (m + m) + k = (m + m) + k))
      (P.atPos k P.cap (k + k) (by omega : k + 2 + (k + k) = (m + m) + k)
        (by omega : k + 0 + (k + k) = k + (k + k))) = 0 := by
    have hcomp := P.atPos_comp 0 (P.castHom rfl h4 (genS n hn))
      (P.atPos k P.cap k (by omega : k + 2 + k = m + m) (by omega : k + 0 + k = m + m - 2)) k
      (by omega : 0 + 0 + k = k) (by omega : 0 + (m + m) + k = (m + m) + k)
      (by omega : 0 + (m + m - 2) + k = k + (k + k))
    rw [P.atPos_atPos,
      P.atPos_congr_lr (by omega : 0 + k = k) (by omega : k + k = k + k)] at hcomp
    rw [hcomp]
    have h0 := d2nPA_otherScaps n hn k (by omega)
    rw [P.capAt_def] at h0
    have h1 := congrArg (P.castHom rfl (by omega : 4 * n - 4 - 2 = m + m - 2)) h0
    rw [P.castHom_zero, ← P.castHom_comp_right, P.castHom_atPos] at h1
    have h2 : P.comp (P.castHom rfl h4 (genS n hn))
        (P.atPos k P.cap k (by omega : k + 2 + k = m + m)
          (by omega : k + 0 + k = m + m - 2)) = 0 := by
      rw [← h1, P.castHom_comp_mid h4 (genS n hn)
        (P.atPos k P.cap k (by omega : k + 2 + k = m + m) (by omega : k + 0 + k = m + m - 2))]
      congr 1
      rw [P.castHom_atPos]
      exact P.atPos_congr_lr rfl (by omega) _ _ _
    rw [h2, P.atPos_zero]
  rw [hcapK, P.comp_zero_left]

/-- The closed trace of `genSSquare n hn` is `0`. -/
lemma rightTrace_genSSquare (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).rightTrace (genSSquare n hn) = 0 := by
  set P := D2nPA n hn
  set k := 2 * n - 3
  have hm : 2 * n - 2 = k + 1 := by omega
  have hcast : P.rightTrace (genSSquare n hn) =
      P.rightTrace (P.castHom hm hm (genSSquare n hn)) := by
    generalize h : (genSSquare n hn) = x
    clear h
    generalize h2 : 2 * n - 2 = a at hm x
    subst hm; rw [P.castHom_rfl]
  rw [hcast, P.rightTrace_def, P.nestedCup_succ k, P.nestedCap_succ k,
    P.comp_assoc (P.nestedCup k), ← P.comp_assoc (P.atPos k P.cup k _ _)]
  have hinner : P.comp
      (P.atPos k P.cup k (by omega : k + 0 + k = k + k)
        (by omega : k + 2 + k = (k + 1) + (k + 1)))
      (P.comp (P.atPos 0 (P.castHom hm hm (genSSquare n hn)) (k + 1)
          (by omega : 0 + (k + 1) + (k + 1) = (k + 1) + (k + 1))
          (by omega : 0 + (k + 1) + (k + 1) = (k + 1) + (k + 1)))
        (P.atPos k P.cap k (by omega : k + 2 + k = (k + 1) + (k + 1))
          (by omega : k + 0 + k = k + k))) =
      P.atPos 0 (P.rightPartialTrace k k 1 (P.castHom hm hm (genSSquare n hn))) k
        (by omega : 0 + k + k = k + k) (by omega : 0 + k + k = k + k) := by
    rw [P.rightPartialTrace_def, P.nestedCup_one, P.nestedCap_one,
      ← P.atPos_comp 0 _ _ k (by omega) (by omega : 0 + (k + 2) + k = (k + 1) + (k + 1)) (by omega),
      ← P.atPos_comp 0 _ _ k (by omega : 0 + (k + 2) + k = (k + 1) + (k + 1))
        (by omega : 0 + (k + 2) + k = (k + 1) + (k + 1)) (by omega),
      P.atPos_atPos, P.atPos_atPos, P.atPos_atPos,
      P.atPos_congr_lr (by omega : 0 + k = k) (by omega : 0 + k = k),
      P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : 1 + k = k + 1),
      P.atPos_congr_lr (by omega : 0 + k = k) (by omega : 0 + k = k)]
  rw [← P.comp_assoc (P.comp (P.atPos k P.cup k _ _) _) (P.atPos k P.cap k _ _) (P.nestedCap k),
    P.comp_assoc (P.atPos k P.cup k _ _), hinner, rightPartialTrace_genSSquare_one n hn,
    P.atPos_zero, P.comp_zero_left, P.comp_zero_right]

/-- The closed trace of `projPQ n hn ε` is `([2n - 1]_q / 2) • id 0`. -/
lemma rightTrace_projPQ (n : ℕ) (hn : 2 ≤ n) (ε : ℂ) :
    (D2nPA n hn).rightTrace (projPQ n hn ε) =
      ((2 : ℂ)⁻¹ * qNum n (2 * n - 1)) • (D2nPA n hn).id 0 := by
  set P := D2nPA n hn
  unfold projPQ
  rw [P.rightTrace_smul, P.rightTrace_add, P.rightTrace_smul,
    P.rightTrace_jwPA (d2nPA_delta n hn) (m := 2 * n - 2) (by omega),
    rightTrace_genSSquare n hn, smul_zero, add_zero, smul_smul]
  have h1 : 2 * n - 2 + 1 = 2 * n - 1 := by omega
  rw [h1]

lemma rightTrace_projP (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).rightTrace (projP n hn) =
      ((2 : ℂ)⁻¹ * qNum n (2 * n - 1)) • (D2nPA n hn).id 0 :=
  rightTrace_projPQ n hn 1

lemma rightTrace_projQ (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).rightTrace (projQ n hn) =
      ((2 : ℂ)⁻¹ * qNum n (2 * n - 1)) • (D2nPA n hn).id 0 :=
  rightTrace_projPQ n hn (-1)

/-! ### Part 3: 180-Degree Rotation (`rightMate`) of `genSSquare` and the Remark after Theorem 4.7
-/

private lemma unbendRight_rightMate (P : UnshadedPlanarAlgebra) (a b : ℕ) (g : P.Hom a b) :
    P.unbendRight a b (P.rightMate g) = P.unbendLeft a b g := by
  rw [P.unbendRight_def, P.unbendLeft_def]
  exact P.rightMate_slide_cup_left g

private lemma unbendLeft_bendRight_eq_rotInv_iter (P : UnshadedPlanarAlgebra) {m : ℕ}
    (hm : 1 ≤ m) : ∀ (r : ℕ) (hr : r ≤ m) (f : P.Hom 0 m),
      P.unbendLeft r (m - r) (P.bendRight (m - r) r (P.castHom rfl (by omega) f)) =
        P.castHom rfl (by omega) ((P.rotInv^[r]) (P.castHom rfl (by omega : m = (m - 1) + 1) f))
  | 0, _, f => by
    rw [Function.iterate_zero, id_eq, P.unbendLeft_def, P.nestedCup_zero, P.id_comp,
      P.atPos_zero_zero_cast, P.bendRight_def, P.nestedCap_zero, P.atPos_id, P.comp_id,
      P.atPos_zero_zero_cast, P.castHom_trans, P.castHom_trans, P.castHom_trans]
  | r + 1, hr, f => by
    rw [Function.iterate_succ_apply']
    have hprev := unbendLeft_bendRight_eq_rotInv_iter P hm r (by omega) f
    set k := m - 1
    have hmk : m = k + 1 := by omega
    have hrot : P.rotInv (P.castHom rfl (by omega : r + (m - r) = k + 1)
          (P.unbendLeft r (m - r) (P.bendRight (m - r) r (P.castHom rfl (by omega) f)))) =
        P.castHom rfl (by omega : r + 1 + (m - (r + 1)) = k + 1)
          (P.unbendLeft (r + 1) (m - (r + 1))
            (P.bendRight (m - (r + 1)) (r + 1) (P.castHom rfl (by omega) f))) := by
      rw [P.rotInv_def, P.unbendLeft_def, P.bendRight_def, P.unbendLeft_def, P.bendRight_def]
      rw [P.atPos_castHom 1 rfl (by omega : r + (m - r) = k + 1) _ 1
          (by omega : 1 + 0 + 1 = 2) (by omega : 1 + (k + 1) + 1 = k + 3),
        ← P.atPos_comp 1 (P.nestedCup r) _ 1 (by omega)
          (by omega : 1 + (r + r) + 1 = r + 1 + (r + 1))
          (by omega : 1 + (r + (m - r)) + 1 = k + 3),
        P.comp_assoc (P.atPos 1 (P.nestedCup r) 1 _ _),
        ← P.comp_assoc P.cup (P.atPos 1 (P.nestedCup r) 1 _ _),
        ← P.nestedCup_succ_outer r]
      have hbody : P.atPos 1
          (P.atPos r
            (P.comp (P.atPos 0 (P.castHom rfl (by omega : m = m - r + r) f) r
                (by omega : 0 + 0 + r = r)
                (by omega : 0 + (m - r + r) + r = (m - r) + (r + r)))
              (P.atPos (m - r) (P.nestedCap r) 0
                (by omega : (m - r) + (r + r) + 0 = (m - r) + (r + r))
                (by omega : (m - r) + 0 + 0 = m - r))) 0
            (by omega : r + r + 0 = r + r) (by omega : r + (m - r) + 0 = r + (m - r))) 1
          (by omega : 1 + (r + r) + 1 = r + 1 + (r + 1))
          (by omega : 1 + (r + (m - r)) + 1 = k + 3) =
        P.comp
          (P.atPos (r + 1) (P.castHom rfl (by omega : m = m - r + r) f) (r + 1)
            (by omega : r + 1 + 0 + (r + 1) = r + 1 + (r + 1))
            (by omega : r + 1 + (m - r + r) + (r + 1) =
              r + 1 + ((m - (r + 1)) + (r + 1 + (r + 1)))))
          (P.atPos (k + 2) (P.nestedCap r) 1
            (by omega : (k + 2) + (r + r) + 1 =
              r + 1 + ((m - (r + 1)) + (r + 1 + (r + 1))))
            (by omega : (k + 2) + 0 + 1 = k + 3)) := by
        rw [← P.atPos_comp r (P.atPos 0 (P.castHom rfl (by omega : m = m - r + r) f) r
              (by omega : 0 + 0 + r = r) (by omega : 0 + (m - r + r) + r = (m - r) + (r + r)))
            (P.atPos (m - r) (P.nestedCap r) 0
              (by omega : (m - r) + (r + r) + 0 = (m - r) + (r + r))
              (by omega : (m - r) + 0 + 0 = m - r)) 0
            (by omega : r + r + 0 = r + r)
            (by omega : r + ((m - r) + (r + r)) + 0 = r + ((m - r) + (r + r)))
            (by omega : r + (m - r) + 0 = r + (m - r)),
          ← P.atPos_comp 1 _ _ 1
            (by omega : 1 + (r + r) + 1 = r + 1 + (r + 1))
            (by omega : 1 + (r + ((m - r) + (r + r))) + 1 =
              r + 1 + ((m - (r + 1)) + (r + 1 + (r + 1))))
            (by omega : 1 + (r + (m - r)) + 1 = k + 3),
          P.atPos_atPos, P.atPos_atPos, P.atPos_atPos, P.atPos_atPos,
          P.atPos_congr_lr (by omega : 1 + r + 0 = r + 1) (by omega : r + 0 + 1 = r + 1),
          P.atPos_congr_lr (by omega : 1 + r + (m - r) = k + 2) (by omega : 0 + 0 + 1 = 1)]
      rw [hbody, P.comp_assoc (P.atPos (r + 1) _ (r + 1) _ _)]
      have hmerge :
          P.comp (P.atPos (k + 2) (P.nestedCap r) 1
              (by omega : (k + 2) + (r + r) + 1 =
                r + 1 + ((m - (r + 1)) + (r + 1 + (r + 1))))
              (by omega : (k + 2) + 0 + 1 = k + 3))
            (P.atPos (k + 1) P.cap 0 (by omega : (k + 1) + 2 + 0 = k + 3) (by omega)) =
          P.castHom rfl (by omega : r + 1 + (m - (r + 1)) = k + 1)
            (P.atPos (r + 1 + (m - (r + 1))) (P.nestedCap (r + 1)) 0
              (by omega : (r + 1 + (m - (r + 1))) + (r + 1 + (r + 1)) + 0 =
                r + 1 + ((m - (r + 1)) + (r + 1 + (r + 1))))
              (by omega)) := by
        rw [P.nestedCap_succ_outer r, P.castHom_atPos,
          ← P.atPos_comp (r + 1 + (m - (r + 1)))
            (P.atPos 1 (P.nestedCap r) 1 (by omega) (by omega)) P.cap 0
            (by omega) (by omega : (r + 1 + (m - (r + 1))) + 2 + 0 = k + 3) (by omega),
          P.atPos_atPos,
          P.atPos_congr_lr (by omega : r + 1 + (m - (r + 1)) + 1 = k + 2) (by omega : 1 + 0 = 1),
          P.atPos_congr_lr (by omega : r + 1 + (m - (r + 1)) = k + 1) rfl]
      rw [hmerge, P.castHom_comp_right, P.castHom_comp_right]
      congr 1
      congr 1
      rw [← P.atPos_comp (r + 1) _ _ 0 (by omega)
        (by omega : r + 1 + ((m - (r + 1)) + (r + 1 + (r + 1))) + 0 =
          r + 1 + ((m - (r + 1)) + (r + 1 + (r + 1)))) (by omega),
        P.atPos_atPos, P.atPos_atPos,
        P.atPos_congr_lr (by omega : r + 1 + 0 = r + 1) (by omega : r + 1 + 0 = r + 1),
        P.atPos_congr_lr (by omega : r + 1 + (m - (r + 1)) = r + 1 + (m - (r + 1)))
          (by omega : 0 + 0 = 0)]
      congr 1
      have h1 := P.atPos_castHom (r + 1) rfl (by omega : m = m - r + r) f (r + 1)
        (by omega : r + 1 + 0 + (r + 1) = r + 1 + (r + 1))
        (by omega : r + 1 + (m - r + r) + (r + 1) =
          r + 1 + (m - (r + 1) + (r + 1 + (r + 1))))
      have h2 := P.atPos_castHom (r + 1) rfl (by omega : m = m - (r + 1) + (r + 1)) f (r + 1)
        (by omega : r + 1 + 0 + (r + 1) = r + 1 + (r + 1))
        (by omega : r + 1 + (m - (r + 1) + (r + 1)) + (r + 1) =
          r + 1 + (m - (r + 1) + (r + 1 + (r + 1))))
      rw [h1, h2]
    rw [hprev, P.castHom_trans, P.castHom_rfl] at hrot
    have hfin := congrArg (P.castHom rfl (by omega : k + 1 = r + 1 + (m - (r + 1)))) hrot
    rw [P.castHom_trans, P.castHom_rfl] at hfin
    exact hfin.symm

private lemma d2nPA_rotInv_iter_genS (n : ℕ) (hn : 2 ≤ n) :
    ∀ r : ℕ,
      ((D2nPA n hn).rotInv^[r])
          ((D2nPA n hn).castHom rfl (by omega : 4 * n - 4 = 4 * n - 5 + 1) (genS n hn)) =
        (-Complex.I) ^ r •
          ((D2nPA n hn).castHom rfl (by omega : 4 * n - 4 = 4 * n - 5 + 1) (genS n hn))
  | 0 => by simp
  | r + 1 => by
    rw [Function.iterate_succ_apply', d2nPA_rotInv_iter_genS n hn r,
      (D2nPA n hn).rotInv_smul]
    have h1 : (D2nPA n hn).rotInv
        ((D2nPA n hn).castHom rfl (by omega : 4 * n - 4 = 4 * n - 5 + 1) (genS n hn)) =
        (-Complex.I) •
          ((D2nPA n hn).castHom rfl (by omega : 4 * n - 4 = 4 * n - 5 + 1) (genS n hn)) := by
      have h := congrArg (D2nPA n hn).rotInv (d2nPA_rotS n hn)
      rw [(D2nPA n hn).rotInv_rot, (D2nPA n hn).rotInv_smul] at h
      have h2 := congrArg ((-Complex.I) • ·) h
      rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h2
      exact h2.symm
    rw [h1, smul_smul, pow_succ]

/-- 180-degree rotation of `genSSquare n hn` is `(-1)^(n - 1) • genSSquare n hn`. -/
theorem rightMate_genSSquare (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).rightMate (genSSquare n hn) = (-1 : ℂ) ^ (n - 1) • genSSquare n hn := by
  set P := D2nPA n hn
  set m := 2 * n - 2
  have h4 : 4 * n - 4 = m + m := by omega
  have hinj : ∀ {x y : P.Hom m m}, P.unbendRight m m x = P.unbendRight m m y → x = y := by
    intro x y h
    have h' := congrArg (P.bendRight m m) h
    rw [P.bendRight_unbendRight, P.bendRight_unbendRight] at h'
    exact h'
  apply hinj
  rw [unbendRight_rightMate]
  have hsmul : P.unbendRight m m ((-1 : ℂ) ^ (n - 1) • genSSquare n hn) =
      (-1 : ℂ) ^ (n - 1) • P.unbendRight m m (genSSquare n hn) := by
    rw [P.unbendRight_def, P.atPos_smul, P.comp_smul_right, P.unbendRight_def]
  rw [hsmul]
  have hunb : P.unbendRight m m (genSSquare n hn) = P.castHom rfl h4 (genS n hn) := by
    rw [genSSquare_def]; exact P.unbendRight_bendRight m m _
  rw [hunb]
  have hiter := unbendLeft_bendRight_eq_rotInv_iter P (m := 4 * n - 4) (by omega) m (by omega)
    (genS n hn)
  have hm_sub : 4 * n - 4 - m = m := by omega
  have hiter' : P.unbendLeft m m (genSSquare n hn) =
      P.castHom rfl (by omega : 4 * n - 5 + 1 = m + m)
        ((P.rotInv^[m]) (P.castHom rfl (by omega : 4 * n - 4 = 4 * n - 5 + 1) (genS n hn))) := by
    have h := congrArg (P.castHom rfl (by omega : m + (4 * n - 4 - m) = m + m)) hiter
    rw [P.castHom_trans] at h
    rw [← h, genSSquare_def]
    have haux : ∀ (a b : ℕ) (hab : a = b) (f : P.Hom 0 (4 * n - 4)) (hfa : 4 * n - 4 = a + m)
        (hfb : 4 * n - 4 = b + m),
        P.unbendLeft m b (P.bendRight b m (P.castHom rfl hfb f)) =
          P.castHom rfl (by omega) (P.unbendLeft m a (P.bendRight a m (P.castHom rfl hfa f))) := by
      intro a b hab f hfa hfb; subst hab; simp
    exact haux (4 * n - 4 - m) m hm_sub (genS n hn) (by omega) h4
  rw [hiter', d2nPA_rotInv_iter_genS n hn m, P.castHom_smul, P.castHom_trans]
  congr 1
  have hm2 : m = 2 * (n - 1) := by omega
  rw [hm2, pow_mul, neg_sq, Complex.I_sq]

/-- 180-degree rotation of `projPQ n hn ε` is `projPQ n hn ((-1)^(n - 1) * ε)`. -/
lemma rightMate_projPQ (n : ℕ) (hn : 2 ≤ n) (ε : ℂ) :
    (D2nPA n hn).rightMate (projPQ n hn ε) = projPQ n hn ((-1 : ℂ) ^ (n - 1) * ε) := by
  set P := D2nPA n hn
  unfold projPQ
  rw [P.rightMate_smul, P.rightMate_add, P.rightMate_smul,
    rightMate_jwPA P (d2nPA_delta n hn) (m := 2 * n - 2) (by omega),
    rightMate_genSSquare n hn, smul_smul]
  congr 2
  congr 1
  exact mul_comm _ _

/-- The `2n` minimal projections of `D2nPA n hn` as objects of the projection category `C_P`. -/
@[expose] noncomputable def d2nObj (n : ℕ) (hn : 2 ≤ n) :
    D2nLabel n → ProjObj (D2nPA n hn)
  | .jw k => ⟨k.val, (D2nPA n hn).jwPA n k.val,
      (D2nPA n hn).jwPA_idem (d2nPA_delta n hn) (by omega)⟩
  | .P => ⟨2 * n - 2, projP n hn, projP_idem n hn⟩
  | .Q => ⟨2 * n - 2, projQ n hn, projQ_idem n hn⟩

/-- **Remark after Theorem 4.7 (part 1)**: Every minimal projection of `D2nPA n hn` is
self-adjoint. -/
theorem adj_d2nObj (n : ℕ) (hn : 2 ≤ n) (i : D2nLabel n) :
    StarPlanarAlgebra.adj (d2nObj n hn i).proj = (d2nObj n hn i).proj := by
  cases i with
  | jw k => exact adj_jwPA (D2nPA n hn) n k.val
  | P =>
    change StarPlanarAlgebra.adj (projP n hn) = projP n hn -- unfold star involution
    rw [projP_eq, StarPlanarAlgebra.adj_smul, StarPlanarAlgebra.adj_add, adj_jwPA, adj_genSSquare]
    simp only [map_inv₀, map_ofNat]
  | Q =>
    change StarPlanarAlgebra.adj (projQ n hn) = projQ n hn -- unfold star involution
    rw [projQ_eq, StarPlanarAlgebra.adj_smul, StarPlanarAlgebra.adj_sub, adj_jwPA, adj_genSSquare]
    simp only [map_inv₀, map_ofNat]

/-- **Remark after Theorem 4.7 (part 2)**: Every Jones-Wenzl minimal projection `f^{(k)}` is
self-dual. -/
theorem dual_d2nObj_jw (n : ℕ) (hn : 2 ≤ n) (k : Fin (2 * n - 2)) :
    (d2nObj n hn (.jw k)).dual = d2nObj n hn (.jw k) := by
  dsimp only [ProjObj.dual, d2nObj]
  congr 1
  exact rightMate_jwPA (D2nPA n hn) (d2nPA_delta n hn) (by omega)

/-- **Remark after Theorem 4.7 (part 3)**: `P` is self-dual when `n` is odd, and dual to `Q` when
`n` is even. -/
theorem dual_d2nObj_P (n : ℕ) (hn : 2 ≤ n) :
    (d2nObj n hn .P).dual = if Odd n then d2nObj n hn .P else d2nObj n hn .Q := by
  split_ifs with hodd
  · dsimp only [ProjObj.dual, d2nObj]
    congr 1
    change (D2nPA n hn).rightMate (projPQ n hn 1) = projPQ n hn 1 -- `projP` is `projPQ n hn 1`
    rw [rightMate_projPQ, mul_one]
    have hev : Even (n - 1) := by
      rcases hodd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
    rw [hev.neg_one_pow]
  · dsimp only [ProjObj.dual, d2nObj]
    congr 1
    -- `projP`, `projQ` are `projPQ n hn 1`, `projPQ n hn (-1)`
    change (D2nPA n hn).rightMate (projPQ n hn 1) = projPQ n hn (-1)
    rw [rightMate_projPQ, mul_one]
    have hodd' : Odd (n - 1) := by
      rw [Nat.not_odd_iff_even] at hodd
      rcases hodd with ⟨m, hm⟩
      exact ⟨m - 1, by omega⟩
    rw [hodd'.neg_one_pow]

/-- **Remark after Theorem 4.7 (part 4)**: `Q` is self-dual when `n` is odd, and dual to `P` when
`n` is even. -/
theorem dual_d2nObj_Q (n : ℕ) (hn : 2 ≤ n) :
    (d2nObj n hn .Q).dual = if Odd n then d2nObj n hn .Q else d2nObj n hn .P := by
  split_ifs with hodd
  · dsimp only [ProjObj.dual, d2nObj]
    congr 1
    -- `projQ` is `projPQ n hn (-1)`
    change (D2nPA n hn).rightMate (projPQ n hn (-1)) = projPQ n hn (-1)
    rw [rightMate_projPQ]
    have hev : Even (n - 1) := by
      rcases hodd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
    rw [hev.neg_one_pow, one_mul]
  · dsimp only [ProjObj.dual, d2nObj]
    congr 1
    -- `projQ`, `projP` are `projPQ n hn (-1)`, `projPQ n hn 1`
    change (D2nPA n hn).rightMate (projPQ n hn (-1)) = projPQ n hn 1
    rw [rightMate_projPQ]
    have hodd' : Odd (n - 1) := by
      rw [Nat.not_odd_iff_even] at hodd
      rcases hodd with ⟨m, hm⟩
      exact ⟨m - 1, by omega⟩
    rw [hodd'.neg_one_pow, neg_mul_neg, one_mul]

/-- Dual involution on `D2nLabel n`: fixes `jw k`, fixes `P, Q` when `n` is odd, swaps `P, Q`
when `n` is even. -/
@[expose] def D2nLabel.dual (n : ℕ) : D2nLabel n → D2nLabel n
  | .jw k => .jw k
  | .P => if Odd n then .P else .Q
  | .Q => if Odd n then .Q else .P

lemma D2nLabel.dual_dual (n : ℕ) (i : D2nLabel n) : (i.dual n).dual n = i := by
  cases i with
  | jw _ => rfl
  | P => dsimp only [D2nLabel.dual]; split_ifs <;> simp_all
  | Q => dsimp only [D2nLabel.dual]; split_ifs <;> simp_all

lemma d2nObj_dual (n : ℕ) (hn : 2 ≤ n) (i : D2nLabel n) :
    (d2nObj n hn i).dual = d2nObj n hn (i.dual n) := by
  cases i with
  | jw k => exact dual_d2nObj_jw n hn k
  | P =>
    rw [dual_d2nObj_P n hn]
    dsimp only [D2nLabel.dual]
    split_ifs <;> rfl
  | Q =>
    rw [dual_d2nObj_Q n hn]
    dsimp only [D2nLabel.dual]
    split_ifs <;> rfl

lemma d2nObj_comp_atPos_cap (n : ℕ) (hn : 2 ≤ n) (l : D2nLabel n) (i : ℕ)
    (hi : i + 1 < (d2nObj n hn l).strands) :
    (D2nPA n hn).comp (d2nObj n hn l).proj
      ((D2nPA n hn).atPos i (D2nPA n hn).cap ((d2nObj n hn l).strands - i - 2) (by omega)
        (by omega : i + 0 + ((d2nObj n hn l).strands - i - 2) =
          (d2nObj n hn l).strands - 2)) = 0 := by
  cases l with
  | jw k =>
    dsimp only [d2nObj] at hi ⊢
    exact (D2nPA n hn).jwPA_comp_atPos_cap (d2nPA_delta n hn) (by omega) hi
  | P => exact projPQ_comp_atPos_cap n hn 1 i hi
  | Q => exact projPQ_comp_atPos_cap n hn (-1) i hi

lemma atPos_cup_comp_d2nObj (n : ℕ) (hn : 2 ≤ n) (l : D2nLabel n) (i : ℕ)
    (hi : i + 1 < (d2nObj n hn l).strands) :
    (D2nPA n hn).comp
      ((D2nPA n hn).atPos i (D2nPA n hn).cup ((d2nObj n hn l).strands - i - 2)
        (by omega : i + 0 + ((d2nObj n hn l).strands - i - 2) =
          (d2nObj n hn l).strands - 2) (by omega))
      (d2nObj n hn l).proj = 0 := by
  cases l with
  | jw k =>
    dsimp only [d2nObj] at hi ⊢
    exact (D2nPA n hn).atPos_cup_comp_jwPA (d2nPA_delta n hn) (by omega) hi
  | P => exact atPos_cup_comp_projPQ n hn 1 i hi
  | Q => exact atPos_cup_comp_projPQ n hn (-1) i hi

/-! ### Part 4: Lemmas 4.8, 4.9, and 4.10 (Minimality and Orthogonality) -/

/-- Helper: if `ProjHom π π` is spanned by `ProjHom.id π` and `π.proj ≠ 0`, then
`IsMinimalProj π`. -/
private lemma isMinimalProj_of_span_id {P : UnshadedPlanarAlgebra} {π : ProjObj P}
    (hne : π.proj ≠ 0) (hspan : ∀ f : ProjHom π π, ∃ c : ℂ, f.val = c • π.proj) :
    IsMinimalProj π := by
  have hne' : ProjHom.id π ≠ 0 := fun h ↦ by
    have h' := congrArg Subtype.val h
    rw [ProjHom.id_val, ZeroMemClass.coe_zero] at h'
    exact hne h'
  let e : ℂ ≃ₗ[ℂ] ProjHom π π := LinearEquiv.ofBijective
    { toFun := fun c ↦ c • ProjHom.id π
      map_add' := fun a b ↦ add_smul a b _
      map_smul' := fun a b ↦ by simp only [RingHom.id_apply, smul_eq_mul, mul_smul] }
    ⟨fun a b hab ↦ by
      have h0 : (a - b) • ProjHom.id π = 0 := by
        rw [sub_smul, sub_eq_zero]; exact hab
      rcases smul_eq_zero.mp h0 with h | h
      · exact sub_eq_zero.mp h
      · exact (hne' h).elim,
    fun f ↦ by
      rcases hspan f with ⟨c, hc⟩
      refine ⟨c, ProjHom.ext ?_⟩
      change (c • ProjHom.id π).val = f.val -- compare underlying morphisms
      rw [SetLike.val_smul, ProjHom.id_val, hc]⟩
  change Module.finrank ℂ (ProjHom π π) = 1 -- `End π` is `ProjHom π π`
  rw [← e.finrank_eq, Module.finrank_self]

/-- Helper: in `D2nPA n hn`, any morphism `f : ProjHom π₁ π₂` between two cap/cup-killing
projections decomposes into a TL term and a one-`S` term via Corollary 3.3 (`d2nPA_at_most_one_S`).
-/
private lemma d2n_projHom_decomp {n : ℕ} (hn : 2 ≤ n) {π₁ π₂ : ProjObj (D2nPA n hn)}
    (hcap₁ : ∀ (i : ℕ) (hi : i + 1 < π₁.strands),
      (D2nPA n hn).comp π₁.proj
        ((D2nPA n hn).atPos i (D2nPA n hn).cap (π₁.strands - i - 2) (by omega)
          (by omega : i + 0 + (π₁.strands - i - 2) = π₁.strands - 2)) = 0)
    (f : ProjHom π₁ π₂) :
    ∃ (t : (D2nPA n hn).Hom π₁.strands π₂.strands)
      (g : (D2nPA n hn).Hom (4 * n - 4 + π₁.strands) π₂.strands),
      t ∈ (D2nPA n hn).tlNormal π₁.strands π₂.strands ∧
      g ∈ (D2nPA n hn).tlNormal (4 * n - 4 + π₁.strands) π₂.strands ∧
      f.val =
        (D2nPA n hn).comp π₁.proj ((D2nPA n hn).comp t π₂.proj) +
        (D2nPA n hn).comp
          ((D2nPA n hn).comp π₁.proj
            ((D2nPA n hn).atPos 0 (genS n hn) π₁.strands (by omega) (by omega)))
          ((D2nPA n hn).comp g π₂.proj) ∧
      (∀ (i : ℕ) (hi : i + 2 ≤ 4 * n - 4),
        (D2nPA n hn).comp
          ((D2nPA n hn).comp π₁.proj
            ((D2nPA n hn).atPos 0 (genS n hn) π₁.strands (by omega) (by omega)))
          ((D2nPA n hn).atPos i (D2nPA n hn).cap ((4 * n - 4 + π₁.strands) - i - 2)
            (by omega : i + 2 + ((4 * n - 4 + π₁.strands) - i - 2) = 4 * n - 4 + π₁.strands)
            (by omega : i + 0 + ((4 * n - 4 + π₁.strands) - i - 2) =
              (4 * n - 4 + π₁.strands) - 2)) = 0) ∧
      (∀ (i : ℕ) (hi : i + 2 ≤ π₁.strands),
        (D2nPA n hn).comp
          ((D2nPA n hn).comp π₁.proj
            ((D2nPA n hn).atPos 0 (genS n hn) π₁.strands (by omega) (by omega)))
          ((D2nPA n hn).atPos (4 * n - 4 + i) (D2nPA n hn).cap
            ((4 * n - 4 + π₁.strands) - (4 * n - 4 + i) - 2)
            (by omega : (4 * n - 4 + i) + 2 + ((4 * n - 4 + π₁.strands) - (4 * n - 4 + i) - 2) =
              4 * n - 4 + π₁.strands)
            (by omega : (4 * n - 4 + i) + 0 + ((4 * n - 4 + π₁.strands) - (4 * n - 4 + i) - 2) =
              (4 * n - 4 + π₁.strands) - 2)) = 0) := by
  rcases d2nPA_at_most_one_S n hn f.val with ⟨t, ht, g, hg, hfg⟩
  refine ⟨t, g, ht, hg, ?_, ?_, ?_⟩
  · have hmem := ProjHom.mem_iff.mp f.property
    have h1 : f.val = (D2nPA n hn).comp π₁.proj ((D2nPA n hn).comp f.val π₂.proj) := by
      rw [hmem.right, hmem.left]
    rw [h1, hfg, (D2nPA n hn).comp_add_left, (D2nPA n hn).comp_add_right,
      (D2nPA n hn).comp_assoc, (D2nPA n hn).comp_assoc]
  · intro i hi
    rw [(D2nPA n hn).comp_assoc]
    have hcomp := (D2nPA n hn).atPos_comp 0 (genS n hn)
      ((D2nPA n hn).atPos i (D2nPA n hn).cap (4 * n - 4 - i - 2)
        (by omega : i + 2 + (4 * n - 4 - i - 2) = 4 * n - 4)
        (by omega : i + 0 + (4 * n - 4 - i - 2) = 4 * n - 4 - 2)) π₁.strands
      (by omega : 0 + 0 + π₁.strands = π₁.strands)
      (by omega : 0 + (4 * n - 4) + π₁.strands = 4 * n - 4 + π₁.strands)
      (by omega : 0 + (4 * n - 4 - 2) + π₁.strands = 4 * n - 4 + π₁.strands - 2)
    rw [(D2nPA n hn).atPos_atPos,
      (D2nPA n hn).atPos_congr_lr (by omega : 0 + i = i)
        (by omega : 4 * n - 4 - i - 2 + π₁.strands = 4 * n - 4 + π₁.strands - i - 2)] at hcomp
    have hcap0 := d2nPA_otherScaps n hn i hi
    rw [(D2nPA n hn).capAt_def] at hcap0
    rw [hcomp, hcap0, (D2nPA n hn).atPos_zero, (D2nPA n hn).comp_zero_right]
  · intro i hi
    have hcomm := (D2nPA n hn).atPos_comm 0 (genS n hn) i (D2nPA n hn).cap (π₁.strands - i - 2)
      (by omega : 0 + 0 + (i + 2 + (π₁.strands - i - 2)) = π₁.strands)
      (by omega : 0 + (4 * n - 4) + (i + 2 + (π₁.strands - i - 2)) = 4 * n - 4 + π₁.strands)
      (by omega : 0 + 0 + i + 0 + (π₁.strands - i - 2) = π₁.strands - 2)
      (by omega : 0 + (4 * n - 4) + i + 0 + (π₁.strands - i - 2) = 4 * n - 4 + π₁.strands - 2)
    rw [(D2nPA n hn).atPos_congr_lr rfl (by omega : i + 2 + (π₁.strands - i - 2) = π₁.strands),
      (D2nPA n hn).atPos_congr_lr (by omega : 0 + (4 * n - 4) + i = 4 * n - 4 + i)
        (by omega : π₁.strands - i - 2 = 4 * n - 4 + π₁.strands - (4 * n - 4 + i) - 2),
      (D2nPA n hn).atPos_congr_lr (by omega : 0 + 0 + i = i) rfl,
      (D2nPA n hn).atPos_congr_lr rfl
        (by omega : i + 0 + (π₁.strands - i - 2) = π₁.strands - 2)] at hcomm
    rw [(D2nPA n hn).comp_assoc, hcomm, ← (D2nPA n hn).comp_assoc,
      hcap₁ i (by omega), (D2nPA n hn).comp_zero_left]

/-- **Lemma 4.8 (`LemmasA1`)**: Every Jones-Wenzl projection `f^{(k)}` (`0 ≤ k ≤ 2n - 3`) is
minimal in `D2nPA n hn`. -/
theorem isMinimalProj_jw (n : ℕ) (hn : 2 ≤ n) (k : Fin (2 * n - 2)) :
    IsMinimalProj (d2nObj n hn (.jw k)) := by
  set P := D2nPA n hn
  apply isMinimalProj_of_span_id
  · intro h0
    have htr := congrArg P.rightTrace h0
    rw [P.rightTrace_zero] at htr
    change P.rightTrace (P.jwPA n k.val) = 0 at htr -- the projection of `.jw k` is `jwPA n k.val`
    rw [P.rightTrace_jwPA (d2nPA_delta n hn) (by omega)] at htr
    rcases smul_eq_zero.mp htr with hq | hid
    · exact qNum_ne_zero (by omega) (by omega) hq
    · exact d2nPA_id_zero_ne_zero n hn hid
  · intro f
    have hcap := d2nObj_comp_atPos_cap n hn (.jw k)
    have hcup := atPos_cup_comp_d2nObj n hn (.jw k)
    rcases d2n_projHom_decomp hn hcap f with ⟨t, g, ht, hg, hfg, hcapL, hcapR⟩
    have hTL := (comp_tlNormal_sandwich (D2nPA n hn) hcap hcup ht).right rfl
    rcases hTL with ⟨c, hc⟩
    have hS0 := (comp_tlNormal_twoBlocks (D2nPA n hn)
      ((D2nPA n hn).comp (d2nObj n hn (.jw k)).proj
        ((D2nPA n hn).atPos 0 (genS n hn) (d2nObj n hn (.jw k)).strands (by omega) (by omega)))
      (d2nObj n hn (.jw k)).proj hcapL hcapR hcup hg).left (by
      change k.val + k.val < 4 * n - 4; omega) -- `.jw k` has `k.val` strands
    rw [hfg, hc, hS0, add_zero, (D2nPA n hn).castHom_rfl, (d2nObj n hn (.jw k)).idem]
    exact ⟨c, rfl⟩

private lemma genS_comp_nestedCap_eq_genSSquare (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp
      ((D2nPA n hn).atPos 0 (genS n hn) (2 * n - 2) (by omega : 0 + 0 + (2 * n - 2) = 2 * n - 2)
        (by omega : 0 + (4 * n - 4) + (2 * n - 2) = 4 * n - 4 + (2 * n - 2)))
      ((D2nPA n hn).atPos (2 * n - 2) ((D2nPA n hn).nestedCap (2 * n - 2)) 0
        (by omega : (2 * n - 2) + ((2 * n - 2) + (2 * n - 2)) + 0 = 4 * n - 4 + (2 * n - 2))
        (by omega : (2 * n - 2) + 0 + 0 = 2 * n - 2)) =
      genSSquare n hn := by
  set P := D2nPA n hn
  set m := 2 * n - 2
  have h4 : 4 * n - 4 = m + m := by omega
  have hmid : 4 * n - 4 + m = m + (m + m) := by omega
  rw [genSSquare_def, P.bendRight_def,
    P.atPos_castHom 0 rfl h4 (genS n hn) m (by omega) (by omega : 0 + (m + m) + m = m + (m + m)),
    ← P.castHom_atPos 0 (genS n hn) m (by omega : 0 + 0 + m = m)
      (by omega : 0 + (4 * n - 4) + m = 4 * n - 4 + m) rfl hmid,
    P.castHom_comp_mid hmid, P.castHom_atPos]

/-- Generalized Lemma 4.9: `projPQ n hn ε` is minimal for any `ε` with `ε ^ 2 = 1`. -/
private lemma isMinimalProj_projPQ (n : ℕ) (hn : 2 ≤ n) {ε : ℂ} (hε : ε ^ 2 = 1) :
    IsMinimalProj (⟨2 * n - 2, projPQ n hn ε, projPQ_idem n hn hε⟩ : ProjObj (D2nPA n hn)) := by
  set P := D2nPA n hn
  set m := 2 * n - 2
  let π : ProjObj P := ⟨m, projPQ n hn ε, projPQ_idem n hn hε⟩
  apply isMinimalProj_of_span_id
  · intro h0
    have htr := congrArg P.rightTrace h0
    rw [P.rightTrace_zero] at htr
    change P.rightTrace (projPQ n hn ε) = 0 at htr -- the projection of `π` is `projPQ n hn ε`
    rw [rightTrace_projPQ n hn ε] at htr
    rcases smul_eq_zero.mp htr with hq | hid
    · have h2 : (2 : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by norm_num)
      exact mul_ne_zero h2 (qNum_ne_zero (by omega) (by omega)) hq
    · exact d2nPA_id_zero_ne_zero n hn hid
  · intro f
    have hcap := projPQ_comp_atPos_cap n hn ε
    have hcup := atPos_cup_comp_projPQ n hn ε
    rcases d2n_projHom_decomp hn (π₁ := π) (π₂ := π) hcap f with
      ⟨t, g, ht, hg, hfg, hcapL, hcapR⟩
    have hTL := (comp_tlNormal_sandwich (D2nPA n hn) hcap hcup ht).right rfl
    rcases hTL with ⟨c, hc⟩
    have hS := (comp_tlNormal_twoBlocks (D2nPA n hn)
      ((D2nPA n hn).comp π.proj
        ((D2nPA n hn).atPos 0 (genS n hn) π.strands (by omega) (by omega)))
      π.proj hcapL hcapR hcup hg).right (by omega : 4 * n - 4 = m + m)
    rcases hS with ⟨α, hα⟩
    have hbend : (D2nPA n hn).comp
        ((D2nPA n hn).comp (projPQ n hn ε)
          ((D2nPA n hn).atPos 0 (genS n hn) m (by omega : 0 + 0 + m = m)
            (by omega : 0 + (4 * n - 4) + m = 4 * n - 4 + m)))
        ((D2nPA n hn).comp
          ((D2nPA n hn).atPos m ((D2nPA n hn).nestedCap m) 0
            (by omega : m + (m + m) + 0 = 4 * n - 4 + m) (by omega : m + 0 + 0 = m))
          (projPQ n hn ε)) =
        ε • projPQ n hn ε := by
      rw [(D2nPA n hn).comp_assoc (projPQ n hn ε),
        ← (D2nPA n hn).comp_assoc ((D2nPA n hn).atPos 0 (genS n hn) m _ _),
        genS_comp_nestedCap_eq_genSSquare n hn,
        ← (D2nPA n hn).comp_assoc, projPQ_comp_genSSquare n hn hε,
        (D2nPA n hn).comp_smul_left, projPQ_idem n hn hε]
    rw [hfg, hc, hα, hbend, (D2nPA n hn).castHom_rfl, projPQ_idem n hn hε, smul_smul, ← add_smul]
    exact ⟨c + α * ε, rfl⟩

/-- **Lemma 4.9 (`LemmasA2`, part 1)**: `P = (f^{(2n - 2)} + S) / 2` is minimal in `D2nPA n hn`. -/
theorem isMinimalProj_P (n : ℕ) (hn : 2 ≤ n) : IsMinimalProj (d2nObj n hn .P) :=
  isMinimalProj_projPQ n hn (ε := 1) (by norm_num)

/-- **Lemma 4.9 (`LemmasA2`, part 2)**: `Q = (f^{(2n - 2)} - S) / 2` is minimal in `D2nPA n hn`. -/
theorem isMinimalProj_Q (n : ℕ) (hn : 2 ≤ n) : IsMinimalProj (d2nObj n hn .Q) :=
  isMinimalProj_projPQ n hn (ε := -1) (by norm_num)

/-- Every `d2nObj n hn i` is minimal (combining Lemmas 4.8 and 4.9). -/
theorem isMinimalProj_d2nObj (n : ℕ) (hn : 2 ≤ n) (i : D2nLabel n) :
    IsMinimalProj (d2nObj n hn i) := by
  cases i with
  | jw k => exact isMinimalProj_jw n hn k
  | P => exact isMinimalProj_P n hn
  | Q => exact isMinimalProj_Q n hn

/-- **Lemma 4.10 (`lem:no-homs`)**: Distinct minimal projections in
`{f^{(0)}, ..., f^{(2n - 3)}, P, Q}` have zero morphism space between them. -/
theorem d2nObj_orthogonal (n : ℕ) (hn : 2 ≤ n) {i j : D2nLabel n} (hij : i ≠ j) :
    Subsingleton (ProjHom (d2nObj n hn i) (d2nObj n hn j)) := by
  refine ⟨fun f g ↦ ?_⟩
  have hzero : ∀ h : ProjHom (d2nObj n hn i) (d2nObj n hn j), h.val = 0 := by
    intro h
    have hcap := d2nObj_comp_atPos_cap n hn i
    have hcup := atPos_cup_comp_d2nObj n hn j
    rcases d2n_projHom_decomp hn hcap h with ⟨t, u, ht, hu, htu, hcapL, hcapR⟩
    have hsand := comp_tlNormal_sandwich (D2nPA n hn) hcap hcup ht
    have htwo := comp_tlNormal_twoBlocks (D2nPA n hn)
      ((D2nPA n hn).comp (d2nObj n hn i).proj
        ((D2nPA n hn).atPos 0 (genS n hn) (d2nObj n hn i).strands (by omega) (by omega)))
      (d2nObj n hn j).proj hcapL hcapR hcup hu
    cases i <;> cases j
    · rename_i a b
      have hab : a.val ≠ b.val := fun heq ↦ hij (congrArg D2nLabel.jw (Fin.ext heq))
      rw [htu, hsand.left hab, htwo.left (by change b.val + a.val < 4 * n - 4; omega), add_zero]
    · rename_i a
      have hab : a.val ≠ 2 * n - 2 := by omega
      rw [htu, hsand.left hab, htwo.left (by change (2 * n - 2) + a.val < 4 * n - 4; omega),
        add_zero]
    · rename_i a
      have hab : a.val ≠ 2 * n - 2 := by omega
      rw [htu, hsand.left hab, htwo.left (by change (2 * n - 2) + a.val < 4 * n - 4; omega),
        add_zero]
    · rename_i b
      have hab : 2 * n - 2 ≠ b.val := by omega
      rw [htu, hsand.left hab, htwo.left (by change b.val + (2 * n - 2) < 4 * n - 4; omega),
        add_zero]
    · exact (hij rfl).elim
    · rcases hsand.right rfl with ⟨c, hc⟩
      rcases htwo.right (by change 4 * n - 4 = (2 * n - 2) + (2 * n - 2); omega) with ⟨α, hα⟩
      have hzero1 : (D2nPA n hn).comp (d2nObj n hn .P).proj
          ((D2nPA n hn).comp t (d2nObj n hn .Q).proj) = 0 := by
        rw [hc]
        -- the `.P`, `.Q` projections are `projP`, `projQ`
        change c • (D2nPA n hn).comp (projP n hn) ((D2nPA n hn).castHom rfl rfl (projQ n hn)) = 0
        rw [(D2nPA n hn).castHom_rfl, projP_comp_projQ n hn, smul_zero]
      have hzero2 : (D2nPA n hn).comp
          ((D2nPA n hn).comp (d2nObj n hn .P).proj
            ((D2nPA n hn).atPos 0 (genS n hn) (d2nObj n hn .P).strands (by omega) (by omega)))
          ((D2nPA n hn).comp u (d2nObj n hn .Q).proj) = 0 := by
        rw [hα]
        -- `.P`, `.Q` projections are `projP`, `projQ` on `2 * n - 2` strands
        change α • (D2nPA n hn).comp
          ((D2nPA n hn).comp (projP n hn)
            ((D2nPA n hn).atPos 0 (genS n hn) (2 * n - 2)
              (by omega : 0 + 0 + (2 * n - 2) = 2 * n - 2)
              (by omega : 0 + (4 * n - 4) + (2 * n - 2) = 4 * n - 4 + (2 * n - 2))))
          ((D2nPA n hn).comp
            ((D2nPA n hn).atPos (2 * n - 2) ((D2nPA n hn).nestedCap (2 * n - 2)) 0
              (by omega : (2 * n - 2) + ((2 * n - 2) + (2 * n - 2)) + 0 = 4 * n - 4 + (2 * n - 2))
              (by omega : (2 * n - 2) + 0 + 0 = 2 * n - 2))
            (projQ n hn)) = 0
        rw [(D2nPA n hn).comp_assoc (projP n hn),
          ← (D2nPA n hn).comp_assoc ((D2nPA n hn).atPos 0 (genS n hn) (2 * n - 2) _ _),
          genS_comp_nestedCap_eq_genSSquare n hn, ← (D2nPA n hn).comp_assoc]
        have hpS : (D2nPA n hn).comp (projP n hn) (genSSquare n hn) = projP n hn := by
          unfold projP; rw [projPQ_comp_genSSquare n hn (ε := 1) (by norm_num), one_smul]
        rw [hpS, projP_comp_projQ n hn, smul_zero]
      rw [htu, hzero1, hzero2, add_zero]
    · rename_i b
      have hab : 2 * n - 2 ≠ b.val := by omega
      rw [htu, hsand.left hab, htwo.left (by change b.val + (2 * n - 2) < 4 * n - 4; omega),
        add_zero]
    · rcases hsand.right rfl with ⟨c, hc⟩
      rcases htwo.right (by change 4 * n - 4 = (2 * n - 2) + (2 * n - 2); omega) with ⟨α, hα⟩
      have hzero1 : (D2nPA n hn).comp (d2nObj n hn .Q).proj
          ((D2nPA n hn).comp t (d2nObj n hn .P).proj) = 0 := by
        rw [hc]
        -- the `.Q`, `.P` projections are `projQ`, `projP`
        change c • (D2nPA n hn).comp (projQ n hn) ((D2nPA n hn).castHom rfl rfl (projP n hn)) = 0
        rw [(D2nPA n hn).castHom_rfl, projQ_comp_projP n hn, smul_zero]
      have hzero2 : (D2nPA n hn).comp
          ((D2nPA n hn).comp (d2nObj n hn .Q).proj
            ((D2nPA n hn).atPos 0 (genS n hn) (d2nObj n hn .Q).strands (by omega) (by omega)))
          ((D2nPA n hn).comp u (d2nObj n hn .P).proj) = 0 := by
        rw [hα]
        -- `.Q`, `.P` projections are `projQ`, `projP` on `2 * n - 2` strands
        change α • (D2nPA n hn).comp
          ((D2nPA n hn).comp (projQ n hn)
            ((D2nPA n hn).atPos 0 (genS n hn) (2 * n - 2)
              (by omega : 0 + 0 + (2 * n - 2) = 2 * n - 2)
              (by omega : 0 + (4 * n - 4) + (2 * n - 2) = 4 * n - 4 + (2 * n - 2))))
          ((D2nPA n hn).comp
            ((D2nPA n hn).atPos (2 * n - 2) ((D2nPA n hn).nestedCap (2 * n - 2)) 0
              (by omega : (2 * n - 2) + ((2 * n - 2) + (2 * n - 2)) + 0 = 4 * n - 4 + (2 * n - 2))
              (by omega : (2 * n - 2) + 0 + 0 = 2 * n - 2))
            (projP n hn)) = 0
        rw [(D2nPA n hn).comp_assoc (projQ n hn),
          ← (D2nPA n hn).comp_assoc ((D2nPA n hn).atPos 0 (genS n hn) (2 * n - 2) _ _),
          genS_comp_nestedCap_eq_genSSquare n hn, ← (D2nPA n hn).comp_assoc]
        have hqS : (D2nPA n hn).comp (projQ n hn) (genSSquare n hn) = (-1 : ℂ) • projQ n hn := by
          unfold projQ; exact projPQ_comp_genSSquare n hn (ε := -1) (by norm_num)
        rw [hqS, (D2nPA n hn).comp_smul_left, projQ_comp_projP n hn, smul_zero, smul_zero]
      rw [htu, hzero1, hzero2, add_zero]
    · exact (hij rfl).elim
  exact ProjHom.ext ((hzero f).trans (hzero g).symm)

end Papers.arxiv_0808_0764
