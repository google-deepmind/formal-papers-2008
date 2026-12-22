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

public import Papers.arxiv_0808_0764.TadpoleQuantum
public import Papers.arxiv_0808_0764.PlanarPresentation

import Mathlib.Tactic.NormNum

/-!
# Appendix A: Presentation and Rotation Discrepancy for the $T_n$ Planar Algebras

This module formalizes the generators-and-relations presentation of the tadpole planar algebras
$T_n$ (`k = 2n + 1`, `q = exp(π i / (2n + 3))`) from Appendix A of Morrison, Peters, and Snyder,
*Skein theory for the $D_{2n}$ planar algebras* (`arXiv:0808.0764v4`):

* `rot_pow_eq_self`: if `P.rot S = lam • S` for `S : P.Hom 0 (k + 1)`, then `lam ^ (k + 1) • S = S`.
* `tnPA_genS_eq_zero_of_rot_eq_I_smul`: **Source discrepancy theorem** showing that the
  literal v4 printing of the rotation relation (`rot S = i • S`) in Appendix A forces `S = 0`
  and `P.id 0 = 0` for every odd strand count `k = 2n + 1`. The unique sharp rotation relation
  is `rot S = S`.
* `TnGen`, `TnRel`, `TnPA n`, `tnGenS n`, `tnGenSDown n`: generators-and-relations presentation
  of `T_n` (an instance of `PresentedPA`) with `delta`, sharp `rotS` (`rot S = S`), `capS`, and
  `twoS`.
* `TnPA.lift`, `TnPA.lift_tnGenS`, `TnPA.hom_ext`, `TnPA.hom_ind`: universal property and
  structural induction for `TnPA n`.
-/

public section

namespace Papers.arxiv_0808_0764

open UnshadedPlanarAlgebra

/-! ### Part 1: Rotation Periodicity and Appendix A Discrepancy Theorem -/

private lemma rot_rotK_step (P : UnshadedPlanarAlgebra) {k a b : ℕ} (hab : a + (b + 1) = k + 1)
    (f : P.Hom 0 (k + 1)) :
    P.rot (P.castHom rfl (by omega : (b + 1) + a = k + 1)
        (P.rotK a (b + 1) (P.castHom rfl hab.symm f))) =
      P.castHom rfl (by omega : b + (a + 1) = k + 1)
        (P.rotK (a + 1) b (P.castHom rfl (by omega : k + 1 = (a + 1) + b) f)) := by
  have hk : b + a = k := by omega
  subst hk
  set f' : P.Hom 0 (a + (b + 1)) := P.castHom rfl hab.symm f
  have hL : P.bendLeft 1 (b + a)
        (P.castHom rfl (by omega : (b + 1) + a = 1 + (b + a)) (P.rotK a (b + 1) f')) =
      P.comp (P.atPos 1 (P.nestedCup a) 0 (by omega) (by omega : 1 + (a + a) + 0 = (1 + a) + a))
        (P.atPos 0 (P.bendLeft (a + 1) b
            (P.castHom rfl (by omega : a + (b + 1) = (a + 1) + b) f')) a
          (by omega) (by omega)) := by
    rw [P.bendLeft_def, P.rotK_def, P.unbendRight_def, P.atPos_castHom]
    rw [← P.atPos_comp 1 (P.nestedCup a)
        (P.atPos 0 (P.bendLeft a (b + 1) f') a (by omega : 0 + a + a = a + a)
          (by omega : 0 + (b + 1) + a = (b + 1) + a)) 0
        (by omega : 1 + 0 + 0 = 1) (by omega : 1 + (a + a) + 0 = (1 + a) + a)
        (by omega : 1 + ((b + 1) + a) + 0 = 1 + 1 + (b + a)),
      P.atPos_atPos, P.atPos_congr_lr (by omega : 1 + 0 = 1) (by omega : a + 0 = a),
      P.comp_assoc, P.nestedCap_one,
      -- split the cap padding `b + a` into `b` then `a` strands
      show P.atPos 0 P.cap (b + a) (by omega : 0 + 2 + (b + a) = 1 + 1 + (b + a))
          (by omega : 0 + 0 + (b + a) = b + a) =
        P.atPos 0 (P.atPos 0 P.cap b (by omega : 0 + 2 + b = 2 + b)
          (by omega : 0 + 0 + b = b)) a
          (by omega : 0 + (2 + b) + a = 1 + 1 + (b + a)) (by omega : 0 + b + a = b + a) from by
        rw [P.atPos_atPos, P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : b + a = b + a)],
      -- factor `atPos 1 (bendLeft ..) a` through padding `0` then `a` strands
      show P.atPos 1 (P.bendLeft a (b + 1) f') a (by omega : 1 + a + a = (1 + a) + a)
          (by omega : 1 + (b + 1) + a = 1 + 1 + (b + a)) =
        P.atPos 0 (P.atPos 1 (P.bendLeft a (b + 1) f') 0 (by omega : 1 + a + 0 = a + 1)
          (by omega : 1 + (b + 1) + 0 = 2 + b)) a
          (by omega : 0 + (a + 1) + a = (1 + a) + a)
          (by omega : 0 + (2 + b) + a = 1 + 1 + (b + a)) from by
        rw [P.atPos_atPos, P.atPos_congr_lr (by omega : 0 + 1 = 1) (by omega : 0 + a = a)],
      P.atPos_comp]
    congr 1; congr 1
    rw [P.bendLeft_def, P.bendLeft_def,
      ← P.atPos_comp 1 (P.atPos a f' 0 (by omega : a + 0 + 0 = a)
          (by omega : a + (a + (b + 1)) + 0 = a + a + (b + 1)))
        (P.atPos 0 (P.nestedCap a) (b + 1)
          (by omega : 0 + (a + a) + (b + 1) = a + a + (b + 1))
          (by omega : 0 + 0 + (b + 1) = b + 1)) 0
        (by omega : 1 + a + 0 = a + 1)
        (by omega : 1 + (a + a + (b + 1)) + 0 = (a + 1) + (a + 1) + b)
        (by omega : 1 + (b + 1) + 0 = 2 + b),
      P.atPos_atPos, P.atPos_atPos, P.comp_assoc,
      P.atPos_congr_lr (by omega : 1 + a = a + 1) (by omega : 0 + 0 = 0),
      P.atPos_congr_lr (by omega : 1 + 0 = 1) (by omega : (b + 1) + 0 = b + 1)]
    have hnc : P.comp (P.atPos 1 (P.nestedCap a) (b + 1)
          (by omega : 1 + (a + a) + (b + 1) = (a + 1) + (a + 1) + b)
          (by omega : 1 + 0 + (b + 1) = 2 + b))
        (P.atPos 0 P.cap b (by omega : 0 + 2 + b = 2 + b) (by omega : 0 + 0 + b = b)) =
        P.atPos 0 (P.nestedCap (a + 1)) b (by omega) (by omega) := by
      have hna := P.nestedCap_add 1 a
      rw [P.nestedCap_one] at hna
      have hna' : P.nestedCap (a + 1) =
          P.comp (P.atPos 1 (P.nestedCap a) 1
            (by omega : 1 + (a + a) + 1 = (a + 1) + (a + 1)) (by omega : 1 + 0 + 1 = 2)) P.cap := by
        have h := congrArg (P.castHom (by omega : (1 + a) + (1 + a) = (a + 1) + (a + 1)) rfl) hna
        rw [← P.castHom_comp_left, P.castHom_atPos] at h
        have h0 : P.castHom (by omega : (1 + a) + (1 + a) = (a + 1) + (a + 1)) rfl
            (P.nestedCap (1 + a)) = P.nestedCap (a + 1) := by
          have : ∀ m n (h : m = n), P.castHom (by omega : m + m = n + n) rfl (P.nestedCap m) =
              P.nestedCap n := by intro _ _ h; subst h; rw [P.castHom_rfl]
          exact this (1 + a) (a + 1) (by omega)
        rw [h0] at h
        exact h
      rw [hna', ← P.atPos_comp 0 _ _ b (by omega) (by omega : 0 + 2 + b = 2 + b)
          (by omega), P.atPos_atPos, P.atPos_congr_lr (by omega : 0 + 1 = 1)
          (by omega : 1 + b = b + 1)]
    rw [hnc]; dsimp only [f']; rw [P.atPos_castHom, P.atPos_castHom, P.atPos_castHom]
  rw [P.rot_eq_unbendRight_bendLeft, P.castHom_trans, hL, P.unbendRight_def,
    ← P.atPos_comp 0 (P.atPos 1 (P.nestedCup a) 0 (by omega) (by omega))
      (P.atPos 0 (P.bendLeft (a + 1) b _) a (by omega) (by omega)) 1
      (by omega : 0 + 1 + 1 = 1 + 1)
      (by omega : 0 + ((1 + a) + a) + 1 = (a + 1) + (a + 1)) (by omega),
    ← P.comp_assoc, P.atPos_atPos, P.atPos_atPos,
    P.atPos_congr_lr (by omega : 0 + 1 = 1) (by omega : 0 + 1 = 1),
    P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : a + 1 = a + 1)]
  have hncup : P.comp (P.nestedCup 1)
      (P.atPos 1 (P.nestedCup a) 1 (by omega : 1 + 0 + 1 = 1 + 1)
        (by omega : 1 + (a + a) + 1 = (a + 1) + (a + 1))) =
      P.nestedCup (a + 1) := by
    have hna := P.nestedCup_add 1 a
    have h0 : P.castHom rfl (by omega : (1 + a) + (1 + a) = (a + 1) + (a + 1))
        (P.nestedCup (1 + a)) = P.nestedCup (a + 1) := by
      have : ∀ m n (h : m = n), P.castHom rfl (by omega : m + m = n + n) (P.nestedCup m) =
          P.nestedCup n := by intro _ _ h; subst h; rw [P.castHom_rfl]
      exact this (1 + a) (a + 1) (by omega)
    rw [← h0, hna, ← P.castHom_comp_right, P.castHom_atPos]
  rw [hncup, P.rotK_def, P.unbendRight_def, ← P.castHom_comp_right, P.castHom_atPos]
  congr 1; congr 1; congr 1
  exact P.castHom_trans _ _ _ _ _

/-- If `P.rot S = lam • S` for `S : P.Hom 0 (k + 1)`, then `lam ^ (k + 1) • S = S`. -/
theorem rot_pow_eq_self (P : UnshadedPlanarAlgebra) {k : ℕ} {lam : ℂ} (S : P.Hom 0 (k + 1))
    (hrot : P.rot S = lam • S) :
    lam ^ (k + 1) • S = S := by
  have hiter : ∀ (a b : ℕ) (hab : a + b = k + 1),
      P.castHom rfl (by omega : b + a = k + 1) (P.rotK a b (P.castHom rfl hab.symm S)) =
        lam ^ a • S := by
    intro a
    induction a with
    | zero =>
      intro b hab
      rw [P.rotK_zero, P.castHom_trans, P.castHom_trans, P.castHom_rfl, pow_zero, one_smul]
    | succ a ih =>
      intro b hab
      have hstep := rot_rotK_step P (by omega : a + (b + 1) = k + 1) S
      rw [ih (b + 1) (by omega), P.rot_smul, hrot, smul_smul, ← pow_succ] at hstep
      exact hstep.symm
  have hfull := hiter (k + 1) 0 (by omega)
  rw [P.rotK_full, P.castHom_trans, P.castHom_trans, P.castHom_rfl] at hfull
  exact hfull.symm

/-- **Appendix A Source Discrepancy Theorem**: In any unshaded planar algebra `P` with loop value
`tnDelta n`, if a `(2n + 1)`-strand generator `S : P.Hom 0 (2n + 1)` satisfies the rotation
relation printed in v4 (`rot S = i • S`) and the two-`S` relation
`rightMate S ∘ S = [n + 1]_q • f^{(2n + 1)}`, then `S = 0` and `P.id 0 = 0` (the planar algebra
collapses to zero). The unique sharp rotation relation for odd `k = 2n + 1` is `rot S = S`. -/
theorem tnPA_genS_eq_zero_of_rot_eq_I_smul (P : UnshadedPlanarAlgebra) (n : ℕ)
    (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    (S : P.Hom 0 (2 * n + 1))
    (hrotI : P.rot S = Complex.I • S)
    (htwoS : P.comp (P.rightMate S) S = tnQNum n (n + 1) • P.tnJwPA n (2 * n + 1)) :
    S = 0 ∧ P.id 0 = 0 := by
  have hpow := rot_pow_eq_self P S hrotI
  have hI : (Complex.I : ℂ) ^ (2 * n + 1) = (-1 : ℂ) ^ n * Complex.I := by
    rw [pow_succ, pow_mul, Complex.I_sq]
  rw [hI] at hpow
  have hne : (-1 : ℂ) ^ n * Complex.I - 1 ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    have hpowR : ((-1 : ℂ) ^ n) = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [hpowR] at him
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, Complex.one_im, sub_zero,
      Complex.zero_im] at him
    exact pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0) him
  have hS0 : S = 0 := by
    have hsub : ((-1 : ℂ) ^ n * Complex.I - 1) • S = 0 := by
      rw [sub_smul, one_smul, hpow, sub_self]
    have h1 := congrArg (((-1 : ℂ) ^ n * Complex.I - 1)⁻¹ • ·) hsub
    simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] using h1
  refine ⟨hS0, ?_⟩
  rw [hS0, P.comp_zero_right] at htwoS
  have hcne : tnQNum n (n + 1) ≠ 0 := tnQNum_ne_zero (by omega) (by omega)
  have hjw0 : P.tnJwPA n (2 * n + 1) = 0 := by
    have h1 := congrArg ((tnQNum n (n + 1))⁻¹ • ·) htwoS.symm
    simpa only [smul_smul, inv_mul_cancel₀ hcne, one_smul, smul_zero] using h1
  have htr := congrArg P.rightTrace hjw0
  rw [P.rightTrace_tnJwPA hδ (by omega), tnQNum_top_one n, one_smul, P.rightTrace_zero] at htr
  exact htr

/-! ### Part 2: Generators-and-Relations Presentation `TnPA n` -/

/-- The generating box of `T_n`: a single `S : 0 → 2n + 1`. -/
inductive TnGen (n : ℕ) : ℕ → ℕ → Type
  | S : TnGen n 0 (2 * n + 1)

/-- The four Appendix A relations for `T_n`, with the sharp rotation relation `rot S = S`. -/
inductive TnRel (n : ℕ) : ∀ a b : ℕ, PExpr (TnGen n) a b → PExpr (TnGen n) a b → Prop
  /-- Appendix A Relation (1): closed loop evaluates to `tnDelta n = 2 cos(π / (2n + 3))`. -/
  | delta : TnRel n 0 0 (.comp .cup .cap) (.smul (tnDelta n) (.id 0))
  /-- Appendix A Relation (2) (sharp form): 1-click rotation fixes `S` (`rot S = S`). -/
  | rotS : TnRel n 0 (2 * n + 1) (PExpr.rotE (.gen .S)) (.gen .S)
  /-- Appendix A Relation (3): capping the first two strands of `S` vanishes for `n ≥ 1`. -/
  | capS (hn : 1 ≤ n) : TnRel n 0 (2 * n + 1 - 2) (PExpr.capAtE (.gen .S) 0 (by omega)) .zero
  /-- Appendix A Relation (4) (`twoS-T`): `rightMate S ∘ S = [n + 1]_q • f^{(2n + 1)}`. -/
  | twoS : TnRel n (2 * n + 1) (2 * n + 1) (.comp (PExpr.rightMate (.gen .S)) (.gen .S))
      (.smul (tnQNum n (n + 1)) (PExpr.jwExpr (TnGen n) (tnQNum n) (2 * n + 1)))

/-- The tadpole planar algebra `T_n` of Appendix A, presented by `TnGen n` and `TnRel n`. -/
noncomputable def TnPA (n : ℕ) : UnshadedPlanarAlgebra := PresentedPA (TnGen n) (TnRel n)

/-- The generating `(0, 2n + 1)`-box `S` of `TnPA n`. -/
noncomputable def tnGenS (n : ℕ) : (TnPA n).Hom 0 (2 * n + 1) :=
  PresentedPA.gen (R := TnRel n) .S

/-- The 180-degree rotated `(2n + 1, 0)`-box `S' = rightMate S` of `TnPA n`. -/
noncomputable def tnGenSDown (n : ℕ) : (TnPA n).Hom (2 * n + 1) 0 :=
  (TnPA n).rightMate (tnGenS n)

lemma tnGenSDown_def (n : ℕ) : tnGenSDown n = (TnPA n).rightMate (tnGenS n) := by rfl

/-- Interpretation of the generating box of `T_n` as a given `s : P.Hom 0 (2n + 1)`. -/
def tnGenEval {n : ℕ} {P : UnshadedPlanarAlgebra} (s : P.Hom 0 (2 * n + 1)) :
    ∀ {a b : ℕ}, TnGen n a b → P.Hom a b
  | _, _, .S => s

@[simp] lemma tnGenEval_S {n : ℕ} {P : UnshadedPlanarAlgebra} (s : P.Hom 0 (2 * n + 1)) :
    tnGenEval s TnGen.S = s := by rfl

private lemma tnRel_eval {n : ℕ} (P : UnshadedPlanarAlgebra) (s : P.Hom 0 (2 * n + 1))
    (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    (hrot : P.rot s = s)
    (hcap : ∀ hn : 1 ≤ n, P.capAt (2 * n + 1) 0 (by omega) s = 0)
    (htwo : P.comp (P.rightMate s) s = tnQNum n (n + 1) • P.tnJwPA n (2 * n + 1))
    {a b : ℕ} {x y : PExpr (TnGen n) a b} (h : TnRel n a b x y) :
    PExpr.eval P (tnGenEval s) x = PExpr.eval P (tnGenEval s) y := by
  cases h with
  | delta =>
    simpa only [PExpr.eval_comp, PExpr.eval_cup, PExpr.eval_cap, PExpr.eval_smul,
      PExpr.eval_id] using hδ
  | rotS => rw [PExpr.eval_rotE, PExpr.eval_gen, tnGenEval_S]; exact hrot
  | capS hn => rw [PExpr.eval_capAtE, PExpr.eval_gen, PExpr.eval_zero, tnGenEval_S]; exact hcap hn
  | twoS =>
    rw [PExpr.eval_comp, PExpr.eval_rightMate, PExpr.eval_gen, PExpr.eval_smul, tnGenEval_S,
      PExpr.eval_jwExpr P _ (tnQNum n) (P.tnJwPA n) (P.tnJwPA_zero n) (P.tnJwPA_one n)
        (P.tnJwPA_succ_succ n)]
    exact htwo

private lemma tnPA_eval_rel {n : ℕ} {a b : ℕ} {x y : PExpr (TnGen n) a b} (h : TnRel n a b x y) :
    PExpr.eval (TnPA n) (tnGenEval (tnGenS n)) x =
      PExpr.eval (TnPA n) (tnGenEval (tnGenS n)) y := by
  have hσ : (fun {a b} (g : TnGen n a b) ↦ tnGenEval (tnGenS n) g) =
      fun {a b} (g : TnGen n a b) ↦ PresentedPA.gen (R := TnRel n) g := by
    funext a b g; cases g; rfl
  rw [hσ]
  exact PresentedPA.eval_eq_of_rel h

/-- Appendix A Relation (1): a closed loop in `TnPA n` evaluates to `tnDelta n`. -/
theorem tnPA_delta (n : ℕ) :
    (TnPA n).comp (TnPA n).cup (TnPA n).cap = tnDelta n • (TnPA n).id 0 := by
  simpa only [PExpr.eval_comp, PExpr.eval_cup, PExpr.eval_cap, PExpr.eval_smul,
    PExpr.eval_id] using tnPA_eval_rel (TnRel.delta (n := n))

/-- Appendix A Relation (2) (sharp form): 1-click rotation fixes `tnGenS n`. -/
theorem tnPA_rotS (n : ℕ) : (TnPA n).rot (tnGenS n) = tnGenS n := by
  have h := tnPA_eval_rel (TnRel.rotS (n := n))
  rwa [PExpr.eval_rotE, PExpr.eval_gen, tnGenEval_S] at h

/-- Appendix A Relation (3): capping the first two strands of `tnGenS n` vanishes for `n ≥ 1`. -/
theorem tnPA_capS {n : ℕ} (hn : 1 ≤ n) :
    (TnPA n).capAt (2 * n + 1) 0 (by omega) (tnGenS n) = 0 := by
  have h := tnPA_eval_rel (TnRel.capS hn)
  rwa [PExpr.eval_capAtE, PExpr.eval_gen, PExpr.eval_zero, tnGenEval_S] at h

/-- Appendix A Relation (4) (`twoS-T`): `rightMate S ∘ S = [n + 1]_q • f^{(2n + 1)}`. -/
theorem tnPA_twoS (n : ℕ) :
    (TnPA n).comp (tnGenSDown n) (tnGenS n) = tnQNum n (n + 1) • (TnPA n).tnJwPA n (2 * n + 1) := by
  have h := tnPA_eval_rel (TnRel.twoS (n := n))
  rwa [PExpr.eval_comp, PExpr.eval_rightMate, PExpr.eval_gen, PExpr.eval_smul, tnGenEval_S,
    PExpr.eval_jwExpr _ _ (tnQNum n) ((TnPA n).tnJwPA n) ((TnPA n).tnJwPA_zero n)
      ((TnPA n).tnJwPA_one n) ((TnPA n).tnJwPA_succ_succ n)] at h

/-- Universal property of `TnPA n`: any `UnshadedPlanarAlgebra` `P` with a `(2n + 1)`-box `s`
satisfying the four Appendix A relations receives a unique `PAHom (TnPA n) P` sending
`tnGenS n ↦ s`. -/
noncomputable def TnPA.lift {n : ℕ} (P : UnshadedPlanarAlgebra) (s : P.Hom 0 (2 * n + 1))
    (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    (hrot : P.rot s = s)
    (hcap : ∀ hn : 1 ≤ n, P.capAt (2 * n + 1) 0 (by omega) s = 0)
    (htwo : P.comp (P.rightMate s) s = tnQNum n (n + 1) • P.tnJwPA n (2 * n + 1)) :
    PAHom (TnPA n) P :=
  PresentedPA.lift P (tnGenEval s) (tnRel_eval P s hδ hrot hcap htwo)

@[simp] lemma TnPA.lift_tnGenS {n : ℕ} (P : UnshadedPlanarAlgebra) (s : P.Hom 0 (2 * n + 1))
    (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    (hrot : P.rot s = s)
    (hcap : ∀ hn : 1 ≤ n, P.capAt (2 * n + 1) 0 (by omega) s = 0)
    (htwo : P.comp (P.rightMate s) s = tnQNum n (n + 1) • P.tnJwPA n (2 * n + 1)) :
    (TnPA.lift P s hδ hrot hcap htwo).toFun (tnGenS n) = s :=
  PresentedPA.lift_gen _ _ _ _

/-- Structural induction on morphisms of `TnPA n`. -/
@[elab_as_elim]
theorem TnPA.hom_ind {n : ℕ} {motive : ∀ {a b : ℕ}, (TnPA n).Hom a b → Prop}
    (zero : ∀ {a b}, motive (0 : (TnPA n).Hom a b))
    (add : ∀ {a b} {x y : (TnPA n).Hom a b}, motive x → motive y → motive (x + y))
    (_neg : ∀ {a b} {x : (TnPA n).Hom a b}, motive x → motive (-x))
    (smul : ∀ {a b} (c : ℂ) {x : (TnPA n).Hom a b}, motive x → motive (c • x))
    (id : ∀ a, motive ((TnPA n).id a))
    (comp : ∀ {a b c} {f : (TnPA n).Hom a b} {g : (TnPA n).Hom b c},
      motive f → motive g → motive ((TnPA n).comp f g))
    (tensor : ∀ {a₁ b₁ a₂ b₂} {f : (TnPA n).Hom a₁ b₁} {g : (TnPA n).Hom a₂ b₂},
      motive f → motive g → motive ((TnPA n).tensor f g))
    (cup : motive (TnPA n).cup)
    (cap : motive (TnPA n).cap)
    (genS : motive (tnGenS n))
    {a b : ℕ} (x : (TnPA n).Hom a b) : motive x :=
  PresentedPA.hom_ind (G := TnGen n) (R := TnRel n) (fun {_ _} x ↦ motive x) zero add smul id
    comp tensor cup cap (fun g ↦ by cases g; exact genS) x

/-- Uniqueness of planar algebra homomorphisms out of `TnPA n`. -/
theorem TnPA.hom_ext {n : ℕ} {P : UnshadedPlanarAlgebra} (φ ψ : PAHom (TnPA n) P)
    (hS : φ.toFun (tnGenS n) = ψ.toFun (tnGenS n)) {a b : ℕ} (x : (TnPA n).Hom a b) :
    φ.toFun x = ψ.toFun x :=
  PresentedPA.hom_ext φ ψ (fun g ↦ by cases g; exact hS) x

end Papers.arxiv_0808_0764
