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

public import Papers.arxiv_0808_0764.BosonExtBase

/-!
# Generic `ℤ/2`-Graded Simple-Current Boson Extension of a Planar Algebra

This module constructs the `ℤ/2`-graded simple-current extension `D.toPA : UnshadedPlanarAlgebra`
from an abstract `BosonExtData` package `(P, k, c, qP, qUnder, qBosonCup, qBosonCap)`.
It is instantiated both for the $D_{2n}$ evaluation model (Section 3.3, `EvalModel.lean`) and
for the $T_n$ evaluation model (Appendix A, `TadpoleModel.lean`).
-/

public section

namespace Papers.arxiv_0808_0764

open UnshadedPlanarAlgebra

variable {D : BosonExtData}

/-! ### Part 1: Auxiliary `nestedCup` decomposition lemmas -/

private lemma nestedCup_add (P : UnshadedPlanarAlgebra) (k : ℕ) :
    ∀ a : ℕ,
      P.nestedCup (k + a) =
        P.comp (P.nestedCup k)
          (P.atPos k (P.nestedCup a) k (by omega) (by omega))
  | 0 => by
    simp only [Nat.add_zero, P.nestedCup_zero, P.atPos_id, P.comp_id]
  | a + 1 => by
    have ih := nestedCup_add P k a
    -- `k + (a + 1)` is `(k + a) + 1`, exposing `nestedCup_succ`
    change P.nestedCup ((k + a) + 1) = _
    rw [P.nestedCup_succ (k + a), P.nestedCup_succ a, ih, P.comp_assoc]
    congr 1
    rw [← P.atPos_comp k (P.nestedCup a) (P.atPos a P.cup a _ _) k
        (by omega) (by omega : k + (a + a) + k = (k + a) + (k + a)) (by omega),
      P.atPos_atPos, P.atPos_congr_lr (by omega : k + a = k + a) (by omega : a + k = k + a)]

private lemma nestedCup_add_comm (P : UnshadedPlanarAlgebra) (k a : ℕ) :
    P.castHom rfl (by omega : (k + a) + (k + a) = (a + k) + (a + k)) (P.nestedCup (k + a)) =
      P.comp (P.nestedCup a)
        (P.atPos a (P.nestedCup k) a (by omega) (by omega)) := by
  have h1 := nestedCup_add P a k
  have hcast : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂),
      P.castHom rfl (by rw [hm]) (P.nestedCup m₁) = P.nestedCup m₂ := by
    rintro m _ rfl; simp
  rw [hcast (Nat.add_comm k a), h1]

/-! ### Part 2: Pivotality helpers and `bePivotal` -/

private lemma bePivotal_lhs_zig (b : ℕ) :
    D.P.comp (D.P.atPos b (D.P.nestedCup D.k) D.k
        (by omega : b + 0 + D.k = b + D.k)
        (by omega : b + (D.k + D.k) + D.k = b + (D.k + D.k) + D.k))
      (D.P.atPos (b + D.k) (D.qBosonCap) 0 (by omega) (by omega : (b + D.k) + 0 + 0 = b + D.k)) =
      D.P.atPos b (D.qP) 0 (by omega) (by omega) := by
  let T := D.P
  set k := D.k
  have hz := congrArg (fun v ↦ T.atPos b v 0 (by omega : b + k + 0 = b + k)
    (by omega : b + k + 0 = b + k)) (D.qBoson_zig_left)
  have hcup_p : D.qBosonCup = T.comp (T.nestedCup k)
      (T.atPos k (D.qP) 0 (by omega) (by omega : k + k + 0 = k + k)) := by
    rw [D.qBosonCup_eq]
    have hs := T.rightMate_slide_cup_left (D.qP)
    rw [D.qP_rightMate] at hs
    rw [T.tensor_eq_comp_atPos (D.qP) (D.qP), ← T.comp_assoc, hs, T.comp_assoc,
      T.atPos_comp, D.qP_idem]
  rw [hcup_p,
    ← T.atPos_comp 0 (T.nestedCup k) (T.atPos k (D.qP) 0 _ _) k
      (by omega) (by omega : 0 + (k + k) + k = k + (k + k)) (by omega),
    T.atPos_atPos, T.atPos_congr_lr (by omega : 0 + k = k) (by omega : 0 + k = k),
    T.comp_assoc,
    -- `atPos k qP k` as `atPos k (atPos 0 qP k) 0`
    show T.atPos k (D.qP) k (by omega : k + k + k = k + (k + k))
        (by omega : k + k + k = k + (k + k)) =
      T.atPos k (T.atPos 0 (D.qP) k (by omega : 0 + k + k = k + k)
        (by omega : 0 + k + k = k + k)) 0 (by omega) (by omega) from by
      rw [T.atPos_atPos, T.atPos_congr_lr (by omega : k + 0 = k) (by omega : k + 0 = k)],
    T.atPos_comp, D.qBosonCap_abs_left] at hz
  rw [← T.atPos_comp b (T.atPos 0 (T.nestedCup k) k _ _) (T.atPos k (D.qBosonCap) 0 _ _) 0
      (by omega) (by omega : b + (k + (k + k)) + 0 = b + (k + k) + k) (by omega),
    T.atPos_atPos, T.atPos_atPos,
    T.atPos_congr_lr (by omega : b + 0 = b) (by omega : k + 0 = k),
    T.atPos_congr_lr (by omega : b + k = b + k) (by omega : 0 + 0 = 0)] at hz
  exact hz

private lemma bePivotal_lhs_cap_slide {a b : ℕ} (g : D.P.Hom (D.k + a) b) :
    D.P.comp (D.P.atPos (b + D.k) (D.P.nestedCup a) (D.k + D.k)
        (by omega : (b + D.k) + 0 + (D.k + D.k) = b + (D.k + D.k) + D.k)
        (by omega : (b + D.k) + (a + a) + (D.k + D.k) = (b + (D.k + a)) + (D.k + a) + D.k))
      (D.P.comp (D.P.atPos b g (a + (D.k + D.k))
          (by omega : b + (D.k + a) + (a + (D.k + D.k)) = (b + (D.k + a)) + (D.k + a) + D.k)
          (by omega : b + b + (a + (D.k + D.k)) = (b + b) + (a + D.k) + D.k))
        (D.P.comp (D.P.atPos 0 (D.P.nestedCap b) (a + (D.k + D.k))
            (by omega : 0 + (b + b) + (a + (D.k + D.k)) = (b + b) + (a + D.k) + D.k)
            (by omega : 0 + 0 + (a + (D.k + D.k)) = a + (D.k + D.k)))
          (D.P.atPos a (D.qBosonCap) 0 (by omega) (by omega : a + 0 + 0 = a)))) =
    D.P.comp (D.P.atPos (b + D.k) (D.qBosonCap) 0
        (by omega) (by omega : (b + D.k) + 0 + 0 = b + D.k))
      (D.P.comp (D.P.atPos (b + D.k) (D.P.nestedCup a) 0
          (by omega) (by omega : (b + D.k) + (a + a) + 0 = b + (D.k + (a + a))))
        (D.P.comp (D.P.atPos b g a (by omega) (by omega : b + b + a = b + b + a))
          (D.P.atPos 0 (D.P.nestedCap b) a (by omega) (by omega)))) := by
  let T := D.P
  let k := D.k
  have hc1 : T.comp (T.atPos 0 (T.nestedCap b) (a + (k + k))
        (by omega : 0 + (b + b) + (a + (k + k)) = (b + b) + (a + k) + k)
        (by omega : 0 + 0 + (a + (k + k)) = a + (k + k)))
      (T.atPos a (D.qBosonCap) 0 (by omega) (by omega : a + 0 + 0 = a)) =
      T.comp (T.atPos (b + b + a) (D.qBosonCap) 0 (by omega)
        (by omega : (b + b + a) + 0 + 0 = b + b + a))
        (T.atPos 0 (T.nestedCap b) a (by omega) (by omega)) := by
    have h := T.atPos_comm 0 (T.nestedCap b) a (D.qBosonCap) 0
      (by omega : 0 + (b + b) + (a + (k + k) + 0) = (b + b) + (a + k) + k)
      (by omega : 0 + 0 + (a + (k + k) + 0) = a + (k + k))
      (by omega : 0 + (b + b) + a + 0 + 0 = b + b + a)
      (by omega : 0 + 0 + a + 0 + 0 = a)
    rw [T.atPos_congr_lr rfl (by omega : a + (k + k) + 0 = a + (k + k)),
      T.atPos_congr_lr (by omega : 0 + 0 + a = a) rfl,
      T.atPos_congr_lr (by omega : 0 + (b + b) + a = b + b + a) rfl,
      T.atPos_congr_lr rfl (by omega : a + 0 + 0 = a)] at h
    exact h
  have hc2 : T.comp (T.atPos b g (a + (k + k))
        (by omega : b + (k + a) + (a + (k + k)) = (b + (k + a)) + (k + a) + k)
        (by omega : b + b + (a + (k + k)) = (b + b) + (a + k) + k))
      (T.atPos (b + b + a) (D.qBosonCap) 0 (by omega)
        (by omega : (b + b + a) + 0 + 0 = b + b + a)) =
      T.comp (T.atPos (b + (k + a) + a) (D.qBosonCap) 0 (by omega)
        (by omega : (b + (k + a) + a) + 0 + 0 = b + (k + (a + a))))
        (T.atPos b g a (by omega) (by omega)) := by
    have h := T.atPos_comm b g a (D.qBosonCap) 0
      (by omega : b + (k + a) + (a + (k + k) + 0) = (b + (k + a)) + (k + a) + k)
      (by omega : b + b + (a + (k + k) + 0) = (b + b) + (a + k) + k)
      (by omega : b + (k + a) + a + 0 + 0 = b + (k + (a + a)))
      (by omega : b + b + a + 0 + 0 = b + b + a)
    rw [T.atPos_congr_lr rfl (by omega : a + (k + k) + 0 = a + (k + k)),
      T.atPos_congr_lr (by omega : b + b + a = b + b + a) rfl,
      T.atPos_congr_lr (by omega : b + (k + a) + a = b + (k + a) + a) rfl,
      T.atPos_congr_lr rfl (by omega : a + 0 + 0 = a)] at h
    exact h
  have hc3 : T.comp (T.atPos (b + k) (T.nestedCup a) (k + k)
        (by omega : (b + k) + 0 + (k + k) = b + (k + k) + k)
        (by omega : (b + k) + (a + a) + (k + k) = (b + (k + a)) + (k + a) + k))
      (T.atPos (b + (k + a) + a) (D.qBosonCap) 0 (by omega)
        (by omega : (b + (k + a) + a) + 0 + 0 = b + (k + (a + a)))) =
      T.comp (T.atPos (b + k) (D.qBosonCap) 0 (by omega)
        (by omega : (b + k) + 0 + 0 = b + k))
        (T.atPos (b + k) (T.nestedCup a) 0 (by omega)
          (by omega : (b + k) + (a + a) + 0 = b + (k + (a + a)))) := by
    have h := T.atPos_comm (b + k) (T.nestedCup a) 0 (D.qBosonCap) 0
      (by omega : (b + k) + 0 + (0 + (k + k) + 0) = b + (k + k) + k)
      (by omega : (b + k) + (a + a) + (0 + (k + k) + 0) = (b + (k + a)) + (k + a) + k)
      (by omega : (b + k) + 0 + 0 + 0 + 0 = b + k)
      (by omega : (b + k) + (a + a) + 0 + 0 + 0 = b + (k + (a + a)))
    rw [T.atPos_congr_lr rfl (by omega : 0 + (k + k) + 0 = k + k),
      T.atPos_congr_lr (by omega : (b + k) + (a + a) + 0 = b + (k + a) + a) rfl,
      T.atPos_congr_lr (by omega : (b + k) + 0 + 0 = b + k) rfl,
      T.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0)] at h
    exact h
  dsimp only [T, k] at hc1 hc2 hc3 ⊢
  rw [hc1, ← D.P.comp_assoc (D.P.atPos b g (a + (D.k + D.k)) _ _), hc2,
    D.P.comp_assoc (D.P.atPos (b + (D.k + a) + a) (D.qBosonCap) 0 _ _),
    ← D.P.comp_assoc (D.P.atPos (b + D.k) (D.P.nestedCup a) (D.k + D.k) _ _), hc3,
    D.P.comp_assoc (D.P.atPos (b + D.k) (D.qBosonCap) 0 _ _)]

private lemma bePivotal_odd_lhs {a b : ℕ} (f : BosonExtHom D a b) :
    D.P.comp (D.P.atPos (D.k + b) (D.P.nestedCup a) 0 (by omega : (D.k + b) + 0 + 0 = D.k + b)
        (by omega : (D.k + b) + (a + a) + 0 = D.k + (b + (a + a))))
      (D.P.comp (D.P.castHom rfl (by omega : b + (b + a) = b + b + a)
          (D.P.comp (D.P.atPos 0 (D.qUnder b) (a + a) (by omega)
              (by omega : 0 + (b + D.k) + (a + a) = b + (D.k + (a + a))))
            (D.P.atPos b f.snd.val a (by omega) (by omega : b + b + a = b + (b + a)))))
        (D.P.atPos 0 (D.P.nestedCap b) a (by omega : 0 + (b + b) + a = b + b + a)
          (by omega : 0 + 0 + a = a))) =
      D.P.comp (D.qUnder b)
        (D.P.comp (D.P.atPos 0
            (D.P.castHom rfl (Nat.add_comm D.k a) (D.P.rightMate f.snd.val)) D.k
            (by omega) (by omega : 0 + (a + D.k) + D.k = a + (D.k + D.k)))
          (D.P.atPos a (D.qBosonCap) 0 (by omega) (by omega))) := by
  let T := D.P
  set k := D.k
  set g := f.snd.val
  rw [← T.castHom_comp (hb := (by omega : b + (k + (a + a)) = b + (k + (a + a)))),
    T.castHom_rfl, T.castHom_atPos]
  rw [T.atPos_castHom, T.rightMate_def, nestedCup_add T k a,
    ← T.atPos_comp b (T.nestedCup k) (T.atPos k (T.nestedCup a) k
        (by omega : k + 0 + k = k + k) (by omega : k + (a + a) + k = (k + a) + (k + a))) 0
      (by omega) (by omega : b + (k + k) + 0 = b + (k + k)) (by omega),
    T.atPos_atPos, T.atPos_congr_lr (by omega : b + k = b + k) (by omega : k + 0 = k),
    T.comp_assoc (T.atPos b (T.nestedCup k) 0 _ _),
    ← T.atPos_comp 0 (T.atPos b (T.nestedCup k) 0 _ _) _ k
      (by omega) (by omega : 0 + (b + (k + k)) + k = b + (k + k) + k) (by omega),
    ← T.atPos_comp 0 (T.atPos (b + k) (T.nestedCup a) k
        (by omega : (b + k) + 0 + k = b + (k + k))
        (by omega : (b + k) + (a + a) + k = b + (k + a) + (k + a))) _ k
      (by omega) (by omega : 0 + (b + (k + a) + (k + a)) + k = (b + (k + a)) + (k + a) + k)
      (by omega),
    ← T.atPos_comp 0 (T.atPos b g (k + a)
        (by omega : b + (k + a) + (k + a) = b + (k + a) + (k + a))
        (by omega : b + b + (k + a) = (b + b) + (k + a)))
      (T.atPos 0 (T.nestedCap b) (k + a) (by omega) (by omega)) k
      (by omega) (by omega : 0 + ((b + b) + (k + a)) + k = (b + b) + (a + k) + k) (by omega),
    T.atPos_atPos, T.atPos_atPos, T.atPos_atPos, T.atPos_atPos,
    T.atPos_congr_lr (by omega : 0 + b = b) (by omega : 0 + k = k),
    T.atPos_congr_lr (by omega : 0 + (b + k) = b + k) (by omega : k + k = k + k),
    T.atPos_congr_lr (by omega : 0 + b = b) (by omega : (k + a) + k = a + (k + k)),
    T.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : (k + a) + k = a + (k + k))]
  have hcomm_u_cup : T.comp (T.atPos (k + b) (T.nestedCup a) 0 (by omega)
        (by omega : (k + b) + (a + a) + 0 = k + (b + (a + a))))
      (T.atPos 0 (D.qUnder b) (a + a) (by omega)
        (by omega : 0 + (b + k) + (a + a) = b + (k + (a + a)))) =
      T.comp (D.qUnder b)
        (T.atPos (b + k) (T.nestedCup a) 0 (by omega)
          (by omega : (b + k) + (a + a) + 0 = b + (k + (a + a)))) := by
    have h := T.atPos_comm 0 (D.qUnder b) 0 (T.nestedCup a) 0
      (by omega : 0 + (k + b) + (0 + 0 + 0) = k + b)
      (by omega : 0 + (b + k) + (0 + 0 + 0) = b + k)
      (by omega : 0 + (k + b) + 0 + (a + a) + 0 = k + (b + (a + a)))
      (by omega : 0 + (b + k) + 0 + (a + a) + 0 = b + (k + (a + a)))
    rw [T.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0),
      T.atPos_congr_lr (by omega : 0 + (b + k) + 0 = b + k) rfl,
      T.atPos_congr_lr (by omega : 0 + (k + b) + 0 = k + b) rfl,
      T.atPos_congr_lr rfl (by omega : 0 + (a + a) + 0 = a + a), T.atPos_zero_zero] at h
    exact h.symm
  have hcomm_p_cup : T.comp (T.atPos b (D.qP) 0
        (by omega : b + k + 0 = b + k) (by omega : b + k + 0 = b + k))
      (T.atPos (b + k) (T.nestedCup a) 0 (by omega)
        (by omega : (b + k) + (a + a) + 0 = b + (k + (a + a)))) =
      T.comp (T.atPos (b + k) (T.nestedCup a) 0 (by omega)
        (by omega : (b + k) + (a + a) + 0 = b + (k + (a + a))))
        (T.atPos b (D.qP) (a + a) (by omega) (by omega)) := by
    have h := T.atPos_comm b (D.qP) 0 (T.nestedCup a) 0
      (by omega : b + k + (0 + 0 + 0) = b + k)
      (by omega : b + k + (0 + 0 + 0) = b + k)
      (by omega : b + k + 0 + (a + a) + 0 = b + (k + (a + a)))
      (by omega : b + k + 0 + (a + a) + 0 = b + (k + (a + a)))
    rw [T.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0),
      T.atPos_congr_lr (by omega : b + k + 0 = b + k) rfl,
      T.atPos_congr_lr rfl (by omega : 0 + (a + a) + 0 = a + a)] at h
    exact h
  rw [T.comp_assoc (T.atPos b (T.nestedCup k) k _ _),
    T.comp_assoc (T.atPos (b + k) (T.nestedCup a) (k + k) _ _),
    T.comp_assoc (T.atPos b g (a + (k + k)) _ _),
    bePivotal_lhs_cap_slide g,
    ← T.comp_assoc (T.atPos b (T.nestedCup k) k _ _), bePivotal_lhs_zig b,
    ← T.comp_assoc (T.atPos b (D.qP) 0 _ _), hcomm_p_cup,
    T.comp_assoc (T.atPos (b + k) (T.nestedCup a) 0 _ _),
    show T.atPos b (D.qP) (a + a) -- `atPos b qP (a + a)` as `atPos b (atPos 0 qP a) a`
        (by omega : b + k + (a + a) = b + (k + (a + a)))
        (by omega : b + k + (a + a) = b + (k + (a + a))) =
      T.atPos b (T.atPos 0 (D.qP) a (by omega : 0 + k + a = k + a)
        (by omega : 0 + k + a = k + a)) a (by omega) (by omega) from by
      rw [T.atPos_atPos, T.atPos_congr_lr (by omega : b + 0 = b) rfl],
    ← T.comp_assoc (T.atPos b (T.atPos 0 (D.qP) a _ _) a _ _),
    T.atPos_comp, bosonOddHom_abs f.snd,
    ← T.comp_assoc (D.qUnder b),
    ← hcomm_u_cup, T.comp_assoc (T.atPos (k + b) (T.nestedCup a) 0 _ _),
    ← T.comp_assoc (T.atPos 0 (D.qUnder b) (a + a) _ _)]

private lemma bePivotal_odd_mid {a b : ℕ} (u : D.P.Hom b (a + D.k)) :
    D.P.comp (D.qUnder b)
      (D.P.comp (D.P.atPos 0 u D.k (by omega : 0 + b + D.k = b + D.k)
          (by omega : 0 + (a + D.k) + D.k = a + (D.k + D.k)))
        (D.P.atPos a (D.qBosonCap) 0 (by omega : a + (D.k + D.k) + 0 = a + (D.k + D.k))
          (by omega : a + 0 + 0 = a))) =
    D.P.comp (D.P.atPos D.k u 0 (by omega : D.k + b + 0 = D.k + b)
        (by omega : D.k + (a + D.k) + 0 = D.k + (a + D.k)))
      (D.P.comp (D.P.atPos 0 (D.qUnder a) D.k (by omega)
          (by omega : 0 + (a + D.k) + D.k = a + (D.k + D.k)))
        (D.P.atPos a (D.qBosonCap) 0 (by omega) (by omega))) := by
  rw [← D.P.comp_assoc (D.qUnder b)]
  have hnat := congrArg
    (D.P.castHom rfl (by omega : (a + D.k) + D.k = a + (D.k + D.k)))
    (D.qUnder_natural u)
  rw [← D.P.castHom_comp_right, ← D.P.castHom_comp_right,
    D.P.castHom_atPos] at hnat
  rw [← hnat, D.P.comp_assoc, D.qUnder_add a D.k,
    ← D.P.castHom_comp_right, D.P.castHom_atPos,
    D.P.comp_assoc (D.P.atPos 0 (D.qUnder a) D.k _ _),
    D.P.atPos_comp, D.qUnder_self_comp_qBosonCap]

private lemma bePivotal_rhs_zig (a b : ℕ) :
    D.P.comp (D.P.atPos (a + D.k) (D.P.nestedCup D.k) (a + b)
        (by omega : (a + D.k) + 0 + (a + b) = a + (D.k + (a + b)))
        (by omega : (a + D.k) + (D.k + D.k) + (a + b) = a + (D.k + D.k) + (D.k + a) + b))
      (D.P.atPos a (D.qBosonCap) ((D.k + a) + b) (by omega)
        (by omega : a + 0 + ((D.k + a) + b) = a + (D.k + (a + b)))) =
      D.P.atPos a (D.qP) (a + b) (by omega) (by omega) := by
  let T := D.P
  set k := D.k
  have hz := congrArg (fun v ↦ T.atPos a v (a + b)
    (by omega : a + k + (a + b) = a + (k + (a + b)))
    (by omega : a + k + (a + b) = a + (k + (a + b)))) (D.qBoson_zig_right)
  have hcup_p : D.qBosonCup =
      T.comp (T.nestedCup k)
        (T.atPos 0 (D.qP) k (by omega) (by omega : 0 + k + k = k + k)) := by
    rw [D.qBosonCup_eq]
    have hs := T.rightMate_slide_cup_left (D.qP)
    rw [D.qP_rightMate] at hs
    rw [T.tensor_eq_comp_atPos (D.qP) (D.qP), ← T.comp_assoc, hs, T.comp_assoc,
      T.atPos_comp, D.qP_idem, ← hs]
  rw [hcup_p,
    ← T.atPos_comp k (T.nestedCup k) (T.atPos 0 (D.qP) k _ _) 0
      (by omega) (by omega : k + (k + k) + 0 = (k + k) + k) (by omega),
    T.atPos_atPos, T.atPos_congr_lr (by omega : k + 0 = k) (by omega : k + 0 = k),
    T.comp_assoc,
    -- `atPos k qP k` as `atPos 0 (atPos k qP 0) k`
    show T.atPos k (D.qP) k (by omega : k + k + k = (k + k) + k)
        (by omega : k + k + k = (k + k) + k) =
      T.atPos 0 (T.atPos k (D.qP) 0 (by omega : k + k + 0 = k + k)
        (by omega : k + k + 0 = k + k)) k (by omega) (by omega) from by
      rw [T.atPos_atPos, T.atPos_congr_lr (by omega : 0 + k = k) (by omega : 0 + k = k)],
    T.atPos_comp, D.qBosonCap_abs_right] at hz
  rw [← T.atPos_comp a (T.atPos k (T.nestedCup k) 0 _ _) (T.atPos 0 (D.qBosonCap) k _ _) (a + b)
      (by omega)
      (by omega : a + ((k + k) + k) + (a + b) = a + (k + k) + (k + a) + b) (by omega),
    T.atPos_atPos, T.atPos_atPos,
    T.atPos_congr_lr (by omega : a + k = a + k) (by omega : 0 + (a + b) = a + b),
    T.atPos_congr_lr (by omega : a + 0 = a) (by omega : k + (a + b) = (k + a) + b)] at hz
  exact hz

private lemma bePivotal_rhs_slide_cap {a b : ℕ} (g : D.P.Hom (D.k + a) b) :
    D.P.comp (D.P.atPos (D.k + (a + D.k)) g b
        (by omega : (D.k + (a + D.k)) + (D.k + a) + b = D.k + ((a + D.k) + (a + D.k) + b))
        (by omega : (D.k + (a + D.k)) + b + b = D.k + ((a + D.k) + (b + b))))
      (D.P.comp (D.P.atPos (D.k + (a + D.k)) (D.P.nestedCap b) 0
          (by omega : (D.k + (a + D.k)) + (b + b) + 0 = D.k + ((a + D.k) + (b + b)))
          (by omega : (D.k + (a + D.k)) + 0 + 0 = D.k + (a + D.k)))
        (D.P.comp (D.P.atPos 0 (D.qUnder a) D.k (by omega)
            (by omega : 0 + (a + D.k) + D.k = a + (D.k + D.k)))
          (D.P.atPos a (D.qBosonCap) 0 (by omega) (by omega : a + 0 + 0 = a)))) =
    D.P.comp (D.P.atPos 0 (D.qUnder a) (D.k + (D.k + a) + b) (by omega)
        (by omega : 0 + (a + D.k) + (D.k + (D.k + a) + b) = a + (D.k + D.k) + (D.k + a) + b))
      (D.P.comp (D.P.atPos a (D.qBosonCap) ((D.k + a) + b) (by omega)
          (by omega : a + 0 + ((D.k + a) + b) = a + (D.k + (a + b))))
        (D.P.comp (D.P.atPos a g b (by omega) (by omega : a + b + b = a + (b + b)))
          (D.P.atPos a (D.P.nestedCap b) 0 (by omega) (by omega)))) := by
  let T := D.P
  let k := D.k
  have hr1 : T.comp (T.atPos (k + (a + k)) (T.nestedCap b) 0
        (by omega : (k + (a + k)) + (b + b) + 0 = k + ((a + k) + (b + b)))
        (by omega : (k + (a + k)) + 0 + 0 = k + (a + k)))
      (T.atPos 0 (D.qUnder a) k (by omega) (by omega : 0 + (a + k) + k = a + (k + k))) =
      T.comp (T.atPos 0 (D.qUnder a) (k + (b + b)) (by omega)
        (by omega : 0 + (a + k) + (k + (b + b)) = a + (k + k) + (b + b)))
        (T.atPos (a + (k + k)) (T.nestedCap b) 0 (by omega)
          (by omega : (a + (k + k)) + 0 + 0 = a + (k + k))) := by
    have h := T.atPos_comm 0 (D.qUnder a) k (T.nestedCap b) 0
      (by omega : 0 + (k + a) + (k + (b + b) + 0) = k + ((a + k) + (b + b)))
      (by omega : 0 + (a + k) + (k + (b + b) + 0) = a + (k + k) + (b + b))
      (by omega : 0 + (k + a) + k + 0 + 0 = k + (a + k))
      (by omega : 0 + (a + k) + k + 0 + 0 = a + (k + k))
    rw [T.atPos_congr_lr rfl (by omega : k + (b + b) + 0 = k + (b + b)),
      T.atPos_congr_lr (by omega : 0 + (a + k) + k = a + (k + k)) rfl,
      T.atPos_congr_lr (by omega : 0 + (k + a) + k = k + (a + k)) rfl,
      T.atPos_congr_lr rfl (by omega : k + 0 + 0 = k)] at h
    exact h.symm
  have hr2 : T.comp (T.atPos (a + (k + k)) (T.nestedCap b) 0
        (by omega : (a + (k + k)) + (b + b) + 0 = a + (k + k) + (b + b))
        (by omega : (a + (k + k)) + 0 + 0 = a + (k + k)))
      (T.atPos a (D.qBosonCap) 0 (by omega) (by omega : a + 0 + 0 = a)) =
      T.comp (T.atPos a (D.qBosonCap) (b + b) (by omega)
        (by omega : a + 0 + (b + b) = a + (b + b)))
        (T.atPos a (T.nestedCap b) 0 (by omega) (by omega)) := by
    have h := T.atPos_comm a (D.qBosonCap) 0 (T.nestedCap b) 0
      (by omega : a + (k + k) + (0 + (b + b) + 0) = a + (k + k) + (b + b))
      (by omega : a + 0 + (0 + (b + b) + 0) = a + (b + b))
      (by omega : a + (k + k) + 0 + 0 + 0 = a + (k + k))
      (by omega : a + 0 + 0 + 0 + 0 = a)
    rw [T.atPos_congr_lr rfl (by omega : 0 + (b + b) + 0 = b + b),
      T.atPos_congr_lr (by omega : a + 0 + 0 = a) rfl,
      T.atPos_congr_lr (by omega : a + (k + k) + 0 = a + (k + k)) rfl,
      T.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0)] at h
    exact h.symm
  have hr3 : T.comp (T.atPos (k + (a + k)) g b
        (by omega : (k + (a + k)) + (k + a) + b = k + ((a + k) + (a + k) + b))
        (by omega : (k + (a + k)) + b + b = k + ((a + k) + (b + b))))
      (T.atPos 0 (D.qUnder a) (k + (b + b)) (by omega)
        (by omega : 0 + (a + k) + (k + (b + b)) = a + (k + k) + (b + b))) =
      T.comp (T.atPos 0 (D.qUnder a) (k + (k + a) + b) (by omega)
        (by omega : 0 + (a + k) + (k + (k + a) + b) = a + (k + k) + (k + a) + b))
        (T.atPos (a + (k + k)) g b (by omega)
          (by omega : (a + (k + k)) + b + b = a + (k + k) + (b + b))) := by
    have h := T.atPos_comm 0 (D.qUnder a) k g b
      (by omega : 0 + (k + a) + (k + (k + a) + b) = k + ((a + k) + (a + k) + b))
      (by omega : 0 + (a + k) + (k + (k + a) + b) = a + (k + k) + (k + a) + b)
      (by omega : 0 + (k + a) + k + b + b = k + ((a + k) + (b + b)))
      (by omega : 0 + (a + k) + k + b + b = a + (k + k) + (b + b))
    rw [T.atPos_congr_lr rfl (by omega : k + (k + a) + b = k + (k + a) + b),
      T.atPos_congr_lr (by omega : 0 + (a + k) + k = a + (k + k)) rfl,
      T.atPos_congr_lr (by omega : 0 + (k + a) + k = k + (a + k)) rfl,
      T.atPos_congr_lr rfl (by omega : k + b + b = k + (b + b))] at h
    exact h.symm
  have hr4 : T.comp (T.atPos (a + (k + k)) g b
        (by omega : (a + (k + k)) + (k + a) + b = a + (k + k) + (k + a) + b)
        (by omega : (a + (k + k)) + b + b = a + (k + k) + (b + b)))
      (T.atPos a (D.qBosonCap) (b + b) (by omega)
        (by omega : a + 0 + (b + b) = a + (b + b))) =
      T.comp (T.atPos a (D.qBosonCap) ((k + a) + b) (by omega)
        (by omega : a + 0 + ((k + a) + b) = a + (k + (a + b))))
        (T.atPos a g b (by omega) (by omega : a + b + b = a + (b + b))) := by
    have h := T.atPos_comm a (D.qBosonCap) 0 g b
      (by omega : a + (k + k) + (0 + (k + a) + b) = a + (k + k) + (k + a) + b)
      (by omega : a + 0 + (0 + (k + a) + b) = a + (k + (a + b)))
      (by omega : a + (k + k) + 0 + b + b = a + (k + k) + (b + b))
      (by omega : a + 0 + 0 + b + b = a + (b + b))
    rw [T.atPos_congr_lr rfl (by omega : 0 + (k + a) + b = (k + a) + b),
      T.atPos_congr_lr (by omega : a + 0 + 0 = a) rfl,
      T.atPos_congr_lr (by omega : a + (k + k) + 0 = a + (k + k)) rfl,
      T.atPos_congr_lr rfl (by omega : 0 + b + b = b + b)] at h
    exact h.symm
  dsimp only [T, k] at hr1 hr2 hr3 hr4 ⊢
  rw [← D.P.comp_assoc (D.P.atPos (D.k + (a + D.k)) (D.P.nestedCap b) 0 _ _), hr1,
    D.P.comp_assoc (D.P.atPos 0 (D.qUnder a) (D.k + (b + b)) _ _), hr2,
    ← D.P.comp_assoc (D.P.atPos (D.k + (a + D.k)) g b _ _), hr3,
    D.P.comp_assoc (D.P.atPos 0 (D.qUnder a) (D.k + (D.k + a) + b) _ _),
    ← D.P.comp_assoc (D.P.atPos (a + (D.k + D.k)) g b _ _), hr4,
    D.P.comp_assoc (D.P.atPos a (D.qBosonCap) ((D.k + a) + b) _ _)]

private lemma bePivotal_odd_rhs {a b : ℕ} (f : BosonExtHom D a b) :
    D.P.comp (D.P.atPos D.k
        (D.P.castHom rfl (Nat.add_comm D.k a) (D.P.leftMate f.snd.val)) 0
        (by omega : D.k + b + 0 = D.k + b)
        (by omega : D.k + (a + D.k) + 0 = D.k + (a + D.k)))
      (D.P.comp (D.P.atPos 0 (D.qUnder a) D.k (by omega)
          (by omega : 0 + (a + D.k) + D.k = a + (D.k + D.k)))
        (D.P.atPos a (D.qBosonCap) 0 (by omega) (by omega : a + 0 + 0 = a))) =
    D.P.comp (D.P.atPos D.k (D.P.atPos 0 (D.P.nestedCup a) b
          (by omega : 0 + 0 + b = b) (by omega : 0 + (a + a) + b = a + a + b)) 0
        (by omega) (by omega : D.k + (a + a + b) + 0 = D.k + (a + a + b)))
      (D.P.comp (D.P.castHom (congrArg (D.k + ·) (by omega : a + (a + b) = a + a + b)) rfl
          (D.P.comp (D.P.atPos 0 (D.qUnder a) (a + b) (by omega)
              (by omega : 0 + (a + D.k) + (a + b) = a + (D.k + (a + b))))
            (D.P.atPos a f.snd.val b (by omega) (by omega : a + b + b = a + (b + b)))))
        (D.P.atPos a (D.P.nestedCap b) 0 (by omega) (by omega))) := by
  let T := D.P
  set k := D.k
  set g := f.snd.val
  rw [T.atPos_castHom, T.leftMate_def,
    ← T.atPos_comp k (T.atPos 0 (T.nestedCup (k + a)) b _ _) _ 0
      (by omega) (by omega : k + ((k + a) + (k + a) + b) + 0 = k + ((a + k) + (a + k) + b))
      (by omega),
    ← T.atPos_comp k (T.atPos (k + a) g b _ _) (T.atPos (k + a) (T.nestedCap b) 0 _ _) 0
      (by omega) (by omega : k + ((k + a) + (b + b)) + 0 = k + ((a + k) + (b + b))) (by omega),
    T.atPos_atPos, T.atPos_atPos, T.atPos_atPos,
    T.atPos_congr_lr (by omega : k + 0 = k) (by omega : b + 0 = b),
    T.atPos_congr_lr (by omega : k + (k + a) = k + (a + k)) (by omega : b + 0 = b),
    T.atPos_congr_lr (by omega : k + (k + a) = k + (a + k)) (by omega : 0 + 0 = 0)]
  have hnc := congrArg (fun v ↦ T.atPos k v b (by omega : k + 0 + b = k + b)
    (by omega : k + ((a + k) + (a + k)) + b = k + ((a + k) + (a + k) + b)))
    (nestedCup_add_comm T k a)
  rw [T.atPos_castHom,
    ← T.atPos_comp k (T.nestedCup a) (T.atPos a (T.nestedCup k) a _ _) b
      (by omega) (by omega : k + (a + a) + b = k + (a + a + b)) (by omega),
    T.atPos_atPos, T.atPos_congr_lr (by omega : k + a = k + a) (by omega : a + b = a + b)] at hnc
  have hr5 : T.comp (T.atPos (k + a) (T.nestedCup k) (a + b)
        (by omega : (k + a) + 0 + (a + b) = k + (a + a + b))
        (by omega : (k + a) + (k + k) + (a + b) = k + ((a + k) + (a + k) + b)))
      (T.atPos 0 (D.qUnder a) (k + (k + a) + b) (by omega)
        (by omega : 0 + (a + k) + (k + (k + a) + b) = a + (k + k) + (k + a) + b)) =
      T.comp (T.atPos 0 (D.qUnder a) (a + b) (by omega)
        (by omega : 0 + (a + k) + (a + b) = a + (k + (a + b))))
        (T.atPos (a + k) (T.nestedCup k) (a + b) (by omega)
          (by omega : (a + k) + (k + k) + (a + b) = a + (k + k) + (k + a) + b)) := by
    have h := T.atPos_comm 0 (D.qUnder a) 0 (T.nestedCup k) (a + b)
      (by omega : 0 + (k + a) + (0 + 0 + (a + b)) = k + (a + a + b))
      (by omega : 0 + (a + k) + (0 + 0 + (a + b)) = a + (k + (a + b)))
      (by omega : 0 + (k + a) + 0 + (k + k) + (a + b) = k + ((a + k) + (a + k) + b))
      (by omega : 0 + (a + k) + 0 + (k + k) + (a + b) = a + (k + k) + (k + a) + b)
    rw [T.atPos_congr_lr rfl (by omega : 0 + 0 + (a + b) = a + b),
      T.atPos_congr_lr (by omega : 0 + (a + k) + 0 = a + k) rfl,
      T.atPos_congr_lr (by omega : 0 + (k + a) + 0 = k + a) rfl,
      T.atPos_congr_lr rfl (by omega : 0 + (k + k) + (a + b) = k + (k + a) + b)] at h
    exact h.symm
  dsimp only [T] at hnc hr5 ⊢
  rw [hnc, D.P.comp_assoc (D.P.atPos k (D.P.nestedCup a) b _ _),
    D.P.comp_assoc (D.P.atPos k (D.P.nestedCup a) b _ _),
    D.P.comp_assoc (D.P.atPos (k + a) (D.P.nestedCup k) (a + b) _ _),
    D.P.comp_assoc (D.P.atPos (k + (a + k)) g b _ _),
    bePivotal_rhs_slide_cap g,
    ← D.P.comp_assoc (D.P.atPos (k + a) (D.P.nestedCup k) (a + b) _ _),
    hr5,
    D.P.comp_assoc (D.P.atPos 0 (D.qUnder a) (a + b) _ _),
    ← D.P.comp_assoc (D.P.atPos (a + k) (D.P.nestedCup k) (a + b) _ _),
    bePivotal_rhs_zig a b,
    show D.P.atPos a (D.qP) (a + b) -- `atPos a qP (a + b)` as `atPos a (atPos 0 qP a) b`
        (by omega : a + k + (a + b) = a + (k + (a + b)))
        (by omega : a + k + (a + b) = a + (k + (a + b))) =
      D.P.atPos a (D.P.atPos 0 (D.qP) a
        (by omega : 0 + k + a = k + a) (by omega : 0 + k + a = k + a)) b
        (by omega) (by omega) from by
      rw [D.P.atPos_atPos, D.P.atPos_congr_lr (by omega : a + 0 = a) rfl],
    ← D.P.comp_assoc (D.P.atPos a (D.P.atPos 0 (D.qP) a _ _) b _ _),
    D.P.atPos_comp, bosonOddHom_abs f.snd,
    D.P.atPos_atPos,
    D.P.atPos_congr_lr (by omega : D.k + 0 = D.k) (by omega : b + 0 = b),
    ← D.P.castHom_comp
      (hb := (by omega : a + (k + (a + b)) = a + (k + (a + b)))),
    D.P.castHom_atPos, D.P.castHom_rfl, D.P.comp_assoc]

/-- Pivotality of `D.toPA`, proved from `T.pivotal`, `D.qUnder_natural`, `qUnder_add`,
`qUnder_self_comp_qBosonCap`, and `qBoson_zig_left`/`qBoson_zig_right`. -/
private lemma bePivotal {a b : ℕ} (f : BosonExtHom D a b) :
    beComp (beTensor (beId D b) (beOfEven (D.P.nestedCup a)))
      (beComp (beCast (by omega : b + a + a = b + (a + a)) rfl
          (beTensor (beTensor (beId D b) f) (beId D a)))
        (beCast rfl (Nat.zero_add a)
          (beTensor (beOfEven (D.P.nestedCap b)) (beId D a)))) =
    beComp (beCast (Nat.zero_add b) rfl
        (beTensor (beOfEven (D.P.nestedCup a)) (beId D b)))
      (beComp (beCast (by omega : a + (a + b) = a + a + b) rfl
          (beTensor (beId D a) (beTensor f (beId D b))))
        (beTensor (beId D a) (beOfEven (D.P.nestedCap b)))) := by
  let T := D.P
  have hL1 : beTensor (beId D b) (beOfEven (T.nestedCup a)) =
      beOfEven (T.atPos b (T.nestedCup a) 0 (by omega) (by omega)) := by
    rw [beId_eq_ofEven, beTensor_ofEven, T.atPos_def, T.tensor_id_right, T.castHom_rfl]
  have hL3 : beCast rfl (Nat.zero_add a) (beTensor (beOfEven (T.nestedCap b)) (beId D a)) =
      beOfEven (T.atPos 0 (T.nestedCap b) a (by omega) (by omega)) := by
    rw [beId_eq_ofEven, beTensor_ofEven, beCast_ofEven, T.atPos_zero_left]
  have hR1 : beCast (Nat.zero_add b) rfl (beTensor (beOfEven (T.nestedCup a)) (beId D b)) =
      beOfEven (T.atPos 0 (T.nestedCup a) b (by omega) (by omega)) := by
    rw [beId_eq_ofEven, beTensor_ofEven, beCast_ofEven, T.atPos_zero_left]
  have hR3 : beTensor (beId D a) (beOfEven (T.nestedCap b)) =
      beOfEven (T.atPos a (T.nestedCap b) 0 (by omega) (by omega)) := by
    rw [beId_eq_ofEven, beTensor_ofEven, T.atPos_def, T.tensor_id_right, T.castHom_rfl]
  have hL2 : beCast (by omega : b + a + a = b + (a + a)) rfl
      (beTensor (beTensor (beId D b) f) (beId D a)) =
      beCast rfl (by omega : b + (b + a) = b + b + a)
        (beWL b (beWR f a)) := by
    rw [beTensor_def, beTensor_def, beWR_id, beId_comp, beWL_id, beComp_id,
      ← beWL_right b f a, beCast_trans]
  have hR2 : beCast (by omega : a + (a + b) = a + a + b) rfl
      (beTensor (beId D a) (beTensor f (beId D b))) =
      beCast (by omega : a + (a + b) = a + a + b) rfl
        (beWL a (beWR f b)) := by
    rw [beTensor_def, beTensor_def, beWR_id, beId_comp, beWL_id, beComp_id]
  rw [hL1, hL2, hL3, hR1, hR2, hR3]
  apply beHom_ext
  · have hp := T.rightMate_eq_leftMate f.fst
    rw [T.rightMate_def, T.leftMate_def] at hp
    simp only [beComp_fst, beOfEven_fst, beOfEven_snd, beCast_fst, beCast_snd,
      beWL_fst, beWR_fst, D.P.atPos_zero, D.P.comp_zero_left, D.P.comp_zero_right,
      smul_zero, add_zero, D.P.atPos_atPos, D.P.castHom_atPos]
    rw [← D.P.castHom_atPos (hm₁ := rfl) (hm₂ := (by omega : b + a + a = b + (a + a)))
        (h₁ := (by omega : b + 0 + 0 = b)) (h₂ := (by omega : b + (a + a) + 0 = b + a + a)),
      D.P.castHom_comp_mid, ← D.P.castHom_comp_left, D.P.castHom_atPos]
    exact hp
  · simp only [beComp_snd, beOfEven_fst, beOfEven_snd, beCast_snd, beWL_snd, beWR_snd,
      D.P.comp_zero_left, D.P.comp_zero_right, zero_add, add_zero]
    rw [D.P.atPos_atPos (l₁ := D.k) (l₂ := b), D.P.atPos_atPos (l₁ := b) (l₂ := 0),
      D.P.atPos_atPos (l₁ := a) (l₂ := 0)]
    let u : D.P.Hom b (a + D.k) :=
      D.P.castHom rfl (Nat.add_comm D.k a) (D.P.rightMate f.snd.val)
    have hu_left : u = D.P.castHom rfl (Nat.add_comm D.k a) (D.P.leftMate f.snd.val) := by
      dsimp only [u]; rw [D.P.rightMate_eq_leftMate f.snd.val]
    calc
      _ = D.P.comp (D.qUnder b)
            (D.P.comp (D.P.atPos 0 u D.k (by omega)
                (by omega : 0 + (a + D.k) + D.k = a + (D.k + D.k)))
              (D.P.atPos a (D.qBosonCap) 0 (by omega) (by omega))) := bePivotal_odd_lhs f
      _ = D.P.comp (D.P.atPos D.k u 0 (by omega : D.k + b + 0 = D.k + b)
              (by omega : D.k + (a + D.k) + 0 = D.k + (a + D.k)))
            (D.P.comp (D.P.atPos 0 (D.qUnder a) D.k (by omega)
                (by omega : 0 + (a + D.k) + D.k = a + (D.k + D.k)))
              (D.P.atPos a (D.qBosonCap) 0 (by omega) (by omega))) := bePivotal_odd_mid u
      _ = _ := by rw [hu_left]; exact bePivotal_odd_rhs f

/-! ### Part 3: Constructing `D.toPA : UnshadedPlanarAlgebra` -/

/-- The `ℤ/2`-graded evaluation planar algebra `D.toPA`: the simple-current extension
of `D.P` by the top Jones-Wenzl boson `D.qP = f^{(4n-4)}`. -/
@[expose] noncomputable def BosonExtData.toPA (D : BosonExtData) : UnshadedPlanarAlgebra where
  Hom := BosonExtHom D
  id := beId D
  comp := beComp
  tensor := beTensor
  cup := beOfEven D.P.cup
  cap := beOfEven D.P.cap
  comp_zero_left g := by exact beComp_zero_left g
  comp_zero_right f := by exact beComp_zero_right f
  comp_add_left f₁ f₂ g := by exact beComp_add_left f₁ f₂ g
  comp_add_right f g₁ g₂ := by exact beComp_add_right f g₁ g₂
  comp_smul_left r f g := by exact beComp_smul_left r f g
  comp_smul_right r f g := by exact beComp_smul_right r f g
  tensor_zero_left g := by
    rw [beTensor_def, beWR_zero, beComp_zero_left]
  tensor_zero_right f := by
    rw [beTensor_def, beWL_zero, beComp_zero_right]
  tensor_add_left f₁ f₂ g := by
    simp only [beTensor_def, beWR_add, beComp_add_left]
  tensor_add_right f g₁ g₂ := by
    simp only [beTensor_def, beWL_add, beComp_add_right]
  tensor_smul_left r f g := by
    simp only [beTensor_def, beWR_smul, beComp_smul_left]
  tensor_smul_right r f g := by
    simp only [beTensor_def, beWL_smul, beComp_smul_right]
  id_comp f := by exact beId_comp f
  comp_id f := by exact beComp_id f
  comp_assoc f g h := by exact beComp_assoc f g h
  tensor_id a b := by
    rw [beTensor_def, beWR_id, beWL_id, beId_comp]
  tensor_comp f₁ g₁ f₂ g₂ := by exact beTensor_comp f₁ g₁ f₂ g₂
  tensor_assoc f g h := by exact beTensor_assoc f g h
  tensor_id_left f := by
    rw [beTensor_def, beWR_id, beId_comp]; exact beWL_zero_l f
  tensor_id_right f := by
    rw [beTensor_def, beWL_id, beComp_id]; exact beWR_zero_r f
  zig_left := by
    change beComp -- boson-extension `comp` and `tensor` in terms of `beComp`, `beTensor`
        (beCast (Nat.zero_add 1) rfl (beTensor (beOfEven D.P.cup) (beId D 1)))
        (beCast (by omega : 1 + 2 = 2 + 1) rfl
          (beTensor (beId D 1) (beOfEven D.P.cap))) =
      beId D 1
    rw [beId_eq_ofEven, beTensor_ofEven, beTensor_ofEven, beCast_ofEven_mp, beCast_ofEven_mp,
      beComp_ofEven]
    exact congrArg beOfEven D.P.zig_left
  zig_right := by
    change beComp -- boson-extension `comp` and `tensor` in terms of `beComp`, `beTensor`
        (beTensor (beId D 1) (beOfEven D.P.cup))
        (beCast (by omega : 2 + 1 = 1 + 2) (Nat.zero_add 1)
          (beTensor (beOfEven D.P.cap) (beId D 1))) =
      beId D 1
    rw [beId_eq_ofEven, beTensor_ofEven, beTensor_ofEven, beCast_ofEven_mp, beComp_ofEven]
    exact congrArg beOfEven D.P.zig_right
  pivotal f := by
    have hnc : ∀ m : ℕ,
        (Nat.rec (motive := fun m ↦ BosonExtHom D 0 (m + m)) (beId D 0) fun k ih ↦
          beCast rfl (by omega : k + (2 + k) = k + 1 + (k + 1))
            (beComp ih (beCast (by omega : k + (0 + k) = k + k) rfl
              (beTensor (beId D k) (beTensor (beOfEven D.P.cup) (beId D k))))))
          m = beOfEven (D.P.nestedCup m) := by
      intro m; induction m with
      | zero => rw [beId_eq_ofEven]; exact congrArg beOfEven (D.P.nestedCup_zero).symm
      | succ m ih =>
        dsimp only []
        rw [ih, beId_eq_ofEven,
          beTensor_ofEven, beTensor_ofEven, beCast_ofEven, beComp_ofEven, beCast_ofEven]
        apply congrArg beOfEven
        rw [D.P.nestedCup_succ m, D.P.atPos_def,
          ← D.P.castHom_comp (hb := (by omega : m + m = m + m)),
          D.P.castHom_rfl, D.P.castHom_trans]
        congr 1
        rw [← D.P.tensor_assoc_castHom (D.P.id m) D.P.cup
          (D.P.id m), D.P.castHom_trans]
    have hnk : ∀ m : ℕ,
        (Nat.rec (motive := fun m ↦ BosonExtHom D (m + m) 0) (beId D 0) fun k ih ↦
          beComp (beCast (by omega : k + (2 + k) = k + 1 + (k + 1)) rfl
              (beTensor (beId D k) (beTensor (beOfEven D.P.cap) (beId D k))))
            (beCast (by omega : k + k = k + (0 + k)) rfl ih))
          m = beOfEven (D.P.nestedCap m) := by
      intro m; induction m with
      | zero => rw [beId_eq_ofEven]; exact congrArg beOfEven (D.P.nestedCap_zero).symm
      | succ m ih =>
        dsimp only []
        rw [ih, beId_eq_ofEven,
          beTensor_ofEven, beTensor_ofEven, beCast_ofEven, beCast_ofEven, beComp_ofEven]
        apply congrArg beOfEven
        rw [D.P.nestedCap_succ m, D.P.atPos_def,
          ← D.P.castHom_comp_mid (by omega : m + (0 + m) = m + m),
          D.P.castHom_trans]
        congr 1
        rw [← D.P.tensor_assoc_castHom (D.P.id m) D.P.cap
          (D.P.id m), D.P.castHom_trans]
    have hp := bePivotal f
    rw [← hnc _, ← hnk _] at hp
    exact hp

/-- The even-grading inclusion `D.P → D.toPA` as a planar algebra homomorphism. -/
noncomputable def BosonExtData.ofEvenHom (D : BosonExtData) :
    PAHom D.P (D.toPA) where
  toFun {_ _} :=
    { toFun := beOfEven
      map_add' := fun x y ↦ beOfEven_add x y
      map_smul' := fun c x ↦ beOfEven_smul c x }
  map_id a := (beId_eq_ofEven D a).symm
  map_comp f g := (beComp_ofEven f g).symm
  map_tensor f g := (beTensor_ofEven f g).symm
  map_cup := rfl
  map_cap := rfl

lemma bosonExt_comp_fst {a b c : ℕ}
    (f : (D.toPA).Hom a b) (g : (D.toPA).Hom b c) :
    ((D.toPA).comp f g).fst =
      D.P.comp f.fst g.fst +
        D.c •
          D.P.comp (D.P.atPos 0 (D.qBosonCup) a (by omega)
              (by omega : 0 + (D.k + D.k) + a = D.k + (D.k + a)))
            (D.P.comp (D.P.atPos D.k f.snd.val 0 (by omega) (by omega))
              g.snd.val) := beComp_fst f g

lemma bosonExt_comp_snd {a b c : ℕ}
    (f : (D.toPA).Hom a b) (g : (D.toPA).Hom b c) :
    ((D.toPA).comp f g).snd.val =
      D.P.comp (D.P.atPos D.k f.fst 0 (by omega) (by omega)) g.snd.val +
        D.P.comp f.snd.val g.fst := beComp_snd f g

lemma bosonExt_castHom_fst {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (f : (D.toPA).Hom a b) :
    ((D.toPA).castHom ha hb f).fst = D.P.castHom ha hb f.fst := by
  subst ha; subst hb; simp

lemma bosonExt_castHom_snd {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (f : (D.toPA).Hom a b) :
    ((D.toPA).castHom ha hb f).snd.val =
      D.P.castHom (congrArg (D.k + ·) ha) hb f.snd.val := by
  subst ha; subst hb; simp

private lemma bosonExt_castHom_eq {a b a' b' : ℕ}
    (ha : a = a') (hb : b = b') (f : (D.toPA).Hom a b) :
    (D.toPA).castHom ha hb f = beCast ha hb f := by
  subst ha; subst hb
  let f' : BosonExtHom D a b := f
  rw [(D.toPA).castHom_rfl]
  exact (beCast_rfl f').symm

lemma bosonExt_atPos_fst (l : ℕ) {a b : ℕ}
    (f : (D.toPA).Hom a b) (r : ℕ) {m₁ m₂ : ℕ}
    (h₁ : l + a + r = m₁) (h₂ : l + b + r = m₂) :
    ((D.toPA).atPos l f r h₁ h₂).fst = D.P.atPos l f.fst r h₁ h₂ := by
  let f' : BosonExtHom D a b := f
  rw [(D.toPA).atPos_def, bosonExt_castHom_eq]
  -- `atPos` in the boson extension is a cast of `beTensor` with identities; even part
  change (beCast h₁ h₂ (beTensor (beTensor (beId D l) f') (beId D r))).fst = _
  have h : beTensor (beTensor (beId D l) f') (beId D r) =
      beWR (beWL l f') r := by
    rw [beTensor_def, beTensor_def, beWR_id, beId_comp, beWL_id, beComp_id]
  rw [h, beCast_fst, beWR_fst, beWL_fst, D.P.castHom_atPos, D.P.atPos_atPos,
    D.P.atPos_congr_lr (by omega : 0 + l = l) (by omega : 0 + r = r)]

lemma bosonExt_atPos_snd (l : ℕ) {a b : ℕ}
    (f : (D.toPA).Hom a b) (r : ℕ) {m₁ m₂ : ℕ}
    (h₁ : l + a + r = m₁) (h₂ : l + b + r = m₂) :
    ((D.toPA).atPos l f r h₁ h₂).snd.val =
      D.P.comp
        (D.P.atPos 0 (D.qUnder l) (a + r) (by omega)
          (by omega : 0 + (l + D.k) + (a + r) = l + (D.k + a) + r))
        (D.P.atPos l f.snd.val r (by omega) h₂) := by
  let T := D.P
  set k := D.k
  let f' : BosonExtHom D a b := f
  rw [(D.toPA).atPos_def, bosonExt_castHom_eq]
  -- `atPos` in the boson extension is a cast of `beTensor` with identities; odd part
  change (beCast h₁ h₂ (beTensor (beTensor (beId D l) f') (beId D r))).snd.val = _
  have h : beTensor (beTensor (beId D l) f') (beId D r) =
      beWR (beWL l f') r := by
    rw [beTensor_def, beTensor_def, beWR_id, beId_comp, beWL_id, beComp_id]
  rw [h, beCast_snd, beWR_snd, beWL_snd]
  rw [← T.atPos_comp 0 (T.atPos 0 (D.qUnder l) a _ _) (T.atPos l f.snd.val 0 _ _) r
      (by omega) (by omega : 0 + (l + (k + a)) + r = l + (k + a) + r) (by omega),
    T.atPos_atPos, T.atPos_atPos,
    ← T.castHom_comp (hb := (by omega : l + (k + a) + r = l + (k + a) + r)),
    T.castHom_atPos, T.castHom_atPos,
    T.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : a + r = a + r),
    T.atPos_congr_lr (by omega : 0 + l = l) (by omega : 0 + r = r)]

@[simp] lemma bosonExt_ofEvenHom_fst {a b : ℕ} (f : D.P.Hom a b) :
    ((D.ofEvenHom).toFun f).fst = f := beOfEven_fst f

@[simp] lemma bosonExt_ofEvenHom_snd {a b : ℕ} (f : D.P.Hom a b) :
    ((D.ofEvenHom).toFun f).snd.val = 0 := beOfEven_snd f

@[simp] lemma bosonExt_id_fst (a : ℕ) :
    ((D.toPA).id a).fst = D.P.id a := beId_fst a

@[simp] lemma bosonExt_id_snd (a : ℕ) :
    ((D.toPA).id a).snd.val = 0 := beId_snd a

@[simp] lemma bosonExt_cup_fst :
    ((D.toPA).cup).fst = D.P.cup := beOfEven_fst D.P.cup

@[simp] lemma bosonExt_cup_snd :
    ((D.toPA).cup).snd.val = 0 := beOfEven_snd D.P.cup

@[simp] lemma bosonExt_cap_fst :
    ((D.toPA).cap).fst = D.P.cap := beOfEven_fst D.P.cap

@[simp] lemma bosonExt_cap_snd :
    ((D.toPA).cap).snd.val = 0 := beOfEven_snd D.P.cap

end Papers.arxiv_0808_0764

end
