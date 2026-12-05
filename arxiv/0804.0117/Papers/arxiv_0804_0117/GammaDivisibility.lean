module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Mironov, "On a Commutative Ring of
   Two Variable Differential Operators with Matrix Coefficients", arXiv:0804.0117 (v1),
   https://arxiv.org/abs/0804.0117. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0804_0117.GammaCoordinate

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Vanishing Divisibility and Finite-Intersection Curve Restriction on $\Gamma$

This module proves the elementary algebraic-geometry divisibility lemmas needed in Lemma 1 and
Theorem 2 of A. E. Mironov, *On a Commutative Ring of Two Variable Differential Operators with
Matrix Coefficients* (`arXiv:0804.0117v1`, `main.tex:628–684`):

* over any integral domain `R` with an injective `ℂ →+* R`, polynomials vanishing at all `ℂ`-points
  are identically zero (`eq_zero_of_eval_algebraMap_eq_zero`), and polynomials vanishing on
  `{fStd K = 0}` are divisible by `fStd K` (`fStd_dvd_of_eval_zero_on_vanishing`);
* finite-intersection curve-restriction cancellation (`fStd_dvd_of_dvd_mul` and general
  `dvd_of_dvd_mul_at_intersection`): whenever `{f = 0} ∩ {f₁ = 0} ⊆ {[P₁], [P₂]}`, divisibility
  `f ∣ f₁ * G` implies `f ∣ G`, and therefore `G` vanishes at `P₁` and `P₂`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_0804_0117

noncomputable section

private theorem eval_map_finSuccEquiv {R : Type*} [CommRing R] (n : ℕ) (a : R) (y : Fin n → R)
    (Q : MvPolynomial (Fin (n + 1)) R) :
    Polynomial.eval a (Polynomial.map (MvPolynomial.eval y) (MvPolynomial.finSuccEquiv R n Q)) =
      MvPolynomial.eval (Fin.cons a y) Q := by
  induction Q using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]

private lemma finSuccEquiv_C {R : Type*} [CommRing R] (n : ℕ) (r : R) :
    MvPolynomial.finSuccEquiv R n (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  rw [IsScalarTower.algebraMap_apply R (MvPolynomial (Fin n) R)
    (Polynomial (MvPolynomial (Fin n) R))]
  rfl

private lemma finSuccEquiv3_X0 {R : Type*} [CommRing R] :
    MvPolynomial.finSuccEquiv R 3 (MvPolynomial.X 0) = Polynomial.X :=
  MvPolynomial.finSuccEquiv_X_zero

private lemma finSuccEquiv3_X1 {R : Type*} [CommRing R] :
    MvPolynomial.finSuccEquiv R 3 (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) := by
  rw [show (1 : Fin 4) = Fin.succ 0 by decide]
  exact MvPolynomial.finSuccEquiv_X_succ

private lemma finSuccEquiv3_X2 {R : Type*} [CommRing R] :
    MvPolynomial.finSuccEquiv R 3 (MvPolynomial.X 2) = Polynomial.C (MvPolynomial.X 1) := by
  rw [show (2 : Fin 4) = Fin.succ 1 by decide]
  exact MvPolynomial.finSuccEquiv_X_succ

private lemma finSuccEquiv3_X3 {R : Type*} [CommRing R] :
    MvPolynomial.finSuccEquiv R 3 (MvPolynomial.X 3) = Polynomial.C (MvPolynomial.X 2) := by
  rw [show (3 : Fin 4) = Fin.succ 2 by decide]
  exact MvPolynomial.finSuccEquiv_X_succ

private def swapFin03 : Equiv.Perm (Fin 4) := Equiv.swap 0 3

private noncomputable def finSuccSwapEquiv (R : Type*) [CommRing R] :
    MvPolynomial (Fin 4) R ≃ₐ[R] Polynomial (MvPolynomial (Fin 3) R) :=
  (MvPolynomial.renameEquiv R swapFin03).trans (MvPolynomial.finSuccEquiv R 3)

private lemma finSuccSwapEquiv_apply {R : Type*} [CommRing R] (p : MvPolynomial (Fin 4) R) :
    finSuccSwapEquiv R p = MvPolynomial.finSuccEquiv R 3 (MvPolynomial.rename swapFin03 p) :=
  rfl

private lemma finSuccSwapEquiv_x23 {R : Type*} [CommRing R] :
    finSuccSwapEquiv R (MvPolynomial.X 2 + MvPolynomial.X 3) =
      Polynomial.X - Polynomial.C (-MvPolynomial.X 1) := by
  rw [map_add, finSuccSwapEquiv_apply, finSuccSwapEquiv_apply, MvPolynomial.rename_X,
    MvPolynomial.rename_X, show swapFin03 2 = 2 by decide, show swapFin03 3 = 0 by decide,
    finSuccEquiv3_X2, finSuccEquiv3_X0]
  simp [sub_neg_eq_add, add_comm]

private lemma eval_finSuccSwapEquiv_at_neg_X1 {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin 4) R) (a b c : R) :
    MvPolynomial.eval ![a, b, c] (Polynomial.eval (-MvPolynomial.X 1) (finSuccSwapEquiv R P)) =
      MvPolynomial.eval ![c, a, b, -b] P := by
  have hev_eval : MvPolynomial.eval ![a, b, c]
        (Polynomial.eval (-MvPolynomial.X 1) (finSuccSwapEquiv R P)) =
      Polynomial.eval (-b)
        (Polynomial.map (MvPolynomial.eval ![a, b, c]) (finSuccSwapEquiv R P)) := by
    induction (finSuccSwapEquiv R P) using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n d => simp
  rw [hev_eval, finSuccSwapEquiv_apply, eval_map_finSuccEquiv, MvPolynomial.eval_rename]
  have hx : Fin.cons (-b) ![a, b, c] ∘ swapFin03 = ![c, a, b, -b] := by
    ext i; fin_cases i <;> rfl
  rw [hx]

private lemma x23_dvd_of_isRoot {R : Type*} [CommRing R] (P : MvPolynomial (Fin 4) R)
    (hroot : Polynomial.IsRoot (finSuccSwapEquiv R P) (-MvPolynomial.X 1)) :
    ∃ Q : MvPolynomial (Fin 4) R, P = (MvPolynomial.X 2 + MvPolynomial.X 3) * Q := by
  obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  rw [← finSuccSwapEquiv_x23] at hg
  refine ⟨(finSuccSwapEquiv R).symm g, ?_⟩
  apply (finSuccSwapEquiv R).injective
  simpa using hg

private lemma eval_map_algebraMap {R : Type*} [CommRing R] [Algebra ℂ R] {n : ℕ}
    (P : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    MvPolynomial.eval (fun i ↦ algebraMap ℂ R (x i)) (MvPolynomial.map (algebraMap ℂ R) P) =
      algebraMap ℂ R (MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Over any integral domain `R` with an injective map `ℂ →+* R`, a polynomial in `n` variables
vanishing on all `ℂ`-valued points is identically `0`. -/
theorem eq_zero_of_eval_algebraMap_eq_zero {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (hinj : Function.Injective (algebraMap ℂ R)) :
    ∀ {n : ℕ} (Q : MvPolynomial (Fin n) R),
      (∀ x : Fin n → ℂ, MvPolynomial.eval (fun i ↦ algebraMap ℂ R (x i)) Q = 0) → Q = 0
  | 0, Q, hQ => by
    have h0 := hQ Fin.elim0
    have hq : Q = MvPolynomial.C (Q.coeff 0) := by
      rw [Q.as_sum, Finset.sum_eq_single 0]
      · simp [MvPolynomial.monomial_zero']
      · intro m _ hm0
        exact absurd (Subsingleton.elim m 0) hm0
      · intro h0'
        simp [MvPolynomial.notMem_support_iff.mp h0']
    rw [hq, MvPolynomial.eval_C] at h0
    rw [hq, h0, map_zero]
  | n + 1, Q, hQ => by
    let P := MvPolynomial.finSuccEquiv R n Q
    have hcoeff : ∀ k : ℕ, P.coeff k = 0 := by
      intro k
      refine eq_zero_of_eval_algebraMap_eq_zero hinj (P.coeff k) fun x ↦ ?_
      let px : Polynomial R := P.map (MvPolynomial.eval (fun i ↦ algebraMap ℂ R (x i)))
      have hinf : Set.Infinite { r : R | px.IsRoot r } := by
        refine (Set.infinite_range_of_injective hinj).mono ?_
        rintro _ ⟨t, rfl⟩
        change px.eval (algebraMap ℂ R t) = 0
        rw [eval_map_finSuccEquiv]
        let y : Fin (n + 1) → ℂ := Fin.cons t x
        have hcomp : Fin.cons (algebraMap ℂ R t) (fun i ↦ algebraMap ℂ R (x i)) =
            (fun i ↦ algebraMap ℂ R (y i)) := by
          ext i
          refine Fin.cases rfl (fun _ ↦ rfl) i
        rw [hcomp]
        exact hQ y
      have hpx0 : px = 0 := Polynomial.eq_zero_of_infinite_isRoot px hinf
      simpa [px] using congrArg (fun p : Polynomial R ↦ p.coeff k) hpx0
    have hP0 : P = 0 := by ext k m; simp [hcoeff k]
    exact (MvPolynomial.finSuccEquiv R n).injective (by simpa [P] using hP0)

private theorem poly_linear_pseudoDiv {S : Type*} [CommRing S] (a b : S) :
    ∀ (d : ℕ) (p : Polynomial S), p.natDegree ≤ d →
      ∃ (q : Polynomial S) (rem : S),
        Polynomial.C (a ^ d) * p = q * (Polynomial.C a * Polynomial.X + Polynomial.C b) +
          Polynomial.C rem
  | 0, p, hp => by
    refine ⟨0, p.coeff 0, ?_⟩
    rw [pow_zero, map_one, one_mul, zero_mul, zero_add]
    exact Polynomial.eq_C_of_natDegree_le_zero hp
  | d + 1, p, hp => by
    let c : S := p.coeff (d + 1)
    let L : Polynomial S := Polynomial.C a * Polynomial.X + Polynomial.C b
    let p' : Polynomial S := Polynomial.C a * p - Polynomial.C c * Polynomial.X ^ d * L
    have hp'_deg : p'.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      have hk1 : k = d + 1 ∨ d + 1 < k := by omega
      rcases hk1 with rfl | hgt
      · have h1 : (Polynomial.C c * Polynomial.X ^ d * L).coeff (d + 1) = a * c := by
          have hexp : Polynomial.C c * Polynomial.X ^ d * L =
              Polynomial.C (c * a) * Polynomial.X ^ (d + 1) +
                Polynomial.C (c * b) * Polynomial.X ^ d := by
            dsimp only [L]
            simp only [pow_succ, Polynomial.C_mul]
            ring
          rw [hexp, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C_mul_X_pow]
          simp [mul_comm]
        simp [p', c, h1]
      · have hp0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hL0 : (Polynomial.C c * Polynomial.X ^ d * L).coeff k = 0 := by
          have : (Polynomial.C c * Polynomial.X ^ d * L).natDegree ≤ d + 1 := by
            calc (Polynomial.C c * Polynomial.X ^ d * L).natDegree
                ≤ (Polynomial.C c * Polynomial.X ^ d).natDegree + L.natDegree :=
                  Polynomial.natDegree_mul_le
              _ ≤ d + 1 := by
                  have h1 : (Polynomial.C c * Polynomial.X ^ d).natDegree ≤ d :=
                    (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le d)
                  have h2 : L.natDegree ≤ 1 := by
                    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
                    · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
                    · simp
                  omega
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [p', hp0, hL0]
    obtain ⟨q', rem', hq'⟩ := poly_linear_pseudoDiv a b d p' hp'_deg
    refine ⟨q' + Polynomial.C (a ^ d * c) * Polynomial.X ^ d, rem', ?_⟩
    have hcalc : Polynomial.C (a ^ (d + 1)) * p =
        Polynomial.C (a ^ d) * p' + Polynomial.C (a ^ d * c) * Polynomial.X ^ d * L := by
      simp only [p', pow_succ', mul_sub, mul_assoc, map_mul]
      ring
    rw [hcalc, hq']
    ring

private theorem fStd_coe (K : ℂ) : (fStd K).1 =
    MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 3 +
      MvPolynomial.C K * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 1 * MvPolynomial.X 3 := by
  have hsub : IsBihomogeneous 1 1 ((fStd K).1 -
      (MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 3 +
        MvPolynomial.C K * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 1 * MvPolynomial.X 3)) :=
    (mem_bihomogeneousSubmodule_iff.mp (fStd K).2).sub
      ((((isBihomogeneous_X_zero.mul isBihomogeneous_X_two).add
        (isBihomogeneous_X_zero.mul isBihomogeneous_X_three)).add
        (((isBihomogeneous_C K).mul isBihomogeneous_X_one).mul isBihomogeneous_X_two)).add
        (isBihomogeneous_X_one.mul isBihomogeneous_X_three))
  rw [← sub_eq_zero]
  refine hsub.isHomogeneous.eq_zero_of_forall_eval_eq_zero fun r ↦ ?_
  have hr : r = ![r 0, r 1, r 2, r 3] := by ext i; fin_cases i <;> rfl
  rw [hr, MvPolynomial.eval_sub, eval_fStd]
  simp

/-- Over any integral domain `R` with an injective map `ℂ →+* R`, if `K ≠ 1` and
`G : MvPolynomial (Fin 4) R` vanishes on `{fStd K = 0} ∩ {z₂ + w₂ ≠ 0}`, then `fStd K ∣ G`. -/
theorem fStd_dvd_of_eval_zero_on_vanishing_ne_one {R : Type*} [CommRing R] [IsDomain R]
    [Algebra ℂ R] (hinj : Function.Injective (algebraMap ℂ R)) {K : ℂ} (hK1 : K ≠ 1)
    (G : MvPolynomial (Fin 4) R)
    (hG : ∀ z₁ w₁ z₂ w₂ : ℂ, z₂ + w₂ ≠ 0 →
      MvPolynomial.eval ![z₁, w₁, z₂, w₂] (fStd K).1 = 0 →
      MvPolynomial.eval (fun i ↦ algebraMap ℂ R (![z₁, w₁, z₂, w₂] i)) G = 0) :
    MvPolynomial.map (algebraMap ℂ R) (fStd K).1 ∣ G := by
  let φ := MvPolynomial.finSuccEquiv R 3
  let fR : MvPolynomial (Fin 4) R := MvPolynomial.map (algebraMap ℂ R) (fStd K).1
  let a : MvPolynomial (Fin 3) R := MvPolynomial.X 1 + MvPolynomial.X 2
  let b : MvPolynomial (Fin 3) R :=
    MvPolynomial.X 0 * (MvPolynomial.C (algebraMap ℂ R K) * MvPolynomial.X 1 + MvPolynomial.X 2)
  have ha_ne : a ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval ![0, 1, 0]) h0
    simp [a] at h1
  have hfStd_eq : (fStd K).1 =
      MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 3 +
        MvPolynomial.C K * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 1 * MvPolynomial.X 3 := fStd_coe K
  have hfR_eq : φ fR = Polynomial.C a * Polynomial.X + Polynomial.C b := by
    simp only [fR, hfStd_eq, map_add, map_mul, MvPolynomial.map_X,
      MvPolynomial.map_C, φ, finSuccEquiv3_X0, finSuccEquiv3_X1, finSuccEquiv3_X2,
      finSuccEquiv3_X3, finSuccEquiv_C, a, b]
    ring
  obtain ⟨q, rem, hdiv⟩ := poly_linear_pseudoDiv a b (φ G).natDegree (φ G) le_rfl
  have harem : a * rem = 0 := by
    refine eq_zero_of_eval_algebraMap_eq_zero hinj (a * rem) fun x ↦ ?_
    let w₁ := x 0
    let z₂ := x 1
    let w₂ := x 2
    by_cases hzw : z₂ + w₂ = 0
    · have ha0 : MvPolynomial.eval (fun i ↦ algebraMap ℂ R (x i)) a = 0 := by
        simp only [a, map_add, MvPolynomial.eval_X]
        rw [← map_add, show x 1 + x 2 = 0 from hzw, map_zero]
      simp [ha0]
    · let z₁ : ℂ := -w₁ * (K * z₂ + w₂) / (z₂ + w₂)
      have hf0 : MvPolynomial.eval ![z₁, w₁, z₂, w₂] (fStd K).1 = 0 := by
        rw [eval_fStd]
        dsimp only [z₁]
        field_simp [hzw]
        ring
      have hG0 := hG z₁ w₁ z₂ w₂ hzw hf0
      have hdiv' := congrArg (fun p : Polynomial (MvPolynomial (Fin 3) R) ↦
        MvPolynomial.eval (fun i ↦ algebraMap ℂ R (x i))
          (Polynomial.eval (MvPolynomial.C (algebraMap ℂ R z₁)) p)) hdiv
      have hlhs : MvPolynomial.eval (fun i ↦ algebraMap ℂ R (x i))
          (Polynomial.eval (MvPolynomial.C (algebraMap ℂ R z₁))
            (Polynomial.C (a ^ (φ G).natDegree) * φ G)) = 0 := by
        rw [Polynomial.eval_mul, Polynomial.eval_C, map_mul]
        have hGev : MvPolynomial.eval (fun i ↦ algebraMap ℂ R (x i))
            (Polynomial.eval (MvPolynomial.C (algebraMap ℂ R z₁)) (φ G)) = 0 := by
          have hcomp : Polynomial.eval (algebraMap ℂ R z₁)
              (Polynomial.map (MvPolynomial.eval (fun i ↦ algebraMap ℂ R (x i))) (φ G)) =
              MvPolynomial.eval (Fin.cons (algebraMap ℂ R z₁)
                (fun i ↦ algebraMap ℂ R (x i))) G :=
            eval_map_finSuccEquiv 3 (algebraMap ℂ R z₁) (fun i ↦ algebraMap ℂ R (x i)) G
          have hxcons : Fin.cons (algebraMap ℂ R z₁) (fun i ↦ algebraMap ℂ R (x i)) =
              (fun i ↦ algebraMap ℂ R (![z₁, w₁, z₂, w₂] i)) := by
            ext i; fin_cases i <;> rfl
          rw [hxcons] at hcomp
          have hev_eval : MvPolynomial.eval (fun i ↦ algebraMap ℂ R (x i))
              (Polynomial.eval (MvPolynomial.C (algebraMap ℂ R z₁)) (φ G)) =
              Polynomial.eval (algebraMap ℂ R z₁)
                (Polynomial.map (MvPolynomial.eval (fun i ↦ algebraMap ℂ R (x i))) (φ G)) := by
            induction (φ G) using Polynomial.induction_on' with
            | add p q hp hq => simp [hp, hq]
            | monomial n c => simp
          rw [hev_eval, hcomp]
          exact hG0
        rw [hGev, mul_zero]
      have hfR_ev : MvPolynomial.eval (fun i ↦ algebraMap ℂ R (x i))
          (Polynomial.eval (MvPolynomial.C (algebraMap ℂ R z₁))
            (Polynomial.C a * Polynomial.X + Polynomial.C b)) = 0 := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, a, b]
        rw [← map_mul (algebraMap ℂ R) K, ← map_add, ← map_mul, ← map_add, ← map_mul,
          ← map_add, ← map_zero (algebraMap ℂ R)]
        congr 1
        dsimp only [w₁, z₂, w₂, z₁] at hzw ⊢
        field_simp [hzw]
        ring
      rw [hlhs, Polynomial.eval_add, map_add, Polynomial.eval_C, Polynomial.eval_mul (p := q),
        map_mul, hfR_ev, mul_zero, zero_add] at hdiv'
      have hrem_ev : MvPolynomial.eval (fun i ↦ algebraMap ℂ R (x i)) rem = 0 := hdiv'.symm
      rw [map_mul, hrem_ev, mul_zero]
  have hrem0 : rem = 0 := (mul_eq_zero.mp harem).resolve_left ha_ne
  rw [hrem0, map_zero, add_zero, ← hfR_eq] at hdiv
  have hpow : ∃ Q : MvPolynomial (Fin 4) R,
      (MvPolynomial.X 2 + MvPolynomial.X 3) ^ (φ G).natDegree * G = Q * fR := by
    refine ⟨φ.symm q, ?_⟩
    have hdiv' := congrArg φ.symm hdiv
    simp only [map_mul, AlgEquiv.symm_apply_apply] at hdiv'
    have ha_symm : φ.symm (Polynomial.C (a ^ (φ G).natDegree)) =
        (MvPolynomial.X 2 + MvPolynomial.X 3) ^ (φ G).natDegree := by
      rw [map_pow Polynomial.C, map_pow]
      congr 1
      simp only [a, map_add]
      congr 1
      · exact φ.symm_apply_eq.mpr finSuccEquiv3_X2.symm
      · exact φ.symm_apply_eq.mpr finSuccEquiv3_X3.symm
    rw [ha_symm] at hdiv'
    exact hdiv'
  obtain ⟨Q, hQ⟩ := hpow
  have hcancel : ∀ (d : ℕ) (Q : MvPolynomial (Fin 4) R),
      (MvPolynomial.X 2 + MvPolynomial.X 3) ^ d * G = Q * fR → fR ∣ G := by
    intro d
    induction d with
    | zero =>
      intro Q hQ0
      rw [pow_zero, one_mul] at hQ0
      exact ⟨Q, by rw [hQ0, mul_comm]⟩
    | succ d ih =>
      intro Q hQd
      have hψ_fR : Polynomial.eval (-MvPolynomial.X 1) (finSuccSwapEquiv R fR) =
          MvPolynomial.C (algebraMap ℂ R (K - 1)) * MvPolynomial.X 0 * MvPolynomial.X 1 := by
        have hfR_exp : fR =
            MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 3 +
              MvPolynomial.C (algebraMap ℂ R K) * MvPolynomial.X 1 * MvPolynomial.X 2 +
              MvPolynomial.X 1 * MvPolynomial.X 3 := by
          simp only [fR, hfStd_eq, map_add, map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
        rw [hfR_exp]
        simp only [map_add, map_mul, finSuccSwapEquiv_apply, MvPolynomial.rename_X,
          MvPolynomial.rename_C]
        rw [show swapFin03 0 = 3 by decide, show swapFin03 1 = 1 by decide,
          show swapFin03 2 = 2 by decide, show swapFin03 3 = 0 by decide,
          finSuccEquiv3_X0, finSuccEquiv3_X1, finSuccEquiv3_X2, finSuccEquiv3_X3, finSuccEquiv_C]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
          map_sub, map_one]
        ring
      have hψ_Q : Polynomial.IsRoot (finSuccSwapEquiv R Q) (-MvPolynomial.X 1) := by
        have h0 := congrArg (fun p : MvPolynomial (Fin 4) R ↦
          Polynomial.eval (-MvPolynomial.X 1) (finSuccSwapEquiv R p)) hQd
        rw [map_mul, map_pow, finSuccSwapEquiv_x23, pow_succ', Polynomial.eval_mul,
          Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_mul, zero_mul, map_mul, Polynomial.eval_mul, hψ_fR] at h0
        have hf_ne : (MvPolynomial.C (algebraMap ℂ R (K - 1)) * MvPolynomial.X 0 *
            MvPolynomial.X 1 : MvPolynomial (Fin 3) R) ≠ 0 := by
          intro hc
          have hev := congrArg (MvPolynomial.eval (fun _ : Fin 3 ↦ (1 : R))) hc
          simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
            mul_one, map_zero] at hev
          exact hK1 (sub_eq_zero.mp (hinj (by simpa using hev)))
        exact (mul_eq_zero.mp h0.symm).resolve_right hf_ne
      obtain ⟨Q', hQ_dvd⟩ := x23_dvd_of_isRoot Q hψ_Q
      have hx23_ne : MvPolynomial.X 2 + MvPolynomial.X 3 ≠ (0 : MvPolynomial (Fin 4) R) := by
        intro h0
        have hev := congrArg (MvPolynomial.eval ![0, 0, 1, 0]) h0
        simp at hev
      have hnext : (MvPolynomial.X 2 + MvPolynomial.X 3) ^ d * G = Q' * fR := by
        apply mul_left_cancel₀ hx23_ne
        rw [← mul_assoc, ← pow_succ', hQd, hQ_dvd]
        ring
      exact ih Q' hnext
  exact hcancel (φ G).natDegree Q hQ

/-- Over any integral domain `R` with an injective map `ℂ →+* R`, if `G : MvPolynomial (Fin 4) R`
vanishes everywhere on `{fStd K = 0}`, then `fStd K ∣ G`. -/
theorem fStd_dvd_of_eval_zero_on_vanishing {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (hinj : Function.Injective (algebraMap ℂ R)) (K : ℂ) (G : MvPolynomial (Fin 4) R)
    (hG : ∀ z₁ w₁ z₂ w₂ : ℂ, MvPolynomial.eval ![z₁, w₁, z₂, w₂] (fStd K).1 = 0 →
      MvPolynomial.eval (fun i ↦ algebraMap ℂ R (![z₁, w₁, z₂, w₂] i)) G = 0) :
    MvPolynomial.map (algebraMap ℂ R) (fStd K).1 ∣ G := by
  by_cases hK1 : K = 1
  · subst hK1
    let φ := MvPolynomial.finSuccEquiv R 3
    let fR : MvPolynomial (Fin 4) R := MvPolynomial.map (algebraMap ℂ R) (fStd 1).1
    have hfStd_eq : (fStd 1).1 =
        MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 3 +
          MvPolynomial.C 1 * MvPolynomial.X 1 * MvPolynomial.X 2 +
          MvPolynomial.X 1 * MvPolynomial.X 3 := fStd_coe 1
    have hfR_fac : fR = (MvPolynomial.X 0 + MvPolynomial.X 1) *
        (MvPolynomial.X 2 + MvPolynomial.X 3) := by
      simp only [fR, hfStd_eq, map_add, map_mul, MvPolynomial.map_X, map_one, one_mul]
      ring
    have hroot1 : Polynomial.IsRoot (φ G) (-MvPolynomial.X 0) := by
      rw [Polynomial.IsRoot]
      refine eq_zero_of_eval_algebraMap_eq_zero hinj _ fun x ↦ ?_
      have hev_eval : MvPolynomial.eval (fun i ↦ algebraMap ℂ R (x i))
          (Polynomial.eval (-MvPolynomial.X 0) (φ G)) =
          Polynomial.eval (algebraMap ℂ R (-x 0))
            (Polynomial.map (MvPolynomial.eval (fun i ↦ algebraMap ℂ R (x i))) (φ G)) := by
        induction (φ G) using Polynomial.induction_on' with
        | add p q hp hq => simp [hp, hq]
        | monomial n c => simp
      rw [hev_eval, eval_map_finSuccEquiv]
      have hxcons : Fin.cons (algebraMap ℂ R (-x 0)) (fun i ↦ algebraMap ℂ R (x i)) =
          (fun i ↦ algebraMap ℂ R (![-x 0, x 0, x 1, x 2] i)) := by
        ext i; fin_cases i <;> rfl
      rw [hxcons]
      exact hG (-x 0) (x 0) (x 1) (x 2) (by simp)
    obtain ⟨g1, hg1⟩ := Polynomial.dvd_iff_isRoot.mpr hroot1
    have hX01 : φ (MvPolynomial.X 0 + MvPolynomial.X 1) =
        Polynomial.X - Polynomial.C (-MvPolynomial.X 0) := by
      dsimp only [φ]
      rw [map_add, finSuccEquiv3_X0, finSuccEquiv3_X1]
      simp [sub_neg_eq_add]
    rw [← hX01] at hg1
    let G₁ := φ.symm g1
    have hG_eq : G = (MvPolynomial.X 0 + MvPolynomial.X 1) * G₁ := by
      apply φ.injective
      simpa [G₁, φ] using hg1
    have hroot2 : Polynomial.IsRoot (finSuccSwapEquiv R G₁) (-MvPolynomial.X 1) := by
      rw [Polynomial.IsRoot]
      refine eq_zero_of_eval_algebraMap_eq_zero hinj _ fun x ↦ ?_
      have hG_pt : ∀ z : Fin 3 → ℂ, MvPolynomial.eval (fun i ↦ algebraMap ℂ R (z i))
          (Polynomial.eval (-MvPolynomial.X 1) (finSuccSwapEquiv R G)) = 0 := by
        intro z
        have hz_eq : (fun i ↦ algebraMap ℂ R (z i)) =
            ![algebraMap ℂ R (z 0), algebraMap ℂ R (z 1), algebraMap ℂ R (z 2)] := by
          ext i; fin_cases i <;> rfl
        have hz4 : ![algebraMap ℂ R (z 2), algebraMap ℂ R (z 0), algebraMap ℂ R (z 1),
              -(algebraMap ℂ R (z 1))] =
            (fun i ↦ algebraMap ℂ R (![z 2, z 0, z 1, -z 1] i)) := by
          ext i; fin_cases i <;> simp
        rw [hz_eq, eval_finSuccSwapEquiv_at_neg_X1, hz4]
        exact hG (z 2) (z 0) (z 1) (-z 1) (by simp)
      have hψ_x01 : Polynomial.eval (-MvPolynomial.X 1)
          (finSuccSwapEquiv R (MvPolynomial.X 0 + MvPolynomial.X 1)) =
          MvPolynomial.X 0 + MvPolynomial.X 2 := by
        rw [map_add, finSuccSwapEquiv_apply, finSuccSwapEquiv_apply, MvPolynomial.rename_X,
          MvPolynomial.rename_X, show swapFin03 0 = 3 by decide, show swapFin03 1 = 1 by decide,
          finSuccEquiv3_X3, finSuccEquiv3_X1]
        simp [add_comm]
      have hG_at := hG_pt x
      rw [hG_eq, map_mul, Polynomial.eval_mul, hψ_x01, map_mul] at hG_at
      by_cases hsum : x 0 + x 2 = 0
      · have hprod0 : (MvPolynomial.X 0 + MvPolynomial.X 2 : MvPolynomial (Fin 3) R) *
            Polynomial.eval (-MvPolynomial.X 1) (finSuccSwapEquiv R G₁) = 0 := by
          refine eq_zero_of_eval_algebraMap_eq_zero hinj _ fun y ↦ ?_
          rw [map_mul]
          have hG_y := hG_pt y
          rw [hG_eq, map_mul, Polynomial.eval_mul, hψ_x01, map_mul] at hG_y
          exact hG_y
        have hX02_ne : (MvPolynomial.X 0 + MvPolynomial.X 2 : MvPolynomial (Fin 3) R) ≠ 0 := by
          intro h0
          have hev := congrArg (MvPolynomial.eval ![1, 0, 0]) h0
          simp at hev
        have hψG₁0 := (mul_eq_zero.mp hprod0).resolve_left hX02_ne
        simp [hψG₁0]
      · have hne : MvPolynomial.eval (fun i ↦ algebraMap ℂ R (x i))
            (MvPolynomial.X 0 + MvPolynomial.X 2) ≠ 0 := by
          rw [map_add, MvPolynomial.eval_X, MvPolynomial.eval_X, ← map_add]
          exact fun hc ↦ hsum (hinj (by simpa using hc))
        exact (mul_eq_zero.mp hG_at).resolve_left hne
    obtain ⟨G₂, hG₁_eq⟩ := x23_dvd_of_isRoot G₁ hroot2
    refine ⟨G₂, ?_⟩
    change G = fR * G₂
    rw [hfR_fac, hG_eq, hG₁_eq]
    ring
  · exact fStd_dvd_of_eval_zero_on_vanishing_ne_one hinj hK1 G fun z₁ w₁ z₂ w₂ _ hfz ↦
      hG z₁ w₁ z₂ w₂ hfz

private theorem not_three_linear_eq {a₁ b₁ a₂ b₂ : ℂ}
    (h1 : a₁ ≠ 0 ∨ b₁ ≠ 0) (h2 : a₂ ≠ 0 ∨ b₂ ≠ 0)
    (h0 : (0 : ℂ) * a₁ = b₁ ∨ (0 : ℂ) * a₂ = b₂)
    (h1' : (1 : ℂ) * a₁ = b₁ ∨ (1 : ℂ) * a₂ = b₂)
    (h2' : (2 : ℂ) * a₁ = b₁ ∨ (2 : ℂ) * a₂ = b₂) : False := by
  have case2 : ∀ (x y : ℂ), x ≠ y → ∀ (a b : ℂ), x * a = b → y * a = b → a ≠ 0 ∨ b ≠ 0 → False := by
    intro x y hxy a b hx hy hab
    have hdiff : (x - y) * a = 0 := by linear_combination hx - hy
    have ha0 : a = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hxy)
    have hb0 : b = 0 := by simpa [ha0] using hx.symm
    rcases hab with h | h <;> exact h (by assumption)
  rcases h0 with h01 | h02 <;> rcases h1' with h11 | h12 <;> rcases h2' with h21 | h22
  · exact case2 0 1 zero_ne_one a₁ b₁ h01 h11 h1
  · exact case2 0 1 zero_ne_one a₁ b₁ h01 h11 h1
  · exact case2 0 2 (by norm_num) a₁ b₁ h01 h21 h1
  · exact case2 1 2 (by norm_num) a₂ b₂ h12 h22 h2
  · exact case2 1 2 (by norm_num) a₁ b₁ h11 h21 h1
  · exact case2 0 2 (by norm_num) a₂ b₂ h02 h22 h2
  · exact case2 0 1 zero_ne_one a₂ b₂ h02 h12 h2
  · exact case2 0 1 zero_ne_one a₂ b₂ h02 h12 h2

/-- Finite-intersection curve-restriction divisibility in normalized coordinates `(stdVec1, stdVec2,
fStd K)`: if `{fStd K = 0} ∩ {f₁ = 0} ⊆ {[P₁], [P₂]}` with valid nonzero `CP1 × CP1` points
`P₁, P₂`, then `fStd K ∣ f₁ * G` implies `fStd K ∣ G` over any integral domain `R` with an
injective `ℂ →+* R`. -/
theorem fStd_dvd_of_dvd_mul {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (hinj : Function.Injective (algebraMap ℂ R)) (K : ℂ) (f₁ : Bihomogeneous ℂ 1 1)
    (P₁ P₂ : Fin 4 → ℂ)
    (hP₁ : (P₁ 0 ≠ 0 ∨ P₁ 1 ≠ 0) ∧ (P₁ 2 ≠ 0 ∨ P₁ 3 ≠ 0))
    (hP₂ : (P₂ 0 ≠ 0 ∨ P₂ 1 ≠ 0) ∧ (P₂ 2 ≠ 0 ∨ P₂ 3 ≠ 0))
    (hInter : ∀ t : Fin 4 → ℂ, (t 0 ≠ 0 ∨ t 1 ≠ 0) → (t 2 ≠ 0 ∨ t 3 ≠ 0) →
      MvPolynomial.eval t (fStd K).1 = 0 → MvPolynomial.eval t f₁.1 = 0 →
      (t 0 * P₁ 1 = t 1 * P₁ 0 ∧ t 2 * P₁ 3 = t 3 * P₁ 2) ∨
        (t 0 * P₂ 1 = t 1 * P₂ 0 ∧ t 2 * P₂ 3 = t 3 * P₂ 2))
    (G : MvPolynomial (Fin 4) R)
    (hdvd : MvPolynomial.map (algebraMap ℂ R) (fStd K).1 ∣
      MvPolynomial.map (algebraMap ℂ R) f₁.1 * G) :
    MvPolynomial.map (algebraMap ℂ R) (fStd K).1 ∣ G := by
  let fR : MvPolynomial (Fin 4) R := MvPolynomial.map (algebraMap ℂ R) (fStd K).1
  let f₁R : MvPolynomial (Fin 4) R := MvPolynomial.map (algebraMap ℂ R) f₁.1
  change fR ∣ f₁R * G at hdvd
  obtain ⟨Q, hQ⟩ := hdvd
  by_cases hK1 : K = 1
  · subst hK1
    have hfStd_eq : (fStd 1).1 =
        MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 3 +
          MvPolynomial.C 1 * MvPolynomial.X 1 * MvPolynomial.X 2 +
          MvPolynomial.X 1 * MvPolynomial.X 3 := fStd_coe 1
    have hfR_fac : fR = (MvPolynomial.X 0 + MvPolynomial.X 1) *
        (MvPolynomial.X 2 + MvPolynomial.X 3) := by
      simp only [fR, hfStd_eq, map_add, map_mul, MvPolynomial.map_X, map_one, one_mul]
      ring
    have hf₁_1 : ∃ w₁ z₂ w₂ : ℂ, MvPolynomial.eval ![-w₁, w₁, z₂, w₂] f₁.1 ≠ 0 := by
      by_contra h0
      push Not at h0
      have hz : ∀ z : ℂ, z * P₁ 3 = P₁ 2 ∨ z * P₂ 3 = P₂ 2 := fun z ↦ by
        have hi := hInter ![-1, 1, z, 1] (Or.inr one_ne_zero) (Or.inr one_ne_zero)
          (by simp) (h0 1 z 1)
        rcases hi with ⟨_, h⟩ | ⟨_, h⟩ <;>
          [exact Or.inl (by simpa using h); exact Or.inr (by simpa using h)]
      exact not_three_linear_eq (Or.symm hP₁.2) (Or.symm hP₂.2) (hz 0) (hz 1) (hz 2)
    have hf₁_2 : ∃ z₁ w₁ z₂ : ℂ, MvPolynomial.eval ![z₁, w₁, z₂, -z₂] f₁.1 ≠ 0 := by
      by_contra h0
      push Not at h0
      have hz : ∀ z : ℂ, z * P₁ 1 = P₁ 0 ∨ z * P₂ 1 = P₂ 0 := fun z ↦ by
        have hi := hInter ![z, 1, 1, -1] (Or.inr one_ne_zero) (Or.inl one_ne_zero)
          (by simp) (h0 z 1 1)
        rcases hi with ⟨h, _⟩ | ⟨h, _⟩ <;>
          [exact Or.inl (by simpa using h); exact Or.inr (by simpa using h)]
      exact not_three_linear_eq (Or.symm hP₁.1) (Or.symm hP₂.1) (hz 0) (hz 1) (hz 2)
    let φ := MvPolynomial.finSuccEquiv R 3
    have hprod1 : Polynomial.eval (-MvPolynomial.X 0) (φ f₁R) *
        Polynomial.eval (-MvPolynomial.X 0) (φ G) = 0 := by
      have h0 := congrArg
        (fun p : MvPolynomial (Fin 4) R ↦ Polynomial.eval (-MvPolynomial.X 0) (φ p)) hQ
      rw [map_mul, Polynomial.eval_mul, hfR_fac, map_mul, map_mul, Polynomial.eval_mul,
        Polynomial.eval_mul] at h0
      have hz : Polynomial.eval (-MvPolynomial.X 0) (φ (MvPolynomial.X 0 + MvPolynomial.X 1)) =
          0 := by
        dsimp only [φ]
        rw [map_add, finSuccEquiv3_X0, finSuccEquiv3_X1]
        simp
      rw [hz, zero_mul, zero_mul] at h0
      exact h0
    have hf₁R_ne1 : Polynomial.eval (-MvPolynomial.X 0) (φ f₁R) ≠ 0 := by
      obtain ⟨w₁, z₂, w₂, hne⟩ := hf₁_1
      intro h0
      have hev := congrArg (MvPolynomial.eval ![algebraMap ℂ R w₁, algebraMap ℂ R z₂,
        algebraMap ℂ R w₂]) h0
      have hev_eval : MvPolynomial.eval ![algebraMap ℂ R w₁, algebraMap ℂ R z₂,
            algebraMap ℂ R w₂] (Polynomial.eval (-MvPolynomial.X 0) (φ f₁R)) =
          Polynomial.eval (algebraMap ℂ R (-w₁))
            (Polynomial.map (MvPolynomial.eval ![algebraMap ℂ R w₁, algebraMap ℂ R z₂,
              algebraMap ℂ R w₂]) (φ f₁R)) := by
        induction (φ f₁R) using Polynomial.induction_on' with
        | add p q hp hq => simp [hp, hq]
        | monomial n c => simp
      rw [hev_eval, eval_map_finSuccEquiv] at hev
      have hxcons : Fin.cons (algebraMap ℂ R (-w₁))
          ![algebraMap ℂ R w₁, algebraMap ℂ R z₂, algebraMap ℂ R w₂] =
          (fun i ↦ algebraMap ℂ R (![-w₁, w₁, z₂, w₂] i)) := by
        ext i; fin_cases i <;> rfl
      rw [hxcons] at hev
      have hmap : MvPolynomial.eval (fun i ↦ algebraMap ℂ R (![-w₁, w₁, z₂, w₂] i)) f₁R =
          algebraMap ℂ R (MvPolynomial.eval ![-w₁, w₁, z₂, w₂] f₁.1) :=
        eval_map_algebraMap f₁.1 ![-w₁, w₁, z₂, w₂]
      rw [hmap, map_zero] at hev
      exact hne (hinj (by simpa using hev))
    have hroot1 : Polynomial.IsRoot (φ G) (-MvPolynomial.X 0) :=
      (mul_eq_zero.mp hprod1).resolve_left hf₁R_ne1
    obtain ⟨g1, hg1⟩ := Polynomial.dvd_iff_isRoot.mpr hroot1
    have hX01 : φ (MvPolynomial.X 0 + MvPolynomial.X 1) =
        Polynomial.X - Polynomial.C (-MvPolynomial.X 0) := by
      dsimp only [φ]
      rw [map_add, finSuccEquiv3_X0, finSuccEquiv3_X1]
      simp [sub_neg_eq_add]
    rw [← hX01] at hg1
    let G₁ := φ.symm g1
    have hG_eq : G = (MvPolynomial.X 0 + MvPolynomial.X 1) * G₁ := by
      apply φ.injective
      simpa [G₁, φ] using hg1
    have hQ1 : f₁R * G₁ = (MvPolynomial.X 2 + MvPolynomial.X 3) * Q := by
      have hx01_ne : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 4) R) ≠ 0 := by
        intro h0
        have hev := congrArg (MvPolynomial.eval ![1, 0, 0, 0]) h0
        simp at hev
      apply mul_left_cancel₀ hx01_ne
      calc (MvPolynomial.X 0 + MvPolynomial.X 1) * (f₁R * G₁)
          = f₁R * ((MvPolynomial.X 0 + MvPolynomial.X 1) * G₁) := by ring
        _ = f₁R * G := by rw [← hG_eq]
        _ = fR * Q := hQ
        _ = (MvPolynomial.X 0 + MvPolynomial.X 1) *
              ((MvPolynomial.X 2 + MvPolynomial.X 3) * Q) := by
            rw [hfR_fac]; ring
    have hprod2 : Polynomial.eval (-MvPolynomial.X 1) (finSuccSwapEquiv R f₁R) *
        Polynomial.eval (-MvPolynomial.X 1) (finSuccSwapEquiv R G₁) = 0 := by
      have h0 := congrArg
        (fun p : MvPolynomial (Fin 4) R ↦
          Polynomial.eval (-MvPolynomial.X 1) (finSuccSwapEquiv R p)) hQ1
      rw [map_mul, Polynomial.eval_mul, map_mul, Polynomial.eval_mul, finSuccSwapEquiv_x23] at h0
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
        zero_mul] at h0
      exact h0
    have hf₁R_ne2 : Polynomial.eval (-MvPolynomial.X 1) (finSuccSwapEquiv R f₁R) ≠ 0 := by
      obtain ⟨z₁, w₁, z₂, hne⟩ := hf₁_2
      intro h0
      have hev := congrArg (MvPolynomial.eval ![algebraMap ℂ R w₁, algebraMap ℂ R z₂,
        algebraMap ℂ R z₁]) h0
      rw [eval_finSuccSwapEquiv_at_neg_X1] at hev
      have hx4 : ![algebraMap ℂ R z₁, algebraMap ℂ R w₁, algebraMap ℂ R z₂,
            -(algebraMap ℂ R z₂)] =
          (fun i ↦ algebraMap ℂ R (![z₁, w₁, z₂, -z₂] i)) := by
        ext i; fin_cases i <;> simp
      rw [hx4, eval_map_algebraMap, map_zero] at hev
      exact hne (hinj (by simpa using hev))
    have hroot2 : Polynomial.IsRoot (finSuccSwapEquiv R G₁) (-MvPolynomial.X 1) :=
      (mul_eq_zero.mp hprod2).resolve_left hf₁R_ne2
    obtain ⟨G₂, hG₁_eq⟩ := x23_dvd_of_isRoot G₁ hroot2
    refine ⟨G₂, ?_⟩
    change G = fR * G₂
    rw [hfR_fac, hG_eq, hG₁_eq]
    ring
  · have hf₁_ne : ∃ w₁' z₂' w₂' : ℂ, z₂' + w₂' ≠ 0 ∧
        MvPolynomial.eval ![-w₁' * (K * z₂' + w₂'), w₁' * (z₂' + w₂'), z₂', w₂'] f₁.1 ≠ 0 := by
      by_contra h0
      push Not at h0
      have hpoint : ∀ z : ℂ, z + 1 ≠ 0 →
          z * P₁ 3 = P₁ 2 ∨ z * P₂ 3 = P₂ 2 := fun z hzn ↦ by
        have hi := hInter ![-(K * z + 1), z + 1, z, 1] (Or.inr hzn) (Or.inr one_ne_zero)
          (by simp; ring) (by simpa using h0 1 z 1 hzn)
        rcases hi with ⟨_, h⟩ | ⟨_, h⟩ <;>
          [exact Or.inl (by simpa using h); exact Or.inr (by simpa using h)]
      exact not_three_linear_eq (Or.symm hP₁.2) (Or.symm hP₂.2)
        (hpoint 0 (by norm_num)) (hpoint 1 (by norm_num)) (hpoint 2 (by norm_num))
    let Φ : MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 3) R :=
      MvPolynomial.aeval ![
        -MvPolynomial.X 0 *
          (MvPolynomial.C (algebraMap ℂ R K) * MvPolynomial.X 1 + MvPolynomial.X 2),
        MvPolynomial.X 0 * (MvPolynomial.X 1 + MvPolynomial.X 2),
        MvPolynomial.X 1,
        MvPolynomial.X 2]
    have hΦ_X0 : Φ (MvPolynomial.X 0) = -MvPolynomial.X 0 *
        (MvPolynomial.C (algebraMap ℂ R K) * MvPolynomial.X 1 + MvPolynomial.X 2) := by
      simp [Φ]
    have hΦ_X1 : Φ (MvPolynomial.X 1) =
        MvPolynomial.X 0 * (MvPolynomial.X 1 + MvPolynomial.X 2) := by
      simp [Φ]
    have hΦ_X2 : Φ (MvPolynomial.X 2) = MvPolynomial.X 1 := by
      simp [Φ]
    have hΦ_X3 : Φ (MvPolynomial.X 3) = MvPolynomial.X 2 := by
      simp [Φ]
    have hΦ_C : ∀ r : R, Φ (MvPolynomial.C r) = MvPolynomial.C r := fun r ↦ by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    have hΦ_fR : Φ fR = 0 := by
      have hfStd_eq : (fStd K).1 =
          MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 3 +
            MvPolynomial.C K * MvPolynomial.X 1 * MvPolynomial.X 2 +
            MvPolynomial.X 1 * MvPolynomial.X 3 := fStd_coe K
      simp only [fR, hfStd_eq, map_add, map_mul, MvPolynomial.map_X, MvPolynomial.map_C,
        hΦ_X0, hΦ_X1, hΦ_X2, hΦ_X3, hΦ_C]
      ring
    have hΦ_f₁R : Φ f₁R ≠ 0 := by
      obtain ⟨w₁', z₂', w₂', _, hne⟩ := hf₁_ne
      intro h0
      have hev := congrArg (MvPolynomial.eval ![algebraMap ℂ R w₁', algebraMap ℂ R z₂',
        algebraMap ℂ R w₂']) h0
      have hcomp : ∀ P : MvPolynomial (Fin 4) ℂ,
          MvPolynomial.eval ![algebraMap ℂ R w₁', algebraMap ℂ R z₂', algebraMap ℂ R w₂']
              (Φ (MvPolynomial.map (algebraMap ℂ R) P)) =
            algebraMap ℂ R (MvPolynomial.eval
              ![-w₁' * (K * z₂' + w₂'), w₁' * (z₂' + w₂'), z₂', w₂'] P) := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C c => simp [Φ]
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp =>
          simp only [map_mul, MvPolynomial.map_X, hp]
          congr 1
          fin_cases i <;> simp [Φ]
      rw [hcomp, map_zero] at hev
      exact hne (hinj (by simpa using hev))
    have hΦ_G : Φ G = 0 := by
      have h0 := congrArg Φ hQ
      rw [map_mul, map_mul, hΦ_fR, zero_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hΦ_f₁R
    refine fStd_dvd_of_eval_zero_on_vanishing_ne_one hinj hK1 G ?_
    intro z₁ w₁ z₂ w₂ hzw hfz
    let w₁' : ℂ := w₁ / (z₂ + w₂)
    have hz1 : -w₁' * (K * z₂ + w₂) = z₁ := by
      rw [eval_fStd] at hfz
      dsimp only [w₁']
      rw [neg_mul, div_mul_eq_mul_div, ← neg_div, div_eq_iff hzw]
      linear_combination -hfz
    have hw1 : w₁' * (z₂ + w₂) = w₁ := by
      dsimp only [w₁']
      exact div_mul_cancel₀ w₁ hzw
    have h0 := congrArg (MvPolynomial.eval ![algebraMap ℂ R w₁', algebraMap ℂ R z₂,
      algebraMap ℂ R w₂]) hΦ_G
    have hev_Φ : ∀ H : MvPolynomial (Fin 4) R,
        MvPolynomial.eval ![algebraMap ℂ R w₁', algebraMap ℂ R z₂, algebraMap ℂ R w₂] (Φ H) =
          MvPolynomial.eval (fun i ↦ algebraMap ℂ R (![z₁, w₁, z₂, w₂] i)) H := by
      intro H
      induction H using MvPolynomial.induction_on with
      | C r => simp [Φ]
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, hp]
        congr 1
        fin_cases i
        · change MvPolynomial.eval ![algebraMap ℂ R w₁', algebraMap ℂ R z₂, algebraMap ℂ R w₂]
              (Φ (MvPolynomial.X 0)) =
            MvPolynomial.eval (fun j ↦ algebraMap ℂ R (![z₁, w₁, z₂, w₂] j)) (MvPolynomial.X 0)
          rw [hΦ_X0]
          simp only [map_mul, map_neg, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]
          change -(algebraMap ℂ R w₁') *
              (algebraMap ℂ R K * algebraMap ℂ R z₂ + algebraMap ℂ R w₂) =
            algebraMap ℂ R z₁
          rw [← map_mul, ← map_add, ← map_neg, ← map_mul, hz1]
        · change MvPolynomial.eval ![algebraMap ℂ R w₁', algebraMap ℂ R z₂, algebraMap ℂ R w₂]
              (Φ (MvPolynomial.X 1)) =
            MvPolynomial.eval (fun j ↦ algebraMap ℂ R (![z₁, w₁, z₂, w₂] j)) (MvPolynomial.X 1)
          rw [hΦ_X1]
          simp only [map_mul, map_add, MvPolynomial.eval_X]
          change algebraMap ℂ R w₁' * (algebraMap ℂ R z₂ + algebraMap ℂ R w₂) =
            algebraMap ℂ R w₁
          rw [← map_add, ← map_mul, hw1]
        · change MvPolynomial.eval ![algebraMap ℂ R w₁', algebraMap ℂ R z₂, algebraMap ℂ R w₂]
              (Φ (MvPolynomial.X 2)) =
            MvPolynomial.eval (fun j ↦ algebraMap ℂ R (![z₁, w₁, z₂, w₂] j)) (MvPolynomial.X 2)
          rw [hΦ_X2]; simp
        · change MvPolynomial.eval ![algebraMap ℂ R w₁', algebraMap ℂ R z₂, algebraMap ℂ R w₂]
              (Φ (MvPolynomial.X 3)) =
            MvPolynomial.eval (fun j ↦ algebraMap ℂ R (![z₁, w₁, z₂, w₂] j)) (MvPolynomial.X 3)
          rw [hΦ_X3]; simp
    rw [hev_Φ, map_zero] at h0
    exact h0

/-- General-coordinate finite-intersection curve-restriction divisibility on `Γ`: whenever
`v₁ ≠ v₂`, `A ≠ 0`, `f` satisfies `(1)` and `hf_nz`, and `{f = 0} ∩ {f₁ = 0} ⊆ {[P₁], [P₂]}`,
divisibility `f ∣ f₁ * G` implies `f ∣ G` and hence `G(P₁) = 0 ∧ G(P₂) = 0`. -/
theorem dvd_of_dvd_mul_at_intersection {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (hinj : Function.Injective (algebraMap ℂ R))
    {v₁ v₂ : Fin 2 → ℂ} (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0)
    {f f₁ : Bihomogeneous ℂ 1 1} {A : ℂ} (hA : A ≠ 0)
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A)
    (hf_nz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0)
    (P₁ P₂ : Fin 4 → ℂ)
    (hP₁ : (P₁ 0 ≠ 0 ∨ P₁ 1 ≠ 0) ∧ (P₁ 2 ≠ 0 ∨ P₁ 3 ≠ 0))
    (hP₂ : (P₂ 0 ≠ 0 ∨ P₂ 1 ≠ 0) ∧ (P₂ 2 ≠ 0 ∨ P₂ 3 ≠ 0))
    (hInter : ∀ t : Fin 4 → ℂ, (t 0 ≠ 0 ∨ t 1 ≠ 0) → (t 2 ≠ 0 ∨ t 3 ≠ 0) →
      MvPolynomial.eval t f.1 = 0 → MvPolynomial.eval t f₁.1 = 0 →
      (t 0 * P₁ 1 = t 1 * P₁ 0 ∧ t 2 * P₁ 3 = t 3 * P₁ 2) ∨
        (t 0 * P₂ 1 = t 1 * P₂ 0 ∧ t 2 * P₂ 3 = t 3 * P₂ 2))
    (G : MvPolynomial (Fin 4) R)
    (hdvd : MvPolynomial.map (algebraMap ℂ R) f.1 ∣
      MvPolynomial.map (algebraMap ℂ R) f₁.1 * G) :
    MvPolynomial.map (algebraMap ℂ R) f.1 ∣ G := by
  let T₁ : GL (Fin 2) ℂ := coordGL v₁ v₂ hp
  let T₂ : GL (Fin 2) ℂ := scaleDiagGL A hA
  let T : GL (Fin 2) ℂ := T₁ * T₂
  let f' := coordMapBihomEquiv ℂ T₁ 1 1 f
  have hf1' : SatisfiesGluingId1 stdVec1 stdVec2 f' A := (satisfiesGluingId1_coordGL hp).mp hf1
  have hf_nz' : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, stdVec2 0, stdVec2 1] f'.1 ≠ 0 :=
    (hf_nz_coordGL_iff hp).mp hf_nz
  let δ := MvPolynomial.eval ![0, 1, 0, 1] f'.1
  have hδ0 : δ ≠ 0 := (coeff_w1w2_ne_zero_of_gluingId1 hA hf1' hf_nz').1
  let K := MvPolynomial.eval ![0, 1, 1, 0] f'.1 / (A * δ)
  have hnorm : δ⁻¹ • coordMapBihomEquiv ℂ T₂ 1 1 f' = fStd K :=
    normalize_to_fStd hA hf1' hf_nz'
  have hTf : coordMapEquiv ℂ T f.1 = δ • (fStd K).1 := by
    have h1 : coordMapEquiv ℂ T₂ (coordMapEquiv ℂ T₁ f.1) = δ • (fStd K).1 := by
      have h2 := congrArg (fun x : Bihomogeneous ℂ 1 1 ↦ δ • x.1) hnorm
      simpa [smul_smul, hδ0, f', T₂, T₁] using h2
    have hcomp : coordMapEquiv ℂ (T₁ * T₂) f.1 = coordMapEquiv ℂ T₂ (coordMapEquiv ℂ T₁ f.1) := by
      simp [coordMapEquiv_apply, coordMapAlgHom_mul]
    exact hcomp.trans h1
  let M : Matrix (Fin 2) (Fin 2) ℂ := (T : Matrix (Fin 2) (Fin 2) ℂ)
  let Minv : Matrix (Fin 2) (Fin 2) ℂ := ((T⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
  have hMMinv : M * Minv = 1 := by simp [M, Minv]
  have hMinvM : Minv * M = 1 := by simp [M, Minv]
  let transformPt : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun t ↦
    ![M 0 0 * t 0 + M 0 1 * t 1, M 1 0 * t 0 + M 1 1 * t 1,
      M 0 0 * t 2 + M 0 1 * t 3, M 1 0 * t 2 + M 1 1 * t 3]
  let invPt : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun t ↦
    ![Minv 0 0 * t 0 + Minv 0 1 * t 1, Minv 1 0 * t 0 + Minv 1 1 * t 1,
      Minv 0 0 * t 2 + Minv 0 1 * t 3, Minv 1 0 * t 2 + Minv 1 1 * t 3]
  have hTinv_cancel : ∀ t : Fin 4 → ℂ, transformPt (invPt t) = t := by
    intro t
    have h1 : Matrix.mulVec M ![invPt t 0, invPt t 1] = ![t 0, t 1] := by
      have hv : ![invPt t 0, invPt t 1] = Matrix.mulVec Minv ![t 0, t 1] := by
        ext j
        fin_cases j <;> simp [invPt, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hv, Matrix.mulVec_mulVec, hMMinv, Matrix.one_mulVec]
    have h2 : Matrix.mulVec M ![invPt t 2, invPt t 3] = ![t 2, t 3] := by
      have hv : ![invPt t 2, invPt t 3] = Matrix.mulVec Minv ![t 2, t 3] := by
        ext j
        fin_cases j <;> simp [invPt, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hv, Matrix.mulVec_mulVec, hMMinv, Matrix.one_mulVec]
    ext i
    fin_cases i
    · simpa [transformPt, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 0
    · simpa [transformPt, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 1
    · simpa [transformPt, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h2 0
    · simpa [transformPt, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h2 1
  have hinv_nz : ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
      (Minv 0 0 * a + Minv 0 1 * b ≠ 0 ∨ Minv 1 0 * a + Minv 1 1 * b ≠ 0) := by
    intro a b hab
    by_contra h0
    push Not at h0
    have hMul : Matrix.mulVec M (Matrix.mulVec Minv ![a, b]) = ![a, b] := by
      rw [Matrix.mulVec_mulVec, hMMinv, Matrix.one_mulVec]
    have hv : Matrix.mulVec Minv ![a, b] = 0 := by
      ext i; fin_cases i
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0.1
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0.2
    rw [hv, Matrix.mulVec_zero] at hMul
    have ha0 : (0 : ℂ) = a := congrFun hMul 0
    have hb0 : (0 : ℂ) = b := congrFun hMul 1
    rcases hab with h | h
    · exact h ha0.symm
    · exact h hb0.symm
  let Q₁ := invPt P₁
  let Q₂ := invPt P₂
  have hQ₁ : (Q₁ 0 ≠ 0 ∨ Q₁ 1 ≠ 0) ∧ (Q₁ 2 ≠ 0 ∨ Q₁ 3 ≠ 0) :=
    ⟨hinv_nz (P₁ 0) (P₁ 1) hP₁.1, hinv_nz (P₁ 2) (P₁ 3) hP₁.2⟩
  have hQ₂ : (Q₂ 0 ≠ 0 ∨ Q₂ 1 ≠ 0) ∧ (Q₂ 2 ≠ 0 ∨ Q₂ 3 ≠ 0) :=
    ⟨hinv_nz (P₂ 0) (P₂ 1) hP₂.1, hinv_nz (P₂ 2) (P₂ 3) hP₂.2⟩
  have hcross : ∀ u₀ u₁ v₀ v₁ : ℂ,
      (M 0 0 * u₀ + M 0 1 * u₁) * v₁ = (M 1 0 * u₀ + M 1 1 * u₁) * v₀ →
      (u₀ * (Minv 1 0 * v₀ + Minv 1 1 * v₁) = u₁ * (Minv 0 0 * v₀ + Minv 0 1 * v₁)) := by
    intro u₀ u₁ v₀ v₁ huv
    have h1 : Matrix.mulVec Minv (Matrix.mulVec M ![u₀, u₁]) = ![u₀, u₁] := by
      rw [Matrix.mulVec_mulVec, hMinvM, Matrix.one_mulVec]
    have hu₀ :
        Minv 0 0 * (M 0 0 * u₀ + M 0 1 * u₁) + Minv 0 1 * (M 1 0 * u₀ + M 1 1 * u₁) = u₀ := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 0
    have hu₁ :
        Minv 1 0 * (M 0 0 * u₀ + M 0 1 * u₁) + Minv 1 1 * (M 1 0 * u₀ + M 1 1 * u₁) = u₁ := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 1
    calc u₀ * (Minv 1 0 * v₀ + Minv 1 1 * v₁)
        = (Minv 0 0 * (M 0 0 * u₀ + M 0 1 * u₁) + Minv 0 1 * (M 1 0 * u₀ + M 1 1 * u₁)) *
            (Minv 1 0 * v₀ + Minv 1 1 * v₁) := by rw [hu₀]
      _ = (Minv 1 0 * (M 0 0 * u₀ + M 0 1 * u₁) + Minv 1 1 * (M 1 0 * u₀ + M 1 1 * u₁)) *
            (Minv 0 0 * v₀ + Minv 0 1 * v₁) := by
          linear_combination (Minv 0 0 * Minv 1 1 - Minv 0 1 * Minv 1 0) * huv
      _ = u₁ * (Minv 0 0 * v₀ + Minv 0 1 * v₁) := by rw [hu₁]
  let f₁' := coordMapBihomEquiv ℂ T 1 1 f₁
  have hInter' : ∀ t : Fin 4 → ℂ, (t 0 ≠ 0 ∨ t 1 ≠ 0) → (t 2 ≠ 0 ∨ t 3 ≠ 0) →
      MvPolynomial.eval t (fStd K).1 = 0 → MvPolynomial.eval t f₁'.1 = 0 →
      (t 0 * Q₁ 1 = t 1 * Q₁ 0 ∧ t 2 * Q₁ 3 = t 3 * Q₁ 2) ∨
        (t 0 * Q₂ 1 = t 1 * Q₂ 0 ∧ t 2 * Q₂ 3 = t 3 * Q₂ 2) := by
    intro t ht01 ht23 htf htf1
    have ht_eq : t = ![t 0, t 1, t 2, t 3] := by ext i; fin_cases i <;> rfl
    have hev_f : MvPolynomial.eval (transformPt t) f.1 = 0 := by
      have h1 := congrArg (MvPolynomial.eval ![t 0, t 1, t 2, t 3]) hTf
      simp only [coordMapEquiv_apply, eval_coordMapAlgHom,
        MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C] at h1
      rw [← ht_eq] at h1
      change MvPolynomial.eval (transformPt t) f.1 = δ * MvPolynomial.eval t (fStd K).1 at h1
      rw [htf, mul_zero] at h1
      exact h1
    have hev_f1 : MvPolynomial.eval (transformPt t) f₁.1 = 0 := by
      have h1 := htf1
      dsimp only [f₁'] at h1
      rw [coordMapBihomEquiv_apply, coordMapBihom_coe] at h1
      conv_lhs at h1 => rw [ht_eq]
      rw [eval_coordMapAlgHom] at h1
      simpa [transformPt] using h1
    have htr01 : transformPt t 0 ≠ 0 ∨ transformPt t 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      have hMul : Matrix.mulVec Minv (Matrix.mulVec M ![t 0, t 1]) = ![t 0, t 1] := by
        rw [Matrix.mulVec_mulVec, hMinvM, Matrix.one_mulVec]
      have hM0 : Matrix.mulVec M ![t 0, t 1] = 0 := by
        ext i; fin_cases i
        · simpa [transformPt, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0.1
        · simpa [transformPt, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0.2
      rw [hM0, Matrix.mulVec_zero] at hMul
      have h00 : (0 : ℂ) = t 0 := congrFun hMul 0
      have h01 : (0 : ℂ) = t 1 := congrFun hMul 1
      rcases ht01 with h | h
      · exact h h00.symm
      · exact h h01.symm
    have htr23 : transformPt t 2 ≠ 0 ∨ transformPt t 3 ≠ 0 := by
      by_contra h0
      push Not at h0
      have hMul : Matrix.mulVec Minv (Matrix.mulVec M ![t 2, t 3]) = ![t 2, t 3] := by
        rw [Matrix.mulVec_mulVec, hMinvM, Matrix.one_mulVec]
      have hM0 : Matrix.mulVec M ![t 2, t 3] = 0 := by
        ext i; fin_cases i
        · simpa [transformPt, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0.1
        · simpa [transformPt, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0.2
      rw [hM0, Matrix.mulVec_zero] at hMul
      have h02 : (0 : ℂ) = t 2 := congrFun hMul 0
      have h03 : (0 : ℂ) = t 3 := congrFun hMul 1
      rcases ht23 with h | h
      · exact h h02.symm
      · exact h h03.symm
    rcases hInter (transformPt t) htr01 htr23 hev_f hev_f1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; exact ⟨hcross (t 0) (t 1) (P₁ 0) (P₁ 1) ha, hcross (t 2) (t 3) (P₁ 2) (P₁ 3) hb⟩
    · right; exact ⟨hcross (t 0) (t 1) (P₂ 0) (P₂ 1) ha, hcross (t 2) (t 3) (P₂ 2) (P₂ 3) hb⟩
  let ΦR := coordMapEquiv R T
  have hΦR_f : ΦR (MvPolynomial.map (algebraMap ℂ R) f.1) =
      MvPolynomial.C (algebraMap ℂ R δ) * MvPolynomial.map (algebraMap ℂ R) (fStd K).1 := by
    dsimp only [ΦR]
    rw [coordMapEquiv_apply, coordMapAlgHom_map, ← coordMapEquiv_apply ℂ T, hTf,
      MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]
  have hΦR_f1 : ΦR (MvPolynomial.map (algebraMap ℂ R) f₁.1) =
      MvPolynomial.map (algebraMap ℂ R) f₁'.1 := by
    dsimp only [ΦR, f₁']
    rw [coordMapEquiv_apply, coordMapAlgHom_map, ← coordMapBihom_coe, ← coordMapBihomEquiv_apply]
  have hdvd' : MvPolynomial.map (algebraMap ℂ R) (fStd K).1 ∣
      MvPolynomial.map (algebraMap ℂ R) f₁'.1 * ΦR G := by
    obtain ⟨Q, hQ⟩ := hdvd
    refine ⟨MvPolynomial.C (algebraMap ℂ R δ) * ΦR Q, ?_⟩
    have hQ' := congrArg ΦR hQ
    rw [map_mul, map_mul, hΦR_f, hΦR_f1] at hQ'
    rw [hQ']
    ring
  obtain ⟨W, hW⟩ := fStd_dvd_of_dvd_mul hinj K f₁' Q₁ Q₂ hQ₁ hQ₂ hInter' (ΦR G) hdvd'
  have hC : MvPolynomial.C (algebraMap ℂ R δ) * MvPolynomial.C (algebraMap ℂ R δ⁻¹) =
      (1 : MvPolynomial (Fin 4) R) := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hδ0, map_one, map_one]
  have hsymm_fStd : ΦR.symm (MvPolynomial.map (algebraMap ℂ R) (fStd K).1) =
      MvPolynomial.C (algebraMap ℂ R δ⁻¹) * MvPolynomial.map (algebraMap ℂ R) f.1 := by
    have h1 := congrArg ΦR.symm hΦR_f
    rw [AlgEquiv.symm_apply_apply, map_mul] at h1
    have hfix : ΦR.symm (MvPolynomial.C (algebraMap ℂ R δ)) =
        MvPolynomial.C (algebraMap ℂ R δ) := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    rw [hfix] at h1
    have h2 := congrArg (MvPolynomial.C (algebraMap ℂ R δ⁻¹) * ·) h1
    calc ΦR.symm (MvPolynomial.map (algebraMap ℂ R) (fStd K).1)
        = (MvPolynomial.C (algebraMap ℂ R δ) * MvPolynomial.C (algebraMap ℂ R δ⁻¹)) *
            ΦR.symm (MvPolynomial.map (algebraMap ℂ R) (fStd K).1) := by rw [hC, one_mul]
      _ = MvPolynomial.C (algebraMap ℂ R δ⁻¹) *
            (MvPolynomial.C (algebraMap ℂ R δ) *
              ΦR.symm (MvPolynomial.map (algebraMap ℂ R) (fStd K).1)) := by ring
      _ = MvPolynomial.C (algebraMap ℂ R δ⁻¹) * MvPolynomial.map (algebraMap ℂ R) f.1 := by
          rw [← h2]
  refine ⟨MvPolynomial.C (algebraMap ℂ R δ⁻¹) * ΦR.symm W, ?_⟩
  have hG' := congrArg ΦR.symm hW
  rw [AlgEquiv.symm_apply_apply, map_mul, hsymm_fStd] at hG'
  rw [hG']
  ring

/-- If `f ∣ f₁ * G` and `{f = 0} ∩ {f₁ = 0} ⊆ {[P₁], [P₂]}`, then `G` vanishes at `P₁` and `P₂`
whenever `f` vanishes at `P₁` and `P₂`. -/
theorem eval_eq_zero_at_intersection_of_dvd_mul {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (hinj : Function.Injective (algebraMap ℂ R))
    {v₁ v₂ : Fin 2 → ℂ} (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0)
    {f f₁ : Bihomogeneous ℂ 1 1} {A : ℂ} (hA : A ≠ 0)
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A)
    (hf_nz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0)
    (P₁ P₂ : Fin 4 → ℂ)
    (hP₁ : (P₁ 0 ≠ 0 ∨ P₁ 1 ≠ 0) ∧ (P₁ 2 ≠ 0 ∨ P₁ 3 ≠ 0))
    (hP₂ : (P₂ 0 ≠ 0 ∨ P₂ 1 ≠ 0) ∧ (P₂ 2 ≠ 0 ∨ P₂ 3 ≠ 0))
    (hfP₁ : MvPolynomial.eval P₁ f.1 = 0) (hfP₂ : MvPolynomial.eval P₂ f.1 = 0)
    (hInter : ∀ t : Fin 4 → ℂ, (t 0 ≠ 0 ∨ t 1 ≠ 0) → (t 2 ≠ 0 ∨ t 3 ≠ 0) →
      MvPolynomial.eval t f.1 = 0 → MvPolynomial.eval t f₁.1 = 0 →
      (t 0 * P₁ 1 = t 1 * P₁ 0 ∧ t 2 * P₁ 3 = t 3 * P₁ 2) ∨
        (t 0 * P₂ 1 = t 1 * P₂ 0 ∧ t 2 * P₂ 3 = t 3 * P₂ 2))
    (G : MvPolynomial (Fin 4) R)
    (hdvd : MvPolynomial.map (algebraMap ℂ R) f.1 ∣
      MvPolynomial.map (algebraMap ℂ R) f₁.1 * G) :
    MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P₁ i)) G = 0 ∧
      MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P₂ i)) G = 0 := by
  obtain ⟨Q, hQ⟩ :=
    dvd_of_dvd_mul_at_intersection hinj hp hA hf1 hf_nz P₁ P₂ hP₁ hP₂ hInter G hdvd
  have hev_map : ∀ (P : MvPolynomial (Fin 4) ℂ) (x : Fin 4 → ℂ),
      MvPolynomial.eval (fun i ↦ algebraMap ℂ R (x i)) (MvPolynomial.map (algebraMap ℂ R) P) =
        algebraMap ℂ R (MvPolynomial.eval x P) := by
    intro P x
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  constructor
  · have h := congrArg (MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P₁ i))) hQ
    rw [map_mul, hev_map f.1 P₁, hfP₁, map_zero, zero_mul] at h
    exact h
  · have h := congrArg (MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P₂ i))) hQ
    rw [map_mul, hev_map f.1 P₂, hfP₂, map_zero, zero_mul] at h
    exact h

end

end Papers.arxiv_0804_0117
