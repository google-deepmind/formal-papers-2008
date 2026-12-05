module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Mironov, "On a Commutative Ring of
   Two Variable Differential Operators with Matrix Coefficients", arXiv:0804.0117 (v1),
   https://arxiv.org/abs/0804.0117. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0804_0117.BakerAkhiezerRank

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_0804_0117.GammaDivisibility

/-!
# Lemma 1, Repaired Lemma 2, and Repaired Theorem 2 (`M = N` Free of Rank 2)

This module formalizes the core structural theorems of Section 3.1 (`main.tex:584–714`) of
A. E. Mironov, *On a Commutative Ring of Two Variable Differential Operators with Matrix
Coefficients* (`arXiv:0804.0117v1`):

* top-order symbol expansion `diffOp2_smul_mkBA_topSymbol` and **Lemma 1**
  (`linearIndependent_baBasis`): $N = \mathcal{D}\psi_1 + \mathcal{D}\psi_2$ is free of rank $2$
  whenever $\{f = 0\} \cap \{f_1 = 0\} \subseteq \{[P_1], [P_2]\}$, $f_2(P_i) \neq 0$, and
  $h_1(P_1) h_2(P_2) - h_1(P_2) h_2(P_1) \neq 0$ in `AnalyticGerm2 p₀`;
* **repaired Lemma 2** (`baFiltrationSubmodule_eq_filtrationRank2Submodule`, `baModule_eq_span`)
  and **repaired Theorem 2** (`unique_diffOp2_rep_of_mem_baModule`): adding the sharp base-point
  non-vanishing hypothesis `germEval p₀ det ≠ 0` (`main.tex:689–714`) yields $N(n) = M(n)$ for
  all $n \ge 1$ and $M = N$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_0804_0117

noncomputable section

/-! ### Top-Order Symbol Congruence and Lemma 1 (`main.tex:607–686`) -/

/-- Homogeneous top-order differential symbol `∑_{s=0}^r D_{s, r-s} f₁^s f₂^{r-s}` of order `r`
in `Bihomogeneous (AnalyticGerm2 p₀) r r`. -/
def topSymbol (p₀ : ℂ × ℂ) (f₁ f₂ : Bihomogeneous ℂ 1 1) (r : ℕ) (D : DiffOp2 p₀) :
    Bihomogeneous (AnalyticGerm2 p₀) r r :=
  ∑ s ∈ Finset.range (r + 1),
    if hs : s ≤ r then
      D.coeff s (r - s) •
        bihomCast (by omega) (by omega)
          (((bihomOfComplex p₀ f₁).pow s).mul ((bihomOfComplex p₀ f₂).pow (r - s)))
    else 0

@[simp]
theorem topSymbol_coe (p₀ : ℂ × ℂ) (f₁ f₂ : Bihomogeneous ℂ 1 1) (r : ℕ) (D : DiffOp2 p₀) :
    (topSymbol p₀ f₁ f₂ r D).1 =
      ∑ s ∈ Finset.range (r + 1),
        D.coeff s (r - s) •
          ((bihomOfComplex p₀ f₁).1 ^ s * (bihomOfComplex p₀ f₂).1 ^ (r - s)) := by
  rw [topSymbol, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  change (if hs : s ≤ r then _ else (0 : Bihomogeneous (AnalyticGerm2 p₀) r r)).1 = _
  rw [dite_eq_left hs']
  simp only [Submodule.coe_smul_of_tower, bihomCast_coe, Bihomogeneous.mul_coe,
    Bihomogeneous.pow_coe]

private lemma iterAction_mkBA_top {p₀ : ℂ × ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0)
    (i j : ℕ) (g : Bihomogeneous (AnalyticGerm2 p₀) 1 1) :
    ∃ Q : Bihomogeneous (AnalyticGerm2 p₀) (i + j) (i + j),
      ((dxAction p₀ hf0 : Module.End ℂ _) ^ i)
          (((dyAction p₀ hf0 : Module.End ℂ _) ^ j) (mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 g)) =
        mkBA (f₁ := f₁) (f₂ := f₂) hf0 (1 + (i + j))
          (bihomCast (by omega) (by omega)
            (g.mul (((bihomOfComplex p₀ f₁).pow i).mul ((bihomOfComplex p₀ f₂).pow j))) +
            (bihomOfComplex p₀ f).mul Q) := by
  have hdy : ∀ k : ℕ, ∃ Q : Bihomogeneous (AnalyticGerm2 p₀) k k,
      ((dyAction p₀ hf0 : Module.End ℂ _) ^ k) (mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 g) =
        mkBA (f₁ := f₁) (f₂ := f₂) hf0 (1 + k)
          (bihomCast (by omega) (by omega) (g.mul ((bihomOfComplex p₀ f₂).pow k)) +
            (bihomOfComplex p₀ f).mul Q) := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, ?_⟩
      rw [pow_zero, one_apply_eq_self, mkBA_eq_mkBA_iff]
      simp [bihomCast_coe, Bihomogeneous.mul_coe, Bihomogeneous.pow_coe]
    | succ k ih =>
      obtain ⟨Qk, hQk⟩ := ih
      rw [pow_succ', mul_apply_eq_comp, hQk, dyAction_mk]
      let numk : Bihomogeneous (AnalyticGerm2 p₀) (1 + k) (1 + k) :=
        bihomCast (by omega) (by omega) (g.mul ((bihomOfComplex p₀ f₂).pow k)) +
          (bihomOfComplex p₀ f).mul Qk
      let Q' : Bihomogeneous (AnalyticGerm2 p₀) (k + 1) (k + 1) :=
        bihomCast (by omega) (by omega) (coeffMapBihom p₀ (partialY p₀).toLinearMap numk) +
          bihomCast (by omega) (by omega) (Qk.mul (bihomOfComplex p₀ f₂))
      refine ⟨Q', ?_⟩
      rw [mkBA_eq_mkBA_iff]
      have hexpf : (bihomOfComplex p₀ f).1 ^ (1 + (k + 1)) =
          (bihomOfComplex p₀ f).1 ^ (1 + k + 1) :=
        congrArg ((bihomOfComplex p₀ f).1 ^ ·) (by omega)
      rw [hexpf]
      congr 1
      simp only [Submodule.coe_add, Bihomogeneous.mul_coe, coeffMapBihom_coe, bihomCast_coe,
        Bihomogeneous.pow_coe, pow_succ, numk, Q']
      ring
  have hdx : ∀ (k : ℕ), ∃ Q : Bihomogeneous (AnalyticGerm2 p₀) (k + j) (k + j),
      ((dxAction p₀ hf0 : Module.End ℂ _) ^ k)
          (((dyAction p₀ hf0 : Module.End ℂ _) ^ j) (mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 g)) =
        mkBA (f₁ := f₁) (f₂ := f₂) hf0 (1 + (k + j))
          (bihomCast (by omega) (by omega)
            (g.mul (((bihomOfComplex p₀ f₁).pow k).mul ((bihomOfComplex p₀ f₂).pow j))) +
            (bihomOfComplex p₀ f).mul Q) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨Qj, hQj⟩ := hdy j
      refine ⟨bihomCast (by omega) (by omega) Qj, ?_⟩
      rw [pow_zero, one_apply_eq_self, hQj, mkBA_eq_mkBA_iff]
      have hexp : (bihomOfComplex p₀ f).1 ^ (1 + j) =
          (bihomOfComplex p₀ f).1 ^ (1 + (0 + j)) :=
        congrArg ((bihomOfComplex p₀ f).1 ^ ·) (by omega)
      rw [hexp]
      congr 1
      simp [bihomCast_coe, Bihomogeneous.mul_coe, Bihomogeneous.pow_coe]
    | succ k ih =>
      obtain ⟨Qk, hQk⟩ := ih
      rw [pow_succ', mul_apply_eq_comp, hQk, dxAction_mk]
      let numk : Bihomogeneous (AnalyticGerm2 p₀) (1 + (k + j)) (1 + (k + j)) :=
        bihomCast (by omega) (by omega)
          (g.mul (((bihomOfComplex p₀ f₁).pow k).mul ((bihomOfComplex p₀ f₂).pow j))) +
          (bihomOfComplex p₀ f).mul Qk
      let Q' : Bihomogeneous (AnalyticGerm2 p₀) ((k + 1) + j) ((k + 1) + j) :=
        bihomCast (by omega) (by omega) (coeffMapBihom p₀ (partialX p₀).toLinearMap numk) +
          bihomCast (by omega) (by omega) (Qk.mul (bihomOfComplex p₀ f₁))
      refine ⟨Q', ?_⟩
      rw [mkBA_eq_mkBA_iff]
      have hexp : (bihomOfComplex p₀ f).1 ^ (1 + ((k + 1) + j)) =
          (bihomOfComplex p₀ f).1 ^ (1 + (k + j) + 1) :=
        congrArg ((bihomOfComplex p₀ f).1 ^ ·) (by omega)
      rw [hexp]
      congr 1
      simp only [Submodule.coe_add, Bihomogeneous.mul_coe, coeffMapBihom_coe, bihomCast_coe,
        Bihomogeneous.pow_coe, pow_succ, numk, Q']
      ring
  exact hdx i

private lemma monomial_smul_ba (p₀ : ℂ × ℂ) {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0)
    (i j : ℕ) (a : AnalyticGerm2 p₀) (ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) :
    DiffOp2.monomial p₀ i j a • ψ =
      a • ((dxAction p₀ hf0 : Module.End ℂ _) ^ i)
        (((dyAction p₀ hf0 : Module.End ℂ _) ^ j) ψ) := by
  have hdx : ∀ (k : ℕ) (φ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0),
      DiffOp2.dx p₀ ^ k • φ = ((dxAction p₀ hf0 : Module.End ℂ _) ^ k) φ := by
    intro k φ
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_smul, ih, dx_smul_ba, ← mul_apply_eq_comp, ← pow_succ']
  have hdy : ∀ (l : ℕ) (φ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0),
      DiffOp2.dy p₀ ^ l • φ = ((dyAction p₀ hf0 : Module.End ℂ _) ^ l) φ := by
    intro l φ
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ', mul_smul, ih, dy_smul_ba, ← mul_apply_eq_comp, ← pow_succ']
  rw [DiffOp2.monomial_eq_ofGerm_mul_dx_pow_mul_dy_pow, mul_smul, mul_smul, ofGerm_smul_ba,
    hdx, hdy]

/-- Expansion of `D • mkBA hf0 1 g` to order `1 + r` (`r ≥ D.order`) isolating `topSymbol`. -/
theorem diffOp2_smul_mkBA_topSymbol (p₀ : ℂ × ℂ) {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0)
    (D : DiffOp2 p₀) {r : ℕ} (hr : D.order ≤ r)
    (g : Bihomogeneous (AnalyticGerm2 p₀) 1 1) :
    ∃ Q : Bihomogeneous (AnalyticGerm2 p₀) r r,
      D • mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 g =
        mkBA (f₁ := f₁) (f₂ := f₂) hf0 (1 + r)
          (bihomCast (by omega) (by omega) (g.mul (topSymbol p₀ f₁ f₂ r D)) +
            (bihomOfComplex p₀ f).mul Q) := by
  have hterm : ∀ ij ∈ D.coeffs.support,
      ∃ Q : Bihomogeneous (AnalyticGerm2 p₀) r r,
        DiffOp2.monomial p₀ ij.1 ij.2 (D.coeff ij.1 ij.2) •
            mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 g =
          mkBA (f₁ := f₁) (f₂ := f₂) hf0 (1 + r)
            ((if heq : ij.1 + ij.2 = r then
                D.coeff ij.1 ij.2 • bihomCast (by omega) (by omega)
                  (g.mul (((bihomOfComplex p₀ f₁).pow ij.1).mul
                    ((bihomOfComplex p₀ f₂).pow ij.2)))
              else 0) + (bihomOfComplex p₀ f).mul Q) := by
    intro ij hij
    have hij_le : ij.1 + ij.2 ≤ r := by
      have hord : ij.1 + ij.2 ≤ D.order := by
        rw [DiffOp2.order_def]
        exact Finset.le_sup (f := fun ab : ℕ × ℕ ↦ ab.1 + ab.2) hij
      exact le_trans hord hr
    obtain ⟨Qij, hQij⟩ := iterAction_mkBA_top hf0 ij.1 ij.2 g
    rw [monomial_smul_ba, hQij, mkBA_smul_germ]
    by_cases heq : ij.1 + ij.2 = r
    · refine ⟨D.coeff ij.1 ij.2 • bihomCast (by omega) (by omega) Qij, ?_⟩
      rw [dite_eq_left heq, mkBA_eq_mkBA_iff]
      have hexpf : (bihomOfComplex p₀ f).1 ^ (1 + r) =
          (bihomOfComplex p₀ f).1 ^ (1 + (ij.1 + ij.2)) :=
        congrArg ((bihomOfComplex p₀ f).1 ^ ·) (by omega)
      rw [hexpf]
      congr 1
      simp only [Submodule.coe_smul_of_tower, Submodule.coe_add, MvPolynomial.smul_eq_C_mul,
        Bihomogeneous.mul_coe, bihomCast_coe]
      ring
    · have hlt : ij.1 + ij.2 < r := lt_of_le_of_ne hij_le heq
      let k := r - (ij.1 + ij.2)
      have hkpos : 1 ≤ k := by omega
      let num0 : Bihomogeneous (AnalyticGerm2 p₀) (1 + (ij.1 + ij.2)) (1 + (ij.1 + ij.2)) :=
        D.coeff ij.1 ij.2 •
          (bihomCast (by omega) (by omega)
            (g.mul (((bihomOfComplex p₀ f₁).pow ij.1).mul
              ((bihomOfComplex p₀ f₂).pow ij.2))) +
            (bihomOfComplex p₀ f).mul Qij)
      have hpad : mkBA (f₁ := f₁) (f₂ := f₂) hf0 (1 + (ij.1 + ij.2)) num0 =
          mkBA (f₁ := f₁) (f₂ := f₂) hf0 (1 + r)
            (bihomCast (by omega) (by omega) (num0.mul ((bihomOfComplex p₀ f).pow k))) := by
        rw [mkBA_mul_pow hf0 (1 + (ij.1 + ij.2)) k num0, mkBA_eq_mkBA_iff]
        have hexpf : (bihomOfComplex p₀ f).1 ^ (1 + r) =
            (bihomOfComplex p₀ f).1 ^ (1 + (ij.1 + ij.2) + k) :=
          congrArg ((bihomOfComplex p₀ f).1 ^ ·) (by omega)
        rw [bihomCast_coe, hexpf]
      let Q' : Bihomogeneous (AnalyticGerm2 p₀) r r :=
        bihomCast (by omega) (by omega) (num0.mul ((bihomOfComplex p₀ f).pow (k - 1)))
      refine ⟨Q', ?_⟩
      rw [hpad, dite_eq_right heq, zero_add, mkBA_eq_mkBA_iff]
      congr 1
      simp only [Q', bihomCast_coe, Bihomogeneous.mul_coe, Bihomogeneous.pow_coe]
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, pow_succ]
      ring
  have hsum_terms : ∀ s : Finset (ℕ × ℕ), s ⊆ D.coeffs.support →
      ∃ Q : Bihomogeneous (AnalyticGerm2 p₀) r r,
        (∑ ij ∈ s, DiffOp2.monomial p₀ ij.1 ij.2 (D.coeff ij.1 ij.2) •
            mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 g) =
          mkBA (f₁ := f₁) (f₂ := f₂) hf0 (1 + r)
            ((∑ ij ∈ s, if heq : ij.1 + ij.2 = r then
                D.coeff ij.1 ij.2 • bihomCast (by omega) (by omega)
                  (g.mul (((bihomOfComplex p₀ f₁).pow ij.1).mul
                    ((bihomOfComplex p₀ f₂).pow ij.2)))
              else 0) + (bihomOfComplex p₀ f).mul Q) := by
    classical
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ?_⟩
      have hmul0 : (bihomOfComplex p₀ f).mul (0 : Bihomogeneous (AnalyticGerm2 p₀) r r) = 0 :=
        Subtype.ext (by simp [Bihomogeneous.mul_coe])
      rw [Finset.sum_empty, Finset.sum_empty, hmul0, add_zero, mkBA_zero]
    | @insert ij s hij_s ih =>
      obtain ⟨Q₁, hQ₁⟩ := hterm ij (hs (Finset.mem_insert_self ij s))
      obtain ⟨Q₂, hQ₂⟩ := ih (fun x hx ↦ hs (Finset.mem_insert_of_mem hx))
      refine ⟨Q₁ + Q₂, ?_⟩
      rw [Finset.sum_insert hij_s, Finset.sum_insert hij_s, hQ₁, hQ₂, mkBA_add]
      congr 1
      apply Subtype.ext
      simp only [Submodule.coe_add, Bihomogeneous.mul_coe]
      ring
  obtain ⟨Q, hQ⟩ := hsum_terms D.coeffs.support Finset.Subset.rfl
  have hD_act : D • mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 g =
      ∑ ij ∈ D.coeffs.support, DiffOp2.monomial p₀ ij.1 ij.2 (D.coeff ij.1 ij.2) •
        mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 g := by
    conv_lhs => rw [DiffOp2.sum_monomial_eq p₀ D]
    rw [Finset.sum_smul]
  have htop_eq : (∑ ij ∈ D.coeffs.support,
      if heq : ij.1 + ij.2 = r then
        (D.coeff ij.1 ij.2 • bihomCast (by omega) (by omega)
          (g.mul (((bihomOfComplex p₀ f₁).pow ij.1).mul
            ((bihomOfComplex p₀ f₂).pow ij.2))) :
          Bihomogeneous (AnalyticGerm2 p₀) (1 + r) (1 + r))
      else 0) =
      bihomCast (by omega) (by omega) (g.mul (topSymbol p₀ f₁ f₂ r D)) := by
    classical
    apply Subtype.ext
    rw [Submodule.coe_sum]
    have hcoe_if : ∀ ij : ℕ × ℕ,
        (if heq : ij.1 + ij.2 = r then
          (D.coeff ij.1 ij.2 • bihomCast (by omega) (by omega)
            (g.mul (((bihomOfComplex p₀ f₁).pow ij.1).mul
              ((bihomOfComplex p₀ f₂).pow ij.2))) :
            Bihomogeneous (AnalyticGerm2 p₀) (1 + r) (1 + r))
        else 0).1 =
        if heq : ij.1 + ij.2 = r then
          (D.coeff ij.1 ij.2 • bihomCast (by omega) (by omega)
            (g.mul (((bihomOfComplex p₀ f₁).pow ij.1).mul
              ((bihomOfComplex p₀ f₂).pow ij.2))) :
            Bihomogeneous (AnalyticGerm2 p₀) (1 + r) (1 + r)).1
        else 0 := fun ij ↦ by split_ifs <;> simp
    simp_rw [hcoe_if]
    let F : ℕ × ℕ → MvPolynomial (Fin 4) (AnalyticGerm2 p₀) := fun ij ↦
      D.coeff ij.1 ij.2 • (g.1 * ((bihomOfComplex p₀ f₁).1 ^ ij.1 *
        (bihomOfComplex p₀ f₂).1 ^ ij.2))
    have hF_zero : ∀ ij : ℕ × ℕ, ij ∉ D.coeffs.support → F ij = 0 := fun ij hij ↦ by
      have hc0 : D.coeff ij.1 ij.2 = 0 := by
        rw [DiffOp2.coeff_def]
        exact Finsupp.notMem_support_iff.mp hij
      simp [F, hc0]
    have hlhs : (∑ ij ∈ D.coeffs.support,
        if heq : ij.1 + ij.2 = r then
          (D.coeff ij.1 ij.2 • bihomCast (by omega) (by omega)
            (g.mul (((bihomOfComplex p₀ f₁).pow ij.1).mul
              ((bihomOfComplex p₀ f₂).pow ij.2))) :
            Bihomogeneous (AnalyticGerm2 p₀) (1 + r) (1 + r)).1
        else 0) = ∑ ij ∈ D.coeffs.support.filter (fun ij ↦ ij.1 + ij.2 = r), F ij := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      split_ifs <;> simp [F, bihomCast_coe, Bihomogeneous.mul_coe, Bihomogeneous.pow_coe]
    let Sall := (Finset.range (r + 1)).image (fun s ↦ (s, r - s))
    have hsub1 : D.coeffs.support.filter (fun ij ↦ ij.1 + ij.2 = r) ⊆ Sall := by
      intro ij hij
      rw [Finset.mem_filter] at hij
      rw [Finset.mem_image]
      refine ⟨ij.1, Finset.mem_range.mpr (by omega), ?_⟩
      exact Prod.ext rfl (by dsimp only; omega)
    have hfilt_eq : ∑ ij ∈ D.coeffs.support.filter (fun ij ↦ ij.1 + ij.2 = r), F ij =
        ∑ ij ∈ Sall, F ij := by
      refine Finset.sum_subset hsub1 fun ij _ hnot ↦ ?_
      have hnot' : ij ∉ D.coeffs.support ∨ ij.1 + ij.2 ≠ r := by
        by_contra h
        push Not at h
        exact hnot (Finset.mem_filter.mpr h)
      rcases hnot' with hns | hnr
      · exact hF_zero ij hns
      · exfalso
        simp only [Sall, Finset.mem_image, Finset.mem_range] at *
        rcases ‹∃ a < r + 1, (a, r - a) = ij› with ⟨a, ha, rfl⟩
        exact hnr (by dsimp; omega)
    have himg : ∑ ij ∈ Sall, F ij = ∑ s ∈ Finset.range (r + 1), F (s, r - s) := by
      refine Finset.sum_image fun a _ b _ hab ↦ congrArg Prod.fst hab
    rw [hlhs, hfilt_eq, himg]
    simp only [bihomCast_coe, Bihomogeneous.mul_coe, topSymbol_coe, Finset.mul_sum, F]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [MvPolynomial.smul_eq_C_mul]
    ring
  refine ⟨Q, ?_⟩
  rw [hD_act, hQ, htop_eq]

private lemma coeff_topSymbol_eq_zero_of_dvd {v₁ v₂ : Fin 2 → ℂ}
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ} (hA : A ≠ 0)
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A)
    (hf_nz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0)
    (P₁ P₂ : Fin 4 → ℂ)
    (hP₁ : (P₁ 0 ≠ 0 ∨ P₁ 1 ≠ 0) ∧ (P₁ 2 ≠ 0 ∨ P₁ 3 ≠ 0))
    (hP₂ : (P₂ 0 ≠ 0 ∨ P₂ 1 ≠ 0) ∧ (P₂ 2 ≠ 0 ∨ P₂ 3 ≠ 0))
    (hfP₁ : MvPolynomial.eval P₁ f.1 = 0) (hfP₂ : MvPolynomial.eval P₂ f.1 = 0)
    (hf₁P₁ : MvPolynomial.eval P₁ f₁.1 = 0) (hf₁P₂ : MvPolynomial.eval P₂ f₁.1 = 0)
    (hf₂P₁ : MvPolynomial.eval P₁ f₂.1 ≠ 0) (hf₂P₂ : MvPolynomial.eval P₂ f₂.1 ≠ 0)
    (hInter : ∀ t : Fin 4 → ℂ, (t 0 ≠ 0 ∨ t 1 ≠ 0) → (t 2 ≠ 0 ∨ t 3 ≠ 0) →
      MvPolynomial.eval t f.1 = 0 → MvPolynomial.eval t f₁.1 = 0 →
      (t 0 * P₁ 1 = t 1 * P₁ 0 ∧ t 2 * P₁ 3 = t 3 * P₁ 2) ∨
        (t 0 * P₂ 1 = t 1 * P₂ 0 ∧ t 2 * P₂ 3 = t 3 * P₂ 2))
    {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (hinj : Function.Injective (algebraMap ℂ R))
    (h₁ h₂ : Bihomogeneous R 1 1)
    (hdet : MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P₁ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P₂ i)) h₂.1 -
      MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P₂ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P₁ i)) h₂.1 ≠ 0)
    (r : ℕ) (a₁ a₂ : ℕ → R)
    (hdvd : MvPolynomial.map (algebraMap ℂ R) f.1 ∣
      h₁.1 * (∑ s ∈ Finset.range (r + 1), a₁ s •
        (MvPolynomial.map (algebraMap ℂ R) f₁.1 ^ s *
          MvPolynomial.map (algebraMap ℂ R) f₂.1 ^ (r - s))) +
      h₂.1 * (∑ s ∈ Finset.range (r + 1), a₂ s •
        (MvPolynomial.map (algebraMap ℂ R) f₁.1 ^ s *
          MvPolynomial.map (algebraMap ℂ R) f₂.1 ^ (r - s)))) :
    ∀ s : ℕ, s ≤ r → a₁ s = 0 ∧ a₂ s = 0 := by
  let fR := MvPolynomial.map (algebraMap ℂ R) f.1
  let f₁R := MvPolynomial.map (algebraMap ℂ R) f₁.1
  let f₂R := MvPolynomial.map (algebraMap ℂ R) f₂.1
  have hdvd_pow : ∀ (m : ℕ) (G : MvPolynomial (Fin 4) R),
      fR ∣ f₁R ^ m * G → fR ∣ G := by
    intro m
    induction m with
    | zero => intro G hG; simpa using hG
    | succ m ih =>
      intro G hG
      apply ih
      refine dvd_of_dvd_mul_at_intersection hinj hp hA hf1 hf_nz P₁ P₂ hP₁ hP₂ hInter _ ?_
      simpa only [pow_succ', mul_assoc] using hG
  have hev_map : ∀ (P : MvPolynomial (Fin 4) ℂ) (x : Fin 4 → ℂ),
      MvPolynomial.eval (fun i ↦ algebraMap ℂ R (x i)) (MvPolynomial.map (algebraMap ℂ R) P) =
        algebraMap ℂ R (MvPolynomial.eval x P) := fun P x ↦ by
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp' hq' => simp [hp', hq']
    | mul_X p i hp' => simp [hp']
  have hstrong : ∀ k : ℕ, k ≤ r → a₁ k = 0 ∧ a₂ k = 0 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hkr
      let Gk : MvPolynomial (Fin 4) R :=
        h₁.1 * (∑ s ∈ Finset.Ico k (r + 1), a₁ s • (f₁R ^ (s - k) * f₂R ^ (r - s))) +
        h₂.1 * (∑ s ∈ Finset.Ico k (r + 1), a₂ s • (f₁R ^ (s - k) * f₂R ^ (r - s)))
      have hsplit : ∀ a : ℕ → R, (∀ t < k, a t = 0) →
          (∑ s ∈ Finset.range (r + 1), a s • (f₁R ^ s * f₂R ^ (r - s))) =
            f₁R ^ k * ∑ s ∈ Finset.Ico k (r + 1), a s • (f₁R ^ (s - k) * f₂R ^ (r - s)) := by
        intro a ha
        rw [Finset.mul_sum]
        have hpart : Finset.range (r + 1) = Finset.range k ∪ Finset.Ico k (r + 1) := by
          ext s; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range k) (Finset.Ico k (r + 1)) :=
          Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
            simp only [Finset.mem_range, Finset.mem_Ico] at hs1 hs2; omega
        rw [hpart, Finset.sum_union hdisj]
        have hzero : ∑ s ∈ Finset.range k, a s • (f₁R ^ s * f₂R ^ (r - s)) = 0 :=
          Finset.sum_eq_zero fun s hs ↦ by simp [ha s (Finset.mem_range.mp hs)]
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hks : k ≤ s := (Finset.mem_Ico.mp hs).1
        have hpow : f₁R ^ s = f₁R ^ k * f₁R ^ (s - k) := by
          rw [← pow_add, Nat.add_sub_cancel' hks]
        rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, hpow]
        ring
      have ha1_lt : ∀ t < k, a₁ t = 0 := fun t ht ↦ (ih t ht (by omega)).1
      have ha2_lt : ∀ t < k, a₂ t = 0 := fun t ht ↦ (ih t ht (by omega)).2
      have hfac : h₁.1 * (∑ s ∈ Finset.range (r + 1), a₁ s • (f₁R ^ s * f₂R ^ (r - s))) +
          h₂.1 * (∑ s ∈ Finset.range (r + 1), a₂ s • (f₁R ^ s * f₂R ^ (r - s))) =
          f₁R ^ k * Gk := by
        rw [hsplit a₁ ha1_lt, hsplit a₂ ha2_lt]
        dsimp only [Gk]
        ring
      have hdvd_Gk : fR ∣ Gk := hdvd_pow k Gk (hfac ▸ hdvd)
      have hev_Gk : ∀ (P : Fin 4 → ℂ), MvPolynomial.eval P f.1 = 0 →
          MvPolynomial.eval P f₁.1 = 0 → MvPolynomial.eval P f₂.1 ≠ 0 →
          MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P i)) h₁.1 * a₁ k +
            MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P i)) h₂.1 * a₂ k = 0 := by
        intro P hfP hf₁P hf₂P
        obtain ⟨W, hW⟩ := hdvd_Gk
        have h0 : MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P i)) Gk = 0 := by
          rw [hW, map_mul, hev_map f.1 P, hfP, map_zero, zero_mul]
        have hsum_eval : ∀ a : ℕ → R,
            MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P i))
                (∑ s ∈ Finset.Ico k (r + 1), a s • (f₁R ^ (s - k) * f₂R ^ (r - s))) =
              a k * algebraMap ℂ R (MvPolynomial.eval P f₂.1 ^ (r - k)) := by
          intro a
          rw [map_sum, Finset.sum_eq_single k]
          · dsimp only [f₂R]
            simp only [Nat.sub_self, pow_zero, one_mul, MvPolynomial.smul_eq_C_mul,
              map_mul, MvPolynomial.eval_C, map_pow, hev_map f₂.1 P]
          · intro s hs hsk
            have hlt : 0 < s - k := by
              have hks := (Finset.mem_Ico.mp hs).1
              omega
            dsimp only [f₁R]
            simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_pow,
              hev_map f₁.1 P, hf₁P, map_zero, zero_pow hlt.ne', zero_mul, mul_zero]
          · intro hk_not
            exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) hk_not
        dsimp only [Gk] at h0
        rw [map_add, map_mul, map_mul, hsum_eval a₁, hsum_eval a₂] at h0
        have hfac0 : (MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P i)) h₁.1 * a₁ k +
              MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P i)) h₂.1 * a₂ k) *
            algebraMap ℂ R (MvPolynomial.eval P f₂.1 ^ (r - k)) = 0 := by
          linear_combination h0
        have hf₂_ne : algebraMap ℂ R (MvPolynomial.eval P f₂.1 ^ (r - k)) ≠ 0 := by
          intro hc
          exact pow_ne_zero (r - k) hf₂P (hinj (hc.trans (map_zero _).symm))
        exact (mul_eq_zero.mp hfac0).resolve_right hf₂_ne
      have he1 := hev_Gk P₁ hfP₁ hf₁P₁ hf₂P₁
      have he2 := hev_Gk P₂ hfP₂ hf₁P₂ hf₂P₂
      have hd1 : (MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P₁ i)) h₁.1 *
            MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P₂ i)) h₂.1 -
          MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P₂ i)) h₁.1 *
            MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P₁ i)) h₂.1) * a₁ k = 0 := by
        linear_combination
          MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P₂ i)) h₂.1 * he1 -
            MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P₁ i)) h₂.1 * he2
      have hd2 : (MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P₁ i)) h₁.1 *
            MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P₂ i)) h₂.1 -
          MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P₂ i)) h₁.1 *
            MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P₁ i)) h₂.1) * a₂ k = 0 := by
        linear_combination
          MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P₁ i)) h₁.1 * he2 -
            MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P₂ i)) h₁.1 * he1
      exact ⟨(mul_eq_zero.mp hd1).resolve_left hdet, (mul_eq_zero.mp hd2).resolve_left hdet⟩
  exact hstrong

/-- **Lemma 1** (`main.tex:607–686`): the generators `ψ₁, ψ₂ ∈ M(1)` are `DiffOp2 p₀`-linearly
independent (so `N = DiffOp2 p₀ ∙ ψ₁ + DiffOp2 p₀ ∙ ψ₂` is free of rank `2`) whenever
`{f = 0} ∩ {f₁ = 0} ⊆ {[P₁], [P₂]}`, `f₂(P₁) ≠ 0`, `f₂(P₂) ≠ 0`, and
`h₁(P₁) h₂(P₂) - h₁(P₂) h₂(P₁) ≠ 0` in `AnalyticGerm2 p₀`. -/
theorem linearIndependent_baBasis {v₁ v₂ : Fin 2 → ℂ}
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hA : A ≠ 0) (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
    (hf_nz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0)
    (P₁ P₂ : Fin 4 → ℂ)
    (hP₁ : (P₁ 0 ≠ 0 ∨ P₁ 1 ≠ 0) ∧ (P₁ 2 ≠ 0 ∨ P₁ 3 ≠ 0))
    (hP₂ : (P₂ 0 ≠ 0 ∨ P₂ 1 ≠ 0) ∧ (P₂ 2 ≠ 0 ∨ P₂ 3 ≠ 0))
    (hfP₁ : MvPolynomial.eval P₁ f.1 = 0) (hfP₂ : MvPolynomial.eval P₂ f.1 = 0)
    (hf₁P₁ : MvPolynomial.eval P₁ f₁.1 = 0) (hf₁P₂ : MvPolynomial.eval P₂ f₁.1 = 0)
    (hf₂P₁ : MvPolynomial.eval P₁ f₂.1 ≠ 0) (hf₂P₂ : MvPolynomial.eval P₂ f₂.1 ≠ 0)
    (hInter : ∀ t : Fin 4 → ℂ, (t 0 ≠ 0 ∨ t 1 ≠ 0) → (t 2 ≠ 0 ∨ t 3 ≠ 0) →
      MvPolynomial.eval t f.1 = 0 → MvPolynomial.eval t f₁.1 = 0 →
      (t 0 * P₁ 1 = t 1 * P₁ 0 ∧ t 2 * P₁ 3 = t 3 * P₁ 2) ∨
        (t 0 * P₂ 1 = t 1 * P₂ 0 ∧ t 2 * P₂ 3 = t 3 * P₂ 2))
    (p₀ : ℂ × ℂ) (h₁ h₂ : Bihomogeneous (AnalyticGerm2 p₀) 1 1)
    (hdet : MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₂.1 -
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₂.1 ≠ 0) :
    LinearIndependent (DiffOp2 p₀)
      ![mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₁, mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₂] := by
  rw [Fintype.linearIndependent_iff]
  intro d hsum
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
  let d₁ := d 0
  let d₂ := d 1
  have h12_eq : d₁ • mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₁ +
      d₂ • mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₂ = 0 := hsum
  have hzero : d₁ = 0 ∧ d₂ = 0 := by
    by_contra hne
    let r := max d₁.order d₂.order
    obtain ⟨Q₁, hQ₁⟩ := diffOp2_smul_mkBA_topSymbol p₀ hf0 d₁ (le_max_left _ _) h₁
    obtain ⟨Q₂, hQ₂⟩ := diffOp2_smul_mkBA_topSymbol p₀ hf0 d₂ (le_max_right _ _) h₂
    rw [hQ₁, hQ₂, mkBA_add, ← mkBA_zero (p₀ := p₀) (f := f) (f₁ := f₁) (f₂ := f₂) hf0 (1 + r),
      mkBA_eq_mkBA_iff] at h12_eq
    have hdvd : MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) f.1 ∣
        h₁.1 * (∑ s ∈ Finset.range (r + 1), d₁.coeff s (r - s) •
          (MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) f₁.1 ^ s *
            MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) f₂.1 ^ (r - s))) +
        h₂.1 * (∑ s ∈ Finset.range (r + 1), d₂.coeff s (r - s) •
          (MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) f₁.1 ^ s *
            MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) f₂.1 ^ (r - s))) := by
      refine ⟨-(Q₁.1 + Q₂.1), ?_⟩
      have hfne : (bihomOfComplex p₀ f).1 ≠ 0 := bihomOfComplex_ne_zero p₀ hf0
      have hpoly0 := mul_right_cancel₀ (pow_ne_zero (1 + r) hfne) h12_eq
      simp only [ZeroMemClass.coe_zero, Submodule.coe_add, bihomCast_coe,
        Bihomogeneous.mul_coe, topSymbol_coe, bihomOfComplex_coe] at hpoly0
      linear_combination hpoly0
    have hcoeff0 := coeff_topSymbol_eq_zero_of_dvd hp hA hf1 hf_nz P₁ P₂ hP₁ hP₂ hfP₁ hfP₂
      hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter (algebraMap_analyticGerm2_injective p₀) h₁ h₂ hdet r
      (fun s ↦ d₁.coeff s (r - s)) (fun s ↦ d₂.coeff s (r - s)) hdvd
    have hord_cases : (d₁.order = r ∧ d₁ ≠ 0) ∨ (d₂.order = r ∧ d₂ ≠ 0) := by
      by_cases h1 : d₁ = 0
      · have h2 : d₂ ≠ 0 := fun h2 ↦ hne ⟨h1, h2⟩
        right; refine ⟨?_, h2⟩
        dsimp only [r]
        rw [h1, DiffOp2.order_zero, max_eq_right (Nat.zero_le _)]
      · by_cases hle : d₂.order ≤ d₁.order
        · left; exact ⟨(max_eq_left hle).symm, h1⟩
        · have h2 : d₂ ≠ 0 := by
            intro h2
            rw [h2, DiffOp2.order_zero] at hle
            exact hle (Nat.zero_le _)
          right; exact ⟨(max_eq_right (le_of_not_ge hle)).symm, h2⟩
    rcases hord_cases with ⟨hord, hd0⟩ | ⟨hord, hd0⟩
    · have hsupp : d₁.coeffs.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, ne_eq, Finsupp.support_eq_empty]
        exact fun h0 ↦ hd0 (DiffOp2.ext h0)
      obtain ⟨⟨i, j⟩, hij, hmax⟩ := Finset.exists_mem_eq_sup d₁.coeffs.support hsupp
        (fun ab : ℕ × ℕ ↦ ab.1 + ab.2)
      have hij_eq : i + j = r := by rw [← hord, DiffOp2.order_def]; exact hmax.symm
      have hc0 : d₁.coeff i (r - i) ≠ 0 := by
        rw [show r - i = j by omega, DiffOp2.coeff_def]
        exact Finsupp.mem_support_iff.mp hij
      exact hc0 (hcoeff0 i (by omega)).1
    · have hsupp : d₂.coeffs.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, ne_eq, Finsupp.support_eq_empty]
        exact fun h0 ↦ hd0 (DiffOp2.ext h0)
      obtain ⟨⟨i, j⟩, hij, hmax⟩ := Finset.exists_mem_eq_sup d₂.coeffs.support hsupp
        (fun ab : ℕ × ℕ ↦ ab.1 + ab.2)
      have hij_eq : i + j = r := by rw [← hord, DiffOp2.order_def]; exact hmax.symm
      have hc0 : d₂.coeff i (r - i) ≠ 0 := by
        rw [show r - i = j by omega, DiffOp2.coeff_def]
        exact Finsupp.mem_support_iff.mp hij
      exact hc0 (hcoeff0 i (by omega)).2
  intro i
  fin_cases i
  · exact hzero.1
  · exact hzero.2

/-! ### Repaired Lemma 2 and Repaired Theorem 2 (`main.tex:584–592, 689–714`) -/

private def orderIdxEquiv (m : ℕ) :
    { ij : ℕ × ℕ // ij.1 + ij.2 ≤ m } ≃
      ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
        (fun ij : ℕ × ℕ ↦ ij.1 + ij.2 ≤ m)) where
  toFun ij := ⟨ij.1, by
    have h := ij.2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, h⟩⟩
  invFun ij := ⟨ij.1, (Finset.mem_filter.mp ij.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma card_orderIndex (m : ℕ) [Fintype { ij : ℕ × ℕ // ij.1 + ij.2 ≤ m }] :
    Fintype.card { ij : ℕ × ℕ // ij.1 + ij.2 ≤ m } = (m + 1) * (m + 2) / 2 := by
  let p₀ : ℂ × ℂ := (0, 0)
  have h1 := DiffOp2.finrank_orderSubmodule p₀ m
  have h2 : Module.finrank (AnalyticGerm2 p₀) (DiffOp2.orderSubmodule p₀ m) =
      Fintype.card { ij : ℕ × ℕ // ij.1 + ij.2 ≤ m } := by
    rw [(DiffOp2.orderSubmoduleLinearEquiv p₀ m).finrank_eq,
      Module.finrank_fintype_fun_eq_card]
  omega

/-- **Repaired Lemma 2** (`main.tex:689–714`) at level `n`: when the base-point evaluation
`germEval p₀ (h₁(P₁) h₂(P₂) - h₁(P₂) h₂(P₁))` is nonzero, `N(n) = M(n)` for every `n ≥ 1`. -/
theorem baFiltrationSubmodule_eq_filtrationRank2Submodule {v₁ v₂ : Fin 2 → ℂ}
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hA : A ≠ 0) (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
    (hf_nz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0)
    (Λ c₁ c₂ : ℂ) (hf₁_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₁ c₁)
    (hf₂_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₂ c₂)
    (P₁ P₂ : Fin 4 → ℂ)
    (hP₁ : (P₁ 0 ≠ 0 ∨ P₁ 1 ≠ 0) ∧ (P₁ 2 ≠ 0 ∨ P₁ 3 ≠ 0))
    (hP₂ : (P₂ 0 ≠ 0 ∨ P₂ 1 ≠ 0) ∧ (P₂ 2 ≠ 0 ∨ P₂ 3 ≠ 0))
    (hfP₁ : MvPolynomial.eval P₁ f.1 = 0) (hfP₂ : MvPolynomial.eval P₂ f.1 = 0)
    (hf₁P₁ : MvPolynomial.eval P₁ f₁.1 = 0) (hf₁P₂ : MvPolynomial.eval P₂ f₁.1 = 0)
    (hf₂P₁ : MvPolynomial.eval P₁ f₂.1 ≠ 0) (hf₂P₂ : MvPolynomial.eval P₂ f₂.1 ≠ 0)
    (hInter : ∀ t : Fin 4 → ℂ, (t 0 ≠ 0 ∨ t 1 ≠ 0) → (t 2 ≠ 0 ∨ t 3 ≠ 0) →
      MvPolynomial.eval t f.1 = 0 → MvPolynomial.eval t f₁.1 = 0 →
      (t 0 * P₁ 1 = t 1 * P₁ 0 ∧ t 2 * P₁ 3 = t 3 * P₁ 2) ∨
        (t 0 * P₂ 1 = t 1 * P₂ 0 ∧ t 2 * P₂ 3 = t 3 * P₂ 2))
    (p₀ : ℂ × ℂ) (h₁ h₂ : Bihomogeneous (AnalyticGerm2 p₀) 1 1)
    (hh₁ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₁)
    (hh₂ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₂)
    (hdet_eval : germEval p₀
      (MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₂.1 -
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₂.1) ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    filtrationRank2Submodule p₀
        (mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₁) (mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₂) 1 n =
      baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n := by
  let ψ₁ := mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₁
  let ψ₂ := mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₂
  have hψ₁_mem : ψ₁ ∈ baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ 1 :=
    mem_baFiltrationSubmodule_iff.mpr ⟨h₁, hh₁, rfl⟩
  have hψ₂_mem : ψ₂ ∈ baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ 1 :=
    mem_baFiltrationSubmodule_iff.mpr ⟨h₂, hh₂, rfl⟩
  have hN_le_M : filtrationRank2Submodule p₀ ψ₁ ψ₂ 1 n ≤
      baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n := by
    intro φ hφ
    rw [mem_filtrationRank2Submodule_iff] at hφ
    rcases hφ with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    rw [DiffOp2.mem_orderSubmodule_iff] at hd₁ hd₂
    have hm₁ := baFiltrationSubmodule_mono hf1 p₀ (m := 1 + d₁.order) (n := n) (by omega)
      (diffOp2_smul_mem_baFiltrationSubmodule hf1 hf₁_eq4 hf₂_eq4 p₀ 1 d₁ hψ₁_mem)
    have hm₂ := baFiltrationSubmodule_mono hf1 p₀ (m := 1 + d₂.order) (n := n) (by omega)
      (diffOp2_smul_mem_baFiltrationSubmodule hf1 hf₁_eq4 hf₂_eq4 p₀ 1 d₂ hψ₂_mem)
    exact Submodule.add_mem _ hm₁ hm₂
  refine le_antisymm hN_le_M ?_
  let R := AnalyticGerm2 p₀
  let idx := { ij : ℕ × ℕ // ij.1 + ij.2 ≤ n - 1 }
  let _ : Fintype idx := Fintype.ofEquiv _ (orderIdxEquiv (n - 1)).symm
  let κ := idx ⊕ idx
  let ι := Fin n × Fin (n + 1)
  have hcard_eq : Fintype.card κ = Fintype.card ι := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_orderIndex]
    have h1 : n - 1 + 1 = n := by omega
    have h2 : n - 1 + 2 = n + 1 := by omega
    rw [h1, h2]
    obtain ⟨q, hq⟩ := (Nat.even_mul_succ_self n).two_dvd
    omega
  let eκ : κ ≃ ι := Fintype.equivOfCardEq hcard_eq
  let ordBox := (Finset.range (n - 1 + 1) ×ˢ Finset.range (n - 1 + 1)).filter
    (fun ab : ℕ × ℕ ↦ ab.1 + ab.2 ≤ n - 1)
  let mkOrdFun : (idx → R) → DiffOp2.orderSubmodule p₀ (n - 1) := fun w ↦
    ⟨∑ ab ∈ ordBox, DiffOp2.monomial p₀ ab.1 ab.2
      (if h : ab.1 + ab.2 ≤ n - 1 then w ⟨ab, h⟩ else 0), by
      refine Submodule.sum_mem (DiffOp2.orderSubmodule p₀ (n - 1)) (fun ab hab ↦ ?_)
      rw [DiffOp2.mem_orderSubmodule_iff]
      exact (DiffOp2.order_monomial_le p₀ ab.1 ab.2 _).trans (Finset.mem_filter.mp hab).2⟩
  have hmkOrd_coeff : ∀ (w : idx → R) (i j : ℕ),
      (mkOrdFun w).1.coeff i j = if h : i + j ≤ n - 1 then w ⟨(i, j), h⟩ else 0 := by
    intro w i j
    dsimp only [mkOrdFun]
    rw [DiffOp2.coeff_sum]
    by_cases hij : i + j ≤ n - 1
    · have hmem : (i, j) ∈ ordBox := by
        simp only [ordBox, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, hij⟩
      rw [dite_eq_left hij, Finset.sum_eq_single (i, j)]
      · simp [DiffOp2.coeff_monomial, hij]
      · intro xy _ hne
        rw [DiffOp2.coeff_monomial, ite_eq_right_iff]
        exact fun hxy ↦ absurd hxy hne
      · intro hnot; exact absurd hmem hnot
    · rw [dite_eq_right hij]
      refine Finset.sum_eq_zero fun xy hxy ↦ ?_
      rw [DiffOp2.coeff_monomial, ite_eq_right_iff]
      intro heq
      have hxy' := (Finset.mem_filter.mp hxy).2
      have hsum : xy.1 + xy.2 = i + j := congrArg (fun p : ℕ × ℕ ↦ p.1 + p.2) heq
      exact absurd (hsum ▸ hxy') hij
  let mkOrd : (idx → R) →ₗ[R] DiffOp2.orderSubmodule p₀ (n - 1) :=
    { toFun := mkOrdFun
      map_add' := fun w₁ w₂ ↦ Subtype.ext (DiffOp2.ext_coeff fun i j ↦ by
        simp only [Submodule.coe_add, DiffOp2.coeff_add, hmkOrd_coeff]
        split_ifs <;> simp)
      map_smul' := fun r w ↦ Subtype.ext (DiffOp2.ext_coeff fun i j ↦ by
        dsimp only [R]
        simp only [Submodule.coe_smul, DiffOp2.coeff_smul_germ, hmkOrd_coeff, RingHom.id_apply]
        split_ifs <;> simp [smul_eq_mul]) }
  let eM := baFiltrationLinearEquiv hp f f₁ f₂ hf0 A Λ c₁ c₂ p₀ hn
  let toPair : (ι → R) →ₗ[R]
      DiffOp2.orderSubmodule p₀ (n - 1) × DiffOp2.orderSubmodule p₀ (n - 1) :=
    { toFun := fun w ↦ (mkOrd (fun i ↦ w (eκ (Sum.inl i))),
        mkOrd (fun i ↦ w (eκ (Sum.inr i))))
      map_add' := fun w₁ w₂ ↦ Prod.ext (mkOrd.map_add _ _) (mkOrd.map_add _ _)
      map_smul' := fun r w ↦ Prod.ext (mkOrd.map_smul r _) (mkOrd.map_smul r _) }
  let inclMap : (ι → R) →ₗ[R] baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n :=
    { toFun := fun w ↦
        let p := toPair w
        ⟨p.1.1 • ψ₁ + p.2.1 • ψ₂,
          hN_le_M (mem_filtrationRank2Submodule_iff.mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩)⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext (by
        simp only [map_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
        abel)
      map_smul' := fun r w ↦ Subtype.ext (by
        simp only [map_smul, Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_add,
          smul_assoc, RingHom.id_apply]) }
  let T_R : (ι → R) →ₗ[R] (ι → R) := eM.toLinearMap.comp inclMap
  let A_mat : Matrix ι ι R := LinearMap.toMatrix' T_R
  let ev : R →+* ℂ := germEval p₀
  have hker_ev : ∀ v : ι → ℂ, (ev.mapMatrix A_mat).mulVec v = 0 → v = 0 := by
    intro v hv
    let w : ι → R := fun i ↦ algebraMap ℂ R (v i)
    let p := toPair w
    let d₁ := p.1.1
    let d₂ := p.2.1
    have hcoeff_range : ∀ (fC : idx → ℂ) (i j : ℕ),
        ∃ c : ℂ, (mkOrd (fun x ↦ algebraMap ℂ R (fC x))).1.coeff i j = algebraMap ℂ R c := by
      intro fC i j
      have h1 : (mkOrd (fun x ↦ algebraMap ℂ R (fC x))).1.coeff i j =
          if h : i + j ≤ n - 1 then algebraMap ℂ R (fC ⟨(i, j), h⟩) else 0 :=
        hmkOrd_coeff (fun x ↦ algebraMap ℂ R (fC x)) i j
      rw [h1]
      split_ifs with h
      · exact ⟨fC ⟨(i, j), h⟩, rfl⟩
      · exact ⟨0, (map_zero _).symm⟩
    have hd₁_range : ∀ i j, ∃ c : ℂ, d₁.coeff i j = algebraMap ℂ R c :=
      hcoeff_range fun i ↦ v (eκ (Sum.inl i))
    have hd₂_range : ∀ i j, ∃ c : ℂ, d₂.coeff i j = algebraMap ℂ R c :=
      hcoeff_range fun i ↦ v (eκ (Sum.inr i))
    have hTR_ev : ∀ i : ι, ev (T_R w i) = 0 := by
      intro i
      have hmul : T_R w = A_mat.mulVec w := (LinearMap.toMatrix'_mulVec T_R w).symm
      rw [hmul]
      change ev (∑ j : ι, A_mat i j * algebraMap ℂ R (v j)) = 0
      rw [map_sum]
      have hrow : (∑ j : ι, ev (A_mat i j * algebraMap ℂ R (v j))) =
          ((ev.mapMatrix A_mat).mulVec v) i := by
        simp only [ev, R, map_mul, germEval_algebraMap, RingHom.mapMatrix_apply, Matrix.map_apply,
          Matrix.mulVec, dotProduct]
      rw [hrow, hv, Pi.zero_apply]
    let xM : baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n := inclMap w
    let g : Bihomogeneous R n n := chooseBaNum xM
    have hg_spec := chooseBaNum_spec xM
    let T_GL : GL (Fin 2) ℂ := coordGL v₁ v₂ hp
    let g_std : Bihomogeneous R n n := coordMapBihomEquiv R T_GL n n g
    let c_std := bihomogeneousLinearEquiv R n n g_std
    have hc_lt : ∀ k : Fin n, ∀ l : Fin (n + 1), ev (c_std (k.castSucc, l)) = 0 := fun k l ↦ by
      simpa only [c_std, g_std, T_GL, g, xM, T_R, eM, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, baFiltrationLinearEquiv_apply] using hTR_ev (k, l)
    have hc_glue : ∀ l : Fin (n + 1),
        c_std (⟨n, Nat.lt_succ_self n⟩, l) =
          ((Λ * A ^ n) • expGerm p₀ (-c₁) (-c₂)) * c_std (l, 0) :=
      (satisfiesGluingId5Num_std_iff_coeff A Λ c₁ c₂ p₀ n g_std).mp
        ((satisfiesGluingId5Num_coordGL_iff hp A Λ c₁ c₂ p₀ n g).mp hg_spec.1)
    have hc_all : ∀ kl : Fin (n + 1) × Fin (n + 1), ev (c_std kl) = 0 := by
      rintro ⟨k, l⟩
      by_cases hk : k.1 < n
      · exact hc_lt ⟨k.1, hk⟩ l
      · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; have := k.2; omega)
        subst hkeq
        rw [hc_glue l, map_mul]
        by_cases hl : l.1 < n
        · have hl' : (⟨l.1, hl⟩ : Fin n).castSucc = l := Fin.ext rfl
          rw [← hl', hc_lt ⟨l.1, hl⟩ 0, mul_zero]
        · have hle : l = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; have := l.2; omega)
          subst hle
          have h0' : (⟨0, hn⟩ : Fin n).castSucc = 0 := Fin.ext rfl
          have h00 : c_std (0, 0) = c_std ((⟨0, hn⟩ : Fin n).castSucc, 0) :=
            congrArg (fun k ↦ c_std (k, 0)) h0'.symm
          rw [hc_glue 0, map_mul, h00, hc_lt ⟨0, hn⟩ 0, mul_zero, mul_zero]
    have hg_std_zero : MvPolynomial.map ev g_std.1 = 0 := by
      have hsum : g_std.1 = ((bihomogeneousLinearEquiv R n n).symm c_std).1 :=
        congrArg Subtype.val ((bihomogeneousLinearEquiv R n n).symm_apply_apply g_std).symm
      rw [hsum, bihomogeneousLinearEquiv_symm_coe, map_sum]
      refine Finset.sum_eq_zero fun kl _ ↦ ?_
      rw [MvPolynomial.map_monomial, hc_all kl, MvPolynomial.monomial_zero]
    have hg_zero : MvPolynomial.map ev g.1 = 0 := by
      have hinv : g = (coordMapBihomEquiv R T_GL n n).symm g_std :=
        ((coordMapBihomEquiv R T_GL n n).symm_apply_apply g).symm
      rw [hinv, coordMapBihomEquiv_symm_apply, coordMapBihom_coe]
      have hmap_coord : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (P : MvPolynomial (Fin 4) R),
          MvPolynomial.map ev (coordMapAlgHom R M P) =
            coordMapAlgHom ℂ M (MvPolynomial.map ev P) := by
        intro M P
        induction P using MvPolynomial.induction_on with
        | C r => simp
        | add a b ha hb => simp [ha, hb]
        | mul_X a i ha =>
          simp only [map_mul, MvPolynomial.map_X, ha]
          congr 1
          fin_cases i <;> simp [coordMapAlgHom_X, ev, R]
      rw [hmap_coord, hg_std_zero, map_zero]
    have hd12_zero : d₁ = 0 ∧ d₂ = 0 := by
      by_contra hne
      let r' := max d₁.order d₂.order
      obtain ⟨Q₁, hQ₁⟩ := diffOp2_smul_mkBA_topSymbol p₀ hf0 d₁ (le_max_left _ _) h₁
      obtain ⟨Q₂, hQ₂⟩ := diffOp2_smul_mkBA_topSymbol p₀ hf0 d₂ (le_max_right _ _) h₂
      have heq_ba : mkBA (f₁ := f₁) (f₂ := f₂) hf0 n g =
          mkBA (f₁ := f₁) (f₂ := f₂) hf0 (1 + r')
            (bihomCast (by omega) (by omega)
                (h₁.mul (topSymbol p₀ f₁ f₂ r' d₁) + h₂.mul (topSymbol p₀ f₁ f₂ r' d₂)) +
              (bihomOfComplex p₀ f).mul (Q₁ + Q₂)) := by
        rw [hg_spec.2]
        change d₁ • ψ₁ + d₂ • ψ₂ = _
        rw [hQ₁, hQ₂, mkBA_add]
        congr 1
        apply Subtype.ext
        simp only [Submodule.coe_add, bihomCast_coe, Bihomogeneous.mul_coe]
        ring
      rw [mkBA_eq_mkBA_iff] at heq_ba
      have heq_ev := congrArg (MvPolynomial.map ev) heq_ba
      rw [map_mul, map_mul, map_pow, map_pow, hg_zero, zero_mul] at heq_ev
      have hf_ev : MvPolynomial.map ev (bihomOfComplex p₀ f).1 = f.1 := by
        rw [bihomOfComplex_coe, MvPolynomial.map_map]
        have hid : ev.comp (algebraMap ℂ R) = RingHom.id ℂ := by
          ext c; simp [ev, R]
        rw [hid, MvPolynomial.map_id]
      rw [hf_ev] at heq_ev
      have hnum_ev0 : MvPolynomial.map ev
          ((bihomCast (by omega) (by omega)
              (h₁.mul (topSymbol p₀ f₁ f₂ r' d₁) + h₂.mul (topSymbol p₀ f₁ f₂ r' d₂)) +
            (bihomOfComplex p₀ f).mul (Q₁ + Q₂)).1) = 0 :=
        (mul_eq_zero.mp heq_ev.symm).resolve_right (pow_ne_zero n hf0)
      let h₁C : Bihomogeneous ℂ 1 1 := ⟨MvPolynomial.map ev h₁.1, by
        rw [mem_bihomogeneousSubmodule_iff, isBihomogeneous_def]
        intro m hm
        exact (isBihomogeneous_def 1 1 h₁.1).mp (mem_bihomogeneousSubmodule_iff.mp h₁.2)
          m (MvPolynomial.support_map_subset _ _ hm)⟩
      let h₂C : Bihomogeneous ℂ 1 1 := ⟨MvPolynomial.map ev h₂.1, by
        rw [mem_bihomogeneousSubmodule_iff, isBihomogeneous_def]
        intro m hm
        exact (isBihomogeneous_def 1 1 h₂.1).mp (mem_bihomogeneousSubmodule_iff.mp h₂.2)
          m (MvPolynomial.support_map_subset _ _ hm)⟩
      have hev_f₁ : MvPolynomial.map ev (bihomOfComplex p₀ f₁).1 = f₁.1 := by
        rw [bihomOfComplex_coe, MvPolynomial.map_map]
        have hid : ev.comp (algebraMap ℂ R) = RingHom.id ℂ := by ext c; simp [ev, R]
        rw [hid, MvPolynomial.map_id]
      have hev_f₂ : MvPolynomial.map ev (bihomOfComplex p₀ f₂).1 = f₂.1 := by
        rw [bihomOfComplex_coe, MvPolynomial.map_map]
        have hid : ev.comp (algebraMap ℂ R) = RingHom.id ℂ := by ext c; simp [ev, R]
        rw [hid, MvPolynomial.map_id]
      have hdvd_C : MvPolynomial.map (algebraMap ℂ ℂ) f.1 ∣
          h₁C.1 * (∑ s ∈ Finset.range (r' + 1), ev (d₁.coeff s (r' - s)) •
            (MvPolynomial.map (algebraMap ℂ ℂ) f₁.1 ^ s *
              MvPolynomial.map (algebraMap ℂ ℂ) f₂.1 ^ (r' - s))) +
          h₂C.1 * (∑ s ∈ Finset.range (r' + 1), ev (d₂.coeff s (r' - s)) •
            (MvPolynomial.map (algebraMap ℂ ℂ) f₁.1 ^ s *
              MvPolynomial.map (algebraMap ℂ ℂ) f₂.1 ^ (r' - s))) := by
        refine ⟨-(MvPolynomial.map ev Q₁.1 + MvPolynomial.map ev Q₂.1), ?_⟩
        simp only [Algebra.algebraMap_self, MvPolynomial.map_id, MvPolynomial.smul_eq_C_mul]
        simp only [Submodule.coe_add, bihomCast_coe, Bihomogeneous.mul_coe, topSymbol_coe,
          map_add, map_mul, map_sum, MvPolynomial.smul_eq_C_mul, MvPolynomial.map_C,
          map_pow, hf_ev, hev_f₁, hev_f₂] at hnum_ev0
        dsimp only [h₁C, h₂C]
        linear_combination hnum_ev0
      have hdet_C : MvPolynomial.eval (fun i ↦ algebraMap ℂ ℂ (P₁ i)) h₁C.1 *
          MvPolynomial.eval (fun i ↦ algebraMap ℂ ℂ (P₂ i)) h₂C.1 -
        MvPolynomial.eval (fun i ↦ algebraMap ℂ ℂ (P₂ i)) h₁C.1 *
          MvPolynomial.eval (fun i ↦ algebraMap ℂ ℂ (P₁ i)) h₂C.1 ≠ 0 := by
        have hev_Pt : ∀ (H : MvPolynomial (Fin 4) R) (P : Fin 4 → ℂ),
            MvPolynomial.eval P (MvPolynomial.map ev H) =
              ev (MvPolynomial.eval (fun i ↦ algebraMap ℂ R (P i)) H) := by
          intro H P
          induction H using MvPolynomial.induction_on with
          | C a => simp
          | add a b ha hb => simp [ha, hb]
          | mul_X a i ha => simp [ha, ev, R]
        simpa [h₁C, h₂C, hev_Pt] using hdet_eval
      have hcoeff0 := coeff_topSymbol_eq_zero_of_dvd hp hA hf1 hf_nz P₁ P₂ hP₁ hP₂ hfP₁ hfP₂
        hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter Function.injective_id h₁C h₂C hdet_C r'
        (fun s ↦ ev (d₁.coeff s (r' - s))) (fun s ↦ ev (d₂.coeff s (r' - s))) hdvd_C
      have hev_inj : ∀ D : DiffOp2 p₀,
          (∀ i j, ∃ c : ℂ, D.coeff i j = algebraMap ℂ R c) →
          ∀ i j, ev (D.coeff i j) = 0 → D.coeff i j = 0 := by
        intro D hDr i j h0
        obtain ⟨c, hc⟩ := hDr i j
        rw [hc, germEval_algebraMap] at h0
        rw [hc, h0, map_zero]
      have hord_cases : (d₁.order = r' ∧ d₁ ≠ 0) ∨ (d₂.order = r' ∧ d₂ ≠ 0) := by
        by_cases h1 : d₁ = 0
        · right; refine ⟨?_, fun h2 ↦ hne ⟨h1, h2⟩⟩
          dsimp only [r']; rw [h1, DiffOp2.order_zero, max_eq_right (Nat.zero_le _)]
        · by_cases hle : d₂.order ≤ d₁.order
          · left; exact ⟨(max_eq_left hle).symm, h1⟩
          · right; exact ⟨(max_eq_right (le_of_not_ge hle)).symm, fun h2 ↦ by
              rw [h2, DiffOp2.order_zero] at hle; exact hle (Nat.zero_le _)⟩
      rcases hord_cases with ⟨hord, hd0⟩ | ⟨hord, hd0⟩
      · have hsupp : d₁.coeffs.support.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty, ne_eq, Finsupp.support_eq_empty]
          exact fun h0 ↦ hd0 (DiffOp2.ext h0)
        obtain ⟨⟨i, j⟩, hij, hmax⟩ := Finset.exists_mem_eq_sup d₁.coeffs.support hsupp
          (fun ab : ℕ × ℕ ↦ ab.1 + ab.2)
        have hij_eq : i + j = r' := by rw [← hord, DiffOp2.order_def]; exact hmax.symm
        have hc0 : d₁.coeff i (r' - i) ≠ 0 := by
          rw [show r' - i = j by omega, DiffOp2.coeff_def]
          exact Finsupp.mem_support_iff.mp hij
        exact hc0 (hev_inj d₁ hd₁_range i (r' - i) (hcoeff0 i (by omega)).1)
      · have hsupp : d₂.coeffs.support.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty, ne_eq, Finsupp.support_eq_empty]
          exact fun h0 ↦ hd0 (DiffOp2.ext h0)
        obtain ⟨⟨i, j⟩, hij, hmax⟩ := Finset.exists_mem_eq_sup d₂.coeffs.support hsupp
          (fun ab : ℕ × ℕ ↦ ab.1 + ab.2)
        have hij_eq : i + j = r' := by rw [← hord, DiffOp2.order_def]; exact hmax.symm
        have hc0 : d₂.coeff i (r' - i) ≠ 0 := by
          rw [show r' - i = j by omega, DiffOp2.coeff_def]
          exact Finsupp.mem_support_iff.mp hij
        exact hc0 (hev_inj d₂ hd₂_range i (r' - i) (hcoeff0 i (by omega)).2)
    have hw_eq : ∀ k : κ, w (eκ k) = 0 := by
      rintro (i | i)
      · have hc := hmkOrd_coeff (fun x ↦ w (eκ (Sum.inl x))) i.1.1 i.1.2
        change d₁.coeff i.1.1 i.1.2 = _ at hc
        rw [hd12_zero.1, DiffOp2.coeff_zero, dite_eq_left i.2] at hc
        exact hc.symm
      · have hc := hmkOrd_coeff (fun x ↦ w (eκ (Sum.inr x))) i.1.1 i.1.2
        change d₂.coeff i.1.1 i.1.2 = _ at hc
        rw [hd12_zero.2, DiffOp2.coeff_zero, dite_eq_left i.2] at hc
        exact hc.symm
    ext j
    have hj := hw_eq (eκ.symm j)
    rw [Equiv.apply_symm_apply] at hj
    exact algebraMap_analyticGerm2_injective p₀ (by simpa [w] using hj)
  have hdet_ev_nz : (ev.mapMatrix A_mat).det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv0 (hker_ev v hmul)
  have hdet_unit : IsUnit A_mat.det := by
    rw [isUnit_germ_iff]
    change ev A_mat.det ≠ 0
    rw [RingHom.map_det]
    exact hdet_ev_nz
  let B_mat : Matrix ι ι R := ((hdet_unit.unit⁻¹ : Rˣ) : R) • A_mat.adjugate
  have hAB : A_mat * B_mat = 1 := by
    dsimp only [B_mat]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
      IsUnit.val_inv_mul hdet_unit, one_smul]
  intro y hy
  let w := B_mat.mulVec (eM ⟨y, hy⟩)
  have hTRw : T_R w = eM ⟨y, hy⟩ := by
    rw [← LinearMap.toMatrix'_mulVec T_R w]
    change A_mat.mulVec (B_mat.mulVec (eM ⟨y, hy⟩)) = eM ⟨y, hy⟩
    rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  have hincl : inclMap w = ⟨y, hy⟩ := eM.injective hTRw
  have heq_y : (inclMap w).1 = y := congrArg Subtype.val hincl
  rw [← heq_y]
  exact mem_filtrationRank2Submodule_iff.mpr
    ⟨(toPair w).1.1, (toPair w).1.2, (toPair w).2.1, (toPair w).2.2, rfl⟩

/-- **Repaired Lemma 2** (`main.tex:689–714`): when `germEval p₀ det ≠ 0`, the Baker–Akhiezer
module `M` equals the `DiffOp2 p₀`-span `N` of `ψ₁, ψ₂`. -/
theorem baModule_eq_span {v₁ v₂ : Fin 2 → ℂ}
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hA : A ≠ 0) (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
    (hf_nz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0)
    (Λ c₁ c₂ : ℂ) (hf₁_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₁ c₁)
    (hf₂_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₂ c₂)
    (P₁ P₂ : Fin 4 → ℂ)
    (hP₁ : (P₁ 0 ≠ 0 ∨ P₁ 1 ≠ 0) ∧ (P₁ 2 ≠ 0 ∨ P₁ 3 ≠ 0))
    (hP₂ : (P₂ 0 ≠ 0 ∨ P₂ 1 ≠ 0) ∧ (P₂ 2 ≠ 0 ∨ P₂ 3 ≠ 0))
    (hfP₁ : MvPolynomial.eval P₁ f.1 = 0) (hfP₂ : MvPolynomial.eval P₂ f.1 = 0)
    (hf₁P₁ : MvPolynomial.eval P₁ f₁.1 = 0) (hf₁P₂ : MvPolynomial.eval P₂ f₁.1 = 0)
    (hf₂P₁ : MvPolynomial.eval P₁ f₂.1 ≠ 0) (hf₂P₂ : MvPolynomial.eval P₂ f₂.1 ≠ 0)
    (hInter : ∀ t : Fin 4 → ℂ, (t 0 ≠ 0 ∨ t 1 ≠ 0) → (t 2 ≠ 0 ∨ t 3 ≠ 0) →
      MvPolynomial.eval t f.1 = 0 → MvPolynomial.eval t f₁.1 = 0 →
      (t 0 * P₁ 1 = t 1 * P₁ 0 ∧ t 2 * P₁ 3 = t 3 * P₁ 2) ∨
        (t 0 * P₂ 1 = t 1 * P₂ 0 ∧ t 2 * P₂ 3 = t 3 * P₂ 2))
    (p₀ : ℂ × ℂ) (h₁ h₂ : Bihomogeneous (AnalyticGerm2 p₀) 1 1)
    (hh₁ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₁)
    (hh₂ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₂)
    (hdet_eval : germEval p₀
      (MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₂.1 -
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₂.1) ≠ 0) :
    baModule v₁ v₂ f f₁ f₂ hf1 hf0 Λ c₁ c₂ hf₁_eq4 hf₂_eq4 p₀ =
      Submodule.span (DiffOp2 p₀)
        {mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₁, mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₂} := by
  let ψ₁ := mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₁
  let ψ₂ := mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₂
  have hψ₁ : ψ₁ ∈ baModule v₁ v₂ f f₁ f₂ hf1 hf0 Λ c₁ c₂ hf₁_eq4 hf₂_eq4 p₀ :=
    mem_baModule_iff.mpr ⟨1, le_rfl, mem_baFiltrationSubmodule_iff.mpr ⟨h₁, hh₁, rfl⟩⟩
  have hψ₂ : ψ₂ ∈ baModule v₁ v₂ f f₁ f₂ hf1 hf0 Λ c₁ c₂ hf₁_eq4 hf₂_eq4 p₀ :=
    mem_baModule_iff.mpr ⟨1, le_rfl, mem_baFiltrationSubmodule_iff.mpr ⟨h₂, hh₂, rfl⟩⟩
  refine le_antisymm ?_
    (Submodule.span_le.mpr (Set.insert_subset hψ₁ (Set.singleton_subset_iff.mpr hψ₂)))
  intro φ hφ
  obtain ⟨n, hn, hφn⟩ := mem_baModule_iff.mp hφ
  have hN := baFiltrationSubmodule_eq_filtrationRank2Submodule hp hA hf1 hf0 hf_nz Λ c₁ c₂
    hf₁_eq4 hf₂_eq4 P₁ P₂ hP₁ hP₂ hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter p₀ h₁ h₂
    hh₁ hh₂ hdet_eval hn
  rw [← hN, mem_filtrationRank2Submodule_iff] at hφn
  rcases hφn with ⟨d₁, _, d₂, _, rfl⟩
  exact Submodule.add_mem _
    (Submodule.smul_mem _ d₁ (Submodule.subset_span (Or.inl rfl)))
    (Submodule.smul_mem _ d₂ (Submodule.subset_span (Or.inr rfl)))

/-- **Repaired Theorem 2** (`main.tex:584–592`): assuming `germEval p₀ det ≠ 0`, every `φ ∈ M`
admits unique `d₁, d₂ ∈ DiffOp2 p₀` such that `d₁ • ψ₁ + d₂ • ψ₂ = φ`. -/
theorem unique_diffOp2_rep_of_mem_baModule {v₁ v₂ : Fin 2 → ℂ}
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hA : A ≠ 0) (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
    (hf_nz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0)
    (Λ c₁ c₂ : ℂ) (hf₁_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₁ c₁)
    (hf₂_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₂ c₂)
    (P₁ P₂ : Fin 4 → ℂ)
    (hP₁ : (P₁ 0 ≠ 0 ∨ P₁ 1 ≠ 0) ∧ (P₁ 2 ≠ 0 ∨ P₁ 3 ≠ 0))
    (hP₂ : (P₂ 0 ≠ 0 ∨ P₂ 1 ≠ 0) ∧ (P₂ 2 ≠ 0 ∨ P₂ 3 ≠ 0))
    (hfP₁ : MvPolynomial.eval P₁ f.1 = 0) (hfP₂ : MvPolynomial.eval P₂ f.1 = 0)
    (hf₁P₁ : MvPolynomial.eval P₁ f₁.1 = 0) (hf₁P₂ : MvPolynomial.eval P₂ f₁.1 = 0)
    (hf₂P₁ : MvPolynomial.eval P₁ f₂.1 ≠ 0) (hf₂P₂ : MvPolynomial.eval P₂ f₂.1 ≠ 0)
    (hInter : ∀ t : Fin 4 → ℂ, (t 0 ≠ 0 ∨ t 1 ≠ 0) → (t 2 ≠ 0 ∨ t 3 ≠ 0) →
      MvPolynomial.eval t f.1 = 0 → MvPolynomial.eval t f₁.1 = 0 →
      (t 0 * P₁ 1 = t 1 * P₁ 0 ∧ t 2 * P₁ 3 = t 3 * P₁ 2) ∨
        (t 0 * P₂ 1 = t 1 * P₂ 0 ∧ t 2 * P₂ 3 = t 3 * P₂ 2))
    (p₀ : ℂ × ℂ) (h₁ h₂ : Bihomogeneous (AnalyticGerm2 p₀) 1 1)
    (hh₁ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₁)
    (hh₂ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₂)
    (hdet_eval : germEval p₀
      (MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₂.1 -
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₂.1) ≠ 0)
    {φ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0}
    (hφ : φ ∈ baModule v₁ v₂ f f₁ f₂ hf1 hf0 Λ c₁ c₂ hf₁_eq4 hf₂_eq4 p₀) :
    ∃! d : DiffOp2 p₀ × DiffOp2 p₀,
      d.1 • mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₁ +
        d.2 • mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₂ = φ := by
  let ψ₁ := mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₁
  let ψ₂ := mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₂
  have hdet : MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₁.1 *
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₂.1 -
    MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₁.1 *
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₂.1 ≠ 0 := by
    intro h0
    apply hdet_eval
    rw [h0, map_zero]
  have hli := linearIndependent_baBasis hp hA hf1 hf0 hf_nz P₁ P₂ hP₁ hP₂ hfP₁ hfP₂
    hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter p₀ h₁ h₂ hdet
  obtain ⟨n, hn, hφn⟩ := mem_baModule_iff.mp hφ
  have hN := baFiltrationSubmodule_eq_filtrationRank2Submodule hp hA hf1 hf0 hf_nz Λ c₁ c₂
    hf₁_eq4 hf₂_eq4 P₁ P₂ hP₁ hP₂ hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter p₀ h₁ h₂
    hh₁ hh₂ hdet_eval hn
  rw [← hN, mem_filtrationRank2Submodule_iff] at hφn
  rcases hφn with ⟨d₁, _, d₂, _, hsum⟩
  refine ⟨(d₁, d₂), hsum, ?_⟩
  rintro ⟨e₁, e₂⟩ he
  have hdiff : (e₁ - d₁) • ψ₁ + (e₂ - d₂) • ψ₂ = 0 := by
    calc (e₁ - d₁) • ψ₁ + (e₂ - d₂) • ψ₂
        = (e₁ • ψ₁ + e₂ • ψ₂) - (d₁ • ψ₁ + d₂ • ψ₂) := by
          rw [sub_smul, sub_smul]; abel
      _ = φ - φ := by rw [he, hsum]
      _ = 0 := sub_self φ
  have h0 := (Fintype.linearIndependent_iff.mp hli) ![e₁ - d₁, e₂ - d₂] (by
    simpa [Fin.sum_univ_two, ψ₁, ψ₂] using hdiff)
  exact Prod.ext (sub_eq_zero.mp (h0 0)) (sub_eq_zero.mp (h0 1))

end

end Papers.arxiv_0804_0117
