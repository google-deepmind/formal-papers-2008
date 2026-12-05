module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Mironov, "On a Commutative Ring of
   Two Variable Differential Operators with Matrix Coefficients", arXiv:0804.0117 (v1),
   https://arxiv.org/abs/0804.0117. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0804_0117.BakerAkhiezerModule

import Mathlib.Tactic.Ring
import Papers.arxiv_0804_0117.GammaDivisibility

/-!
# Rank of the Baker–Akhiezer Filtration $M(n)$

This module establishes the coordinate-normalized characterization of the glued numerator boundary
condition `(5')` (`main.tex:529–530`) and the exact rank formula for the `AnalyticGerm2 p₀`-module
$M(n)$ from Section 2.2 (`main.tex:517–537`) of A. E. Mironov, *On a Commutative Ring of Two
Variable Differential Operators with Matrix Coefficients* (`arXiv:0804.0117v1`):

* `bihomCast`, `bihomogeneousLinearEquiv_symm_coe`, `satisfiesGluingId5Num_coordGL_iff`, and
  `satisfiesGluingId5Num_std_iff_coeff`;
* `baFiltrationLinearEquiv : M(n) ≃ₗ[AnalyticGerm2 p₀] (Fin n × Fin (n + 1) → AnalyticGerm2 p₀)`
  together with freeness, finite generation, `finrank_baFiltrationSubmodule` ($n(n+1)$), and
  matching with formula `(3)` at $m_0 = 1$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_0804_0117

noncomputable section

/-- Cast a bihomogeneous polynomial along equalities of its left and right bidegrees. -/
def bihomCast {R : Type*} [CommSemiring R] {d₁ d₂ e₁ e₂ : ℕ}
    (h₁ : d₁ = e₁) (h₂ : d₂ = e₂) (g : Bihomogeneous R d₁ d₂) : Bihomogeneous R e₁ e₂ :=
  ⟨g.1, h₁ ▸ h₂ ▸ g.2⟩

@[simp]
theorem bihomCast_coe {R : Type*} [CommSemiring R] {d₁ d₂ e₁ e₂ : ℕ}
    (h₁ : d₁ = e₁) (h₂ : d₂ = e₂) (g : Bihomogeneous R d₁ d₂) :
    (bihomCast h₁ h₂ g).1 = g.1 :=
  (rfl)

/-- Explicit polynomial expansion of `(bihomogeneousLinearEquiv R n n).symm c`. -/
theorem bihomogeneousLinearEquiv_symm_coe {R : Type*} [CommRing R] (n : ℕ)
    (c : Fin (n + 1) × Fin (n + 1) → R) :
    ((bihomogeneousLinearEquiv R n n).symm c).1 =
      ∑ kl : Fin (n + 1) × Fin (n + 1),
        MvPolynomial.monomial (bihomExp n n kl.1 kl.2) (c kl) := by
  let P₀ : MvPolynomial (Fin 4) R :=
    ∑ kl : Fin (n + 1) × Fin (n + 1), MvPolynomial.monomial (bihomExp n n kl.1 kl.2) (c kl)
  have hP₀ : IsBihomogeneous n n P₀ := by
    rw [← mem_bihomogeneousSubmodule_iff]
    refine Submodule.sum_mem _ fun kl _ ↦ ?_
    rw [mem_bihomogeneousSubmodule_iff, isBihomogeneous_def]
    intro m hm
    have hmeq : m = bihomExp n n kl.1 kl.2 := by
      have hsub := MvPolynomial.support_monomial_subset hm
      exact Finset.mem_singleton.mp hsub
    rw [hmeq]
    exact (bihomExp_mem_iff (bihomExp n n kl.1 kl.2)).mpr ⟨kl, rfl⟩
  let G : Bihomogeneous R n n := ⟨P₀, mem_bihomogeneousSubmodule_iff.mpr hP₀⟩
  have hG : bihomogeneousLinearEquiv R n n G = c := by
    ext kl
    rw [bihomogeneousLinearEquiv_apply]
    change P₀.coeff (bihomExp n n kl.1 kl.2) = c kl
    dsimp only [P₀]
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, (bihomExp_injective n n).eq_iff,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hEq : (bihomogeneousLinearEquiv R n n).symm c = G :=
    (bihomogeneousLinearEquiv R n n).injective (by rw [LinearEquiv.apply_symm_apply, hG])
  exact congrArg Subtype.val hEq

private lemma eval_coordGL_pullback_germ {v₁ v₂ : Fin 2 → ℂ}
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) (t₁ t₂ : ℂ) :
    ∃ s₁ s₂ : ℂ, v₁ 0 * s₁ + v₂ 0 * s₂ = t₁ ∧ v₁ 1 * s₁ + v₂ 1 * s₂ = t₂ := by
  let T : GL (Fin 2) ℂ := coordGL v₁ v₂ hp
  let M : Matrix (Fin 2) (Fin 2) ℂ := (T : Matrix (Fin 2) (Fin 2) ℂ)
  let Minv : Matrix (Fin 2) (Fin 2) ℂ := ((T⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
  let s : Fin 2 → ℂ := Matrix.mulVec Minv ![t₁, t₂]
  have hMul : Matrix.mulVec M s = ![t₁, t₂] := by
    change Matrix.mulVec M (Matrix.mulVec Minv ![t₁, t₂]) = ![t₁, t₂]
    rw [Matrix.mulVec_mulVec]
    have hMM : M * Minv = 1 := by simp [M, Minv]
    rw [hMM, Matrix.one_mulVec]
  refine ⟨s 0, s 1, ?_, ?_⟩
  · have h0 := congrFun hMul 0
    simpa [M, T, Matrix.mulVec, dotProduct, Fin.sum_univ_two, coordGL_apply] using h0
  · have h1 := congrFun hMul 1
    simpa [M, T, Matrix.mulVec, dotProduct, Fin.sum_univ_two, coordGL_apply] using h1

/-- Reduction of the numerator gluing condition `(5')` to standard `(stdVec1, stdVec2)`
coordinates via `coordGL`. -/
theorem satisfiesGluingId5Num_coordGL_iff {v₁ v₂ : Fin 2 → ℂ}
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) (A Λ c₁ c₂ : ℂ) (p₀ : ℂ × ℂ) (n : ℕ)
    (g : Bihomogeneous (AnalyticGerm2 p₀) n n) :
    SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ n g ↔
      SatisfiesGluingId5Num stdVec1 stdVec2 A Λ c₁ c₂ p₀ n
        (coordMapBihomEquiv (AnalyticGerm2 p₀) (coordGL v₁ v₂ hp) n n g) := by
  rw [satisfiesGluingId5Num_def, satisfiesGluingId5Num_def]
  have hev1 : ∀ s₁ s₂ : ℂ,
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![1, 0, s₁, s₂] i))
          (coordMapBihomEquiv (AnalyticGerm2 p₀) (coordGL v₁ v₂ hp) n n g).1 =
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀)
            (![v₁ 0, v₁ 1, v₁ 0 * s₁ + v₂ 0 * s₂, v₁ 1 * s₁ + v₂ 1 * s₂] i)) g.1 := by
    intro s₁ s₂
    have hvec : (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![1, 0, s₁, s₂] i)) =
        ![algebraMap ℂ (AnalyticGerm2 p₀) 1, algebraMap ℂ (AnalyticGerm2 p₀) 0,
          algebraMap ℂ (AnalyticGerm2 p₀) s₁, algebraMap ℂ (AnalyticGerm2 p₀) s₂] := by
      ext i; fin_cases i <;> rfl
    rw [coordMapBihomEquiv_apply, coordMapBihom_coe, hvec, eval_coordMapAlgHom]
    have harg : ![
        algebraMap ℂ (AnalyticGerm2 p₀) ((coordGL v₁ v₂ hp : Matrix (Fin 2) (Fin 2) ℂ) 0 0) *
          algebraMap ℂ (AnalyticGerm2 p₀) 1 +
        algebraMap ℂ (AnalyticGerm2 p₀) ((coordGL v₁ v₂ hp : Matrix (Fin 2) (Fin 2) ℂ) 0 1) *
          algebraMap ℂ (AnalyticGerm2 p₀) 0,
        algebraMap ℂ (AnalyticGerm2 p₀) ((coordGL v₁ v₂ hp : Matrix (Fin 2) (Fin 2) ℂ) 1 0) *
          algebraMap ℂ (AnalyticGerm2 p₀) 1 +
        algebraMap ℂ (AnalyticGerm2 p₀) ((coordGL v₁ v₂ hp : Matrix (Fin 2) (Fin 2) ℂ) 1 1) *
          algebraMap ℂ (AnalyticGerm2 p₀) 0,
        algebraMap ℂ (AnalyticGerm2 p₀) ((coordGL v₁ v₂ hp : Matrix (Fin 2) (Fin 2) ℂ) 0 0) *
          algebraMap ℂ (AnalyticGerm2 p₀) s₁ +
        algebraMap ℂ (AnalyticGerm2 p₀) ((coordGL v₁ v₂ hp : Matrix (Fin 2) (Fin 2) ℂ) 0 1) *
          algebraMap ℂ (AnalyticGerm2 p₀) s₂,
        algebraMap ℂ (AnalyticGerm2 p₀) ((coordGL v₁ v₂ hp : Matrix (Fin 2) (Fin 2) ℂ) 1 0) *
          algebraMap ℂ (AnalyticGerm2 p₀) s₁ +
        algebraMap ℂ (AnalyticGerm2 p₀) ((coordGL v₁ v₂ hp : Matrix (Fin 2) (Fin 2) ℂ) 1 1) *
          algebraMap ℂ (AnalyticGerm2 p₀) s₂] =
        fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀)
          (![v₁ 0, v₁ 1, v₁ 0 * s₁ + v₂ 0 * s₂, v₁ 1 * s₁ + v₂ 1 * s₂] i) := by
      ext i; fin_cases i <;> simp [coordGL_apply]
    rw [harg]
  have hev2 : ∀ s₁ s₂ : ℂ,
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![s₁, s₂, 0, 1] i))
          (coordMapBihomEquiv (AnalyticGerm2 p₀) (coordGL v₁ v₂ hp) n n g).1 =
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀)
            (![v₁ 0 * s₁ + v₂ 0 * s₂, v₁ 1 * s₁ + v₂ 1 * s₂, v₂ 0, v₂ 1] i)) g.1 := by
    intro s₁ s₂
    have hvec : (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![s₁, s₂, 0, 1] i)) =
        ![algebraMap ℂ (AnalyticGerm2 p₀) s₁, algebraMap ℂ (AnalyticGerm2 p₀) s₂,
          algebraMap ℂ (AnalyticGerm2 p₀) 0, algebraMap ℂ (AnalyticGerm2 p₀) 1] := by
      ext i; fin_cases i <;> rfl
    rw [coordMapBihomEquiv_apply, coordMapBihom_coe, hvec, eval_coordMapAlgHom]
    have harg : ![
        algebraMap ℂ (AnalyticGerm2 p₀) ((coordGL v₁ v₂ hp : Matrix (Fin 2) (Fin 2) ℂ) 0 0) *
          algebraMap ℂ (AnalyticGerm2 p₀) s₁ +
        algebraMap ℂ (AnalyticGerm2 p₀) ((coordGL v₁ v₂ hp : Matrix (Fin 2) (Fin 2) ℂ) 0 1) *
          algebraMap ℂ (AnalyticGerm2 p₀) s₂,
        algebraMap ℂ (AnalyticGerm2 p₀) ((coordGL v₁ v₂ hp : Matrix (Fin 2) (Fin 2) ℂ) 1 0) *
          algebraMap ℂ (AnalyticGerm2 p₀) s₁ +
        algebraMap ℂ (AnalyticGerm2 p₀) ((coordGL v₁ v₂ hp : Matrix (Fin 2) (Fin 2) ℂ) 1 1) *
          algebraMap ℂ (AnalyticGerm2 p₀) s₂,
        algebraMap ℂ (AnalyticGerm2 p₀) ((coordGL v₁ v₂ hp : Matrix (Fin 2) (Fin 2) ℂ) 0 0) *
          algebraMap ℂ (AnalyticGerm2 p₀) 0 +
        algebraMap ℂ (AnalyticGerm2 p₀) ((coordGL v₁ v₂ hp : Matrix (Fin 2) (Fin 2) ℂ) 0 1) *
          algebraMap ℂ (AnalyticGerm2 p₀) 1,
        algebraMap ℂ (AnalyticGerm2 p₀) ((coordGL v₁ v₂ hp : Matrix (Fin 2) (Fin 2) ℂ) 1 0) *
          algebraMap ℂ (AnalyticGerm2 p₀) 0 +
        algebraMap ℂ (AnalyticGerm2 p₀) ((coordGL v₁ v₂ hp : Matrix (Fin 2) (Fin 2) ℂ) 1 1) *
          algebraMap ℂ (AnalyticGerm2 p₀) 1] =
        fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀)
          (![v₁ 0 * s₁ + v₂ 0 * s₂, v₁ 1 * s₁ + v₂ 1 * s₂, v₂ 0, v₂ 1] i) := by
      ext i; fin_cases i <;> simp [coordGL_apply]
    rw [harg]
  constructor
  · intro h s₁ s₂
    simpa only [stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero, stdVec2_apply_one,
      hev1 s₁ s₂, hev2 s₁ s₂] using h (v₁ 0 * s₁ + v₂ 0 * s₂) (v₁ 1 * s₁ + v₂ 1 * s₂)
  · intro h t₁ t₂
    obtain ⟨s₁, s₂, hs0, hs1⟩ := eval_coordGL_pullback_germ hp t₁ t₂
    have hs := h s₁ s₂
    simp only [stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero, stdVec2_apply_one,
      hev1 s₁ s₂, hev2 s₁ s₂, hs0, hs1] at hs
    exact hs

private lemma eval_std_row_coeff (p₀ : ℂ × ℂ) (n : ℕ)
    (g : Bihomogeneous (AnalyticGerm2 p₀) n n) (t₁ t₂ : ℂ) :
    MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![1, 0, t₁, t₂] i)) g.1 =
      ∑ l : Fin (n + 1), bihomogeneousLinearEquiv (AnalyticGerm2 p₀) n n g
          (⟨n, Nat.lt_succ_self n⟩, l) *
        algebraMap ℂ (AnalyticGerm2 p₀) (t₁ ^ l.1 * t₂ ^ (n - l.1)) := by
  let c := bihomogeneousLinearEquiv (AnalyticGerm2 p₀) n n g
  have hsum : g.1 = ((bihomogeneousLinearEquiv (AnalyticGerm2 p₀) n n).symm c).1 :=
    congrArg Subtype.val
      ((bihomogeneousLinearEquiv (AnalyticGerm2 p₀) n n).symm_apply_apply g).symm
  rw [hsum, bihomogeneousLinearEquiv_symm_coe, map_sum, Fintype.sum_prod_type,
    Fintype.sum_eq_single ⟨n, Nat.lt_succ_self n⟩]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hv0 : (![1, 0, t₁, t₂] : Fin 4 → ℂ) 0 = 1 := rfl
    have hv2 : (![1, 0, t₁, t₂] : Fin 4 → ℂ) 2 = t₁ := rfl
    have hv3 : (![1, 0, t₁, t₂] : Fin 4 → ℂ) 3 = t₂ := rfl
    simp only [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_four, bihomExp_zero, bihomExp_one, bihomExp_two, bihomExp_three,
      Nat.sub_self, pow_zero, mul_one, hv0, hv2, hv3, map_one, one_pow, one_mul, map_mul,
      map_pow, c]
  · intro k hk
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hkne : n - k.1 ≠ 0 := by
      have hklt : k.1 < n + 1 := k.2
      intro heq
      apply hk
      ext
      dsimp
      omega
    simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_four, bihomExp_one, zero_pow hkne]

private lemma eval_std_col_coeff (p₀ : ℂ × ℂ) (n : ℕ)
    (g : Bihomogeneous (AnalyticGerm2 p₀) n n) (t₁ t₂ : ℂ) :
    MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![t₁, t₂, 0, 1] i)) g.1 =
      ∑ k : Fin (n + 1), bihomogeneousLinearEquiv (AnalyticGerm2 p₀) n n g (k, 0) *
        algebraMap ℂ (AnalyticGerm2 p₀) (t₁ ^ k.1 * t₂ ^ (n - k.1)) := by
  let c := bihomogeneousLinearEquiv (AnalyticGerm2 p₀) n n g
  have hsum : g.1 = ((bihomogeneousLinearEquiv (AnalyticGerm2 p₀) n n).symm c).1 :=
    congrArg Subtype.val
      ((bihomogeneousLinearEquiv (AnalyticGerm2 p₀) n n).symm_apply_apply g).symm
  rw [hsum, bihomogeneousLinearEquiv_symm_coe, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_eq_single 0]
  · have hv0 : (![t₁, t₂, 0, 1] : Fin 4 → ℂ) 0 = t₁ := rfl
    have hv1 : (![t₁, t₂, 0, 1] : Fin 4 → ℂ) 1 = t₂ := rfl
    have hv3 : (![t₁, t₂, 0, 1] : Fin 4 → ℂ) 3 = 1 := rfl
    simp only [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_four, bihomExp_zero, bihomExp_one, bihomExp_two, bihomExp_three,
      Fin.val_zero, pow_zero, Nat.sub_zero, hv0, hv1, hv3, map_one, one_pow, mul_one, map_mul,
      map_pow, c]
  · intro l hl
    have hl0 : l.1 ≠ 0 := fun h0 ↦ hl (Fin.ext h0)
    simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_four, bihomExp_two, zero_pow hl0]

/-- Coefficient-by-coefficient characterization of `(5')` in standard `(stdVec1, stdVec2)`
coordinates (`main.tex:532–535`). -/
theorem satisfiesGluingId5Num_std_iff_coeff (A Λ c₁ c₂ : ℂ) (p₀ : ℂ × ℂ) (n : ℕ)
    (g : Bihomogeneous (AnalyticGerm2 p₀) n n) :
    SatisfiesGluingId5Num stdVec1 stdVec2 A Λ c₁ c₂ p₀ n g ↔
      ∀ l : Fin (n + 1),
        bihomogeneousLinearEquiv (AnalyticGerm2 p₀) n n g (⟨n, Nat.lt_succ_self n⟩, l) =
          ((Λ * A ^ n) • expGerm p₀ (-c₁) (-c₂)) *
            bihomogeneousLinearEquiv (AnalyticGerm2 p₀) n n g (l, 0) := by
  let c := bihomogeneousLinearEquiv (AnalyticGerm2 p₀) n n g
  let u : AnalyticGerm2 p₀ := (Λ * A ^ n) • expGerm p₀ (-c₁) (-c₂)
  rw [satisfiesGluingId5Num_def]
  simp only [stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero, stdVec2_apply_one,
    eval_std_row_coeff, eval_std_col_coeff]
  constructor
  · intro h l
    let Q : MvPolynomial (Fin 2) (AnalyticGerm2 p₀) :=
      ∑ k : Fin (n + 1), MvPolynomial.C (c (⟨n, Nat.lt_succ_self n⟩, k) - u * c (k, 0)) *
        MvPolynomial.X 0 ^ k.1 * MvPolynomial.X 1 ^ (n - k.1)
    have hQ0 : Q = 0 := by
      refine eq_zero_of_eval_algebraMap_eq_zero
        (algebraMap_analyticGerm2_injective p₀) Q fun x ↦ ?_
      have hx := h (x 0) (x 1)
      change ∑ k : Fin (n + 1), c (⟨n, Nat.lt_succ_self n⟩, k) *
            algebraMap ℂ (AnalyticGerm2 p₀) (x 0 ^ k.1 * x 1 ^ (n - k.1)) =
          u * ∑ k : Fin (n + 1), c (k, 0) *
            algebraMap ℂ (AnalyticGerm2 p₀) (x 0 ^ k.1 * x 1 ^ (n - k.1)) at hx
      dsimp only [Q]
      simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
        map_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum] at hx ⊢
      rw [sub_eq_zero]
      calc ∑ k : Fin (n + 1), c (⟨n, Nat.lt_succ_self n⟩, k) *
              algebraMap ℂ (AnalyticGerm2 p₀) (x 0) ^ k.1 *
              algebraMap ℂ (AnalyticGerm2 p₀) (x 1) ^ (n - k.1)
          = ∑ k : Fin (n + 1), c (⟨n, Nat.lt_succ_self n⟩, k) *
              (algebraMap ℂ (AnalyticGerm2 p₀) (x 0) ^ k.1 *
                algebraMap ℂ (AnalyticGerm2 p₀) (x 1) ^ (n - k.1)) :=
              Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k : Fin (n + 1), u * (c (k, 0) *
              (algebraMap ℂ (AnalyticGerm2 p₀) (x 0) ^ k.1 *
                algebraMap ℂ (AnalyticGerm2 p₀) (x 1) ^ (n - k.1))) := hx
        _ = ∑ k : Fin (n + 1), u * c (k, 0) *
              algebraMap ℂ (AnalyticGerm2 p₀) (x 0) ^ k.1 *
              algebraMap ℂ (AnalyticGerm2 p₀) (x 1) ^ (n - k.1) :=
              Finset.sum_congr rfl fun k _ ↦ by ring
    let m₀ : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) l.1 + Finsupp.single 1 (n - l.1)
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) (AnalyticGerm2 p₀) ↦ p.coeff m₀) hQ0
    have hmono : ∀ k : Fin (n + 1),
        MvPolynomial.C (c (⟨n, Nat.lt_succ_self n⟩, k) - u * c (k, 0)) *
            MvPolynomial.X 0 ^ k.1 * MvPolynomial.X 1 ^ (n - k.1) =
          MvPolynomial.monomial (Finsupp.single (0 : Fin 2) k.1 + Finsupp.single 1 (n - k.1))
            (c (⟨n, Nat.lt_succ_self n⟩, k) - u * c (k, 0)) := fun k ↦ by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two]
      simp [mul_assoc]
    have hm_inj : ∀ k : Fin (n + 1),
        (Finsupp.single (0 : Fin 2) k.1 + Finsupp.single 1 (n - k.1) = m₀) ↔ k = l := fun k ↦ by
      constructor
      · intro heq
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.isValue,
          ↓reduceIte, Fin.reduceEq, add_zero, m₀] at h0
        exact Fin.ext h0
      · rintro rfl; rfl
    dsimp only [Q] at hcoeff
    rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    simp only [hmono, MvPolynomial.coeff_monomial, hm_inj, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, sub_eq_zero] at hcoeff
    exact hcoeff
  · intro hc t₁ t₂
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change c (⟨n, Nat.lt_succ_self n⟩, l) *
        algebraMap ℂ (AnalyticGerm2 p₀) (t₁ ^ l.1 * t₂ ^ (n - l.1)) =
      u * (c (l, 0) * algebraMap ℂ (AnalyticGerm2 p₀) (t₁ ^ l.1 * t₂ ^ (n - l.1)))
    dsimp only [c]
    rw [hc l, mul_assoc]

/-! ### Rank of $M(n)$ (`main.tex:520–537`) -/

/-- Chosen bidegree-`(n, n)` numerator representing an element of `M(n)`. -/
noncomputable def chooseBaNum {v₁ v₂ : Fin 2 → ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1}
    {hf0 : f.1 ≠ 0} {A Λ c₁ c₂ : ℂ} {p₀ : ℂ × ℂ} {n : ℕ}
    (x : baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n) :
    Bihomogeneous (AnalyticGerm2 p₀) n n :=
  Classical.choose (mem_baFiltrationSubmodule_iff.mp x.2)

/-- Defining property of `chooseBaNum x`: it satisfies `(5')` and represents `x.1`. -/
theorem chooseBaNum_spec {v₁ v₂ : Fin 2 → ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1}
    {hf0 : f.1 ≠ 0} {A Λ c₁ c₂ : ℂ} {p₀ : ℂ × ℂ} {n : ℕ}
    (x : baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n) :
    SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ n (chooseBaNum x) ∧
      mkBA (f₁ := f₁) (f₂ := f₂) hf0 n (chooseBaNum x) = x.1 :=
  Classical.choose_spec (mem_baFiltrationSubmodule_iff.mp x.2)

/-- Explicit `AnalyticGerm2 p₀`-linear equivalence identifying `M(n)` (`n ≥ 1`) with
`Fin n × Fin (n + 1) → AnalyticGerm2 p₀`. -/
def baFiltrationLinearEquiv {v₁ v₂ : Fin 2 → ℂ} (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0)
    (f f₁ f₂ : Bihomogeneous ℂ 1 1) (hf0 : f.1 ≠ 0) (A Λ c₁ c₂ : ℂ) (p₀ : ℂ × ℂ)
    {n : ℕ} (hn : 1 ≤ n) :
    baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n ≃ₗ[AnalyticGerm2 p₀]
      (Fin n × Fin (n + 1) → AnalyticGerm2 p₀) :=
  let T : GL (Fin 2) ℂ := coordGL v₁ v₂ hp
  let u : AnalyticGerm2 p₀ := (Λ * A ^ n) • expGerm p₀ (-c₁) (-c₂)
  let eB := bihomogeneousLinearEquiv (AnalyticGerm2 p₀) n n
  let eC := coordMapBihomEquiv (AnalyticGerm2 p₀) T n n
  let toCoeff : baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n →
      (Fin (n + 1) × Fin (n + 1) → AnalyticGerm2 p₀) :=
    fun x ↦ eB (eC (chooseBaNum x))
  have hadd_g : ∀ x y : baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n,
      chooseBaNum (x + y) = chooseBaNum x + chooseBaNum y := by
    intro x y
    apply mkBA_injective (p₀ := p₀) (f := f) (f₁ := f₁) (f₂ := f₂) hf0 n
    rw [(chooseBaNum_spec (x + y)).2, ← mkBA_add hf0 n,
      (chooseBaNum_spec x).2, (chooseBaNum_spec y).2]
    rfl
  have hsmul_g : ∀ (r : AnalyticGerm2 p₀)
      (x : baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n),
      chooseBaNum (r • x) = r • chooseBaNum x := by
    intro r x
    apply mkBA_injective (p₀ := p₀) (f := f) (f₁ := f₁) (f₂ := f₂) hf0 n
    rw [(chooseBaNum_spec (r • x)).2, ← mkBA_smul_germ hf0 r n, (chooseBaNum_spec x).2]
    rfl
  let reconstruct : (Fin n × Fin (n + 1) → AnalyticGerm2 p₀) →
      (Fin (n + 1) × Fin (n + 1) → AnalyticGerm2 p₀) :=
    fun a kl ↦
      if hk : kl.1.1 < n then a (⟨kl.1.1, hk⟩, kl.2)
      else if hl : kl.2.1 < n then u * a (⟨kl.2.1, hl⟩, 0)
      else u * (u * a (⟨0, hn⟩, 0))
  have hrec_glue : ∀ (a : Fin n × Fin (n + 1) → AnalyticGerm2 p₀) (l : Fin (n + 1)),
      reconstruct a (⟨n, Nat.lt_succ_self n⟩, l) = u * reconstruct a (l, 0) := by
    intro a l
    dsimp only [reconstruct]
    by_cases hl : l.1 < n
    · rw [dite_eq_right (Nat.lt_irrefl n), dite_eq_left hl, dite_eq_left hl]
    · have h0n : (0 : Fin (n + 1)).1 < n := hn
      rw [dite_eq_right (Nat.lt_irrefl n), dite_eq_right hl, dite_eq_right hl, dite_eq_left h0n]
      rfl
  let invG : (Fin n × Fin (n + 1) → AnalyticGerm2 p₀) →
      Bihomogeneous (AnalyticGerm2 p₀) n n :=
    fun a ↦ eC.symm (eB.symm (reconstruct a))
  have hinvG_glue : ∀ a, SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ n (invG a) := by
    intro a
    rw [satisfiesGluingId5Num_coordGL_iff hp, satisfiesGluingId5Num_std_iff_coeff]
    intro l
    change (eB (eC (eC.symm (eB.symm (reconstruct a))))) _ =
      u * (eB (eC (eC.symm (eB.symm (reconstruct a))))) _
    simp only [LinearEquiv.apply_symm_apply]
    exact hrec_glue a l
  { toFun := fun x kl ↦ toCoeff x (kl.1.castSucc, kl.2)
    map_add' := fun x y ↦ by
      ext kl
      dsimp only [toCoeff]
      rw [hadd_g x y, map_add, map_add]
      rfl
    map_smul' := fun r x ↦ by
      ext kl
      dsimp only [toCoeff]
      rw [hsmul_g r x, map_smul, map_smul]
      rfl
    invFun := fun a ↦
      ⟨mkBA hf0 n (invG a), mem_baFiltrationSubmodule_iff.mpr ⟨invG a, hinvG_glue a, rfl⟩⟩
    left_inv := fun x ↦ by
      apply Subtype.ext
      change mkBA hf0 n (invG fun kl ↦ toCoeff x (kl.1.castSucc, kl.2)) = x.1
      rw [← (chooseBaNum_spec x).2]
      congr 1
      apply eC.injective
      apply eB.injective
      dsimp only [invG]
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      have hglue : ∀ l : Fin (n + 1),
          toCoeff x (⟨n, Nat.lt_succ_self n⟩, l) = u * toCoeff x (l, 0) :=
        (satisfiesGluingId5Num_std_iff_coeff A Λ c₁ c₂ p₀ n (eC (chooseBaNum x))).mp
          ((satisfiesGluingId5Num_coordGL_iff hp A Λ c₁ c₂ p₀ n (chooseBaNum x)).mp
            (chooseBaNum_spec x).1)
      funext ⟨k, l⟩
      dsimp only [reconstruct]
      by_cases hk : k.1 < n
      · rw [dite_eq_left hk]
        have hk' : (⟨k.1, hk⟩ : Fin n).castSucc = k := Fin.ext rfl
        rw [hk']
      · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; have hk2 := k.2; omega)
        subst hkeq
        rw [dite_eq_right hk]
        by_cases hl : l.1 < n
        · rw [dite_eq_left hl]
          have hl' : (⟨l.1, hl⟩ : Fin n).castSucc = l := Fin.ext rfl
          rw [hl']
          exact (hglue l).symm
        · have hle : l = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; have hl2 := l.2; omega)
          subst hle
          rw [dite_eq_right hl]
          have h0 : (⟨0, hn⟩ : Fin n).castSucc = 0 := Fin.ext rfl
          have htop := hglue ⟨n, Nat.lt_succ_self n⟩
          have hzero := hglue 0
          rw [h0]
          change u * (u * toCoeff x (0, 0)) =
            toCoeff x (⟨n, Nat.lt_succ_self n⟩, ⟨n, Nat.lt_succ_self n⟩)
          rw [htop, hzero]
    right_inv := fun a ↦ by
      funext ⟨k, l⟩
      let x : baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n :=
        ⟨mkBA hf0 n (invG a), mem_baFiltrationSubmodule_iff.mpr ⟨invG a, hinvG_glue a, rfl⟩⟩
      have hchoose : chooseBaNum x = invG a := by
        apply mkBA_injective (p₀ := p₀) (f := f) (f₁ := f₁) (f₂ := f₂) hf0 n
        exact (chooseBaNum_spec x).2
      dsimp only
      change toCoeff x (k.castSucc, l) = a (k, l)
      dsimp only [toCoeff]
      rw [hchoose]
      dsimp only [invG]
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      dsimp only [reconstruct]
      have hklt : k.castSucc.1 < n := k.2
      rw [dite_eq_left hklt]
      rfl }

@[simp]
theorem baFiltrationLinearEquiv_apply {v₁ v₂ : Fin 2 → ℂ} (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0)
    (f f₁ f₂ : Bihomogeneous ℂ 1 1) (hf0 : f.1 ≠ 0) (A Λ c₁ c₂ : ℂ) (p₀ : ℂ × ℂ)
    {n : ℕ} (hn : 1 ≤ n) (x : baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n)
    (k : Fin n) (l : Fin (n + 1)) :
    baFiltrationLinearEquiv hp f f₁ f₂ hf0 A Λ c₁ c₂ p₀ hn x (k, l) =
      bihomogeneousLinearEquiv (AnalyticGerm2 p₀) n n
        (coordMapBihomEquiv (AnalyticGerm2 p₀) (coordGL v₁ v₂ hp) n n (chooseBaNum x))
        (k.castSucc, l) :=
  (rfl)

/-- `M(n)` (`n ≥ 1`) is a free `AnalyticGerm2 p₀`-module (`main.tex:517–522`). -/
theorem free_baFiltrationSubmodule {v₁ v₂ : Fin 2 → ℂ}
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) (f f₁ f₂ : Bihomogeneous ℂ 1 1) (hf0 : f.1 ≠ 0)
    (A Λ c₁ c₂ : ℂ) (p₀ : ℂ × ℂ) {n : ℕ} (hn : 1 ≤ n) :
    Module.Free (AnalyticGerm2 p₀)
      (baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n) :=
  Module.Free.of_equiv (baFiltrationLinearEquiv hp f f₁ f₂ hf0 A Λ c₁ c₂ p₀ hn).symm

/-- `M(n)` (`n ≥ 1`) is finitely generated over `AnalyticGerm2 p₀` (`main.tex:517–522`). -/
theorem finite_baFiltrationSubmodule {v₁ v₂ : Fin 2 → ℂ}
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) (f f₁ f₂ : Bihomogeneous ℂ 1 1) (hf0 : f.1 ≠ 0)
    (A Λ c₁ c₂ : ℂ) (p₀ : ℂ × ℂ) {n : ℕ} (hn : 1 ≤ n) :
    Module.Finite (AnalyticGerm2 p₀)
      (baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n) :=
  Module.Finite.equiv (baFiltrationLinearEquiv hp f f₁ f₂ hf0 A Λ c₁ c₂ p₀ hn).symm

/-- Rank formula for `M(n)` (`main.tex:521`): `rank_𝒪 M(n) = n * (n + 1)` for `n ≥ 1`
(corresponding to `m₀ = 1` in `(3)`). -/
theorem finrank_baFiltrationSubmodule {v₁ v₂ : Fin 2 → ℂ}
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) (f f₁ f₂ : Bihomogeneous ℂ 1 1) (hf0 : f.1 ≠ 0)
    (A Λ c₁ c₂ : ℂ) (p₀ : ℂ × ℂ) {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank (AnalyticGerm2 p₀)
        (baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n) = n * (n + 1) := by
  rw [(baFiltrationLinearEquiv hp f f₁ f₂ hf0 A Λ c₁ c₂ p₀ hn).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Agreement of `n * (n + 1)` with rank formula `(3)` at `m₀ = 1` (`main.tex:536–537`). -/
theorem rank_baFiltration_eq_formula3 {n : ℕ} (hn : 1 ≤ n) :
    n * (n + 1) / 2 + (n - 1 + 1) * (n - 1 + 2) / 2 = n * (n + 1) := by
  have h1 : n - 1 + 1 = n := by omega
  have h2 : n - 1 + 2 = n + 1 := by omega
  rw [h1, h2]
  obtain ⟨q, hq⟩ := (Nat.even_mul_succ_self n).two_dvd
  rw [hq, Nat.mul_div_right _ zero_lt_two]
  omega

end

end Papers.arxiv_0804_0117
