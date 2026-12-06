module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. A. Glinka, "Quantum gravity as the way
   from spacetime to space quantum states thermodynamics", arXiv:0803.1533 (v1),
   https://arxiv.org/abs/0803.1533. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# ADM 3+1 Geometry, Wheeler Superspace Metric, and Determinant Chain Rule

Formalization under standard Lean axioms of Sections 2 and 3 of L. A. Glinka,
*Quantum gravity as the way from spacetime to space quantum states thermodynamics*
(`arXiv:0803.1533v1`), covering:

1. **Canonical $3+1$ ADM metric, inverse, determinant, and unit timelike normal**:
   reconstruction of the $4$-dimensional Lorentzian spacetime metric $g_{\mu\nu}$ and its inverse
   $g^{\mu\nu}$ from lapse $N$, shift $N^i$, and spatial $3$-metric $h_{ij}$; verification that
   $g \cdot g^{-1} = I_4$ and $g^{-1} \cdot g = I_4$; exact determinant identity
   $\det g = -N^2 \det h$; and unit timelike normal vector/covector relations.
2. **DeWitt Wheeler superspace metric and ADM momentum contractions**:
   definition of the covariant Wheeler superspace metric $G_{ijkl}$ and conjugate momentum
   $\pi^{ij}$, proof of the double inverse contraction
   $G_{ijkl} h^{ij} h^{kl} = -\frac{3}{2} h^{-1/2}$, and proof of the kinetic contraction
   $G_{ijkl} \pi^{ij} \pi^{kl} = \sqrt{h}\bigl(\mathrm{tr}(h^{-1} K h^{-1} K) -
   (\mathrm{tr}(h^{-1} K))^2\bigr)$.
3. **Global one-dimensionality and exact determinant chain rule**:
   first and second Fréchet derivatives of $H \mapsto \psi(\det H)$ on invertible $3 \times 3$
   matrices, contraction of $-G_{ijkl}$ with the coordinate Hessian of $\psi \circ \det$ yielding
   $\frac{3}{2} h^{3/2} \psi''(h) + 6 h^{1/2} \psi'(h)$, Liouville reduction via
   $\phi(h) = h^2 \psi(h)$ with effective squared mass
   $m^2[h] = \frac{2}{3h}(R - 2\Lambda - 6\varrho)$, and concrete positive-definite counterexamples
   to the unadjusted matrix-inverse and reduced Wheeler–DeWitt formulas.

## Main declarations

- `Papers.arxiv_0803_1533.admMetric4`, `Papers.arxiv_0803_1533.admInvMetric4`,
  `Papers.arxiv_0803_1533.admMetric4_mul_admInvMetric4`,
  `Papers.arxiv_0803_1533.admInvMetric4_mul_admMetric4`,
  `Papers.arxiv_0803_1533.admMetric4_det`,
  `Papers.arxiv_0803_1533.admMetric4_det_counterexample`.
- `Papers.arxiv_0803_1533.admNormalVec`, `Papers.arxiv_0803_1533.admNormalCovec`,
  `Papers.arxiv_0803_1533.admNormalVec_dotProduct_admNormalCovec`,
  `Papers.arxiv_0803_1533.admMetric4_mulVec_admNormalVec`,
  `Papers.arxiv_0803_1533.admMetric4_mulVec_neg_admNormalVec`,
  `Papers.arxiv_0803_1533.admMetric4_quadForm_admNormalVec`,
  `Papers.arxiv_0803_1533.admNormalVec_paper_not_dual_counterexample`.
- `Papers.arxiv_0803_1533.dewittMetric`, `Papers.arxiv_0803_1533.admMomentum`,
  `Papers.arxiv_0803_1533.dewittMetric_contract_inv`,
  `Papers.arxiv_0803_1533.dewittMetric_contract_momentum`,
  `Papers.arxiv_0803_1533.dewittMetric_contract_momentum_counterexample`.
- `Papers.arxiv_0803_1533.bosonMassSq`, `Papers.arxiv_0803_1533.detCompFDeriv`,
  `Papers.arxiv_0803_1533.hasFDerivAt_comp_det`,
  `Papers.arxiv_0803_1533.secondDeriv_comp_det`,
  `Papers.arxiv_0803_1533.neg_dewittMetric_contract_hessian_comp_det`,
  `Papers.arxiv_0803_1533.wheelerDeWitt_repaired_liouville`,
  `Papers.arxiv_0803_1533.wheelerDeWitt_comp_det_iff`,
  `Papers.arxiv_0803_1533.inv_entrywise_ne_matrix_inv_counterexample`,
  `Papers.arxiv_0803_1533.wheelerDeWitt_det_reduction_counterexample`.

## Source correspondence

- eqs. (9)–(12) (`ed.tex`, Section 2.2): `admMetric4`, `admInvMetric4`,
  `admMetric4_mul_admInvMetric4`, `admInvMetric4_mul_admMetric4`, `admMetric4_det`,
  `admNormalVec`, `admNormalCovec`.
- eqs. (14) and (24) (`ed.tex`, Section 2.2): `dewittMetric`,
  `admMomentum`, `dewittMetric_contract_momentum`.
- eqs. (39) and (55)
  (`ed.tex`, Section 3): `hasFDerivAt_comp_det`, `secondDeriv_comp_det`,
  `dewittMetric_contract_inv`, `neg_dewittMetric_contract_hessian_comp_det`, `bosonMassSq`,
  `wheelerDeWitt_repaired_liouville`, `wheelerDeWitt_comp_det_iff`.

## Formalization Notes

1. **Sign of the $4$-metric determinant (eq. (12), `arXiv:0803.1533v1`)**: The source states
   $g = N^2 h$. In Lorentzian signature $(-,+,+,+)$ with $g_{00} = -N^2 + N_i N^i$, column
   elimination yields $\det g = -N^2 \det h$ (`admMetric4_det`), refuted for $g = N^2 h$ at
   $N = 1$, $N^i = 0$, $h = I_3$ (`admMetric4_det_counterexample`).
2. **Unit timelike normal vector and covector signs (eqs. (16)–(19),
   `arXiv:0803.1533v1`)**: The source writes $n^\mu = [-1/N, -N^i/N]$, $n_\mu = [-N, 0]$, and
   $n^\mu n_\mu = 1$. For nonzero shift $N^i \neq 0$, $[-1/N, -N^i/N]$ is not orthogonal to
   constant-time slices since $(g n)_i = -2 N_i / N \neq 0$. Setting $n^\mu = [-1/N, +N^i/N]$
   restores $(g n)_i = 0$ and formal contraction $n^\mu n_\mu = 1$, while metric index lowering
   gives $g_{\mu\nu} n^\nu = [+N, 0] = -n_\mu$ (and $g_{\mu\nu}(-n^\nu) = [-N, 0] = n_\mu$) with
   Lorentzian norm $g_{\mu\nu} n^\mu n^\nu = -1$ (`admMetric4_mulVec_admNormalVec`,
   `admMetric4_quadForm_admNormalVec`, `admNormalVec_paper_not_dual_counterexample`).
3. **Kinetic contraction sign (eq. (14), `arXiv:0803.1533v1`)**: Contracting
   the covariant DeWitt metric
   $G_{ijkl} = \frac{1}{2} h^{-1/2}(h_{ik}h_{jl} + h_{il}h_{jk} - h_{ij}h_{kl})$ with
   $\pi^{ij} = \sqrt{h}(h^{ij} K^a_a - K^{ij})$ yields
   $\sqrt{h}\bigl((K^2)^i_i - (K^i_i)^2\bigr)$ (`dewittMetric_contract_momentum`), opposite in sign
   to the $+\sqrt{h}\bigl((K^i_i)^2 - (K^2)^i_i\bigr)$ term written in the Hamiltonian constraint.
4. **Matrix-inverse variation and reduced Wheeler–DeWitt first-derivative term
   (eqs. (47)–(54), `arXiv:0803.1533v1`)**: Treating $h^{ij}$ as the entrywise
   reciprocal $1/h_{ij}$ omits the off-diagonal and trace-coupled terms in
   $\delta(h^{-1}) = -h^{-1}(\delta h)h^{-1}$ (`inv_entrywise_ne_matrix_inv_counterexample`) and
   drops the first-derivative contribution $h(h^{ij}h^{kl} - h^{il}h^{jk})\psi'(h)$ in
   $\frac{\partial^2 \psi(\det h)}{\partial h_{ij}\partial h_{kl}}$ (`secondDeriv_comp_det`).
   Contracting $-G_{ijkl}$ gives $\frac{3}{2} h^{3/2} \psi''(h) + 6 h^{1/2} \psi'(h)$
   (`neg_dewittMetric_contract_hessian_comp_det`, refuting the $\frac{3}{2} h^{3/2} \psi''(h)$
   reduction at $H = \mathrm{diag}(1,2,3)$, $\psi = \mathrm{id}$ in
   `wheelerDeWitt_det_reduction_counterexample`), which transforms to the 1D Klein–Gordon–Fock
   form $(h^2 \psi)'' + (m^2[h] - 2/h^2)(h^2 \psi) = 0$ (`wheelerDeWitt_repaired_liouville`).
-/

public section

open scoped Matrix Matrix.Norms.Operator

namespace Papers.arxiv_0803_1533

/-! ### Section 2: ADM 3+1 Spacetime Metric, Inverse, Determinant, and Normal Vector -/

/-- Four-dimensional Lorentzian ADM spacetime metric $g_{\mu\nu}$ reconstructed from the lapse
$N$, shift vector $N^i$, and spatial $3$-metric $h_{ij}$, with covariant shift
$N_i = \sum_j h_{ij} N^j$. -/
@[expose] def admMetric4 (N : ℝ) (shift : Fin 3 → ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν ↦
    Fin.cases
      (Fin.cases
        (-(N ^ 2) + ∑ i : Fin 3, (∑ j : Fin 3, h i j * shift j) * shift i)
        (fun j ↦ ∑ k : Fin 3, h j k * shift k)
        ν)
      (fun i ↦
        Fin.cases
          (∑ j : Fin 3, h i j * shift j)
          (fun j ↦ h i j)
          ν)
      μ

/-- Definitional unfolding of `admMetric4`. -/
theorem admMetric4_def (N : ℝ) (shift : Fin 3 → ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) :
    admMetric4 N shift h =
      Matrix.of fun μ ν ↦
        Fin.cases
          (Fin.cases
            (-(N ^ 2) + ∑ i : Fin 3, (∑ j : Fin 3, h i j * shift j) * shift i)
            (fun j ↦ ∑ k : Fin 3, h j k * shift k)
            ν)
          (fun i ↦
            Fin.cases
              (∑ j : Fin 3, h i j * shift j)
              (fun j ↦ h i j)
              ν)
          μ :=
  rfl

@[simp]
theorem admMetric4_zero_zero (N : ℝ) (shift : Fin 3 → ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) :
    admMetric4 N shift h 0 0 =
      -(N ^ 2) + ∑ i : Fin 3, (∑ j : Fin 3, h i j * shift j) * shift i :=
  rfl

@[simp]
theorem admMetric4_zero_succ (N : ℝ) (shift : Fin 3 → ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ)
    (j : Fin 3) :
    admMetric4 N shift h 0 j.succ = ∑ k : Fin 3, h j k * shift k :=
  rfl

@[simp]
theorem admMetric4_succ_zero (N : ℝ) (shift : Fin 3 → ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ)
    (i : Fin 3) :
    admMetric4 N shift h i.succ 0 = ∑ j : Fin 3, h i j * shift j :=
  rfl

@[simp]
theorem admMetric4_succ_succ (N : ℝ) (shift : Fin 3 → ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) :
    admMetric4 N shift h i.succ j.succ = h i j :=
  rfl

/-- Symmetry of the $4$-dimensional ADM spacetime metric whenever the spatial $3$-metric is
symmetric. -/
theorem admMetric4_isSymm {N : ℝ} {shift : Fin 3 → ℝ} {h : Matrix (Fin 3) (Fin 3) ℝ}
    (hh : h.IsSymm) : (admMetric4 N shift h).IsSymm := by
  ext μ ν
  refine Fin.cases ?_ (fun i ↦ ?_) μ <;> refine Fin.cases ?_ (fun j ↦ ?_) ν
  · rfl
  · rfl
  · rfl
  · exact hh.apply i j

/-- Four-dimensional inverse ADM spacetime metric $g^{\mu\nu}$ built from lapse $N$, shift
vector $N^i$, and inverse spatial $3$-metric $h^{ij} = (h^{-1})_{ij}$. -/
@[expose] noncomputable def admInvMetric4 (N : ℝ) (shift : Fin 3 → ℝ)
    (h : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν ↦
    Fin.cases
      (Fin.cases
        (-(N ^ 2)⁻¹)
        (fun j ↦ shift j / N ^ 2)
        ν)
      (fun i ↦
        Fin.cases
          (shift i / N ^ 2)
          (fun j ↦ h⁻¹ i j - shift i * shift j / N ^ 2)
          ν)
      μ

/-- Definitional unfolding of `admInvMetric4`. -/
theorem admInvMetric4_def (N : ℝ) (shift : Fin 3 → ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) :
    admInvMetric4 N shift h =
      Matrix.of fun μ ν ↦
        Fin.cases
          (Fin.cases
            (-(N ^ 2)⁻¹)
            (fun j ↦ shift j / N ^ 2)
            ν)
          (fun i ↦
            Fin.cases
              (shift i / N ^ 2)
              (fun j ↦ h⁻¹ i j - shift i * shift j / N ^ 2)
              ν)
          μ :=
  rfl

@[simp]
theorem admInvMetric4_zero_zero (N : ℝ) (shift : Fin 3 → ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) :
    admInvMetric4 N shift h 0 0 = -(N ^ 2)⁻¹ :=
  rfl

@[simp]
theorem admInvMetric4_zero_succ (N : ℝ) (shift : Fin 3 → ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ)
    (j : Fin 3) :
    admInvMetric4 N shift h 0 j.succ = shift j / N ^ 2 :=
  rfl

@[simp]
theorem admInvMetric4_succ_zero (N : ℝ) (shift : Fin 3 → ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ)
    (i : Fin 3) :
    admInvMetric4 N shift h i.succ 0 = shift i / N ^ 2 :=
  rfl

@[simp]
theorem admInvMetric4_succ_succ (N : ℝ) (shift : Fin 3 → ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) :
    admInvMetric4 N shift h i.succ j.succ = h⁻¹ i j - shift i * shift j / N ^ 2 :=
  rfl

private lemma isSymm_inv_of_isSymm {h : Matrix (Fin 3) (Fin 3) ℝ} (hsymm : h.IsSymm) :
    h⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsymm.eq]

/-- Right inverse identity $g \cdot g^{-1} = I_4$ for the $4$-dimensional ADM metric when
$N \neq 0$, $h$ is symmetric, and $\det h$ is a unit. -/
theorem admMetric4_mul_admInvMetric4 {N : ℝ} {shift : Fin 3 → ℝ} {h : Matrix (Fin 3) (Fin 3) ℝ}
    (hN : N ≠ 0) (hsymm : h.IsSymm) (hdet : IsUnit h.det) :
    admMetric4 N shift h * admInvMetric4 N shift h = 1 := by
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
  have hmul : h * h⁻¹ = 1 := Matrix.mul_nonsing_inv h hdet
  ext μ ν
  refine Fin.cases ?_ (fun i ↦ ?_) μ <;> refine Fin.cases ?_ (fun j ↦ ?_) ν
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [admMetric4_zero_zero, admInvMetric4_zero_zero, admMetric4_zero_succ,
      admInvMetric4_succ_zero, Matrix.one_apply_eq]
    have hsum : ∑ x : Fin 3, (∑ m : Fin 3, h x m * shift m) * (shift x / N ^ 2) =
        (∑ x : Fin 3, (∑ m : Fin 3, h x m * shift m) * shift x) / N ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hsum]
    field_simp [hN2]
    ring
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [admMetric4_zero_zero, admInvMetric4_zero_succ, admMetric4_zero_succ,
      admInvMetric4_succ_succ, Matrix.one_apply, (Fin.succ_ne_zero j).symm, ↓reduceIte]
    have h1 : ∑ x : Fin 3, (∑ m : Fin 3, h x m * shift m) * (h⁻¹ x j - shift x * shift j / N ^ 2) =
        (∑ x : Fin 3, (∑ m : Fin 3, h x m * shift m) * h⁻¹ x j) -
          (∑ x : Fin 3, (∑ m : Fin 3, h x m * shift m) * shift x) * (shift j / N ^ 2) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    have h2 : ∑ x : Fin 3, (∑ m : Fin 3, h x m * shift m) * h⁻¹ x j = shift j := by
      calc ∑ x : Fin 3, (∑ m : Fin 3, h x m * shift m) * h⁻¹ x j
          = ∑ x : Fin 3, ∑ m : Fin 3, shift m * (h m x * h⁻¹ x j) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [hsymm.apply m x]
            ring
        _ = ∑ m : Fin 3, shift m * ∑ x : Fin 3, h m x * h⁻¹ x j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ m : Fin 3, shift m * (1 : Matrix (Fin 3) (Fin 3) ℝ) m j := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← Matrix.mul_apply, hmul]
        _ = shift j := by simp [Matrix.one_apply]
    rw [h1, h2]
    field_simp [hN2]
    ring
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [admMetric4_succ_zero, admInvMetric4_zero_zero, admMetric4_succ_succ,
      admInvMetric4_succ_zero, Matrix.one_apply, Fin.succ_ne_zero, ↓reduceIte]
    have hsum : ∑ x : Fin 3, h i x * (shift x / N ^ 2) =
        (∑ x : Fin 3, h i x * shift x) / N ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hsum]
    field_simp [hN2]
    ring
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [admMetric4_succ_zero, admInvMetric4_zero_succ, admMetric4_succ_succ,
      admInvMetric4_succ_succ, Matrix.one_apply, Fin.succ_inj]
    have h1 : ∑ x : Fin 3, h i x * (h⁻¹ x j - shift x * shift j / N ^ 2) =
        (∑ x : Fin 3, h i x * h⁻¹ x j) -
          (∑ x : Fin 3, h i x * shift x) * (shift j / N ^ 2) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    have h2 : ∑ x : Fin 3, h i x * h⁻¹ x j = if i = j then 1 else 0 := by
      rw [← Matrix.mul_apply, hmul, Matrix.one_apply]
    rw [h1, h2]
    ring

/-- Left inverse identity $g^{-1} \cdot g = I_4$ for the $4$-dimensional ADM metric when $N \neq 0$,
$h$ is symmetric, and $\det h$ is a unit. -/
theorem admInvMetric4_mul_admMetric4 {N : ℝ} {shift : Fin 3 → ℝ} {h : Matrix (Fin 3) (Fin 3) ℝ}
    (hN : N ≠ 0) (hsymm : h.IsSymm) (hdet : IsUnit h.det) :
    admInvMetric4 N shift h * admMetric4 N shift h = 1 := by
  have h1 : (admMetric4 N shift h).IsSymm := admMetric4_isSymm hsymm
  have hinv_symm : h⁻¹.IsSymm := isSymm_inv_of_isSymm hsymm
  have h2 : (admInvMetric4 N shift h).IsSymm := by
    ext μ ν
    refine Fin.cases ?_ (fun i ↦ ?_) μ <;> refine Fin.cases ?_ (fun j ↦ ?_) ν
    · rfl
    · rfl
    · rfl
    · simp only [Matrix.transpose_apply, admInvMetric4_succ_succ, hinv_symm.apply i j,
        mul_comm (shift i) (shift j)]
  calc admInvMetric4 N shift h * admMetric4 N shift h
      = (admInvMetric4 N shift h)ᵀ * (admMetric4 N shift h)ᵀ := by rw [h2.eq, h1.eq]
    _ = (admMetric4 N shift h * admInvMetric4 N shift h)ᵀ := (Matrix.transpose_mul _ _).symm
    _ = 1 := by rw [admMetric4_mul_admInvMetric4 hN hsymm hdet, Matrix.transpose_one]

/-- Exact determinant formula $\det g_{\mu\nu} = -N^2 \det h_{ij}$ for the $4$-dimensional ADM
spacetime metric (valid for arbitrary $3 \times 3$ matrices $h$ by column elimination). -/
theorem admMetric4_det (N : ℝ) (shift : Fin 3 → ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) :
    (admMetric4 N shift h).det = -(N ^ 2) * h.det := by
  set M₀ : Matrix (Fin 4) (Fin 4) ℝ := admMetric4 N shift h
  set M₁ : Matrix (Fin 4) (Fin 4) ℝ := M₀.updateCol 0 fun μ ↦ M₀ μ 0 + (-shift 0) • M₀ μ 1
  set M₂ : Matrix (Fin 4) (Fin 4) ℝ := M₁.updateCol 0 fun μ ↦ M₁ μ 0 + (-shift 1) • M₁ μ 2
  set M₃ : Matrix (Fin 4) (Fin 4) ℝ := M₂.updateCol 0 fun μ ↦ M₂ μ 0 + (-shift 2) • M₂ μ 3
  have hdet01 : M₁.det = M₀.det :=
    Matrix.det_updateCol_add_smul_self M₀ (by decide : (0 : Fin 4) ≠ 1) (-shift 0)
  have hdet12 : M₂.det = M₁.det :=
    Matrix.det_updateCol_add_smul_self M₁ (by decide : (0 : Fin 4) ≠ 2) (-shift 1)
  have hdet23 : M₃.det = M₂.det :=
    Matrix.det_updateCol_add_smul_self M₂ (by decide : (0 : Fin 4) ≠ 3) (-shift 2)
  have hM3_00 : M₃ 0 0 = -(N ^ 2) := by
    simp only [M₃, M₂, M₁, M₀, Matrix.updateCol_self,
      Matrix.updateCol_ne (by decide : (2 : Fin 4) ≠ 0),
      Matrix.updateCol_ne (by decide : (3 : Fin 4) ≠ 0)]
    change admMetric4 N shift h 0 0 + (-shift 0) * admMetric4 N shift h 0 (0 : Fin 3).succ +
      (-shift 1) * admMetric4 N shift h 0 (1 : Fin 3).succ +
      (-shift 2) * admMetric4 N shift h 0 (2 : Fin 3).succ = -(N ^ 2)
    simp only [admMetric4_zero_zero, admMetric4_zero_succ, Fin.sum_univ_three]
    ring
  have hM3_succ0 : ∀ i : Fin 3, M₃ i.succ 0 = 0 := by
    intro i
    simp only [M₃, M₂, M₁, M₀, Matrix.updateCol_self,
      Matrix.updateCol_ne (by decide : (2 : Fin 4) ≠ 0),
      Matrix.updateCol_ne (by decide : (3 : Fin 4) ≠ 0)]
    change admMetric4 N shift h i.succ 0 +
      (-shift 0) * admMetric4 N shift h i.succ (0 : Fin 3).succ +
      (-shift 1) * admMetric4 N shift h i.succ (1 : Fin 3).succ +
      (-shift 2) * admMetric4 N shift h i.succ (2 : Fin 3).succ = 0
    simp only [admMetric4_succ_zero, admMetric4_succ_succ, Fin.sum_univ_three]
    ring
  have hM3_sub : M₃.submatrix Fin.succ Fin.succ = h := by
    ext i j
    simp only [Matrix.submatrix_apply, M₃, M₂, M₁, M₀,
      Matrix.updateCol_ne (Fin.succ_ne_zero j)]
    exact admMetric4_succ_succ N shift h i j
  rw [← hdet01, ← hdet12, ← hdet23, Matrix.det_succ_column_zero M₃, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hM3_00, hM3_sub,
    Fin.val_succ, hM3_succ0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

/-- Counterexample demonstrating that $\det g = N^2 \det h$ fails for $N = 1$, $N^i = 0$,
and $h = I_3$, where $\det g = -1 \neq 1 = N^2 \det h$. -/
theorem admMetric4_det_counterexample :
    (admMetric4 1 0 1).det = -1 ∧
      (admMetric4 1 0 1).det ≠ (1 : ℝ) ^ 2 * (1 : Matrix (Fin 3) (Fin 3) ℝ).det := by
  have hdet : (admMetric4 1 0 1).det = -1 := by
    rw [admMetric4_det, Matrix.det_one]
    norm_num
  refine ⟨hdet, ?_⟩
  rw [hdet, Matrix.det_one]
  norm_num

/-- Contravariant unit timelike normal vector $n^\mu = (-1/N, N^i / N)$ to the constant-time
hypersurfaces in the ADM $3+1$ foliation. -/
@[expose] noncomputable def admNormalVec (N : ℝ) (shift : Fin 3 → ℝ) : Fin 4 → ℝ :=
  Fin.cases (-1 / N) (fun i ↦ shift i / N)

/-- Definitional unfolding of `admNormalVec`. -/
theorem admNormalVec_def (N : ℝ) (shift : Fin 3 → ℝ) :
    admNormalVec N shift = Fin.cases (-1 / N) (fun i ↦ shift i / N) :=
  rfl

@[simp]
theorem admNormalVec_zero (N : ℝ) (shift : Fin 3 → ℝ) :
    admNormalVec N shift 0 = -N⁻¹ := by
  simp [admNormalVec, neg_div]

@[simp]
theorem admNormalVec_succ (N : ℝ) (shift : Fin 3 → ℝ) (i : Fin 3) :
    admNormalVec N shift i.succ = shift i / N :=
  rfl

/-- Covariant unit timelike normal covector $n_\mu = (-N, 0)$ to the constant-time
hypersurfaces. -/
@[expose] def admNormalCovec (N : ℝ) : Fin 4 → ℝ :=
  Fin.cases (-N) (fun _ ↦ 0)

/-- Definitional unfolding of `admNormalCovec`. -/
theorem admNormalCovec_def (N : ℝ) :
    admNormalCovec N = Fin.cases (-N) (fun _ ↦ 0) :=
  rfl

@[simp]
theorem admNormalCovec_zero (N : ℝ) : admNormalCovec N 0 = -N :=
  rfl

@[simp]
theorem admNormalCovec_succ (N : ℝ) (i : Fin 3) : admNormalCovec N i.succ = 0 :=
  rfl

/-- Contraction $n^\mu n_\mu = 1$ between `admNormalVec` and `admNormalCovec` for $N \neq 0$. -/
theorem admNormalVec_dotProduct_admNormalCovec {N : ℝ} (hN : N ≠ 0) (shift : Fin 3 → ℝ) :
    dotProduct (admNormalVec N shift) (admNormalCovec N) = 1 := by
  simp [dotProduct, Fin.sum_univ_succ, hN]

/-- Lowering the index of the past-directed unit normal `admNormalVec` via `admMetric4` produces
`-admNormalCovec N = [N, 0, 0, 0]`. -/
theorem admMetric4_mulVec_admNormalVec {N : ℝ} (hN : N ≠ 0) (shift : Fin 3 → ℝ)
    (h : Matrix (Fin 3) (Fin 3) ℝ) :
    (admMetric4 N shift h).mulVec (admNormalVec N shift) = -admNormalCovec N := by
  ext μ
  refine Fin.cases ?_ (fun i ↦ ?_) μ
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [admMetric4_zero_zero, admNormalVec_zero, admMetric4_zero_succ, admNormalVec_succ,
      Pi.neg_apply, admNormalCovec_zero, neg_neg]
    have hsum : ∑ x : Fin 3, (∑ k : Fin 3, h x k * shift k) * (shift x / N) =
        (∑ x : Fin 3, (∑ k : Fin 3, h x k * shift k) * shift x) / N := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hsum]
    field_simp [hN]
    ring
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [admMetric4_succ_zero, admNormalVec_zero, admMetric4_succ_succ, admNormalVec_succ,
      Pi.neg_apply, admNormalCovec_succ, neg_zero]
    have hsum : ∑ x : Fin 3, h i x * (shift x / N) = (∑ x : Fin 3, h i x * shift x) / N := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hsum]
    field_simp [hN]
    ring

/-- Lowering the index of the future-directed unit normal `-admNormalVec` via `admMetric4`
produces `admNormalCovec N = [-N, 0, 0, 0]`. -/
theorem admMetric4_mulVec_neg_admNormalVec {N : ℝ} (hN : N ≠ 0) (shift : Fin 3 → ℝ)
    (h : Matrix (Fin 3) (Fin 3) ℝ) :
    (admMetric4 N shift h).mulVec (-admNormalVec N shift) = admNormalCovec N := by
  rw [Matrix.mulVec_neg, admMetric4_mulVec_admNormalVec hN shift h, neg_neg]

/-- Lorentzian squared norm $g_{\mu\nu} n^\mu n^\nu = -1$ of the unit timelike normal vector. -/
theorem admMetric4_quadForm_admNormalVec {N : ℝ} (hN : N ≠ 0) (shift : Fin 3 → ℝ)
    (h : Matrix (Fin 3) (Fin 3) ℝ) :
    dotProduct (admNormalVec N shift) ((admMetric4 N shift h).mulVec (admNormalVec N shift)) =
      -1 := by
  rw [admMetric4_mulVec_admNormalVec hN shift h, dotProduct_neg,
    admNormalVec_dotProduct_admNormalCovec hN shift]

/-- Counterexample showing that the vector $n^\mu_{\mathrm{paper}} = [-1/N, -N^i/N]$ with negative
spatial shift sign fails spatial orthogonality and metric duality with $\pm n_\mu$ whenever
$N^i \neq 0$, and that `admNormalVec` has metric dual $-n_\mu$ rather than $+n_\mu$. -/
theorem admNormalVec_paper_not_dual_counterexample :
    let shift : Fin 3 → ℝ := ![1, 0, 0]
    let nPaper : Fin 4 → ℝ := Fin.cases (-1 : ℝ) (fun i ↦ -shift i)
    ((admMetric4 1 shift 1).mulVec nPaper) 1 = -2 ∧
      (admMetric4 1 shift 1).mulVec nPaper ≠ admNormalCovec 1 ∧
      (admMetric4 1 shift 1).mulVec nPaper ≠ -admNormalCovec 1 ∧
      (admMetric4 1 0 1).mulVec (admNormalVec 1 0) ≠ admNormalCovec 1 := by
  intro shift nPaper
  have h1 : ((admMetric4 1 shift 1).mulVec nPaper) 1 = -2 := by
    have hn0 : nPaper 0 = -1 := rfl
    have hn1 : nPaper (0 : Fin 3).succ = -1 := by
      change Fin.cases (motive := fun _ ↦ ℝ) (-1) (fun i ↦ -shift i) (0 : Fin 3).succ = -1
      rw [Fin.cases_succ]
      simp [shift]
    have hn2 : nPaper (1 : Fin 3).succ = 0 := by
      change Fin.cases (motive := fun _ ↦ ℝ) (-1) (fun i ↦ -shift i) (1 : Fin 3).succ = 0
      rw [Fin.cases_succ]
      simp [shift]
    have hn3 : nPaper (2 : Fin 3).succ = 0 := by
      change Fin.cases (motive := fun _ ↦ ℝ) (-1) (fun i ↦ -shift i) (2 : Fin 3).succ = 0
      rw [Fin.cases_succ]
      simp [shift]
    change ((admMetric4 1 shift 1).mulVec nPaper) (0 : Fin 3).succ = -2
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_three]
    simp only [admMetric4_succ_zero, admMetric4_succ_succ, hn0, hn1, hn2, hn3,
      Fin.sum_univ_three]
    simp [shift]
    norm_num
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro heq
    have h0 := congrFun heq 1
    rw [h1] at h0
    change (-2 : ℝ) = admNormalCovec 1 (0 : Fin 3).succ at h0
    rw [admNormalCovec_succ] at h0
    norm_num at h0
  · intro heq
    have h0 := congrFun heq 1
    rw [h1] at h0
    change (-2 : ℝ) = (-admNormalCovec 1) (0 : Fin 3).succ at h0
    rw [Pi.neg_apply, admNormalCovec_succ, neg_zero] at h0
    norm_num at h0
  · intro heq
    have h0 := congrFun heq 0
    rw [admMetric4_mulVec_admNormalVec one_ne_zero 0 1, Pi.neg_apply, admNormalCovec_zero] at h0
    norm_num at h0

/-! ### Section 2: DeWitt Superspace Metric and Extrinsic Curvature Contraction -/

/-- DeWitt Wheeler superspace metric
$G_{ijkl} = \frac{1}{2} (\det h)^{-1/2} (h_{ik} h_{jl} + h_{il} h_{jk} - h_{ij} h_{kl})$ on
the space of $3$-metrics. -/
@[expose] noncomputable def dewittMetric (h : Matrix (Fin 3) (Fin 3) ℝ) (i j k l : Fin 3) : ℝ :=
  (1 / 2) * (h.det) ^ (-(1 / 2 : ℝ)) * (h i k * h j l + h i l * h j k - h i j * h k l)

/-- Definitional unfolding of `dewittMetric`. -/
theorem dewittMetric_def (h : Matrix (Fin 3) (Fin 3) ℝ) (i j k l : Fin 3) :
    dewittMetric h i j k l =
      (1 / 2) * (h.det) ^ (-(1 / 2 : ℝ)) * (h i k * h j l + h i l * h j k - h i j * h k l) :=
  rfl

@[simp]
theorem dewittMetric_apply (h : Matrix (Fin 3) (Fin 3) ℝ) (i j k l : Fin 3) :
    dewittMetric h i j k l =
      (2 : ℝ)⁻¹ * (h.det) ^ (-(2 : ℝ)⁻¹) * (h i k * h j l + h i l * h j k - h i j * h k l) := by
  simp [dewittMetric]

/-- Canonical ADM conjugate momentum tensor
$\pi^{ij} = \sqrt{\det h}\bigl(\mathrm{tr}(h^{-1} K) h^{ij} - (h^{-1} K h^{-1})_{ij}\bigr)$. -/
@[expose] noncomputable def admMomentum (h K : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Real.sqrt h.det • ((h⁻¹ * K).trace • h⁻¹ - h⁻¹ * K * h⁻¹)

/-- Definitional unfolding of `admMomentum`. -/
theorem admMomentum_def (h K : Matrix (Fin 3) (Fin 3) ℝ) :
    admMomentum h K = Real.sqrt h.det • ((h⁻¹ * K).trace • h⁻¹ - h⁻¹ * K * h⁻¹) :=
  rfl

@[simp]
theorem admMomentum_apply (h K : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    admMomentum h K i j =
      Real.sqrt h.det * ((h⁻¹ * K).trace * h⁻¹ i j - (h⁻¹ * K * h⁻¹) i j) := by
  simp [admMomentum]

private lemma trace_eq_sum_diag (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.trace = ∑ i : Fin 3, M i i :=
  rfl

private lemma sum_dewittKernel_eq_trace {h A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : h.IsSymm) (hB : B.IsSymm) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      (h i k * h j l + h i l * h j k - h i j * h k l) * A i j * B k l =
      2 * (Aᵀ * h * B * h).trace - (Aᵀ * h).trace * (B * h).trace := by
  have hterm1 :
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, h i k * h j l * A i j * B k l =
        (Aᵀ * h * B * h).trace := by
    symm
    rw [trace_eq_sum_diag]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    conv_lhs =>
      arg 2; ext j; arg 2; ext l; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hsymm.apply j l]
    ring
  have hterm2 :
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, h i l * h j k * A i j * B k l =
        (Aᵀ * h * B * h).trace := by
    symm
    rw [trace_eq_sum_diag]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    conv_lhs =>
      arg 2; ext j; arg 2; ext l; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hB.apply l k, hsymm.apply k j]
    ring
  have hterm3 :
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, h i j * h k l * A i j * B k l =
        (Aᵀ * h).trace * (B * h).trace := by
    have hL : ∑ i : Fin 3, ∑ j : Fin 3, h i j * A i j = (Aᵀ * h).trace := by
      rw [trace_eq_sum_diag]
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hR : ∑ k : Fin 3, ∑ l : Fin 3, h k l * B k l = (B * h).trace := by
      rw [trace_eq_sum_diag]
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hsymm.apply l k]
      ring
    rw [← hL, ← hR, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hsplit :
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        (h i k * h j l + h i l * h j k - h i j * h k l) * A i j * B k l =
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, h i k * h j l * A i j * B k l) +
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, h i l * h j k * A i j * B k l) -
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, h i j * h k l * A i j * B k l) := by
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsplit, hterm1, hterm2, hterm3]
  ring

/-- Double contraction $G_{ijkl} h^{ij} h^{kl} = -\frac{3}{2} (\det h)^{-1/2}$ of the DeWitt
superspace metric with the inverse $3$-metric. -/
theorem dewittMetric_contract_inv {h : Matrix (Fin 3) (Fin 3) ℝ}
    (hdet : 0 < h.det) (hsymm : h.IsSymm) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      dewittMetric h i j k l * h⁻¹ i j * h⁻¹ k l =
      -(3 / 2 : ℝ) * (h.det) ^ (-(1 / 2 : ℝ)) := by
  have hunit : IsUnit h.det := isUnit_iff_ne_zero.mpr hdet.ne'
  have hinv_symm : h⁻¹.IsSymm := isSymm_inv_of_isSymm hsymm
  have hinv_mul : h⁻¹ * h = 1 := Matrix.nonsing_inv_mul h hunit
  have hkernel := sum_dewittKernel_eq_trace (A := h⁻¹) (B := h⁻¹) hsymm hinv_symm
  rw [hinv_symm.eq, hinv_mul, Matrix.one_mul, hinv_mul, Matrix.trace_one,
    Fintype.card_fin] at hkernel
  have hfactor :
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        dewittMetric h i j k l * h⁻¹ i j * h⁻¹ k l =
        (1 / 2 : ℝ) * (h.det) ^ (-(1 / 2 : ℝ)) *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            (h i k * h j l + h i l * h j k - h i j * h k l) * h⁻¹ i j * h⁻¹ k l := by
    simp_rw [dewittMetric_def, mul_assoc, ← Finset.mul_sum]
  rw [hfactor, hkernel]
  norm_num
  ring

/-- Contraction $G_{ijkl} \pi^{ij} \pi^{kl} = \sqrt{\det h}\bigl(\mathrm{tr}(h^{-1} K h^{-1} K) -
(\mathrm{tr}(h^{-1} K))^2\bigr)$ of the DeWitt superspace metric with the ADM conjugate momentum. -/
theorem dewittMetric_contract_momentum {h K : Matrix (Fin 3) (Fin 3) ℝ}
    (hdet : 0 < h.det) (hsymm : h.IsSymm) (hK : K.IsSymm) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      dewittMetric h i j k l * admMomentum h K i j * admMomentum h K k l =
      Real.sqrt h.det * ((h⁻¹ * K * h⁻¹ * K).trace - (h⁻¹ * K).trace ^ 2) := by
  have hunit : IsUnit h.det := isUnit_iff_ne_zero.mpr hdet.ne'
  have hinv_symm : h⁻¹.IsSymm := isSymm_inv_of_isSymm hsymm
  have hinv_mul : h⁻¹ * h = 1 := Matrix.nonsing_inv_mul h hunit
  have hpi_symm : (admMomentum h K).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, admMomentum_apply]
    have h1 : (h⁻¹ * K * h⁻¹) j i = (h⁻¹ * K * h⁻¹) i j := by
      have hT : (h⁻¹ * K * h⁻¹)ᵀ = h⁻¹ * K * h⁻¹ := by
        simp [Matrix.transpose_mul, hinv_symm.eq, hK.eq, Matrix.mul_assoc]
      calc (h⁻¹ * K * h⁻¹) j i = (h⁻¹ * K * h⁻¹)ᵀ i j := rfl
        _ = (h⁻¹ * K * h⁻¹) i j := by rw [hT]
    rw [hinv_symm.apply j i, h1]
  have hpi_mul : admMomentum h K * h =
      Real.sqrt h.det • ((h⁻¹ * K).trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) - h⁻¹ * K) := by
    rw [admMomentum_def, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc,
      hinv_mul, Matrix.mul_one]
  set T : ℝ := (h⁻¹ * K).trace
  have htr1 : (admMomentum h K * h).trace = 2 * Real.sqrt h.det * T := by
    rw [hpi_mul, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, smul_eq_mul]
    change Real.sqrt h.det * (T * 3 - T) = 2 * Real.sqrt h.det * T
    ring
  have htr2 : (admMomentum h K * h * admMomentum h K * h).trace =
      h.det * (T ^ 2 + (h⁻¹ * K * h⁻¹ * K).trace) := by
    have hsq : admMomentum h K * h * admMomentum h K * h =
        (Real.sqrt h.det * Real.sqrt h.det) •
          ((T ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (2 * T) • (h⁻¹ * K) +
            h⁻¹ * K * h⁻¹ * K) := by
      calc admMomentum h K * h * admMomentum h K * h
          = (admMomentum h K * h) * (admMomentum h K * h) := by simp only [Matrix.mul_assoc]
        _ = (Real.sqrt h.det • (T • (1 : Matrix (Fin 3) (Fin 3) ℝ) - h⁻¹ * K)) *
              (Real.sqrt h.det • (T • (1 : Matrix (Fin 3) (Fin 3) ℝ) - h⁻¹ * K)) := by
            rw [hpi_mul]
        _ = (Real.sqrt h.det * Real.sqrt h.det) •
              ((T • (1 : Matrix (Fin 3) (Fin 3) ℝ) - h⁻¹ * K) *
                (T • (1 : Matrix (Fin 3) (Fin 3) ℝ) - h⁻¹ * K)) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = (Real.sqrt h.det * Real.sqrt h.det) •
              ((T ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (2 * T) • (h⁻¹ * K) +
                h⁻¹ * K * h⁻¹ * K) := by
            congr 1
            ext i j
            simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
            ring
    rw [hsq, Real.mul_self_sqrt hdet.le, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    change h.det * (T ^ 2 * 3 - 2 * T * T + (h⁻¹ * K * h⁻¹ * K).trace) =
      h.det * (T ^ 2 + (h⁻¹ * K * h⁻¹ * K).trace)
    ring
  have hkernel := sum_dewittKernel_eq_trace (A := admMomentum h K) (B := admMomentum h K)
    hsymm hpi_symm
  rw [hpi_symm.eq, htr2, htr1] at hkernel
  have hfactor :
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        dewittMetric h i j k l * admMomentum h K i j * admMomentum h K k l =
        (1 / 2 : ℝ) * (h.det) ^ (-(1 / 2 : ℝ)) *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            (h i k * h j l + h i l * h j k - h i j * h k l) *
              admMomentum h K i j * admMomentum h K k l := by
    simp_rw [dewittMetric_def, mul_assoc, ← Finset.mul_sum]
  rw [hfactor, hkernel]
  have hpow : (h.det) ^ (-(1 / 2 : ℝ)) * h.det = Real.sqrt h.det := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => rhs; rw [← Real.rpow_one h.det]
    rw [← Real.rpow_add hdet]
    norm_num
  have hsqrt_sq : Real.sqrt h.det * Real.sqrt h.det = h.det := Real.mul_self_sqrt hdet.le
  calc (1 / 2 : ℝ) * (h.det) ^ (-(1 / 2 : ℝ)) *
        (2 * (h.det * (T ^ 2 + (h⁻¹ * K * h⁻¹ * K).trace)) -
          2 * Real.sqrt h.det * T * (2 * Real.sqrt h.det * T))
      = (1 / 2 : ℝ) * (h.det) ^ (-(1 / 2 : ℝ)) *
          (2 * h.det * (T ^ 2 + (h⁻¹ * K * h⁻¹ * K).trace) -
            4 * (Real.sqrt h.det * Real.sqrt h.det) * T ^ 2) := by ring
    _ = ((h.det) ^ (-(1 / 2 : ℝ)) * h.det) * ((h⁻¹ * K * h⁻¹ * K).trace - T ^ 2) := by
          rw [hsqrt_sq]
          ring
    _ = Real.sqrt h.det * ((h⁻¹ * K * h⁻¹ * K).trace - T ^ 2) := by rw [hpow]

/-- Counterexample showing that for $h = I_3$ and $K = \mathrm{diag}(0, 1, 2)$, the DeWitt kinetic
contraction $G_{ijkl}\pi^{ij}\pi^{kl}$ equals $-4$, refuting the opposite sign
$+\sqrt{h}\bigl((K^i_i)^2 - (K^2)^i_i\bigr) = +4$. -/
theorem dewittMetric_contract_momentum_counterexample :
    let h : Matrix (Fin 3) (Fin 3) ℝ := 1
    let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun i : Fin 3 ↦ (i : ℝ)
    h.PosDef ∧ h.IsSymm ∧ K.IsSymm ∧
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        dewittMetric h i j k l * admMomentum h K i j * admMomentum h K k l) = -4 ∧
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        dewittMetric h i j k l * admMomentum h K i j * admMomentum h K k l) ≠
        Real.sqrt h.det * ((h⁻¹ * K).trace ^ 2 - (h⁻¹ * K * h⁻¹ * K).trace) := by
  intro h K
  have hh_pos : h.PosDef := Matrix.PosDef.one
  have hh_symm : h.IsSymm := Matrix.isSymm_one
  have hK_symm : K.IsSymm := Matrix.isSymm_diagonal _
  have hdet : 0 < h.det := by simp [h]
  have hcontract := dewittMetric_contract_momentum hdet hh_symm hK_symm
  have htr1 : (h⁻¹ * K).trace = 3 := by
    simp only [h, K, inv_one, Matrix.one_mul, Matrix.trace_diagonal, Fin.sum_univ_three]
    norm_num
  have htr2 : (h⁻¹ * K * h⁻¹ * K).trace = 5 := by
    simp only [h, K, inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_three]
    norm_num
  rw [htr1, htr2] at hcontract
  simp only [h, Matrix.det_one, Real.sqrt_one, one_mul] at hcontract
  have hval :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        dewittMetric h i j k l * admMomentum h K i j * admMomentum h K k l) = -4 := by
    linarith
  refine ⟨hh_pos, hh_symm, hK_symm, hval, ?_⟩
  rw [hval, htr1, htr2]
  simp only [h, Matrix.det_one, Real.sqrt_one, one_mul]
  norm_num

/-! ### Section 3: Global One-Dimensionality and Exact Determinant Chain Rule -/

/-- Effective squared mass $m^2[h] = \frac{2}{3h}(R - 2\Lambda - 6\varrho)$ of the
one-dimensional bosonic Wheeler–DeWitt field. -/
@[expose] noncomputable def bosonMassSq (R Λ ϱ h : ℝ) : ℝ :=
  (2 / (3 * h)) * (R - 2 * Λ - 6 * ϱ)

/-- Definitional unfolding of `bosonMassSq`. -/
theorem bosonMassSq_def (R Λ ϱ h : ℝ) :
    bosonMassSq R Λ ϱ h = (2 / (3 * h)) * (R - 2 * Λ - 6 * ϱ) :=
  rfl

@[simp]
theorem bosonMassSq_eq (R Λ ϱ h : ℝ) :
    bosonMassSq R Λ ϱ h = 2 / (3 * h) * (R - 2 * Λ - 6 * ϱ) :=
  rfl

/-- Continuous linear functional representing the first Fréchet derivative of
$M \mapsto \psi(\det M)$ at $H$: $A \mapsto \psi'(\det H)\,(\det H)\,\mathrm{tr}(H^{-1} A)$. -/
@[expose] noncomputable def detCompFDeriv (ψ : ℝ → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  (deriv ψ H.det * H.det) •
    ({ toFun := Matrix.trace
       map_add' := Matrix.trace_add
       map_smul' := Matrix.trace_smul
       cont := continuous_id.matrix_trace } :
      Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ).comp
      (ContinuousLinearMap.mul ℝ (Matrix (Fin 3) (Fin 3) ℝ) H⁻¹)

/-- Definitional unfolding of `detCompFDeriv`. -/
theorem detCompFDeriv_def (ψ : ℝ → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    detCompFDeriv ψ H =
      (deriv ψ H.det * H.det) •
        ({ toFun := Matrix.trace
           map_add' := Matrix.trace_add
           map_smul' := Matrix.trace_smul
           cont := continuous_id.matrix_trace } :
          Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ).comp
          (ContinuousLinearMap.mul ℝ (Matrix (Fin 3) (Fin 3) ℝ) H⁻¹) :=
  rfl

@[simp]
theorem detCompFDeriv_apply (ψ : ℝ → ℝ) (H A : Matrix (Fin 3) (Fin 3) ℝ) :
    detCompFDeriv ψ H A = deriv ψ H.det * H.det * (H⁻¹ * A).trace :=
  rfl

/-- First Fréchet derivative of $M \mapsto \psi(\det M)$ at any invertible $3 \times 3$ matrix
$H$. -/
theorem hasFDerivAt_comp_det {ψ : ℝ → ℝ} {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : IsUnit H.det) (hψ : DifferentiableAt ℝ ψ H.det) :
    HasFDerivAt (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ ψ M.det) (detCompFDeriv ψ H) H := by
  have h1 :
      HasFDerivAt ψ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv ψ H.det)) H.det :=
    hψ.hasDerivAt.hasFDerivAt
  have h2 := Matrix.hasFDerivAt_det hH
  refine (h1.comp H h2).congr_fderiv ?_
  ext A
  change (H.det * (H⁻¹ * A).trace) * deriv ψ H.det = deriv ψ H.det * H.det * (H⁻¹ * A).trace
  ring

private lemma fderiv_comp_det_apply {ψ : ℝ → ℝ} {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : IsUnit H.det) (hψ : DifferentiableAt ℝ ψ H.det) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    fderiv ℝ (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ ψ M.det) H A =
      deriv ψ H.det * H.det * (H⁻¹ * A).trace := by
  rw [(hasFDerivAt_comp_det hH hψ).fderiv, detCompFDeriv_apply]

private lemma hasFDerivAt_matrix_inv {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : IsUnit H.det) :
    HasFDerivAt (Inv.inv : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin 3) (Fin 3) ℝ) H⁻¹ H⁻¹) H := by
  let u : (Matrix (Fin 3) (Fin 3) ℝ)ˣ :=
    ⟨H, H⁻¹, Matrix.mul_nonsing_inv H hH, Matrix.nonsing_inv_mul H hH⟩
  have hring := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hev : (Inv.inv : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) =ᶠ[nhds H]
      Ring.inverse := by
    have hopen : IsOpen {M : Matrix (Fin 3) (Fin 3) ℝ | M.det ≠ 0} :=
      isOpen_ne.preimage Matrix.differentiable_det.continuous
    filter_upwards [hopen.mem_nhds (IsUnit.ne_zero hH)] with M hM
    have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
    let uM : (Matrix (Fin 3) (Fin 3) ℝ)ˣ :=
      ⟨M, M⁻¹, Matrix.mul_nonsing_inv M hMu, Matrix.nonsing_inv_mul M hMu⟩
    exact (Ring.inverse_unit uM).symm
  exact hring.congr_of_eventuallyEq hev

private lemma fderiv_matrix_inv_apply {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : IsUnit H.det)
    (X : Matrix (Fin 3) (Fin 3) ℝ) :
    fderiv ℝ (Inv.inv : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) H X =
      -(H⁻¹ * X * H⁻¹) := by
  let e : @LinearEquiv ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
      (Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ)
      Matrix.addCommGroup.toAddCommMonoid Matrix.linftyOpNormedAddCommGroup.toAddCommMonoid
      Matrix.module Matrix.linftyOpNormedSpace.toModule :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ce : @ContinuousLinearEquiv ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
      (Matrix (Fin 3) (Fin 3) ℝ) instTopologicalSpaceMatrix
      Matrix.addCommGroup.toAddCommMonoid
      (Matrix (Fin 3) (Fin 3) ℝ) Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      Matrix.linftyOpNormedAddCommGroup.toAddCommMonoid
      Matrix.module Matrix.linftyOpNormedSpace.toModule :=
    e.toContinuousLinearEquiv
  have hcomp :=
    ce.symm.toContinuousLinearMap.hasFDerivAt.comp H
      ((hasFDerivAt_matrix_inv hH).comp H ce.toContinuousLinearMap.hasFDerivAt)
  change HasFDerivAt (Inv.inv : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) _ H at hcomp
  rw [hcomp.fderiv]
  rfl

/-- Exact second directional Fréchet derivative of $M \mapsto \psi(\det M)$ at any invertible
$3 \times 3$ matrix $H$ in directions $A, B$. -/
theorem secondDeriv_comp_det {ψ : ℝ → ℝ} {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : IsUnit H.det) (hψ : ContDiffAt ℝ 2 ψ H.det)
    (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    fderiv ℝ (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
        fderiv ℝ (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ ψ X.det) M A) H B =
      deriv (deriv ψ) H.det * (H.det) ^ 2 * (H⁻¹ * A).trace * (H⁻¹ * B).trace +
        deriv ψ H.det * H.det *
          ((H⁻¹ * A).trace * (H⁻¹ * B).trace - (H⁻¹ * A * H⁻¹ * B).trace) := by
  have hev :
      (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
          fderiv ℝ (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ ψ X.det) M A) =ᶠ[nhds H]
        fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ deriv ψ M.det * M.det * (M⁻¹ * A).trace := by
    have hψ_ev : ∀ᶠ y in nhds H.det, ContDiffAt ℝ 2 ψ y := hψ.eventually (by simp)
    have hdet_ev : ∀ᶠ M in nhds H, ContDiffAt ℝ 2 ψ M.det :=
      Matrix.differentiable_det.continuous.continuousAt.eventually hψ_ev
    have hopen : IsOpen {M : Matrix (Fin 3) (Fin 3) ℝ | M.det ≠ 0} :=
      isOpen_ne.preimage Matrix.differentiable_det.continuous
    filter_upwards [hdet_ev, hopen.mem_nhds (IsUnit.ne_zero hH)] with M hM_cd hM_det
    exact fderiv_comp_det_apply (isUnit_iff_ne_zero.mpr hM_det)
      (hM_cd.differentiableAt (by norm_num)) A
  have hdψ_diff : DifferentiableAt ℝ (deriv ψ) H.det :=
    (hψ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : HasFDerivAt (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ deriv ψ M.det)
      (detCompFDeriv (deriv ψ) H) H :=
    hasFDerivAt_comp_det hH hdψ_diff
  have hg2 := Matrix.hasFDerivAt_det hH
  have hg12 := hg1.mul hg2
  let traceMulRightA : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
    ({ toFun := Matrix.trace
       map_add' := Matrix.trace_add
       map_smul' := Matrix.trace_smul
       cont := continuous_id.matrix_trace } :
      Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ).comp
      ((ContinuousLinearMap.mul ℝ (Matrix (Fin 3) (Fin 3) ℝ)).flip A)
  have hg3 : HasFDerivAt (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ (M⁻¹ * A).trace)
      (traceMulRightA.comp
        (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin 3) (Fin 3) ℝ) H⁻¹ H⁻¹)) H :=
    traceMulRightA.hasFDerivAt.comp H (hasFDerivAt_matrix_inv hH)
  have hprod :
      HasFDerivAt
        (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ deriv ψ M.det * M.det * (M⁻¹ * A).trace) _ H :=
    hg12.mul hg3
  rw [(hprod.congr_of_eventuallyEq hev).fderiv]
  change (deriv ψ H.det * H.det) * (-(H⁻¹ * B * H⁻¹) * A).trace +
      (H⁻¹ * A).trace * (deriv ψ H.det * (H.det * (H⁻¹ * B).trace) +
        H.det * (deriv (deriv ψ) H.det * H.det * (H⁻¹ * B).trace)) =
    deriv (deriv ψ) H.det * (H.det) ^ 2 * (H⁻¹ * A).trace * (H⁻¹ * B).trace +
      deriv ψ H.det * H.det *
        ((H⁻¹ * A).trace * (H⁻¹ * B).trace - (H⁻¹ * A * H⁻¹ * B).trace)
  have htr_cyc : (-(H⁻¹ * B * H⁻¹) * A).trace = -(H⁻¹ * A * H⁻¹ * B).trace := by
    rw [Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc,
      Matrix.trace_mul_comm (H⁻¹ * B) (H⁻¹ * A)]
    simp only [Matrix.mul_assoc]
  rw [htr_cyc]
  ring

private lemma trace_mul_single (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (M * Matrix.single i j (1 : ℝ)).trace = M j i := by
  change ∑ a : Fin 3, (M * Matrix.single i j (1 : ℝ)) a a = M j i
  rw [Finset.sum_eq_single j]
  · simp [Matrix.mul_single_apply_same]
  · intro a _ ha
    simp [Matrix.mul_single_apply_of_ne, ha]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

private lemma trace_mul_single_mul_single (M N : Matrix (Fin 3) (Fin 3) ℝ)
    (i j k l : Fin 3) :
    (M * Matrix.single i j (1 : ℝ) * N * Matrix.single k l (1 : ℝ)).trace = M l i * N j k := by
  rw [trace_mul_single (M * Matrix.single i j (1 : ℝ) * N) k l, Matrix.mul_apply,
    Finset.sum_eq_single j]
  · simp [Matrix.mul_single_apply_same]
  · intro b _ hb
    simp [Matrix.mul_single_apply_of_ne, hb]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

private lemma sum_dewittMetric_contract_swap_inv {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hdet : 0 < H.det) (hsymm : H.IsSymm) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      dewittMetric H i j k l * H⁻¹ i l * H⁻¹ j k =
      (9 / 2 : ℝ) * (H.det) ^ (-(1 / 2 : ℝ)) := by
  have hunit : IsUnit H.det := isUnit_iff_ne_zero.mpr hdet.ne'
  have hmul : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hunit
  have hinv_mul : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hunit
  have hinv_symm : H⁻¹.IsSymm := isSymm_inv_of_isSymm hsymm
  have h1 :
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        H i k * H j l * H⁻¹ i l * H⁻¹ j k = 3 := by
    calc ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          H i k * H j l * H⁻¹ i l * H⁻¹ j k
        = ∑ i : Fin 3, ∑ j : Fin 3,
            (∑ k : Fin 3, H i k * H⁻¹ k j) * (∑ l : Fin 3, H j l * H⁻¹ l i) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hinv_symm.apply k j, hinv_symm.apply l i]
          ring
      _ = ∑ i : Fin 3, ∑ j : Fin 3,
            (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) j i := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Matrix.mul_apply, ← Matrix.mul_apply, hmul]
      _ = 3 := by
          simp [Matrix.one_apply]
  have h2 :
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        H i l * H j k * H⁻¹ i l * H⁻¹ j k = 9 := by
    have hA : ∑ i : Fin 3, ∑ l : Fin 3, H i l * H⁻¹ i l = 3 := by
      calc ∑ i : Fin 3, ∑ l : Fin 3, H i l * H⁻¹ i l
          = ∑ i : Fin 3, ∑ l : Fin 3, H i l * H⁻¹ l i := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hinv_symm.apply l i]
        _ = (H * H⁻¹).trace := by
            rw [trace_eq_sum_diag]
            simp only [Matrix.mul_apply]
        _ = 3 := by rw [hmul, Matrix.trace_one, Fintype.card_fin]; norm_num
    symm
    calc (9 : ℝ)
        = (∑ i : Fin 3, ∑ l : Fin 3, H i l * H⁻¹ i l) *
            (∑ j : Fin 3, ∑ k : Fin 3, H j k * H⁻¹ j k) := by
          rw [hA]
          norm_num
      _ = ∑ i : Fin 3, ∑ l : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            H i l * H⁻¹ i l * (H j k * H⁻¹ j k) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            H i l * H j k * H⁻¹ i l * H⁻¹ j k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          ring
  have h3 :
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        H i j * H k l * H⁻¹ i l * H⁻¹ j k = 3 := by
    symm
    calc (3 : ℝ)
        = (H⁻¹ * H).trace := by
            rw [hinv_mul, Matrix.trace_one, Fintype.card_fin]
            norm_num
      _ = ∑ l : Fin 3, ∑ i : Fin 3, H⁻¹ l i * H i l := by
            rw [trace_eq_sum_diag]
            simp only [Matrix.mul_apply]
      _ = ∑ l : Fin 3, ∑ i : Fin 3,
            H⁻¹ l i * ∑ k : Fin 3, H k l * (1 : Matrix (Fin 3) (Fin 3) ℝ) i k := by
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Matrix.one_apply]
      _ = ∑ l : Fin 3, ∑ i : Fin 3,
            H⁻¹ l i * ∑ k : Fin 3, H k l * ∑ j : Fin 3, H i j * H⁻¹ j k := by
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Matrix.mul_apply, hmul]
      _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            H i j * H k l * H⁻¹ i l * H⁻¹ j k := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hinv_symm.apply l i]
            ring
  have hfactor :
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        dewittMetric H i j k l * H⁻¹ i l * H⁻¹ j k =
        (1 / 2 : ℝ) * (H.det) ^ (-(1 / 2 : ℝ)) *
          ((∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
              H i k * H j l * H⁻¹ i l * H⁻¹ j k) +
            (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
              H i l * H j k * H⁻¹ i l * H⁻¹ j k) -
            (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
              H i j * H k l * H⁻¹ i l * H⁻¹ j k)) := by
    simp only [dewittMetric_def, add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hfactor, h1, h2, h3]
  ring

/-- Contraction of `-dewittMetric H` with the coordinate second partial derivatives of
$M \mapsto \psi(\det M)$ at a symmetric positive-determinant $3 \times 3$ matrix $H$:
$-G_{ijkl} \frac{\partial^2 \psi(\det H)}{\partial H_{ij} \partial H_{kl}} =
\frac{3}{2} (\det H)^{3/2} \psi''(\det H) + 6 (\det H)^{1/2} \psi'(\det H)$. -/
theorem neg_dewittMetric_contract_hessian_comp_det {ψ : ℝ → ℝ}
    {H : Matrix (Fin 3) (Fin 3) ℝ} (hdet : 0 < H.det) (hsymm : H.IsSymm)
    (hψ : ContDiffAt ℝ 2 ψ H.det) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      -dewittMetric H i j k l *
        fderiv ℝ (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
          fderiv ℝ (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ ψ X.det) M
            (Matrix.single i j 1)) H (Matrix.single k l 1) =
      (3 / 2 : ℝ) * (H.det) ^ (3 / 2 : ℝ) * deriv (deriv ψ) H.det +
        6 * (H.det) ^ (1 / 2 : ℝ) * deriv ψ H.det := by
  have hH : IsUnit H.det := isUnit_iff_ne_zero.mpr hdet.ne'
  have hinv_symm : H⁻¹.IsSymm := isSymm_inv_of_isSymm hsymm
  have hentry : ∀ i j k l : Fin 3,
      -dewittMetric H i j k l *
        fderiv ℝ (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
          fderiv ℝ (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ ψ X.det) M
            (Matrix.single i j 1)) H (Matrix.single k l 1) =
      -(deriv (deriv ψ) H.det * (H.det) ^ 2) * (dewittMetric H i j k l * H⁻¹ i j * H⁻¹ k l) -
        (deriv ψ H.det * H.det) *
          (dewittMetric H i j k l * H⁻¹ i j * H⁻¹ k l -
            dewittMetric H i j k l * H⁻¹ i l * H⁻¹ j k) := by
    intro i j k l
    rw [secondDeriv_comp_det hH hψ (Matrix.single i j 1) (Matrix.single k l 1),
      trace_mul_single H⁻¹ i j, trace_mul_single H⁻¹ k l,
      trace_mul_single_mul_single H⁻¹ H⁻¹ i j k l,
      hinv_symm.apply i j, hinv_symm.apply k l, hinv_symm.apply i l]
    ring
  have hsplit :
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        -dewittMetric H i j k l *
          fderiv ℝ (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
            fderiv ℝ (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ ψ X.det) M
              (Matrix.single i j 1)) H (Matrix.single k l 1) =
        -(deriv (deriv ψ) H.det * (H.det) ^ 2) *
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            dewittMetric H i j k l * H⁻¹ i j * H⁻¹ k l) -
        (deriv ψ H.det * H.det) *
          ((∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
              dewittMetric H i j k l * H⁻¹ i j * H⁻¹ k l) -
            (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
              dewittMetric H i j k l * H⁻¹ i l * H⁻¹ j k)) := by
    simp only [hentry, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsplit, dewittMetric_contract_inv hdet hsymm, sum_dewittMetric_contract_swap_inv hdet hsymm]
  have hpow32 : (H.det) ^ (2 : ℝ) * (H.det) ^ (-(1 / 2 : ℝ)) = (H.det) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hdet]
    norm_num
  have hpow12 : H.det * (H.det) ^ (-(1 / 2 : ℝ)) = (H.det) ^ (1 / 2 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one H.det]
    rw [← Real.rpow_add hdet]
    norm_num
  have hsq : (H.det) ^ 2 = (H.det) ^ (2 : ℝ) := (Real.rpow_two H.det).symm
  calc -(deriv (deriv ψ) H.det * (H.det) ^ 2) * (-(3 / 2 : ℝ) * (H.det) ^ (-(1 / 2 : ℝ))) -
        deriv ψ H.det * H.det *
          (-(3 / 2 : ℝ) * (H.det) ^ (-(1 / 2 : ℝ)) - (9 / 2 : ℝ) * (H.det) ^ (-(1 / 2 : ℝ)))
      = (3 / 2 : ℝ) * ((H.det) ^ (2 : ℝ) * (H.det) ^ (-(1 / 2 : ℝ))) * deriv (deriv ψ) H.det +
          6 * (H.det * (H.det) ^ (-(1 / 2 : ℝ))) * deriv ψ H.det := by
          rw [hsq]
          ring
    _ = (3 / 2 : ℝ) * (H.det) ^ (3 / 2 : ℝ) * deriv (deriv ψ) H.det +
          6 * (H.det) ^ (1 / 2 : ℝ) * deriv ψ H.det := by
          rw [hpow32, hpow12]

/-- Liouville equivalence for the repaired one-dimensional Wheeler–DeWitt equation: for $h > 0$
and $C^2$ wave function $\psi$, $\psi''(h) + \frac{4}{h}\psi'(h) + m^2 \psi(h) = 0$ if and
only if $(h^2 \psi)''(h) + \left(m^2 - \frac{2}{h^2}\right)(h^2 \psi)(h) = 0$. -/
theorem wheelerDeWitt_repaired_liouville {ψ : ℝ → ℝ} {h mSq : ℝ}
    (hh : 0 < h) (hψ : ContDiffAt ℝ 2 ψ h) :
    deriv (deriv ψ) h + (4 / h) * deriv ψ h + mSq * ψ h = 0 ↔
      deriv (deriv (fun x ↦ x ^ 2 * ψ x)) h + (mSq - 2 / h ^ 2) * (h ^ 2 * ψ h) = 0 := by
  have hψ_ev : ∀ᶠ x in nhds h, ContDiffAt ℝ 2 ψ x := hψ.eventually (by simp)
  have hd_ev : (fun x : ℝ ↦ deriv (fun y : ℝ ↦ y ^ 2 * ψ y) x) =ᶠ[nhds h]
      fun x : ℝ ↦ 2 * x * ψ x + x ^ 2 * deriv ψ x := by
    filter_upwards [hψ_ev] with x hx
    have hx_diff : DifferentiableAt ℝ ψ x := hx.differentiableAt (by norm_num)
    have hmul := (hasDerivAt_pow 2 x).mul hx_diff.hasDerivAt
    change deriv ((fun y : ℝ ↦ y ^ 2) * ψ) x = 2 * x * ψ x + x ^ 2 * deriv ψ x
    rw [hmul.deriv]
    ring
  have hderiv_eq : deriv (deriv (fun x : ℝ ↦ x ^ 2 * ψ x)) h =
      deriv (fun x : ℝ ↦ 2 * x * ψ x + x ^ 2 * deriv ψ x) h :=
    Filter.EventuallyEq.deriv_eq hd_ev
  have hψ_diff : DifferentiableAt ℝ ψ h := hψ.differentiableAt (by norm_num)
  have hdψ_diff : DifferentiableAt ℝ (deriv ψ) h :=
    (hψ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x * ψ x) (2 * ψ h + 2 * h * deriv ψ h) h := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 h := by
      simpa using (hasDerivAt_id h).const_mul 2
    convert hlin.mul hψ_diff.hasDerivAt using 1
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 * deriv ψ x)
      (2 * h * deriv ψ h + h ^ 2 * deriv (deriv ψ) h) h := by
    convert (hasDerivAt_pow 2 h).mul hdψ_diff.hasDerivAt using 1
    norm_num
  have h12 : HasDerivAt (fun x : ℝ ↦ 2 * x * ψ x + x ^ 2 * deriv ψ x)
      ((2 * ψ h + 2 * h * deriv ψ h) + (2 * h * deriv ψ h + h ^ 2 * deriv (deriv ψ) h)) h :=
    HasDerivAt.add h1 h2
  have hsum_deriv : deriv (fun x : ℝ ↦ 2 * x * ψ x + x ^ 2 * deriv ψ x) h =
      h ^ 2 * deriv (deriv ψ) h + 4 * h * deriv ψ h + 2 * ψ h := by
    rw [h12.deriv]
    ring
  rw [hderiv_eq, hsum_deriv]
  have hh_ne : h ≠ 0 := hh.ne'
  have hh2_ne : h ^ 2 ≠ 0 := pow_ne_zero 2 hh_ne
  have hid : h ^ 2 * deriv (deriv ψ) h + 4 * h * deriv ψ h + 2 * ψ h +
      (mSq - 2 / h ^ 2) * (h ^ 2 * ψ h) =
      h ^ 2 * (deriv (deriv ψ) h + (4 / h) * deriv ψ h + mSq * ψ h) := by
    field_simp [hh_ne, hh2_ne]
    ring
  rw [hid, mul_eq_zero]
  simp [hh2_ne]

/-- Equivalence between the full superspatial Wheeler–DeWitt equation applied to
$\Psi[H] = \psi(\det H)$ on symmetric positive-determinant $3 \times 3$ metrics and the
repaired one-dimensional radial equation with effective squared mass `bosonMassSq R Λ ϱ H.det`. -/
theorem wheelerDeWitt_comp_det_iff {ψ : ℝ → ℝ} {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hdet : 0 < H.det) (hsymm : H.IsSymm) (hψ : ContDiffAt ℝ 2 ψ H.det)
    (R Λ ϱ : ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      -dewittMetric H i j k l *
        fderiv ℝ (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
          fderiv ℝ (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ ψ X.det) M
            (Matrix.single i j 1)) H (Matrix.single k l 1)) +
      Real.sqrt H.det * (R - 2 * Λ - 6 * ϱ) * ψ H.det = 0 ↔
      deriv (deriv ψ) H.det + (4 / H.det) * deriv ψ H.det +
        bosonMassSq R Λ ϱ H.det * ψ H.det = 0 := by
  rw [neg_dewittMetric_contract_hessian_comp_det hdet hsymm hψ, bosonMassSq_def]
  have hsqrt : Real.sqrt H.det = (H.det) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow H.det
  have hpow : (H.det) ^ (3 / 2 : ℝ) = (H.det) ^ (1 / 2 : ℝ) * H.det := by
    conv_rhs => rhs; rw [← Real.rpow_one H.det]
    rw [← Real.rpow_add hdet]
    norm_num
  have hdet_ne : H.det ≠ 0 := hdet.ne'
  have hrpow_pos : 0 < (H.det) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hdet (1 / 2)
  have hpref_ne : (3 / 2 : ℝ) * (H.det) ^ (3 / 2 : ℝ) ≠ 0 :=
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos hdet (3 / 2))).ne'
  have hid :
      (3 / 2 : ℝ) * (H.det) ^ (3 / 2 : ℝ) * deriv (deriv ψ) H.det +
        6 * (H.det) ^ (1 / 2 : ℝ) * deriv ψ H.det +
        Real.sqrt H.det * (R - 2 * Λ - 6 * ϱ) * ψ H.det =
        ((3 / 2 : ℝ) * (H.det) ^ (3 / 2 : ℝ)) *
          (deriv (deriv ψ) H.det + (4 / H.det) * deriv ψ H.det +
            (2 / (3 * H.det)) * (R - 2 * Λ - 6 * ϱ) * ψ H.det) := by
    rw [hsqrt, hpow]
    field_simp [hdet_ne, hrpow_pos.ne']
    ring
  rw [hid, mul_eq_zero]
  simp [hpref_ne]

/-- Counterexample showing that for the symmetric positive-definite $3 \times 3$ metric
$H = \begin{pmatrix} 2 & 1 & 0 \\ 1 & 2 & 0 \\ 0 & 0 & 1 \end{pmatrix}$ (whose $(0, 1)$
entry is nonzero, so $t \mapsto ((H + t A)_{01})^{-1}$ is differentiable at $t = 0$), neither
$\delta h^{ij} = -\frac{h^{ij}}{h}\delta h$ nor the entrywise reciprocal formula
$\delta h^{ij} = \delta(1/h_{ij})$ agrees with the true matrix inverse differential
$\delta(h^{-1}) = -h^{-1}(\delta h)h^{-1}$. -/
theorem inv_entrywise_ne_matrix_inv_counterexample :
    let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1, 0], ![1, 2, 0], ![0, 0, 1]]
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]
    H.PosDef ∧ H.IsSymm ∧ A.IsSymm ∧
      DifferentiableAt ℝ (fun t : ℝ ↦ ((H + t • A) 0 1)⁻¹) 0 ∧
      (fderiv ℝ (Inv.inv : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) H 1) 0 0 ≠
        (-(H.det)⁻¹ • (H.det * (H⁻¹ * 1).trace) • H⁻¹) 0 0 ∧
      (fderiv ℝ (Inv.inv : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) H A) 0 1 ≠
        deriv (fun t : ℝ ↦ ((H + t • A) 0 1)⁻¹) 0 := by
  intro H A
  have hH_symm : H.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hA_symm : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hH_pos : H.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hH_symm, fun x hx ↦ ?_⟩
    have hsum : star x ⬝ᵥ H.mulVec x =
        (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, Fin.sum_univ_three]
      simp [H]
      ring
    rw [hsum]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hx
      ext i
      fin_cases i <;> simp [h0]
    rcases hne with h0 | h1 | h2
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      positivity
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      positivity
    · have : 0 < x 2 ^ 2 := sq_pos_of_ne_zero h2
      positivity
  have hH_det : H.det = 3 := by
    rw [Matrix.det_fin_three]
    norm_num [H]
  have hH_unit : IsUnit H.det := by
    rw [hH_det]
    norm_num
  let Hinv : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![2 / 3, -1 / 3, 0], ![-1 / 3, 2 / 3, 0], ![0, 0, 1]]
  have hH_mul_inv : H * Hinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H, Hinv, Matrix.mul_apply, Fin.sum_univ_three]
  have hinv_eq : H⁻¹ = Hinv := Matrix.inv_eq_right_inv hH_mul_inv
  have hfd_one :
      (fderiv ℝ (Inv.inv : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) H 1) 0 0 =
        -(5 / 9 : ℝ) := by
    rw [fderiv_matrix_inv_apply hH_unit 1, Matrix.neg_apply, Matrix.mul_one, hinv_eq]
    norm_num [Hinv, Matrix.mul_apply, Fin.sum_univ_three]
  have hclaimed_one : (-(H.det)⁻¹ • (H.det * (H⁻¹ * 1).trace) • H⁻¹) 0 0 = -(14 / 9 : ℝ) := by
    have htr : (H⁻¹ * 1).trace = 7 / 3 := by
      rw [Matrix.mul_one, hinv_eq, Matrix.trace_fin_three]
      norm_num [Hinv]
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, htr, hH_det, hinv_eq]
    norm_num [Hinv]
  have hfd_A :
      (fderiv ℝ (Inv.inv : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) H A) 0 1 =
        -(5 / 9 : ℝ) := by
    rw [fderiv_matrix_inv_apply hH_unit A, Matrix.neg_apply, hinv_eq]
    norm_num [Hinv, A, Matrix.mul_apply, Fin.sum_univ_three]
  have hentry_hd : HasDerivAt (fun t : ℝ ↦ ((H + t • A) 0 1)⁻¹) (-1 : ℝ) 0 := by
    have hfun : (fun t : ℝ ↦ ((H + t • A) 0 1)⁻¹) = fun t : ℝ ↦ (1 + t)⁻¹ := by
      ext t
      have hH01 : H 0 1 = 1 := rfl
      have hA01 : A 0 1 = 1 := rfl
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hH01, hA01, mul_one]
    rw [hfun]
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t) (0 + 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))
    convert hlin.inv (by norm_num : (1 + (0 : ℝ)) ≠ 0) using 1
    norm_num
  refine ⟨hH_pos, hH_symm, hA_symm, hentry_hd.differentiableAt, ?_, ?_⟩
  · rw [hfd_one, hclaimed_one]
    norm_num
  · rw [hfd_A, hentry_hd.deriv]
    norm_num

/-- Counterexample showing that for the positive-definite $3 \times 3$ metric
$H = \mathrm{diag}(1, 2, 3)$ and $\psi = \mathrm{id}$, contracting $-G_{ijkl}$ with the
coordinate Hessian of $M \mapsto \psi(\det M)$ equals $6\sqrt{6} \neq 0$, refuting the
reduced expression $\frac{3}{2} h^{3/2} \psi''(h)$ that omits $6 h^{1/2} \psi'(h)$. -/
theorem wheelerDeWitt_det_reduction_counterexample :
    let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
    let ψ : ℝ → ℝ := id
    H.PosDef ∧ H.IsSymm ∧
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        -dewittMetric H i j k l *
          fderiv ℝ (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
            fderiv ℝ (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ ψ X.det) M
              (Matrix.single i j 1)) H (Matrix.single k l 1)) =
        6 * Real.sqrt 6 ∧
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        -dewittMetric H i j k l *
          fderiv ℝ (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
            fderiv ℝ (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ ψ X.det) M
              (Matrix.single i j 1)) H (Matrix.single k l 1)) ≠
        (3 / 2 : ℝ) * (H.det) ^ (3 / 2 : ℝ) * deriv (deriv ψ) H.det := by
  intro H ψ
  have hH_eq : H = Matrix.diagonal fun i : Fin 3 ↦ (i : ℝ) + 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [H]
  have hH_pos : H.PosDef := by
    rw [hH_eq, Matrix.posDef_diagonal_iff]
    intro i
    positivity
  have hH_symm : H.IsSymm := Matrix.isSymm_diagonal ![1, 2, 3]
  have hH_det : H.det = 6 := by
    rw [hH_eq, Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num
  have hdet_pos : 0 < H.det := by
    rw [hH_det]
    norm_num
  have hψ_cd : ContDiffAt ℝ 2 ψ H.det := contDiffAt_id
  have hcontract := neg_dewittMetric_contract_hessian_comp_det hdet_pos hH_symm hψ_cd
  have hd1 : deriv ψ H.det = 1 := by
    simp [ψ]
  have hd2 : deriv (deriv ψ) H.det = 0 := by
    have hfun : deriv ψ = fun _ : ℝ ↦ 1 := by
      ext x
      simp [ψ]
    rw [hfun]
    simp
  rw [hd1, hd2, hH_det, ← Real.sqrt_eq_rpow] at hcontract
  have hval :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        -dewittMetric H i j k l *
          fderiv ℝ (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
            fderiv ℝ (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ ψ X.det) M
              (Matrix.single i j 1)) H (Matrix.single k l 1)) =
        6 * Real.sqrt 6 := by
    linarith
  refine ⟨hH_pos, hH_symm, hval, ?_⟩
  rw [hval, hd2]
  simp only [mul_zero, ne_eq]
  positivity

end Papers.arxiv_0803_1533

end
