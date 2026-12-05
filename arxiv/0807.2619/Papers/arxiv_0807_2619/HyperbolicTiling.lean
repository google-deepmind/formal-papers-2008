module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. G. Barriuso, J. J. Monzon, L. L.
   Sanchez-Soto, A. F. Costa, "Escherlike quasiperiodic heterostructures", arXiv:0807.2619 (v1),
   https://arxiv.org/abs/0807.2619. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0807_2619.Defs
public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.GaussBonnet
public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.Triangle.Basic
public import TauCeti.GroupTheory.TriangleGroup.Signatures
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Hyperbolic Tilings, Fuchsian Triangle Generators, and Ideal Triangle Geometry

This module formalizes the geometric and algebraic properties of the hyperbolic tessellations and
Fuchsian generators from Barriuso, Monzón, Sánchez-Soto, and Costa, *Escherlike quasiperiodic
heterostructures* (`arXiv:0807.2619v1`, lines 209–338, Eq. (7)):

1. **Euclidean vs. Hyperbolic Regular Tessellations $\{p, q\}$**:
   * Classification of all regular Euclidean tessellations satisfying $(p - 2)(q - 2) = 4$ into
     $\{4, 4\}$, $\{6, 3\}$, and $\{3, 6\}$, bridge to `TauCeti.orbifoldEulerChar`, and proof
     that the hyperbolic condition $(p - 2)(q - 2) > 4$ admits infinitely many pairs $\{p, q\}$.
2. **Fuchsian Generators $\mathsf{A}$ and $\mathsf{B}$ (Eq. (7), `\label{mattrian}`)**:
   * Membership in $\mathrm{SU}(1,1)$, trace, discriminant, parabolic/elliptic classification,
     projective involution $\mathsf{B}^2 = -I$, fixed points of $\mathsf{A}$ and $\mathsf{B}$,
     nilpotent decomposition $\mathsf{A} = I + \frac{1}{\sqrt{3}}\mathsf{N}$, closed-form integer
     powers $\mathsf{A}^k$, and $\mathrm{Tr}(\mathsf{B}\mathsf{A}^k) = -2k$.
3. **Fundamental Ideal Equilateral Triangle and Hyperbolic Area $\pi$**:
   * Explicit coordinates, unit-circle membership, equilateral chord lengths $\sqrt{3}$, origin
     barycenter, fixed-point characterization for $\mathsf{A}$, $\mathsf{A}\mathsf{B}$, and
     $\mathsf{B}\mathsf{A}$, side-pairing actions, and hyperbolic area $\pi$.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_0807_2619

open Complex Matrix MeasureTheory
open scoped Matrix ComplexConjugate UpperHalfPlane OnePoint

/-! ## 1. Euclidean vs. Hyperbolic Regular Tessellations $\{p, q\}$ -/

/-- The regular Euclidean tessellation condition $p \ge 3$, $q \ge 3$, $(p - 2)(q - 2) = 4$ holds
if and only if $(p, q)$ is $\{4, 4\}$, $\{6, 3\}$, or $\{3, 6\}$ (`prlv1.tex:216–221`). -/
theorem isEuclideanRegularTiling_iff_cases (p q : ℕ) :
    IsEuclideanRegularTiling p q ↔ (p, q) = (4, 4) ∨ (p, q) = (6, 3) ∨ (p, q) = (3, 6) := by
  rw [isEuclideanRegularTiling_iff]
  constructor
  · rintro ⟨hp, hq, hmul⟩
    have hp6 : p ≤ 6 := by
      have := Nat.le_mul_of_pos_right (p - 2) (show 0 < q - 2 by omega); omega
    have hq6 : q ≤ 6 := by
      have := Nat.le_mul_of_pos_left (q - 2) (show 0 < p - 2 by omega); omega
    interval_cases p <;> interval_cases q <;> simp_all
  · rintro (h | h | h) <;> rcases h with ⟨rfl, rfl⟩ <;> decide

private lemma orbifoldEulerChar_two_eq {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    TauCeti.orbifoldEulerChar 2 p q =
      (4 - (((p - 2) * (q - 2) : ℕ) : ℚ)) / (2 * (p : ℚ) * (q : ℚ)) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp2 : ((p - 2 : ℕ) : ℚ) = (p : ℚ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hq2 : ((q - 2 : ℕ) : ℚ) = (q : ℚ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [TauCeti.orbifoldEulerChar_def, Nat.cast_mul, hp2, hq2]
  field_simp [hp0, hq0]; ring

/-- For $p, q \ge 3$, $\{p, q\}$ is a regular Euclidean tessellation iff the triangle orbifold
Euler characteristic $\chi(2, p, q)$ vanishes (`prlv1.tex:216–221`). -/
theorem isEuclideanRegularTiling_iff_orbifoldEulerChar_eq_zero {p q : ℕ}
    (hp : 3 ≤ p) (hq : 3 ≤ q) :
    IsEuclideanRegularTiling p q ↔ TauCeti.orbifoldEulerChar 2 p q = 0 := by
  rw [isEuclideanRegularTiling_iff, orbifoldEulerChar_two_eq hp hq]
  have hden : (0 : ℚ) < 2 * (p : ℚ) * (q : ℚ) := by positivity
  rw [div_eq_zero_iff, sub_eq_zero]
  refine ⟨fun ⟨_, _, h⟩ => Or.inl (by exact_mod_cast h.symm), ?_⟩
  rintro (h | h)
  · exact ⟨hp, hq, by exact_mod_cast h.symm⟩
  · linarith

/-- For $p, q \ge 3$, $\{p, q\}$ is a regular Euclidean tessellation iff
$(2, \min(p, q), \max(p, q))$ is a Euclidean signature (`prlv1.tex:216–221`). -/
theorem isEuclideanRegularTiling_iff_isEuclideanSignature {p q : ℕ}
    (hp : 3 ≤ p) (hq : 3 ≤ q) :
    IsEuclideanRegularTiling p q ↔ TauCeti.IsEuclideanSignature 2 (min p q) (max p q) := by
  rw [TauCeti.isEuclideanSignature_iff (by omega) (by omega) (by omega)]
  rcases le_total p q with hpq | hqp
  · rw [min_eq_left hpq, max_eq_right hpq]
    exact isEuclideanRegularTiling_iff_orbifoldEulerChar_eq_zero hp hq
  · rw [min_eq_right hqp, max_eq_left hqp]
    have hcomm : TauCeti.orbifoldEulerChar 2 q p = TauCeti.orbifoldEulerChar 2 p q := by
      simp only [TauCeti.orbifoldEulerChar_def]; ring
    rw [hcomm]
    exact isEuclideanRegularTiling_iff_orbifoldEulerChar_eq_zero hp hq

/-- For $p, q \ge 3$, $\{p, q\}$ is a regular hyperbolic tessellation iff the triangle orbifold
Euler characteristic $\chi(2, p, q)$ is strictly negative (`prlv1.tex:223–225`). -/
theorem isHyperbolicRegularTiling_iff_orbifoldEulerChar_lt_zero {p q : ℕ}
    (hp : 3 ≤ p) (hq : 3 ≤ q) :
    IsHyperbolicRegularTiling p q ↔ TauCeti.orbifoldEulerChar 2 p q < 0 := by
  rw [isHyperbolicRegularTiling_iff, orbifoldEulerChar_two_eq hp hq]
  have hden : (0 : ℚ) < 2 * (p : ℚ) * (q : ℚ) := by positivity
  rw [div_lt_iff₀ hden, zero_mul]
  refine ⟨fun ⟨_, _, h⟩ => ?_, fun hlt => ⟨hp, hq, ?_⟩⟩
  · have : (4 : ℚ) < (((p - 2) * (q - 2) : ℕ) : ℚ) := by exact_mod_cast h
    linarith
  · have : (4 : ℚ) < (((p - 2) * (q - 2) : ℕ) : ℚ) := by linarith
    exact_mod_cast this

/-- Every pair $\{p, q\}$ with $p \ge 3$ and $q \ge 7$ defines a regular hyperbolic tessellation
(`prlv1.tex:223–225`). -/
theorem isHyperbolicRegularTiling_of_ge (p q : ℕ) (hp : 3 ≤ p) (hq : 7 ≤ q) :
    IsHyperbolicRegularTiling p q := by
  rw [isHyperbolicRegularTiling_iff]
  have hle := Nat.mul_le_mul (by omega : 1 ≤ p - 2) (by omega : 5 ≤ q - 2)
  exact ⟨hp, by omega, by omega⟩

/-- There exist infinitely many regular hyperbolic tessellations $\{p, q\}$
(`prlv1.tex:223–225`). -/
theorem infinite_hyperbolicRegularTilings :
    {pq : ℕ × ℕ | IsHyperbolicRegularTiling pq.1 pq.2}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (3, n + 7)) ?_ ?_
  · intro a b hab; simpa using congrArg Prod.snd hab
  · exact fun n => isHyperbolicRegularTiling_of_ge 3 (n + 7) (by omega) (by omega)

/-! ## 2. Fuchsian Generators $\mathsf{A}$ and $\mathsf{B}$ (Eq. (7), `\label{mattrian}`) -/

private lemma sqrt3_pos : (0 : ℝ) < Real.sqrt 3 := by positivity

private lemma sqrt3_ne_zero : (Real.sqrt 3 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt sqrt3_pos)

private lemma sqrt3_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  norm_cast; exact Real.sq_sqrt (by norm_num)

private lemma sqrt3_pow_three : (Real.sqrt 3 : ℂ) ^ 3 = 3 * (Real.sqrt 3 : ℂ) := by
  rw [pow_succ, sqrt3_sq]

private lemma I_pow_three : Complex.I ^ 3 = -Complex.I := by
  rw [pow_succ, Complex.I_sq, neg_one_mul]

private lemma ext_fin_two {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma mul_apply_fin_two (M N : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (M * N) i j = M i 0 * N 0 j + M i 1 * N 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma transferFun_eq_of_mul_eq {M : Matrix (Fin 2) (Fin 2) ℂ} {z w : ℂ}
    (hden : M 0 0 + M 0 1 * z ≠ 0)
    (heq : M 1 0 + M 1 1 * z = w * (M 0 0 + M 0 1 * z)) :
    transferFun M z = w := by
  rw [transferFun_def]; exact (div_eq_iff hden).mpr heq

private lemma transferFun_eq_self_iff_of_sq {M : Matrix (Fin 2) (Fin 2) ℂ} {w : ℂ}
    (h00 : M 0 0 ≠ 0) (h01 : M 0 1 ≠ 0) (hw : M 0 0 + M 0 1 * w ≠ 0)
    (hfac : ∀ z : ℂ, M 1 0 + M 1 1 * z - z * (M 0 0 + M 0 1 * z) = -M 0 1 * (z - w) ^ 2) :
    ∀ z : ℂ, transferFun M z = z ↔ z = w := by
  intro z; rw [transferFun_def]; constructor
  · intro hz
    by_cases hden : M 0 0 + M 0 1 * z = 0
    · rw [hden, div_zero] at hz; subst hz; simp [h00] at hden
    · have hsub : M 1 0 + M 1 1 * z - z * (M 0 0 + M 0 1 * z) = 0 :=
        sub_eq_zero.mpr ((div_eq_iff hden).mp hz)
      rw [hfac z, neg_mul, neg_eq_zero, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at hsub
      exact hsub.resolve_left h01
  · rintro rfl; refine (div_eq_iff hw).mpr (sub_eq_zero.mp ?_)
    rw [hfac z, sub_self, sq, mul_zero, mul_zero]

/-- The generator $\mathsf{A}$ in Eq. (7) has unit determinant $\det \mathsf{A} = 1$. -/
theorem det_matrixA : matrixA.det = 1 := by
  rw [det_fin_two, matrixA_apply_zero_zero, matrixA_apply_zero_one,
    matrixA_apply_one_zero, matrixA_apply_one_one]
  field_simp [sqrt3_ne_zero]; ring_nf; simp only [Complex.I_sq, sqrt3_sq]; ring

/-- The generator $\mathsf{A}$ belongs to $\mathrm{SU}(1,1)$ (`prlv1.tex:262–271`, Eq. (7)). -/
theorem isSU11_matrixA : IsSU11 matrixA := by
  rw [isSU11_iff]; refine ⟨by simp, by simp [sub_eq_add_neg, neg_div], det_matrixA⟩

/-- The generator $\mathsf{A}$ has trace $\mathrm{Tr}(\mathsf{A}) = 2$ (`prlv1.tex:262–271`). -/
theorem trace_matrixA : matrixA.trace = 2 := by
  rw [trace_fin_two, matrixA_apply_zero_zero, matrixA_apply_one_one]; ring

/-- The trace discriminant $[\mathrm{Tr}(\mathsf{A})]^2 - 4$ of $\mathsf{A}$ vanishes. -/
theorem traceDiscr_matrixA : traceDiscr matrixA = 0 := by
  rw [traceDiscr_apply, trace_matrixA]; norm_num

/-- The generator $\mathsf{A}$ induces a parabolic $\mathrm{SU}(1,1)$ action
(`prlv1.tex:259–271`). -/
theorem isParabolicAction_matrixA : IsParabolicAction matrixA := by
  rw [isParabolicAction_iff, trace_matrixA, matrixA_apply_zero_one]
  exact ⟨by norm_num, one_div_ne_zero sqrt3_ne_zero⟩

/-- The generator $\mathsf{A}$ is parabolic in the sense of `Matrix.IsParabolic`. -/
theorem isParabolic_matrixA : matrixA.IsParabolic := by
  refine ⟨?_, by rw [discr_fin_two, trace_matrixA, det_matrixA]; ring⟩
  rintro ⟨c, hc⟩
  have h01 := congrFun (congrFun hc 0) 1
  simp only [scalar_apply, diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    matrixA_apply_zero_one] at h01
  exact one_div_ne_zero sqrt3_ne_zero h01.symm

/-- The generator $\mathsf{B}$ in Eq. (7) has unit determinant $\det \mathsf{B} = 1$. -/
theorem det_matrixB : matrixB.det = 1 := by
  rw [det_fin_two, matrixB_apply_zero_zero, matrixB_apply_zero_one,
    matrixB_apply_one_zero, matrixB_apply_one_one]
  field_simp [sqrt3_ne_zero]; ring_nf; simp only [Complex.I_sq, sqrt3_sq]; ring

/-- The generator $\mathsf{B}$ belongs to $\mathrm{SU}(1,1)$ (`prlv1.tex:273–280`, Eq. (7)). -/
theorem isSU11_matrixB : IsSU11 matrixB := by
  rw [isSU11_iff]; refine ⟨by simp, by simp [neg_div], det_matrixB⟩

/-- The matrix $\mathsf{B}$ is traceless: $\mathrm{Tr}(\mathsf{B}) = 0$ (`prlv1.tex:273–280`). -/
theorem trace_matrixB : matrixB.trace = 0 := by
  rw [trace_fin_two, matrixB_apply_zero_zero, matrixB_apply_one_one]; ring

/-- The trace discriminant $[\mathrm{Tr}(\mathsf{B})]^2 - 4$ of $\mathsf{B}$ equals $-4$. -/
theorem traceDiscr_matrixB : traceDiscr matrixB = -4 := by
  rw [traceDiscr_apply, trace_matrixB]; norm_num

/-- The generator $\mathsf{B}$ induces an elliptic $\mathrm{SU}(1,1)$ action
(`prlv1.tex:258–280`). -/
theorem isEllipticAction_matrixB : IsEllipticAction matrixB := by
  rw [isEllipticAction_iff, trace_matrixB]; norm_num

/-- Projective involution identity $\mathsf{B}\mathsf{B} = -I$ (`prlv1.tex:286–287`). -/
theorem matrixB_mul_self : matrixB * matrixB = -1 := by
  refine ext_fin_two ?_ ?_ ?_ ?_
  · rw [mul_apply_fin_two, Matrix.neg_apply, Matrix.one_apply_eq,
      matrixB_apply_zero_zero, matrixB_apply_zero_one, matrixB_apply_one_zero]
    field_simp [sqrt3_ne_zero]; ring_nf; simp only [Complex.I_sq, sqrt3_sq]; ring
  · rw [mul_apply_fin_two, Matrix.neg_apply, Matrix.one_apply_ne (by decide),
      matrixB_apply_zero_zero, matrixB_apply_zero_one, matrixB_apply_one_one]; ring
  · rw [mul_apply_fin_two, Matrix.neg_apply, Matrix.one_apply_ne (by decide),
      matrixB_apply_one_zero, matrixB_apply_zero_zero, matrixB_apply_one_one]; ring
  · rw [mul_apply_fin_two, Matrix.neg_apply, Matrix.one_apply_eq,
      matrixB_apply_one_zero, matrixB_apply_zero_one, matrixB_apply_one_one]
    field_simp [sqrt3_ne_zero]; ring_nf; simp only [Complex.I_sq, sqrt3_sq]; ring

/-- Projective involution identity $\mathsf{B}^2 = -I$ (`prlv1.tex:286–287`). -/
theorem matrixB_sq : matrixB ^ 2 = -1 := by rw [sq, matrixB_mul_self]

/-- The matrix inverse of $\mathsf{B}$ satisfies $\mathsf{B}^{-1} = -\mathsf{B}$. -/
theorem matrixB_inv : matrixB⁻¹ = -matrixB := by
  refine inv_eq_right_inv ?_; rw [mul_neg, matrixB_mul_self, neg_neg]

/-- Because $\mathsf{B}^{-1} = -\mathsf{B}$, the Möbius action of $\mathsf{B}^{-1}$ coincides
with that of $\mathsf{B}$ (`prlv1.tex:286–287`). -/
theorem transferFun_matrixB_inv (z : ℂ) :
    transferFun matrixB⁻¹ z = transferFun matrixB z := by
  rw [matrixB_inv, transferFun_def, transferFun_def]; simp only [Matrix.neg_apply]
  rw [show -matrixB 1 0 + -matrixB 1 1 * z = -(matrixB 1 0 + matrixB 1 1 * z) by ring,
      show -matrixB 0 0 + -matrixB 0 1 * z = -(matrixB 0 0 + matrixB 0 1 * z) by ring,
      neg_div_neg_eq]

/-- The Möbius action of $\mathsf{B}$ is an involution on $\mathbb{C} \setminus \{2i\}$
(`prlv1.tex:286–287`). -/
theorem transferFun_matrixB_involutive {z : ℂ} (hz : z ≠ 2 * Complex.I) :
    transferFun matrixB (transferFun matrixB z) = z := by
  have hs0 := sqrt3_ne_zero
  have hden1 : 2 * Complex.I - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hB : ∀ w : ℂ, transferFun matrixB w = (-1 - 2 * Complex.I * w) / (2 * Complex.I - w) := by
    intro w; rw [transferFun_def, matrixB_apply_zero_zero, matrixB_apply_zero_one,
      matrixB_apply_one_zero, matrixB_apply_one_one]; field_simp [hs0]; ring
  rw [hB z, hB]
  have hden2 : 2 * Complex.I - (-1 - 2 * Complex.I * z) / (2 * Complex.I - z) =
      -3 / (2 * Complex.I - z) := by
    field_simp [hden1]; ring_nf; simp only [Complex.I_sq]; ring
  rw [hden2]; field_simp [hden1]; ring_nf; simp only [Complex.I_sq]; ring

/-- The nilpotent part $\mathsf{N} = \begin{pmatrix} i & 1 \\ 1 & -i \end{pmatrix}$ of
$\mathsf{A} = I + \frac{1}{\sqrt{3}}\mathsf{N}$ (`prlv1.tex:262–271`, Eq. (7)). -/
noncomputable def nilpotentA : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I, 1; 1, -Complex.I]

lemma nilpotentA_def : nilpotentA = !![Complex.I, 1; 1, -Complex.I] := by rfl

@[simp] lemma nilpotentA_apply_zero_zero : nilpotentA 0 0 = Complex.I := by rfl
@[simp] lemma nilpotentA_apply_zero_one : nilpotentA 0 1 = 1 := by rfl
@[simp] lemma nilpotentA_apply_one_zero : nilpotentA 1 0 = 1 := by rfl
@[simp] lemma nilpotentA_apply_one_one : nilpotentA 1 1 = -Complex.I := by rfl

/-- The matrix $\mathsf{N}$ satisfies $\mathsf{N}\mathsf{N} = 0$. -/
theorem nilpotentA_mul_self : nilpotentA * nilpotentA = 0 := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> (rw [mul_apply_fin_two]; simp)

/-- The matrix $\mathsf{N}$ is nilpotent of index $2$: $\mathsf{N}^2 = 0$. -/
theorem nilpotentA_sq : nilpotentA ^ 2 = 0 := by rw [sq, nilpotentA_mul_self]

/-- Nilpotent decomposition $\mathsf{A} = I + \frac{1}{\sqrt{3}}\mathsf{N}$
(`prlv1.tex:262–271`). -/
theorem matrixA_eq_one_add :
    matrixA = 1 + (1 / (Real.sqrt 3 : ℂ)) • nilpotentA := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp [div_eq_inv_mul, sub_eq_add_neg]

private noncomputable def matrixAPowForm (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 + (w / (Real.sqrt 3 : ℂ)) • nilpotentA

private lemma matrixAPowForm_eq (w : ℂ) :
    matrixAPowForm w =
      !![1 + Complex.I * w / (Real.sqrt 3 : ℂ), w / (Real.sqrt 3 : ℂ);
         w / (Real.sqrt 3 : ℂ), 1 - Complex.I * w / (Real.sqrt 3 : ℂ)] := by
  refine ext_fin_two ?_ ?_ ?_ ?_
  · simp [matrixAPowForm, div_eq_inv_mul]; ring
  · simp [matrixAPowForm, div_eq_inv_mul]
  · simp [matrixAPowForm, div_eq_inv_mul]
  · simp [matrixAPowForm, div_eq_inv_mul, sub_eq_add_neg]; ring

private lemma matrixAPowForm_zero : matrixAPowForm 0 = 1 := by simp [matrixAPowForm]

private lemma matrixAPowForm_one : matrixAPowForm 1 = matrixA := by
  rw [matrixA_eq_one_add, matrixAPowForm]

private lemma matrixAPowForm_neg_one : matrixAPowForm (-1) = Letter.AInv.toMatrix := by
  rw [Letter.toMatrix_AInv]
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp [matrixAPowForm, div_eq_inv_mul, sub_eq_add_neg]

private lemma matrixAPowForm_add (a b : ℂ) :
    matrixAPowForm (a + b) = matrixAPowForm a * matrixAPowForm b := by
  dsimp [matrixAPowForm]
  simp only [add_mul, mul_add, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
    nilpotentA_mul_self, smul_zero, add_zero]
  rw [add_assoc, ← add_smul, ← add_div]

/-- Right inverse identity $\mathsf{A}\mathsf{A}^{-1} = I$ for `Letter.AInv.toMatrix`. -/
theorem matrixA_mul_toMatrix_AInv : matrixA * Letter.AInv.toMatrix = 1 := by
  rw [← matrixAPowForm_one, ← matrixAPowForm_neg_one, ← matrixAPowForm_add,
    add_neg_cancel, matrixAPowForm_zero]

/-- Left inverse identity $\mathsf{A}^{-1}\mathsf{A} = I$ for `Letter.AInv.toMatrix`. -/
theorem toMatrix_AInv_mul_matrixA : Letter.AInv.toMatrix * matrixA = 1 := by
  rw [← matrixAPowForm_neg_one, ← matrixAPowForm_one, ← matrixAPowForm_add,
    neg_add_cancel, matrixAPowForm_zero]

/-- The inverse of $\mathsf{A}$ equals `Letter.AInv.toMatrix` (`prlv1.tex:285–287`). -/
theorem matrixA_inv : matrixA⁻¹ = Letter.AInv.toMatrix :=
  inv_eq_right_inv matrixA_mul_toMatrix_AInv

private lemma matrixA_pow_eq_form (n : ℕ) : matrixA ^ n = matrixAPowForm (n : ℂ) := by
  induction n with
  | zero => simp [matrixAPowForm_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← matrixAPowForm_one, ← matrixAPowForm_add, Nat.cast_add, Nat.cast_one]

private lemma toMatrix_AInv_pow_eq_form (n : ℕ) :
    Letter.AInv.toMatrix ^ n = matrixAPowForm (-(n : ℂ)) := by
  induction n with
  | zero => simp [matrixAPowForm_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← matrixAPowForm_neg_one, ← matrixAPowForm_add, Nat.cast_add,
      Nat.cast_one, neg_add_rev, add_comm]

private lemma matrixZPow_matrixA_eq_form (k : ℤ) :
    matrixZPow matrixA k = matrixAPowForm (k : ℂ) := by
  rw [matrixZPow_def]
  split_ifs with hk
  · rw [matrixA_pow_eq_form, show ((k.toNat : ℕ) : ℂ) = (k : ℂ) from by
      exact_mod_cast Int.toNat_of_nonneg hk]
  · rw [matrixA_inv, toMatrix_AInv_pow_eq_form, show (((-k).toNat : ℕ) : ℂ) = -(k : ℂ) from by
      exact_mod_cast Int.toNat_of_nonneg (by omega), neg_neg]

/-- Closed-form expression for all integer powers $\mathsf{A}^k$ ($k \in \mathbb{Z}$) of the
parabolic generator $\mathsf{A}$ (`prlv1.tex:262–271, 387–397`, Eqs. (7), (9)). -/
theorem matrixZPow_matrixA (k : ℤ) :
    matrixZPow matrixA k =
      !![1 + Complex.I * (k : ℂ) / (Real.sqrt 3 : ℂ), (k : ℂ) / (Real.sqrt 3 : ℂ);
         (k : ℂ) / (Real.sqrt 3 : ℂ), 1 - Complex.I * (k : ℂ) / (Real.sqrt 3 : ℂ)] := by
  rw [matrixZPow_matrixA_eq_form, matrixAPowForm_eq]

/-- Additive exponent law $\mathsf{A}^{k_1 + k_2} = \mathsf{A}^{k_1} \mathsf{A}^{k_2}$ for all
$k_1, k_2 \in \mathbb{Z}$. -/
theorem matrixZPow_matrixA_add (k₁ k₂ : ℤ) :
    matrixZPow matrixA (k₁ + k₂) = matrixZPow matrixA k₁ * matrixZPow matrixA k₂ := by
  simp only [matrixZPow_matrixA_eq_form, Int.cast_add, matrixAPowForm_add]

/-- Every integer power $\mathsf{A}^k$ ($k \in \mathbb{Z}$) belongs to $\mathrm{SU}(1,1)$. -/
theorem isSU11_matrixZPow_matrixA (k : ℤ) : IsSU11 (matrixZPow matrixA k) := by
  rw [isSU11_iff, matrixZPow_matrixA]
  refine ⟨by simp, by simp [sub_eq_add_neg, neg_div], ?_⟩
  rw [det_fin_two]; dsimp
  field_simp [sqrt3_ne_zero]; ring_nf; simp only [Complex.I_sq, sqrt3_sq]; ring

/-- The trace of $\mathsf{B}\mathsf{A}^k$ equals $-2k$ for every $k \in \mathbb{Z}$. -/
theorem trace_matrixB_mul_matrixZPow_matrixA (k : ℤ) :
    (matrixB * matrixZPow matrixA k).trace = -2 * (k : ℂ) := by
  rw [trace_fin_two, mul_apply_fin_two, mul_apply_fin_two, matrixZPow_matrixA,
    matrixB_apply_zero_zero, matrixB_apply_zero_one, matrixB_apply_one_zero,
    matrixB_apply_one_one]
  dsimp; field_simp [sqrt3_ne_zero]; ring_nf; simp only [Complex.I_sq, sqrt3_sq]; ring

/-- A complex number $z \in \mathbb{C}$ is fixed by the Möbius action of $\mathsf{A}$ iff
$z = -i$ (`idealVertex0`, `prlv1.tex:281, 329–331`). -/
theorem transferFun_matrixA_eq_self_iff (z : ℂ) :
    transferFun matrixA z = z ↔ z = idealVertex0 := by
  rw [idealVertex0_def]
  refine transferFun_eq_self_iff_of_sq ?_ ?_ ?_ ?_ z
  · intro h0; have := congrArg Complex.re h0; simp [matrixA_apply_zero_zero] at this
  · rw [matrixA_apply_zero_one]; exact one_div_ne_zero sqrt3_ne_zero
  · rw [matrixA_apply_zero_zero, matrixA_apply_zero_one]
    intro h0; have := congrArg Complex.re h0; simp at this
  · intro w
    rw [matrixA_apply_zero_zero, matrixA_apply_zero_one,
      matrixA_apply_one_zero, matrixA_apply_one_one]
    ring_nf; simp only [Complex.I_sq]; ring

/-- The ideal vertex $-i$ (`idealVertex0`) is fixed by $\mathsf{A}$ (`prlv1.tex:281`). -/
theorem transferFun_matrixA_idealVertex0 :
    transferFun matrixA idealVertex0 = idealVertex0 :=
  (transferFun_matrixA_eq_self_iff idealVertex0).mpr rfl

/-- The $+$ branch of the fixed-point formula (Eq. (6)) for $\mathsf{A}$ equals $-i$. -/
theorem fixedPointPlus_matrixA : fixedPointPlus matrixA = idealVertex0 := by
  rw [fixedPointPlus_def, traceDiscrSqrt_def, traceDiscr_matrixA, idealVertex0_def,
    matrixA_apply_zero_zero, matrixA_apply_zero_one]
  simp; field_simp [sqrt3_ne_zero]

/-- The $-$ branch of the fixed-point formula (Eq. (6)) for $\mathsf{A}$ equals $-i$. -/
theorem fixedPointMinus_matrixA : fixedPointMinus matrixA = idealVertex0 := by
  rw [fixedPointMinus_def, traceDiscrSqrt_def, traceDiscr_matrixA, idealVertex0_def,
    matrixA_apply_zero_zero, matrixA_apply_zero_one]
  simp; field_simp [sqrt3_ne_zero]

private lemma one_lt_sqrt3 : (1 : ℝ) < Real.sqrt 3 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt3_lt_two : Real.sqrt 3 < 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The fixed point $i(2 - \sqrt{3})$ of $\mathsf{B}$ lies inside the open unit disk $\mathbb{D}$
(`prlv1.tex:281–282`). -/
theorem diskFixedPointB_mem_openUnitDisk : diskFixedPointB ∈ openUnitDisk := by
  rw [mem_openUnitDisk_iff, diskFixedPointB_def]
  have hcast : (2 : ℂ) - (Real.sqrt 3 : ℂ) = ((2 - Real.sqrt 3 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith [sqrt3_lt_two])]
  linarith [one_lt_sqrt3]

/-- The point $i(2 - \sqrt{3})$ (`diskFixedPointB`) is fixed by $\mathsf{B}$
(`prlv1.tex:281–282`). -/
theorem transferFun_matrixB_diskFixedPointB :
    transferFun matrixB diskFixedPointB = diskFixedPointB := by
  rw [diskFixedPointB_def]
  refine transferFun_eq_of_mul_eq ?_ ?_
  · rw [matrixB_apply_zero_zero, matrixB_apply_zero_one]
    have hden : 2 * Complex.I / (Real.sqrt 3 : ℂ) +
        -1 / (Real.sqrt 3 : ℂ) * (Complex.I * (2 - (Real.sqrt 3 : ℂ))) = Complex.I := by
      field_simp [sqrt3_ne_zero]; ring
    rw [hden]; exact Complex.I_ne_zero
  · rw [matrixB_apply_zero_zero, matrixB_apply_zero_one,
      matrixB_apply_one_zero, matrixB_apply_one_one]
    field_simp [sqrt3_ne_zero]; ring_nf; simp only [Complex.I_sq, sqrt3_sq]; ring

/-- A complex number $z \in \mathbb{C}$ is fixed by $\mathsf{B}$ iff $z = i(2 - \sqrt{3})$
(`diskFixedPointB`) or $z = i(2 + \sqrt{3})$ (`prlv1.tex:184–191, 281–282`). -/
theorem transferFun_matrixB_eq_self_iff (z : ℂ) :
    transferFun matrixB z = z ↔
      z = diskFixedPointB ∨ z = Complex.I * (2 + (Real.sqrt 3 : ℂ)) := by
  constructor
  · intro hz
    rw [transferFun_def, matrixB_apply_zero_zero, matrixB_apply_zero_one,
      matrixB_apply_one_zero, matrixB_apply_one_one] at hz
    have hs0 := sqrt3_ne_zero
    by_cases hden : 2 * Complex.I / (Real.sqrt 3 : ℂ) + -1 / (Real.sqrt 3 : ℂ) * z = 0
    · rw [hden, div_zero] at hz; subst hz; simp [hs0] at hden
    · have hmul := (div_eq_iff hden).mp hz
      have hfac : (z - diskFixedPointB) * (z - Complex.I * (2 + (Real.sqrt 3 : ℂ))) = 0 := by
        rw [diskFixedPointB_def]
        apply mul_left_cancel₀ (one_div_ne_zero hs0)
        have hstep : 1 / (Real.sqrt 3 : ℂ) *
            ((z - Complex.I * (2 - (Real.sqrt 3 : ℂ))) *
              (z - Complex.I * (2 + (Real.sqrt 3 : ℂ)))) =
            (-1 / (Real.sqrt 3 : ℂ) + -2 * Complex.I / (Real.sqrt 3 : ℂ) * z) -
              z * (2 * Complex.I / (Real.sqrt 3 : ℂ) + -1 / (Real.sqrt 3 : ℂ) * z) := by
          field_simp [hs0]; ring_nf; simp only [Complex.I_sq, sqrt3_sq]; ring
        rw [hstep, hmul, sub_self, mul_zero]
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (sub_eq_zero.mp h2)
  · rintro (rfl | rfl)
    · exact transferFun_matrixB_diskFixedPointB
    · refine transferFun_eq_of_mul_eq ?_ ?_
      · rw [matrixB_apply_zero_zero, matrixB_apply_zero_one]
        have hden : 2 * Complex.I / (Real.sqrt 3 : ℂ) +
            -1 / (Real.sqrt 3 : ℂ) * (Complex.I * (2 + (Real.sqrt 3 : ℂ))) = -Complex.I := by
          field_simp [sqrt3_ne_zero]; ring
        rw [hden]; exact neg_ne_zero.mpr Complex.I_ne_zero
      · rw [matrixB_apply_zero_zero, matrixB_apply_zero_one,
          matrixB_apply_one_zero, matrixB_apply_one_one]
        field_simp [sqrt3_ne_zero]; ring_nf; simp only [Complex.I_sq, sqrt3_sq]; ring

/-- Inside the open unit disk $\mathbb{D}$, $i(2 - \sqrt{3})$ (`diskFixedPointB`) is the unique
fixed point of $\mathsf{B}$ (`prlv1.tex:188–191, 281–282`). -/
theorem transferFun_matrixB_eq_self_and_mem_openUnitDisk_iff (z : ℂ) :
    (transferFun matrixB z = z ∧ z ∈ openUnitDisk) ↔ z = diskFixedPointB := by
  rw [transferFun_matrixB_eq_self_iff]
  refine ⟨?_, fun h => ⟨Or.inl h, h ▸ diskFixedPointB_mem_openUnitDisk⟩⟩
  rintro ⟨rfl | rfl, hz⟩
  · rfl
  · exfalso; rw [mem_openUnitDisk_iff] at hz
    have hcast : (2 : ℂ) + (Real.sqrt 3 : ℂ) = ((2 + Real.sqrt 3 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [sqrt3_pos])] at hz
    linarith [sqrt3_pos]

/-! ## 3. Fundamental Ideal Equilateral Triangle and Hyperbolic Area $\pi$ -/

/-- Explicit algebraic form $\exp(i\pi/6) = \frac{\sqrt{3} + i}{2}$ of `idealVertex1`
(`prlv1.tex:328–331`). -/
theorem idealVertex1_eq :
    idealVertex1 = ((Real.sqrt 3 : ℂ) + Complex.I) / 2 := by
  rw [idealVertex1_def,
    show Complex.I * (Real.pi : ℂ) / 6 = ((Real.pi / 6 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast; ring

/-- Explicit algebraic form $\exp(i 5\pi/6) = \frac{-\sqrt{3} + i}{2}$ of `idealVertex2`
(`prlv1.tex:328–331`). -/
theorem idealVertex2_eq :
    idealVertex2 = (-(Real.sqrt 3 : ℂ) + Complex.I) / 2 := by
  rw [idealVertex2_def,
    show Complex.I * 5 * (Real.pi : ℂ) / 6 =
      ((Real.pi - Real.pi / 6 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast; ring

/-- Bottom vertex $-i$ (`idealVertex0`) lies on `unitCircle` (`prlv1.tex:255–257, 328–331`). -/
theorem idealVertex0_mem_unitCircle : idealVertex0 ∈ unitCircle := by
  rw [mem_unitCircle_iff, idealVertex0_def, norm_neg, Complex.norm_I]

/-- The upper-right vertex $\exp(i\pi/6)$ (`idealVertex1`) lies on `unitCircle`. -/
theorem idealVertex1_mem_unitCircle : idealVertex1 ∈ unitCircle := by
  rw [mem_unitCircle_iff, idealVertex1_def,
    show Complex.I * (Real.pi : ℂ) / 6 = ((Real.pi / 6 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- The upper-left vertex $\exp(i 5\pi/6)$ (`idealVertex2`) lies on `unitCircle`. -/
theorem idealVertex2_mem_unitCircle : idealVertex2 ∈ unitCircle := by
  rw [mem_unitCircle_iff, idealVertex2_def,
    show Complex.I * 5 * (Real.pi : ℂ) / 6 =
      ((5 * Real.pi / 6 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Euclidean chord length $|\exp(i\pi/6) - (-i)| = \sqrt{3}$ (`prlv1.tex:328–331`). -/
theorem norm_idealVertex1_sub_idealVertex0 :
    ‖idealVertex1 - idealVertex0‖ = Real.sqrt 3 := by
  rw [idealVertex1_eq, idealVertex0_def, Complex.norm_def]
  congr 1; rw [Complex.normSq_apply]
  simp only [div_re, add_re, ofReal_re, I_re, sub_re, neg_re, div_im, add_im, ofReal_im, I_im,
    sub_im, neg_im, re_ofNat, im_ofNat, normSq_ofNat]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Euclidean chord length $|\exp(i 5\pi/6) - \exp(i\pi/6)| = \sqrt{3}$ (`prlv1.tex:328–331`). -/
theorem norm_idealVertex2_sub_idealVertex1 :
    ‖idealVertex2 - idealVertex1‖ = Real.sqrt 3 := by
  rw [idealVertex2_eq, idealVertex1_eq,
    show (-(Real.sqrt 3 : ℂ) + Complex.I) / 2 - ((Real.sqrt 3 : ℂ) + Complex.I) / 2 =
      -(Real.sqrt 3 : ℂ) by ring,
    norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt sqrt3_pos)]

/-- Euclidean chord length $|(-i) - \exp(i 5\pi/6)| = \sqrt{3}$ (`prlv1.tex:328–331`). -/
theorem norm_idealVertex0_sub_idealVertex2 :
    ‖idealVertex0 - idealVertex2‖ = Real.sqrt 3 := by
  rw [idealVertex0_def, idealVertex2_eq, Complex.norm_def]
  congr 1; rw [Complex.normSq_apply]
  simp only [div_re, add_re, ofReal_re, I_re, sub_re, neg_re, div_im, add_im, ofReal_im, I_im,
    sub_im, neg_im, re_ofNat, im_ofNat, normSq_ofNat]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- The barycenter of the fundamental ideal equilateral triangle is the origin $z_0 = 0$. -/
theorem idealTriangle_barycenter_eq_zero :
    (idealVertex0 + idealVertex1 + idealVertex2) / 3 = 0 := by
  rw [idealVertex0_def, idealVertex1_eq, idealVertex2_eq]; ring

/-- The upper-right ideal vertex $\exp(i\pi/6)$ lies on the Euclidean circle centered at $2i$ of
radius $\sqrt{3}$ (`prlv1.tex:258–260, 281–282`). -/
theorem idealVertex1_mem_sphere_two_mul_I :
    idealVertex1 ∈ Metric.sphere (2 * Complex.I) (Real.sqrt 3) := by
  rw [Metric.mem_sphere, Complex.dist_eq,
    show idealVertex1 - 2 * Complex.I = idealVertex0 - idealVertex2 by
      rw [idealVertex1_eq, idealVertex0_def, idealVertex2_eq]; ring]
  exact norm_idealVertex0_sub_idealVertex2

/-- The upper-left ideal vertex $\exp(i 5\pi/6)$ lies on the Euclidean circle centered at $2i$ of
radius $\sqrt{3}$ (`prlv1.tex:258–260, 281–282`). -/
theorem idealVertex2_mem_sphere_two_mul_I :
    idealVertex2 ∈ Metric.sphere (2 * Complex.I) (Real.sqrt 3) := by
  rw [Metric.mem_sphere, Complex.dist_eq,
    show idealVertex2 - 2 * Complex.I = -(idealVertex1 - idealVertex0) by
      rw [idealVertex2_eq, idealVertex1_eq, idealVertex0_def]; ring,
    norm_neg]
  exact norm_idealVertex1_sub_idealVertex0

/-- The elliptic fixed point $i(2 - \sqrt{3})$ (`diskFixedPointB`) lies on the Euclidean circle
centered at $2i$ of radius $\sqrt{3}$ (`prlv1.tex:258–260, 281–282`). -/
theorem diskFixedPointB_mem_sphere_two_mul_I :
    diskFixedPointB ∈ Metric.sphere (2 * Complex.I) (Real.sqrt 3) := by
  rw [Metric.mem_sphere, Complex.dist_eq, diskFixedPointB_def,
    show Complex.I * (2 - (Real.sqrt 3 : ℂ)) - 2 * Complex.I =
      -(Complex.I * (Real.sqrt 3 : ℂ)) by ring,
    norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (le_of_lt sqrt3_pos)]

/-- Orthogonality of the upper geodesic circle $|z - 2i| = \sqrt{3}$ to the unit circle $|z| = 1$:
$|2i|^2 = 1^2 + (\sqrt{3})^2$ (`prlv1.tex:258–260`). -/
theorem upperEdgeCircle_orthogonal_unitCircle :
    ‖(2 * Complex.I : ℂ)‖ ^ 2 = (1 : ℝ) ^ 2 + (Real.sqrt 3) ^ 2 := by
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Euclidean distance symmetry of the midpoint `diskFixedPointB` to the two upper ideal vertices:
$|i(2 - \sqrt{3}) - \exp(i\pi/6)| = |i(2 - \sqrt{3}) - \exp(i 5\pi/6)|$
(`prlv1.tex:258–260, 281–282`). -/
theorem norm_diskFixedPointB_sub_idealVertex1_eq :
    ‖diskFixedPointB - idealVertex1‖ = ‖diskFixedPointB - idealVertex2‖ := by
  have hconj : diskFixedPointB - idealVertex2 = -star (diskFixedPointB - idealVertex1) := by
    rw [diskFixedPointB_def, idealVertex1_eq, idealVertex2_eq, Complex.star_def]
    simp only [map_sub, map_div₀, map_add, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  rw [hconj, norm_neg, norm_star]

private lemma matrixA_mul_matrixB_eq :
    matrixA * matrixB =
      !![-1 + 2 * Complex.I / (Real.sqrt 3 : ℂ), -Complex.I - 1 / (Real.sqrt 3 : ℂ);
         Complex.I - 1 / (Real.sqrt 3 : ℂ), -1 - 2 * Complex.I / (Real.sqrt 3 : ℂ)] := by
  rw [matrixA_def, matrixB_def]
  refine ext_fin_two ?_ ?_ ?_ ?_
  · rw [mul_apply_fin_two]; dsimp; field_simp [sqrt3_ne_zero]; ring_nf
    simp only [Complex.I_sq, sqrt3_sq]; ring
  · rw [mul_apply_fin_two]; dsimp; field_simp [sqrt3_ne_zero]; ring_nf
    simp only [sqrt3_sq]; ring
  · rw [mul_apply_fin_two]; dsimp; field_simp [sqrt3_ne_zero]; ring_nf
    simp only [sqrt3_sq]
  · rw [mul_apply_fin_two]; dsimp; field_simp [sqrt3_ne_zero]; ring_nf
    simp only [Complex.I_sq, sqrt3_sq]; ring

private lemma matrixB_mul_matrixA_eq :
    matrixB * matrixA =
      !![-1 + 2 * Complex.I / (Real.sqrt 3 : ℂ), Complex.I - 1 / (Real.sqrt 3 : ℂ);
         -Complex.I - 1 / (Real.sqrt 3 : ℂ), -1 - 2 * Complex.I / (Real.sqrt 3 : ℂ)] := by
  have hA : matrixAᵀ = matrixA := by ext i j; fin_cases i <;> fin_cases j <;> simp
  have hB : matrixBᵀ = matrixB := by ext i j; fin_cases i <;> fin_cases j <;> simp
  have ht : matrixB * matrixA = (matrixA * matrixB)ᵀ := by rw [transpose_mul, hA, hB]
  rw [ht, matrixA_mul_matrixB_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The product $\mathsf{A}\mathsf{B}$ has trace $\mathrm{Tr}(\mathsf{A}\mathsf{B}) = -2$. -/
theorem trace_matrixA_mul_matrixB : (matrixA * matrixB).trace = -2 := by
  rw [Matrix.trace_mul_comm, ← matrixZPow_one matrixA, trace_matrixB_mul_matrixZPow_matrixA]; ring

/-- The product $\mathsf{A}\mathsf{B}$ induces a parabolic $\mathrm{SU}(1,1)$ action. -/
theorem isParabolicAction_matrixA_mul_matrixB : IsParabolicAction (matrixA * matrixB) := by
  rw [isParabolicAction_iff, trace_matrixA_mul_matrixB, matrixA_mul_matrixB_eq]
  refine ⟨by norm_num, fun h0 => ?_⟩
  have him := congrArg Complex.im h0; simp at him

/-- A complex number $z \in \mathbb{C}$ is fixed by $\mathsf{A}\mathsf{B}$ iff $z = \exp(i\pi/6)$
(`idealVertex1`, `prlv1.tex:329–331`). -/
theorem transferFun_matrixA_mul_matrixB_eq_self_iff (z : ℂ) :
    transferFun (matrixA * matrixB) z = z ↔ z = idealVertex1 := by
  rw [matrixA_mul_matrixB_eq, idealVertex1_eq]
  refine transferFun_eq_self_iff_of_sq ?_ ?_ ?_ ?_ z
  · intro h0; have hre := congrArg Complex.re h0; simp at hre
  · intro h0; have him := congrArg Complex.im h0; simp at him
  · dsimp
    have h1 : (-1 + 2 * Complex.I / (Real.sqrt 3 : ℂ)) +
        (-Complex.I - 1 / (Real.sqrt 3 : ℂ)) * (((Real.sqrt 3 : ℂ) + Complex.I) / 2) = -1 := by
      field_simp [sqrt3_ne_zero]; ring_nf; simp only [Complex.I_sq, sqrt3_sq]; ring
    rw [h1]; norm_num
  · intro w; dsimp; field_simp [sqrt3_ne_zero]; ring_nf
    simp only [Complex.I_sq, I_pow_three, sqrt3_sq, sqrt3_pow_three]; ring

/-- The product $\mathsf{B}\mathsf{A}$ has trace $\mathrm{Tr}(\mathsf{B}\mathsf{A}) = -2$. -/
theorem trace_matrixB_mul_matrixA : (matrixB * matrixA).trace = -2 := by
  simpa using trace_matrixB_mul_matrixZPow_matrixA 1

/-- The product $\mathsf{B}\mathsf{A}$ induces a parabolic $\mathrm{SU}(1,1)$ action. -/
theorem isParabolicAction_matrixB_mul_matrixA : IsParabolicAction (matrixB * matrixA) := by
  rw [isParabolicAction_iff, trace_matrixB_mul_matrixA, matrixB_mul_matrixA_eq]
  refine ⟨by norm_num, fun h0 => ?_⟩
  have him := congrArg Complex.im h0; simp at him

/-- A point $z \in \mathbb{C}$ is fixed by $\mathsf{B}\mathsf{A}$ iff $z = \exp(i 5\pi/6)$
(`idealVertex2`, `prlv1.tex:329–331`). -/
theorem transferFun_matrixB_mul_matrixA_eq_self_iff (z : ℂ) :
    transferFun (matrixB * matrixA) z = z ↔ z = idealVertex2 := by
  rw [matrixB_mul_matrixA_eq, idealVertex2_eq]
  refine transferFun_eq_self_iff_of_sq ?_ ?_ ?_ ?_ z
  · intro h0; have hre := congrArg Complex.re h0; simp at hre
  · intro h0; have him := congrArg Complex.im h0; simp at him
  · dsimp
    have h1 : (-1 + 2 * Complex.I / (Real.sqrt 3 : ℂ)) +
        (Complex.I - 1 / (Real.sqrt 3 : ℂ)) * ((-(Real.sqrt 3 : ℂ) + Complex.I) / 2) = -1 := by
      field_simp [sqrt3_ne_zero]; ring_nf; simp only [Complex.I_sq, sqrt3_sq]; ring
    rw [h1]; norm_num
  · intro w; dsimp; field_simp [sqrt3_ne_zero]; ring_nf
    simp only [Complex.I_sq, I_pow_three, sqrt3_sq, sqrt3_pow_three]; ring

private lemma ne_zero_of_mul_im {z w : ℂ}
    (hw : z * (2 * (Real.sqrt 3 : ℂ)) = w) (him : w.im ≠ 0) : z ≠ 0 := by
  intro h0; rw [h0, zero_mul] at hw; exact him (by rw [← hw, zero_im])

/-- The parabolic generator $\mathsf{A}$ maps `idealVertex2` to `idealVertex1`. -/
theorem transferFun_matrixA_idealVertex2 :
    transferFun matrixA idealVertex2 = idealVertex1 := by
  rw [idealVertex1_eq, idealVertex2_eq]
  refine transferFun_eq_of_mul_eq (ne_zero_of_mul_im (w := (Real.sqrt 3 : ℂ) + 3 * Complex.I)
    (by rw [matrixA_apply_zero_zero, matrixA_apply_zero_one]; field_simp [sqrt3_ne_zero]; ring)
    (by simp)) ?_
  rw [matrixA_apply_zero_zero, matrixA_apply_zero_one,
    matrixA_apply_one_zero, matrixA_apply_one_one]
  field_simp [sqrt3_ne_zero]; ring_nf; simp only [Complex.I_sq, sqrt3_sq]; ring

/-- The elliptic generator $\mathsf{B}$ maps `idealVertex1` to `idealVertex2`. -/
theorem transferFun_matrixB_idealVertex1 :
    transferFun matrixB idealVertex1 = idealVertex2 := by
  rw [idealVertex1_eq, idealVertex2_eq]
  refine transferFun_eq_of_mul_eq (ne_zero_of_mul_im (w := -(Real.sqrt 3 : ℂ) + 3 * Complex.I)
    (by rw [matrixB_apply_zero_zero, matrixB_apply_zero_one]; field_simp [sqrt3_ne_zero]; ring)
    (by simp)) ?_
  rw [matrixB_apply_zero_zero, matrixB_apply_zero_one,
    matrixB_apply_one_zero, matrixB_apply_one_one]
  field_simp [sqrt3_ne_zero]; ring_nf; simp only [Complex.I_sq, sqrt3_sq]; ring

/-- The elliptic generator $\mathsf{B}$ maps `idealVertex2` to `idealVertex1`. -/
theorem transferFun_matrixB_idealVertex2 :
    transferFun matrixB idealVertex2 = idealVertex1 := by
  rw [idealVertex1_eq, idealVertex2_eq]
  refine transferFun_eq_of_mul_eq (ne_zero_of_mul_im (w := (Real.sqrt 3 : ℂ) + 3 * Complex.I)
    (by rw [matrixB_apply_zero_zero, matrixB_apply_zero_one]; field_simp [sqrt3_ne_zero]; ring)
    (by simp)) ?_
  rw [matrixB_apply_zero_zero, matrixB_apply_zero_one,
    matrixB_apply_one_zero, matrixB_apply_one_one]
  field_simp [sqrt3_ne_zero]; ring_nf; simp only [Complex.I_sq, sqrt3_sq]; ring

/-- Every ideal hyperbolic triangle (with all three vertices on the ideal boundary) has hyperbolic
area $\pi$ in `ℝ≥0∞` (`prlv1.tex:332`). -/
theorem idealTriangle_volume_eq_pi (P : TauCeti.UpperHalfPlane.ConvexPolygon 3)
    (h : ∀ i, ∃ ξ : OnePoint ℝ, P.vertex i = .inr ξ) :
    volume P.carrier = ENNReal.ofReal Real.pi :=
  P.volume_carrier_three_of_forall_eq_inr h

/-- Every ideal hyperbolic triangle (with all three vertices on the ideal boundary) has real
hyperbolic area $\pi$ (`prlv1.tex:332`). -/
theorem idealTriangle_toReal_volume_eq_pi (P : TauCeti.UpperHalfPlane.ConvexPolygon 3)
    (h : ∀ i, ∃ ξ : OnePoint ℝ, P.vertex i = .inr ξ) :
    (volume P.carrier).toReal = Real.pi := by
  rw [idealTriangle_volume_eq_pi P h, ENNReal.toReal_ofReal Real.pi_nonneg]

/-- Concrete model of an ideal hyperbolic triangle with ideal vertices at $-1$, $1$, and $\infty$
on the boundary $\partial\mathbb{H}$ of the upper half-plane model (`prlv1.tex:203–207, 332`). -/
noncomputable def standardIdealTriangle : TauCeti.UpperHalfPlane.ConvexPolygon 3 :=
  TauCeti.UpperHalfPlane.ConvexPolygon.triangleInfty
    (p := .inr ((-1 : ℝ) : OnePoint ℝ)) (q := .inr ((1 : ℝ) : OnePoint ℝ))
    (fun h => OnePoint.coe_ne_infty (-1 : ℝ) (Sum.inr_injective h))
    (fun h => OnePoint.coe_ne_infty (1 : ℝ) (Sum.inr_injective h))
    (by
      rw [TauCeti.UpperHalfPlane.toComplex_inr_coe, TauCeti.UpperHalfPlane.toComplex_inr_coe]
      norm_num)

lemma standardIdealTriangle_vertex_zero :
    standardIdealTriangle.vertex 0 = .inr ((-1 : ℝ) : OnePoint ℝ) := by
  rw [standardIdealTriangle, TauCeti.UpperHalfPlane.ConvexPolygon.vertex_triangleInfty]; rfl

lemma standardIdealTriangle_vertex_one :
    standardIdealTriangle.vertex 1 = .inr ((1 : ℝ) : OnePoint ℝ) := by
  rw [standardIdealTriangle, TauCeti.UpperHalfPlane.ConvexPolygon.vertex_triangleInfty]; rfl

lemma standardIdealTriangle_vertex_two :
    standardIdealTriangle.vertex 2 = .inr (∞ : OnePoint ℝ) := by
  rw [standardIdealTriangle, TauCeti.UpperHalfPlane.ConvexPolygon.vertex_triangleInfty]; rfl

/-- All three vertices of `standardIdealTriangle` lie on $\partial\mathbb{H}$. -/
theorem standardIdealTriangle_forall_vertex_eq_inr :
    ∀ i : Fin 3, ∃ ξ : OnePoint ℝ, standardIdealTriangle.vertex i = .inr ξ := by
  intro i
  fin_cases i
  · exact ⟨_, standardIdealTriangle_vertex_zero⟩
  · exact ⟨_, standardIdealTriangle_vertex_one⟩
  · exact ⟨_, standardIdealTriangle_vertex_two⟩

/-- The concrete ideal triangle `standardIdealTriangle` has hyperbolic area $\pi$ in `ℝ≥0∞`. -/
theorem volume_standardIdealTriangle :
    volume standardIdealTriangle.carrier = ENNReal.ofReal Real.pi :=
  idealTriangle_volume_eq_pi standardIdealTriangle standardIdealTriangle_forall_vertex_eq_inr

/-- The concrete ideal triangle `standardIdealTriangle` has real-valued hyperbolic area $\pi$. -/
theorem toReal_volume_standardIdealTriangle :
    (volume standardIdealTriangle.carrier).toReal = Real.pi :=
  idealTriangle_toReal_volume_eq_pi standardIdealTriangle
    standardIdealTriangle_forall_vertex_eq_inr

end Papers.arxiv_0807_2619
