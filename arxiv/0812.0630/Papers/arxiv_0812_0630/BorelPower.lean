module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Weihua, Wu Junde, "The Uniqueness
   Problem of Sequence Product on Operator Effect Algebra $\varepsilon (H)$", arXiv:0812.0630
   (v1), https://arxiv.org/abs/0812.0630, DOI: https://doi.org/10.1088/1751-8113/42/18/185206.
   Original paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_0812_0630.Defs
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
public import TauCeti.Analysis.InnerProductSpace.FunctionalCalculusComparison

import TauCeti.Analysis.InnerProductSpace.NormalOperator

/-!
# Borel Functional Calculus and Complex Powers on Quantum Effects

This module develops the Borel functional calculus tools and complex operator powers $A^z$
needed for the non-Lüders sequential product construction in Section 4 of Liu Weihua and
Wu Junde, *The Uniqueness Problem of Sequence Product on Operator Effect Algebra $\mathcal{E}(H)$*
(`arXiv:0812.0630v1`), under standard Lean axioms:

1. **Scalar Borel power function** `scalarPowerFun`: the Borel function
   $f_z(u) = \exp(z \ln u)$ for $u > 0$ and $f_z(u) = 0$ for $u \le 0$, with measurability,
   imaginary-exponent unitarity identities, and multiplicativity on $[0, \infty)$.
2. **Spectral localization and Borel symbols**: proof that the spectrum of any `QuantumEffect H`
   lies in $[0, 1]$, together with the bounded Borel symbols `complexPowerSymbol`,
   `rangeProjSymbol`, `kerProjSymbol`, and `sqrtSymbol`, and identification of the Borel
   calculus of `sqrtSymbol` with `CFC.sqrt`.
3. **Operator identities and range/kernel decompositions**: orthogonal projection properties of
   `rangeProj` ($P_0$) and `kerProj` ($P_1$), unitary-on-range properties of $A^{it}$,
   commutativity of $A^{1/2}$ and $A^z$, and dominated-convergence proofs that
   $\mathrm{ran}(P_1) = \ker(A) = \ker(A^{1/2})$ and
   $\mathrm{ran}(P_0) = \overline{\mathrm{ran}(A)} = \overline{\mathrm{ran}(A^{1/2})}$.
4. **Finite-dimensional eigenvector and commuting-product formulas**: action of the Borel
   calculus, `complexPower`, and `CFC.sqrt` on eigenvectors, closure of `QuantumEffect H` under
   commuting operator composition `mulEffect`, and the product identities
   $(AB)^{1/2} = A^{1/2} B^{1/2}$ and $(AB)^z = A^z B^z$.

## Main declarations

* `Papers.«arxiv-0812.0630».scalarPowerFun`
* `Papers.«arxiv-0812.0630».spectrum_subset_Icc`
* `Papers.«arxiv-0812.0630».complexPowerSymbol`
* `Papers.«arxiv-0812.0630».complexPower`
* `Papers.«arxiv-0812.0630».rangeProj`
* `Papers.«arxiv-0812.0630».kerProj`
* `Papers.«arxiv-0812.0630».sqrtSymbol`
* `Papers.«arxiv-0812.0630».borelCalculus_sqrtSymbol`
* `Papers.«arxiv-0812.0630».range_kerProj_eq_ker`
* `Papers.«arxiv-0812.0630».range_rangeProj_eq_closure_range`
* `Papers.«arxiv-0812.0630».ker_sqrt_eq_ker`
* `Papers.«arxiv-0812.0630».closure_range_sqrt_eq`
* `Papers.«arxiv-0812.0630».borelCalculus_apply_of_apply_eq_smul`
* `Papers.«arxiv-0812.0630».complexPower_apply_of_apply_eq_smul`
* `Papers.«arxiv-0812.0630».sqrt_apply_of_apply_eq_smul`
* `Papers.«arxiv-0812.0630».mulEffect`
* `Papers.«arxiv-0812.0630».sqrt_mul_of_commute`
* `Papers.«arxiv-0812.0630».complexPower_mul_of_commute`

## Source correspondence

`main.tex` (`arXiv:0812.0630v1`, Section 4, lines 513–525, and
spectral steps in Theorems 4.1–4.3).
-/

namespace Papers.arxiv_0812_0630

open Filter Function MeasureTheory TauCeti Topology
open scoped ComplexOrder InnerProductSpace

@[expose] public section

section ScalarPower

/-- The scalar Borel power function `f_z(u) = exp(z * log u)` for `u > 0` and `0` for `u ≤ 0`. -/
noncomputable def scalarPowerFun (z : ℂ) (u : ℝ) : ℂ :=
  if 0 < u then Complex.exp (z * Complex.ofReal (Real.log u)) else 0

/-- For every complex exponent `z`, `scalarPowerFun z` is Borel measurable on `ℝ`. -/
theorem scalarPowerFun_meas (z : ℂ) : Measurable (scalarPowerFun z) := by
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
  exact Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp Real.measurable_log))

/-- Evaluation of `scalarPowerFun z u` on positive real arguments `0 < u`. -/
theorem scalarPowerFun_of_pos {z : ℂ} {u : ℝ} (hu : 0 < u) :
    scalarPowerFun z u = Complex.exp (z * Complex.ofReal (Real.log u)) :=
  ite_eq_left_iff.mpr fun h => absurd hu h

/-- Evaluation of `scalarPowerFun z u` on nonpositive real arguments `u ≤ 0`. -/
theorem scalarPowerFun_of_nonpos {z : ℂ} {u : ℝ} (hu : u ≤ 0) :
    scalarPowerFun z u = 0 :=
  ite_eq_right_iff.mpr fun h => absurd (h.trans_le hu) (lt_irrefl 0)

/-- At `u = 1`, `scalarPowerFun z 1 = 1` for all `z : ℂ`. -/
@[simp]
theorem scalarPowerFun_one (z : ℂ) : scalarPowerFun z 1 = 1 := by
  rw [scalarPowerFun_of_pos zero_lt_one, Real.log_one, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero]

/-- At `u = 0`, `scalarPowerFun z 0 = 0` for all `z : ℂ`. -/
@[simp]
theorem scalarPowerFun_zero (z : ℂ) : scalarPowerFun z 0 = 0 :=
  scalarPowerFun_of_nonpos le_rfl

/-- For purely imaginary exponents `t * I` and positive `u`, `‖scalarPowerFun (t * I) u‖ = 1`. -/
theorem norm_scalarPowerFun_imag_of_pos {t u : ℝ} (hu : 0 < u) :
    ‖scalarPowerFun (t * Complex.I) u‖ = 1 := by
  rw [scalarPowerFun_of_pos hu]
  have hre : (t * Complex.I * Complex.ofReal (Real.log u)).re = 0 := by simp
  rw [Complex.norm_exp, hre, Real.exp_zero]

/-- For purely imaginary exponents `t * I`, `‖scalarPowerFun (t * I) u‖ ≤ 1` for all `u : ℝ`. -/
theorem norm_scalarPowerFun_imag_le_one (t u : ℝ) :
    ‖scalarPowerFun (t * Complex.I) u‖ ≤ 1 := by
  by_cases hu : 0 < u
  · rw [norm_scalarPowerFun_imag_of_pos hu]
  · rw [scalarPowerFun_of_nonpos (not_lt.mp hu), norm_zero]
    exact zero_le_one

/-- Complex conjugation sends `scalarPowerFun (t * I) u` to `scalarPowerFun ((-t) * I) u`. -/
theorem star_scalarPowerFun_imag (t u : ℝ) :
    star (scalarPowerFun (t * Complex.I) u) = scalarPowerFun ((-t) * Complex.I) u := by
  by_cases hu : 0 < u
  · rw [scalarPowerFun_of_pos hu, scalarPowerFun_of_pos hu, Complex.star_def,
      ← Complex.exp_conj]
    congr 1
    simp
  · have hu' : u ≤ 0 := not_lt.mp hu
    rw [scalarPowerFun_of_nonpos hu', scalarPowerFun_of_nonpos hu', star_zero]

/-- Multiplying `scalarPowerFun (t * I) u` by `scalarPowerFun ((-t) * I) u` yields the indicator
of `(0, ∞)`. -/
theorem scalarPowerFun_imag_mul_neg (t u : ℝ) :
    scalarPowerFun (t * Complex.I) u * scalarPowerFun ((-t) * Complex.I) u =
      if 0 < u then 1 else 0 := by
  by_cases hu : 0 < u
  · have hite : (if 0 < u then (1 : ℂ) else 0) = 1 := ite_eq_left_iff.mpr fun h => absurd hu h
    rw [scalarPowerFun_of_pos hu, scalarPowerFun_of_pos hu, hite, ← Complex.exp_add]
    have hsum : t * Complex.I * Complex.ofReal (Real.log u) +
        (-t) * Complex.I * Complex.ofReal (Real.log u) = 0 := by ring
    rw [hsum, Complex.exp_zero]
  · have hu' : u ≤ 0 := not_lt.mp hu
    rw [scalarPowerFun_of_nonpos hu', zero_mul, ite_eq_right_iff.mpr fun h => absurd h hu]

/-- Multiplicativity `f_z(u * v) = f_z(u) * f_z(v)` for all `z : ℂ` and `0 ≤ u, 0 ≤ v`. -/
theorem scalarPowerFun_mul_of_nonneg (z : ℂ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    scalarPowerFun z (u * v) = scalarPowerFun z u * scalarPowerFun z v := by
  rcases eq_or_lt_of_le hu with rfl | hu'
  · simp
  · rcases eq_or_lt_of_le hv with rfl | hv'
    · simp
    · have huv : 0 < u * v := mul_pos hu' hv'
      rw [scalarPowerFun_of_pos huv, scalarPowerFun_of_pos hu', scalarPowerFun_of_pos hv',
        Real.log_mul hu'.ne' hv'.ne', Complex.ofReal_add, mul_add, Complex.exp_add]

end ScalarPower

section SpectrumAndSymbols

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every element of the spectrum of a quantum effect `A` is real and lies in `[0, 1]`. -/
theorem spectrum_subset_Icc (A : QuantumEffect H) {z : ℂ}
    (hz : z ∈ spectrum ℂ (A : H →L[ℂ] H)) :
    (z.re : ℂ) = z ∧ 0 ≤ z.re ∧ z.re ≤ 1 := by
  have hre : (z.re : ℂ) = z := (A.isSelfAdjoint.mem_spectrum_eq_re hz).symm
  have hmem_real : z.re ∈ spectrum ℝ (A : H →L[ℂ] H) := by
    rw [← spectrum.algebraMap_mem_iff ℝ]
    exact hre.symm ▸ hz
  have h0 : 0 ≤ z.re := spectrum_nonneg_of_nonneg A.nonneg hmem_real
  have h1 : z.re ≤ 1 := by
    rcases subsingleton_or_nontrivial H with _ | _
    · exfalso
      exact hz ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
    · calc
        z.re ≤ ‖z‖ := Complex.re_le_norm z
        _ ≤ ‖(A : H →L[ℂ] H)‖ := spectrum.norm_le_norm_of_mem hz
        _ ≤ 1 := A.opNorm_le_one
  exact ⟨hre, h0, h1⟩

/-- The bounded Borel symbol `x ↦ scalarPowerFun z x.1.re` on the spectrum of `A` (extended by `0`
when `scalarPowerFun z` is unbounded on `spectrum ℂ A`, which only occurs if `Re z < 0` in
infinite dimension with `0` an accumulation point of the spectrum). -/
noncomputable def complexPowerSymbol (A : QuantumEffect H) (z : ℂ) :
    TauCeti.BoundedBorelFunction (spectrum ℂ (A : H →L[ℂ] H)) := by
  classical
  exact if h : ∃ M : ℝ, 0 ≤ M ∧
      ∀ x : spectrum ℂ (A : H →L[ℂ] H), ‖scalarPowerFun z x.1.re‖ ≤ M
    then TauCeti.BoundedBorelFunction.ofFunction
      (fun x : spectrum ℂ (A : H →L[ℂ] H) => scalarPowerFun z x.1.re)
      ((scalarPowerFun_meas z).comp
        (Complex.continuous_re.measurable.comp continuous_subtype_val.measurable))
      h
    else 0

/-- When `scalarPowerFun z` is bounded on `spectrum ℂ A`, `complexPowerSymbol A z` evaluates to
`scalarPowerFun z x.1.re`. -/
theorem complexPowerSymbol_apply_of_bounded {A : QuantumEffect H} {z : ℂ}
    (h : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : spectrum ℂ (A : H →L[ℂ] H), ‖scalarPowerFun z x.1.re‖ ≤ M)
    (x : spectrum ℂ (A : H →L[ℂ] H)) :
    complexPowerSymbol A z x = scalarPowerFun z x.1.re := by
  dsimp only [complexPowerSymbol]
  split_ifs with h'
  · exact TauCeti.BoundedBorelFunction.ofFunction_apply _ _ h' x
  · exact absurd h h'

/-- Whenever `0 ≤ z.re`, `complexPowerSymbol A z` evaluates to `scalarPowerFun z x.1.re` in
arbitrary dimension. -/
@[simp]
theorem complexPowerSymbol_apply_of_re_nonneg {A : QuantumEffect H} {z : ℂ} (hz : 0 ≤ z.re)
    (x : spectrum ℂ (A : H →L[ℂ] H)) :
    complexPowerSymbol A z x = scalarPowerFun z x.1.re := by
  refine complexPowerSymbol_apply_of_bounded ⟨1, zero_le_one, fun y => ?_⟩ x
  obtain ⟨_, hy0, hy1⟩ := spectrum_subset_Icc A y.2
  by_cases hy_pos : 0 < y.1.re
  · rw [scalarPowerFun_of_pos hy_pos, Complex.norm_exp]
    have hlog : Real.log y.1.re ≤ 0 := Real.log_nonpos hy0 hy1
    have hre : (z * Complex.ofReal (Real.log y.1.re)).re ≤ 0 := by
      simpa using mul_nonpos_of_nonneg_of_nonpos hz hlog
    exact Real.exp_le_one_iff.mpr hre
  · rw [scalarPowerFun_of_nonpos (not_lt.mp hy_pos), norm_zero]
    exact zero_le_one

/-- On a finite-dimensional space `H`, `complexPowerSymbol A z` evaluates to
`scalarPowerFun z x.1.re` for every `z : ℂ`. -/
@[simp]
theorem complexPowerSymbol_apply_of_finiteDimensional [FiniteDimensional ℂ H]
    (A : QuantumEffect H) (z : ℂ) (x : spectrum ℂ (A : H →L[ℂ] H)) :
    complexPowerSymbol A z x = scalarPowerFun z x.1.re := by
  have hfin : (spectrum ℂ (A : H →L[ℂ] H)).Finite := (A : H →L[ℂ] H).finite_spectrum ℂ
  have : Finite (spectrum ℂ (A : H →L[ℂ] H)) := hfin.to_subtype
  obtain ⟨M, hM⟩ :=
    (Set.finite_range (fun y : spectrum ℂ (A : H →L[ℂ] H) => ‖scalarPowerFun z y.1.re‖)).bddAbove
  exact complexPowerSymbol_apply_of_bounded
    ⟨max M 0, le_max_right _ _, fun y => (hM ⟨y, rfl⟩).trans (le_max_left _ _)⟩ x

/-- The Borel complex power `A ^ z = f_z(A)` of a quantum effect `A`. -/
noncomputable def complexPower (A : QuantumEffect H) (z : ℂ) : H →L[ℂ] H :=
  have := A.isStarNormal
  (A : H →L[ℂ] H).borelCalculus (complexPowerSymbol A z)

/-- The bounded Borel symbol `x ↦ if 0 < x.1.re then 1 else 0` on `spectrum ℂ A`. -/
noncomputable def rangeProjSymbol (A : QuantumEffect H) :
    TauCeti.BoundedBorelFunction (spectrum ℂ (A : H →L[ℂ] H)) :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun x : spectrum ℂ (A : H →L[ℂ] H) => if 0 < x.1.re then (1 : ℂ) else 0)
    (Measurable.ite
      (measurableSet_lt measurable_const
        (Complex.continuous_re.measurable.comp continuous_subtype_val.measurable))
      measurable_const measurable_const)
    ⟨1, zero_le_one, fun x => by split_ifs <;> simp⟩

@[simp]
theorem rangeProjSymbol_apply (A : QuantumEffect H) (x : spectrum ℂ (A : H →L[ℂ] H)) :
    rangeProjSymbol A x = if 0 < x.1.re then 1 else 0 :=
  TauCeti.BoundedBorelFunction.ofFunction_apply _ _ _ x

/-- The orthogonal projection `P₀` onto the closure of the range of `A`. -/
noncomputable def rangeProj (A : QuantumEffect H) : H →L[ℂ] H :=
  have := A.isStarNormal
  (A : H →L[ℂ] H).borelCalculus (rangeProjSymbol A)

/-- The bounded Borel symbol `x ↦ if x.1.re ≤ 0 then 1 else 0` on `spectrum ℂ A`. -/
noncomputable def kerProjSymbol (A : QuantumEffect H) :
    TauCeti.BoundedBorelFunction (spectrum ℂ (A : H →L[ℂ] H)) :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun x : spectrum ℂ (A : H →L[ℂ] H) => if x.1.re ≤ 0 then (1 : ℂ) else 0)
    (Measurable.ite
      (measurableSet_le
        (Complex.continuous_re.measurable.comp continuous_subtype_val.measurable) measurable_const)
      measurable_const measurable_const)
    ⟨1, zero_le_one, fun x => by split_ifs <;> simp⟩

@[simp]
theorem kerProjSymbol_apply (A : QuantumEffect H) (x : spectrum ℂ (A : H →L[ℂ] H)) :
    kerProjSymbol A x = if x.1.re ≤ 0 then 1 else 0 :=
  TauCeti.BoundedBorelFunction.ofFunction_apply _ _ _ x

/-- The orthogonal projection `P₁` onto the kernel of `A`. -/
noncomputable def kerProj (A : QuantumEffect H) : H →L[ℂ] H :=
  have := A.isStarNormal
  (A : H →L[ℂ] H).borelCalculus (kerProjSymbol A)

/-- The bounded Borel symbol `x ↦ (Real.sqrt x.1.re : ℂ)` on `spectrum ℂ A`. -/
noncomputable def sqrtSymbol (A : QuantumEffect H) :
    TauCeti.BoundedBorelFunction (spectrum ℂ (A : H →L[ℂ] H)) :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun x : spectrum ℂ (A : H →L[ℂ] H) => (Real.sqrt x.1.re : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp
        (Complex.continuous_re.measurable.comp continuous_subtype_val.measurable)))
    ⟨1, zero_le_one, fun x => by
      have hx1 : x.1.re ≤ 1 := (spectrum_subset_Icc A x.2).2.2
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr hx1⟩

@[simp]
theorem sqrtSymbol_apply (A : QuantumEffect H) (x : spectrum ℂ (A : H →L[ℂ] H)) :
    sqrtSymbol A x = (Real.sqrt x.1.re : ℂ) :=
  TauCeti.BoundedBorelFunction.ofFunction_apply _ _ _ x

private noncomputable def fourthRootSymbol (A : QuantumEffect H) :
    TauCeti.BoundedBorelFunction (spectrum ℂ (A : H →L[ℂ] H)) :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun x : spectrum ℂ (A : H →L[ℂ] H) => (Real.sqrt (Real.sqrt x.1.re) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp
        (Real.continuous_sqrt.measurable.comp
          (Complex.continuous_re.measurable.comp continuous_subtype_val.measurable))))
    ⟨1, zero_le_one, fun x => by
      have hx1 : x.1.re ≤ 1 := (spectrum_subset_Icc A x.2).2.2
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr hx1)⟩

/-- The Borel functional calculus of `sqrtSymbol A` coincides with `CFC.sqrt A`. -/
theorem borelCalculus_sqrtSymbol (A : QuantumEffect H) :
    have := A.isStarNormal
    (A : H →L[ℂ] H).borelCalculus (sqrtSymbol A) = CFC.sqrt (A : H →L[ℂ] H) := by
  have := A.isStarNormal
  let s : H →L[ℂ] H := (A : H →L[ℂ] H).borelCalculus (sqrtSymbol A)
  have hs_sq : s * s = (A : H →L[ℂ] H) := by
    have hid := (A : H →L[ℂ] H).borelCalculus_restrict_id
    dsimp only [s]
    rw [← map_mul]
    refine Eq.trans (congrArg (A : H →L[ℂ] H).borelCalculus ?_) hid
    ext x
    obtain ⟨hx_re, hx0, _⟩ := spectrum_subset_Icc A x.2
    simp only [TauCeti.BoundedBorelFunction.mul_apply, sqrtSymbol_apply,
      TauCeti.BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
      ContinuousMap.id_apply]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx0, hx_re]
  have hs_nn : 0 ≤ s := by
    have hq : star (fourthRootSymbol A) * fourthRootSymbol A = sqrtSymbol A := by
      ext x
      simp only [TauCeti.BoundedBorelFunction.mul_apply, TauCeti.BoundedBorelFunction.star_apply,
        fourthRootSymbol, TauCeti.BoundedBorelFunction.ofFunction_apply, sqrtSymbol_apply,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (Real.sqrt_nonneg _)]
    have hs_eq : s = star ((A : H →L[ℂ] H).borelCalculus (fourthRootSymbol A)) *
        (A : H →L[ℂ] H).borelCalculus (fourthRootSymbol A) := by
      rw [← map_star, ← map_mul, hq]
    rw [hs_eq]
    exact star_mul_self_nonneg _
  exact (CFC.sqrt_unique hs_sq hs_nn).symm

end SpectrumAndSymbols

section OperatorIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `rangeProj A` is a star projection on `H`. -/
theorem isStarProjection_rangeProj (A : QuantumEffect H) :
    IsStarProjection (rangeProj A) := by
  have := A.isStarNormal
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, rangeProj, ← map_mul]
    refine congrArg (A : H →L[ℂ] H).borelCalculus ?_
    ext x
    by_cases hx : 0 < x.1.re <;> simp [hx]
  · rw [IsSelfAdjoint, rangeProj, ← map_star]
    refine congrArg (A : H →L[ℂ] H).borelCalculus ?_
    ext x
    by_cases hx : 0 < x.1.re <;> simp [hx]

/-- `kerProj A` is a star projection on `H`. -/
theorem isStarProjection_kerProj (A : QuantumEffect H) :
    IsStarProjection (kerProj A) := by
  have := A.isStarNormal
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, kerProj, ← map_mul]
    refine congrArg (A : H →L[ℂ] H).borelCalculus ?_
    ext x
    by_cases hx : x.1.re ≤ 0 <;> simp [hx]
  · rw [IsSelfAdjoint, kerProj, ← map_star]
    refine congrArg (A : H →L[ℂ] H).borelCalculus ?_
    ext x
    by_cases hx : x.1.re ≤ 0 <;> simp [hx]

/-- `rangeProj A` and `kerProj A` form a complementary pair of projections: `P₀ + P₁ = 1`. -/
theorem rangeProj_add_kerProj (A : QuantumEffect H) :
    rangeProj A + kerProj A = 1 := by
  have := A.isStarNormal
  rw [rangeProj, kerProj, ← map_add, ← map_one (A : H →L[ℂ] H).borelCalculus]
  refine congrArg (A : H →L[ℂ] H).borelCalculus ?_
  ext x
  by_cases hx : 0 < x.1.re
  · have hx' : ¬ x.1.re ≤ 0 := not_le.mpr hx
    simp [hx, hx']
  · have hx' : x.1.re ≤ 0 := not_lt.mp hx
    simp [hx, hx']

/-- `rangeProj A ∘L kerProj A = 0`. -/
theorem rangeProj_comp_kerProj (A : QuantumEffect H) :
    rangeProj A ∘L kerProj A = 0 := by
  have := A.isStarNormal
  rw [← ContinuousLinearMap.mul_def, rangeProj, kerProj, ← map_mul,
    ← map_zero (A : H →L[ℂ] H).borelCalculus]
  refine congrArg (A : H →L[ℂ] H).borelCalculus ?_
  ext x
  by_cases hx : 0 < x.1.re
  · have hx' : ¬ x.1.re ≤ 0 := not_le.mpr hx
    simp [hx, hx']
  · have hx' : x.1.re ≤ 0 := not_lt.mp hx
    simp [hx, hx']

/-- `kerProj A ∘L rangeProj A = 0`. -/
theorem kerProj_comp_rangeProj (A : QuantumEffect H) :
    kerProj A ∘L rangeProj A = 0 := by
  have := A.isStarNormal
  rw [← ContinuousLinearMap.mul_def, kerProj, rangeProj, ← map_mul,
    ← map_zero (A : H →L[ℂ] H).borelCalculus]
  refine congrArg (A : H →L[ℂ] H).borelCalculus ?_
  ext x
  by_cases hx : 0 < x.1.re
  · have hx' : ¬ x.1.re ≤ 0 := not_le.mpr hx
    simp [hx, hx']
  · have hx' : x.1.re ≤ 0 := not_lt.mp hx
    simp [hx, hx']

/-- For every real `t`, `complexPower A (t * I)` is a contraction: `‖A ^ (it)‖ ≤ 1`. -/
theorem opNorm_complexPower_imag_le_one (A : QuantumEffect H) (t : ℝ) :
    ‖complexPower A (t * Complex.I)‖ ≤ 1 := by
  have := A.isStarNormal
  refine (A : H →L[ℂ] H).norm_borelCalculus_le zero_le_one fun x => ?_
  rw [complexPowerSymbol_apply_of_re_nonneg (by simp)]
  exact norm_scalarPowerFun_imag_le_one t x.1.re

/-- The adjoint of `A ^ (it)` is `A ^ (-it)`. -/
theorem adjoint_complexPower_imag (A : QuantumEffect H) (t : ℝ) :
    ContinuousLinearMap.adjoint (complexPower A (t * Complex.I)) =
      complexPower A ((-t) * Complex.I) := by
  have := A.isStarNormal
  rw [← ContinuousLinearMap.star_eq_adjoint, complexPower, ← map_star, complexPower]
  refine congrArg (A : H →L[ℂ] H).borelCalculus ?_
  ext x
  rw [TauCeti.BoundedBorelFunction.star_apply, complexPowerSymbol_apply_of_re_nonneg (by simp),
    complexPowerSymbol_apply_of_re_nonneg (by simp)]
  exact star_scalarPowerFun_imag t x.1.re

/-- `A ^ (it) ∘L A ^ (-it) = rangeProj A`. -/
theorem complexPower_imag_comp_neg (A : QuantumEffect H) (t : ℝ) :
    complexPower A (t * Complex.I) ∘L complexPower A ((-t) * Complex.I) = rangeProj A := by
  have := A.isStarNormal
  rw [← ContinuousLinearMap.mul_def, complexPower, complexPower, ← map_mul, rangeProj]
  refine congrArg (A : H →L[ℂ] H).borelCalculus ?_
  ext x
  rw [TauCeti.BoundedBorelFunction.mul_apply, complexPowerSymbol_apply_of_re_nonneg (by simp),
    complexPowerSymbol_apply_of_re_nonneg (by simp), rangeProjSymbol_apply]
  exact scalarPowerFun_imag_mul_neg t x.1.re

/-- `A ^ (-it) ∘L A ^ (it) = rangeProj A`. -/
theorem complexPower_neg_comp_imag (A : QuantumEffect H) (t : ℝ) :
    complexPower A ((-t) * Complex.I) ∘L complexPower A (t * Complex.I) = rangeProj A := by
  simpa using complexPower_imag_comp_neg A (-t)

/-- At exponent `0`, `complexPower A 0` equals the range projection `rangeProj A`. -/
@[simp]
theorem complexPower_zero_exp (A : QuantumEffect H) :
    complexPower A 0 = rangeProj A := by
  have := A.isStarNormal
  rw [complexPower, rangeProj]
  refine congrArg (A : H →L[ℂ] H).borelCalculus ?_
  ext x
  rw [complexPowerSymbol_apply_of_re_nonneg (by simp), rangeProjSymbol_apply]
  by_cases hx : 0 < x.1.re <;> simp [scalarPowerFun, hx]

/-- For the identity effect `1`, `1 ^ (it) = 1`. -/
theorem complexPower_one_imag (t : ℝ) :
    complexPower (1 : QuantumEffect H) (t * Complex.I) = 1 := by
  have := (1 : QuantumEffect H).isStarNormal
  rw [complexPower, ← map_one ((1 : QuantumEffect H) : H →L[ℂ] H).borelCalculus]
  refine congrArg ((1 : QuantumEffect H) : H →L[ℂ] H).borelCalculus ?_
  ext x
  have hx1 : x.1 = 1 := by
    have hx : x.1 ∈ spectrum ℂ (1 : H →L[ℂ] H) := x.2
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hx
    by_contra hne
    have hne' : x.1 - 1 ≠ 0 := sub_ne_zero.mpr hne
    have heq : (x.1 - 1) • (1 : H →L[ℂ] H) = x.1 • (1 : H →L[ℂ] H) - 1 := by
      rw [sub_smul, one_smul]
    refine hx ⟨⟨(x.1 - 1) • (1 : H →L[ℂ] H), (x.1 - 1)⁻¹ • (1 : H →L[ℂ] H), ?_, ?_⟩, heq⟩
    · rw [smul_mul_smul_comm, mul_inv_cancel₀ hne', one_mul, one_smul]
    · rw [smul_mul_smul_comm, inv_mul_cancel₀ hne', one_mul, one_smul]
  rw [complexPowerSymbol_apply_of_re_nonneg (by simp), hx1, Complex.one_re,
    scalarPowerFun_one, TauCeti.BoundedBorelFunction.one_apply]

/-- For the zero effect `0`, `0 ^ (it) = 0`. -/
theorem complexPower_zero_imag (t : ℝ) :
    complexPower (0 : QuantumEffect H) (t * Complex.I) = 0 := by
  have := (0 : QuantumEffect H).isStarNormal
  rw [complexPower, ← map_zero ((0 : QuantumEffect H) : H →L[ℂ] H).borelCalculus]
  refine congrArg ((0 : QuantumEffect H) : H →L[ℂ] H).borelCalculus ?_
  ext x
  have hx0 : x.1 = 0 := by
    have hx : x.1 ∈ spectrum ℂ (0 : H →L[ℂ] H) := x.2
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, sub_zero] at hx
    by_contra hne
    refine hx ⟨⟨x.1 • (1 : H →L[ℂ] H), x.1⁻¹ • (1 : H →L[ℂ] H), ?_, ?_⟩, rfl⟩
    · rw [smul_mul_smul_comm, mul_inv_cancel₀ hne, one_mul, one_smul]
    · rw [smul_mul_smul_comm, inv_mul_cancel₀ hne, one_mul, one_smul]
  rw [complexPowerSymbol_apply_of_re_nonneg (by simp), hx0, Complex.zero_re,
    scalarPowerFun_zero, TauCeti.BoundedBorelFunction.zero_apply]

/-- `CFC.sqrt A ∘L rangeProj A = CFC.sqrt A`. -/
theorem sqrt_comp_rangeProj (A : QuantumEffect H) :
    CFC.sqrt (A : H →L[ℂ] H) ∘L rangeProj A = CFC.sqrt (A : H →L[ℂ] H) := by
  have := A.isStarNormal
  rw [← borelCalculus_sqrtSymbol, ← ContinuousLinearMap.mul_def, rangeProj, ← map_mul]
  refine congrArg (A : H →L[ℂ] H).borelCalculus ?_
  ext x
  simp only [TauCeti.BoundedBorelFunction.mul_apply, sqrtSymbol_apply, rangeProjSymbol_apply]
  by_cases hx : 0 < x.1.re
  · simp [hx]
  · simp [hx, Real.sqrt_eq_zero_of_nonpos (not_lt.mp hx)]

/-- `rangeProj A ∘L CFC.sqrt A = CFC.sqrt A`. -/
theorem rangeProj_comp_sqrt (A : QuantumEffect H) :
    rangeProj A ∘L CFC.sqrt (A : H →L[ℂ] H) = CFC.sqrt (A : H →L[ℂ] H) := by
  have := A.isStarNormal
  rw [← borelCalculus_sqrtSymbol, ← ContinuousLinearMap.mul_def, rangeProj, ← map_mul, mul_comm,
    map_mul, ContinuousLinearMap.mul_def, borelCalculus_sqrtSymbol]
  exact sqrt_comp_rangeProj A

/-- `A ∘L rangeProj A = A`. -/
theorem comp_rangeProj_self (A : QuantumEffect H) :
    (A : H →L[ℂ] H) ∘L rangeProj A = A := by
  have := A.isStarNormal
  have hid := (A : H →L[ℂ] H).borelCalculus_restrict_id
  rw [← ContinuousLinearMap.mul_def]
  nth_rw 1 [← hid]
  rw [rangeProj, ← map_mul]
  refine Eq.trans (congrArg (A : H →L[ℂ] H).borelCalculus ?_) hid
  ext x
  obtain ⟨hx_re, hx0, _⟩ := spectrum_subset_Icc A x.2
  simp only [TauCeti.BoundedBorelFunction.mul_apply,
    TauCeti.BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
    ContinuousMap.id_apply, rangeProjSymbol_apply]
  by_cases hx : 0 < x.1.re
  · simp [hx]
  · have hx_eq : x.1.re = 0 := le_antisymm (not_lt.mp hx) hx0
    have hx_zero : x.1 = 0 := by rw [← hx_re, hx_eq, Complex.ofReal_zero]
    simp [hx_zero]

/-- `rangeProj A ∘L A = A`. -/
theorem rangeProj_comp_self (A : QuantumEffect H) :
    rangeProj A ∘L (A : H →L[ℂ] H) = A := by
  have := A.isStarNormal
  have hid := (A : H →L[ℂ] H).borelCalculus_restrict_id
  rw [← ContinuousLinearMap.mul_def]
  nth_rw 1 [← hid]
  rw [rangeProj, ← map_mul, mul_comm, map_mul, ContinuousLinearMap.mul_def, hid]
  exact comp_rangeProj_self A

/-- `CFC.sqrt A` commutes with `complexPower A z` for every `z : ℂ`. -/
theorem commute_sqrt_complexPower (A : QuantumEffect H) (z : ℂ) :
    Commute (CFC.sqrt (A : H →L[ℂ] H)) (complexPower A z) := by
  have := A.isStarNormal
  rw [← borelCalculus_sqrtSymbol, complexPower]
  exact (A : H →L[ℂ] H).commute_borelCalculus_borelCalculus _ _

/-- `complexPower A z` and `complexPower A w` commute for all `z w : ℂ`. -/
theorem commute_complexPower (A : QuantumEffect H) (z w : ℂ) :
    Commute (complexPower A z) (complexPower A w) := by
  have := A.isStarNormal
  exact (A : H →L[ℂ] H).commute_borelCalculus_borelCalculus _ _

/-- `complexPower A z ∘L rangeProj A = complexPower A z` for all `z : ℂ`. -/
theorem complexPower_comp_rangeProj (A : QuantumEffect H) (z : ℂ) :
    complexPower A z ∘L rangeProj A = complexPower A z := by
  have := A.isStarNormal
  rw [← ContinuousLinearMap.mul_def, complexPower, rangeProj, ← map_mul]
  refine congrArg (A : H →L[ℂ] H).borelCalculus ?_
  ext x
  rw [TauCeti.BoundedBorelFunction.mul_apply, rangeProjSymbol_apply]
  dsimp only [complexPowerSymbol]
  split_ifs with h hx
  · rw [TauCeti.BoundedBorelFunction.ofFunction_apply, mul_one]
  · rw [TauCeti.BoundedBorelFunction.ofFunction_apply,
      scalarPowerFun_of_nonpos (not_lt.mp hx), mul_zero]
  · rw [TauCeti.BoundedBorelFunction.zero_apply, zero_mul]
  · rw [TauCeti.BoundedBorelFunction.zero_apply, zero_mul]

/-- `rangeProj A ∘L complexPower A z = complexPower A z` for all `z : ℂ`. -/
theorem rangeProj_comp_complexPower (A : QuantumEffect H) (z : ℂ) :
    rangeProj A ∘L complexPower A z = complexPower A z := by
  have := A.isStarNormal
  rw [← ContinuousLinearMap.mul_def, rangeProj, complexPower, ← map_mul, mul_comm, map_mul,
    ContinuousLinearMap.mul_def]
  exact complexPower_comp_rangeProj A z

/-- `complexPower A z ∘L kerProj A = 0` for all `z : ℂ`. -/
theorem complexPower_comp_kerProj (A : QuantumEffect H) (z : ℂ) :
    complexPower A z ∘L kerProj A = 0 := by
  have := A.isStarNormal
  rw [← ContinuousLinearMap.mul_def, complexPower, kerProj, ← map_mul,
    ← map_zero (A : H →L[ℂ] H).borelCalculus]
  refine congrArg (A : H →L[ℂ] H).borelCalculus ?_
  ext x
  rw [TauCeti.BoundedBorelFunction.mul_apply, kerProjSymbol_apply,
    TauCeti.BoundedBorelFunction.zero_apply]
  dsimp only [complexPowerSymbol]
  split_ifs with h hx
  · rw [TauCeti.BoundedBorelFunction.ofFunction_apply, scalarPowerFun_of_nonpos hx, zero_mul]
  · rw [TauCeti.BoundedBorelFunction.ofFunction_apply, mul_zero]
  · rw [TauCeti.BoundedBorelFunction.zero_apply, zero_mul]
  · rw [TauCeti.BoundedBorelFunction.zero_apply, zero_mul]

/-- `kerProj A ∘L complexPower A z = 0` for all `z : ℂ`. -/
theorem kerProj_comp_complexPower (A : QuantumEffect H) (z : ℂ) :
    kerProj A ∘L complexPower A z = 0 := by
  have := A.isStarNormal
  rw [← ContinuousLinearMap.mul_def, kerProj, complexPower, ← map_mul, mul_comm, map_mul,
    ContinuousLinearMap.mul_def]
  exact complexPower_comp_kerProj A z

private noncomputable def approxRangeProjSymbol (A : QuantumEffect H) (n : ℕ) :
    TauCeti.BoundedBorelFunction (spectrum ℂ (A : H →L[ℂ] H)) :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun x : spectrum ℂ (A : H →L[ℂ] H) =>
      if (1 / (n + 1 : ℝ)) ≤ x.1.re then (1 : ℂ) else 0)
    (Measurable.ite
      (measurableSet_le measurable_const
        (Complex.continuous_re.measurable.comp continuous_subtype_val.measurable))
      measurable_const measurable_const)
    ⟨1, zero_le_one, fun x => by split_ifs <;> simp⟩

private lemma approxRangeProjSymbol_apply (A : QuantumEffect H) (n : ℕ)
    (x : spectrum ℂ (A : H →L[ℂ] H)) :
    approxRangeProjSymbol A n x = if (1 / (n + 1 : ℝ)) ≤ x.1.re then 1 else 0 :=
  TauCeti.BoundedBorelFunction.ofFunction_apply _ _ _ x

private noncomputable def invTruncSymbol (A : QuantumEffect H) (n : ℕ) :
    TauCeti.BoundedBorelFunction (spectrum ℂ (A : H →L[ℂ] H)) :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun x : spectrum ℂ (A : H →L[ℂ] H) =>
      if (1 / (n + 1 : ℝ)) ≤ x.1.re then ((1 / x.1.re : ℝ) : ℂ) else 0)
    (Measurable.ite
      (measurableSet_le measurable_const
        (Complex.continuous_re.measurable.comp continuous_subtype_val.measurable))
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_const (a := (1 : ℝ))).div
          (Complex.continuous_re.measurable.comp continuous_subtype_val.measurable)))
      measurable_const)
    ⟨(n + 1 : ℝ), by positivity, fun x => by
      by_cases hx : (1 / (n + 1 : ℝ)) ≤ x.1.re
      · have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        have hxpos : 0 < x.1.re := hpos.trans_le hx
        rw [ite_eq_left_iff.mpr fun h => absurd hx h, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        simpa using one_div_le_one_div_of_le hpos hx
      · rw [ite_eq_right_iff.mpr fun h => absurd h hx, norm_zero]
        positivity⟩

private noncomputable def invSqrtTruncSymbol (A : QuantumEffect H) (n : ℕ) :
    TauCeti.BoundedBorelFunction (spectrum ℂ (A : H →L[ℂ] H)) :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun x : spectrum ℂ (A : H →L[ℂ] H) =>
      if (1 / (n + 1 : ℝ)) ≤ x.1.re then ((1 / Real.sqrt x.1.re : ℝ) : ℂ) else 0)
    (Measurable.ite
      (measurableSet_le measurable_const
        (Complex.continuous_re.measurable.comp continuous_subtype_val.measurable))
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_const (a := (1 : ℝ))).div
          (Real.continuous_sqrt.measurable.comp
            (Complex.continuous_re.measurable.comp continuous_subtype_val.measurable))))
      measurable_const)
    ⟨Real.sqrt (n + 1 : ℝ), Real.sqrt_nonneg _, fun x => by
      by_cases hx : (1 / (n + 1 : ℝ)) ≤ x.1.re
      · have hpos : (0 : ℝ) < Real.sqrt (1 / (n + 1 : ℝ)) := Real.sqrt_pos.mpr (by positivity)
        have hle : Real.sqrt (1 / (n + 1 : ℝ)) ≤ Real.sqrt x.1.re := Real.sqrt_le_sqrt hx
        rw [ite_eq_left_iff.mpr fun h => absurd hx h, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        calc
          1 / Real.sqrt x.1.re ≤ 1 / Real.sqrt (1 / (n + 1 : ℝ)) :=
            one_div_le_one_div_of_le hpos hle
          _ = Real.sqrt (n + 1 : ℝ) := by
            simp only [one_div, Real.sqrt_inv, inv_inv]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hx, norm_zero]
        exact Real.sqrt_nonneg _⟩

private lemma tendsto_approxRangeProj_apply (A : QuantumEffect H) (x : H) :
    have := A.isStarNormal
    Tendsto (fun n : ℕ => (A : H →L[ℂ] H).borelCalculus (approxRangeProjSymbol A n) x)
      atTop (𝓝 (rangeProj A x)) := by
  have := A.isStarNormal
  have hlim : Tendsto
      (fun n : ℕ => (A : H →L[ℂ] H).spectralPVM.integral (approxRangeProjSymbol A n) x)
      atTop (𝓝 ((A : H →L[ℂ] H).spectralPVM.integral (rangeProjSymbol A) x)) := by
    refine (A : H →L[ℂ] H).spectralPVM.tendsto_integral_apply_filter_of_dominated_convergence
      (l := (atTop : Filter ℕ)) (M := 1)
      (Eventually.of_forall fun n => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => ?_) x
    · rw [approxRangeProjSymbol_apply]
      split_ifs <;> simp
    · by_cases hy : 0 < y.1.re
      · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hy
        have hev : ∀ᶠ n : ℕ in atTop,
            approxRangeProjSymbol A n y = rangeProjSymbol A y := by
          refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
          have hle : (1 / (n + 1 : ℝ)) ≤ y.1.re := by
            have h1 : (1 / (n + 1 : ℝ)) ≤ 1 / (N + 1 : ℝ) :=
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
            exact h1.trans hN.le
          rw [approxRangeProjSymbol_apply, rangeProjSymbol_apply,
            ite_eq_left_iff.mpr fun h => absurd hle h,
            ite_eq_left_iff.mpr fun h => absurd hy h]
        exact tendsto_const_nhds.congr' (EventuallyEq.symm hev)
      · have hy' : y.1.re ≤ 0 := not_lt.mp hy
        have hev : ∀ n : ℕ, approxRangeProjSymbol A n y = rangeProjSymbol A y := fun n => by
          have hnot : ¬ (1 / (n + 1 : ℝ)) ≤ y.1.re :=
            not_le.mpr (hy'.trans_lt (by positivity))
          rw [approxRangeProjSymbol_apply, rangeProjSymbol_apply,
            ite_eq_right_iff.mpr fun h => absurd h hnot,
            ite_eq_right_iff.mpr fun h => absurd h hy]
        simp [hev]
  rw [rangeProj]
  simpa only [(A : H →L[ℂ] H).integral_spectralPVM] using hlim

private lemma invTruncSymbol_mul_id (A : QuantumEffect H) (n : ℕ) :
    invTruncSymbol A n * TauCeti.BoundedBorelFunction.ofContinuousMap
      ((ContinuousMap.id ℂ).restrict (spectrum ℂ (A : H →L[ℂ] H))) =
      approxRangeProjSymbol A n := by
  ext y
  obtain ⟨hy_re, _, _⟩ := spectrum_subset_Icc A y.2
  simp only [TauCeti.BoundedBorelFunction.mul_apply, invTruncSymbol,
    TauCeti.BoundedBorelFunction.ofFunction_apply,
    TauCeti.BoundedBorelFunction.ofContinuousMap_apply,
    ContinuousMap.restrict_apply, ContinuousMap.id_apply, approxRangeProjSymbol]
  by_cases hy : (1 / (n + 1 : ℝ)) ≤ y.1.re
  · have hy_pos : 0 < y.1.re := lt_of_lt_of_le (by positivity) hy
    rw [ite_eq_left_iff.mpr fun h => absurd hy h, ite_eq_left_iff.mpr fun h => absurd hy h]
    nth_rw 2 [← hy_re]
    rw [← Complex.ofReal_mul, one_div_mul_cancel hy_pos.ne', Complex.ofReal_one]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hy, ite_eq_right_iff.mpr fun h => absurd h hy,
      zero_mul]

private lemma invSqrtTruncSymbol_mul_sqrt (A : QuantumEffect H) (n : ℕ) :
    invSqrtTruncSymbol A n * sqrtSymbol A = approxRangeProjSymbol A n := by
  ext y
  simp only [TauCeti.BoundedBorelFunction.mul_apply, invSqrtTruncSymbol,
    TauCeti.BoundedBorelFunction.ofFunction_apply, sqrtSymbol_apply, approxRangeProjSymbol]
  by_cases hy : (1 / (n + 1 : ℝ)) ≤ y.1.re
  · have hy_pos : 0 < y.1.re := lt_of_lt_of_le (by positivity) hy
    have hsqrt_pos : 0 < Real.sqrt y.1.re := Real.sqrt_pos.mpr hy_pos
    rw [ite_eq_left_iff.mpr fun h => absurd hy h, ite_eq_left_iff.mpr fun h => absurd hy h,
      ← Complex.ofReal_mul, one_div_mul_cancel hsqrt_pos.ne', Complex.ofReal_one]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hy, ite_eq_right_iff.mpr fun h => absurd h hy,
      zero_mul]

/-- The range of `kerProj A` coincides with the kernel of `A`. -/
theorem range_kerProj_eq_ker (A : QuantumEffect H) :
    LinearMap.range (kerProj A : H →ₗ[ℂ] H) = LinearMap.ker (A : H →ₗ[ℂ] H) := by
  have := A.isStarNormal
  ext x
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    have hcomp : (A : H →L[ℂ] H) ∘L kerProj A = 0 := by
      rw [← comp_rangeProj_self A, ContinuousLinearMap.comp_assoc, rangeProj_comp_kerProj,
        ContinuousLinearMap.comp_zero]
    exact DFunLike.congr_fun hcomp y
  · intro hAx
    have hzero : ∀ n : ℕ,
        (A : H →L[ℂ] H).borelCalculus (approxRangeProjSymbol A n) x = 0 := fun n => by
      rw [← invTruncSymbol_mul_id A n, map_mul, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, (A : H →L[ℂ] H).borelCalculus_restrict_id, hAx, map_zero]
    have hlim := tendsto_approxRangeProj_apply A x
    simp_rw [hzero] at hlim
    have hrp : rangeProj A x = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
    refine ⟨x, ?_⟩
    have hsum := DFunLike.congr_fun (rangeProj_add_kerProj A) x
    rw [add_apply, one_apply_eq_self, hrp, zero_add] at hsum
    exact hsum

/-- The range of `rangeProj A` coincides with the topological closure of the range of `A`. -/
theorem range_rangeProj_eq_closure_range (A : QuantumEffect H) :
    LinearMap.range (rangeProj A : H →ₗ[ℂ] H) =
      (LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosure := by
  have := A.isStarNormal
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hmem : ∀ n : ℕ,
        (A : H →L[ℂ] H).borelCalculus (approxRangeProjSymbol A n) x ∈
          (LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosure := fun n => by
      refine Submodule.le_topologicalClosure _
        ⟨(A : H →L[ℂ] H).borelCalculus (invTruncSymbol A n) x, ?_⟩
      change (A : H →L[ℂ] H) ((A : H →L[ℂ] H).borelCalculus (invTruncSymbol A n) x) = _
      have hid := (A : H →L[ℂ] H).borelCalculus_restrict_id
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def]
      nth_rw 1 [← hid]
      rw [← map_mul, mul_comm, invTruncSymbol_mul_id]
    exact (LinearMap.range (A : H →ₗ[ℂ] H)).isClosed_topologicalClosure.mem_of_tendsto
      (tendsto_approxRangeProj_apply A x) (Eventually.of_forall hmem)
  · refine Submodule.topologicalClosure_minimal _ ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨(A : H →L[ℂ] H) x, DFunLike.congr_fun (rangeProj_comp_self A) x⟩
    · have hset : (LinearMap.range (rangeProj A : H →ₗ[ℂ] H) : Set H) =
          {y : H | rangeProj A y = y} := by
        ext y
        simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨z, rfl⟩
          exact DFunLike.congr_fun (isStarProjection_rangeProj A).isIdempotentElem z
        · intro hy
          exact ⟨y, hy⟩
      rw [hset]
      exact isClosed_eq (rangeProj A).continuous continuous_id

/-- The kernel of `CFC.sqrt A` coincides with the kernel of `A`. -/
theorem ker_sqrt_eq_ker (A : QuantumEffect H) :
    LinearMap.ker ((CFC.sqrt (A : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      LinearMap.ker (A : H →ₗ[ℂ] H) := by
  ext x
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hsx
    have hsq : CFC.sqrt (A : H →L[ℂ] H) * CFC.sqrt (A : H →L[ℂ] H) = A :=
      CFC.sqrt_mul_sqrt_self (A : H →L[ℂ] H) A.nonneg
    rw [← DFunLike.congr_fun hsq x, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, hsx, map_zero]
  · intro hAx
    have hmem : x ∈ LinearMap.range (kerProj A : H →ₗ[ℂ] H) := by
      rw [range_kerProj_eq_ker]
      exact hAx
    obtain ⟨y, rfl⟩ := hmem
    change (CFC.sqrt (A : H →L[ℂ] H) ∘L kerProj A) y = 0
    rw [← sqrt_comp_rangeProj A, ContinuousLinearMap.comp_assoc, rangeProj_comp_kerProj,
      ContinuousLinearMap.comp_zero, zero_apply]

/-- The topological closure of the range of `CFC.sqrt A` coincides with the topological closure
of the range of `A`. -/
theorem closure_range_sqrt_eq (A : QuantumEffect H) :
    (LinearMap.range ((CFC.sqrt (A : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure =
      (LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosure := by
  have := A.isStarNormal
  rw [← range_rangeProj_eq_closure_range A]
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨CFC.sqrt (A : H →L[ℂ] H) x, DFunLike.congr_fun (rangeProj_comp_sqrt A) x⟩
    · have hset : (LinearMap.range (rangeProj A : H →ₗ[ℂ] H) : Set H) =
          {y : H | rangeProj A y = y} := by
        ext y
        simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨z, rfl⟩
          exact DFunLike.congr_fun (isStarProjection_rangeProj A).isIdempotentElem z
        · intro hy
          exact ⟨y, hy⟩
      rw [hset]
      exact isClosed_eq (rangeProj A).continuous continuous_id
  · rintro _ ⟨x, rfl⟩
    have hmem : ∀ n : ℕ,
        (A : H →L[ℂ] H).borelCalculus (approxRangeProjSymbol A n) x ∈
          (LinearMap.range ((CFC.sqrt (A : H →L[ℂ] H) : H →L[ℂ] H) :
            H →ₗ[ℂ] H)).topologicalClosure := fun n => by
      refine Submodule.le_topologicalClosure _
        ⟨(A : H →L[ℂ] H).borelCalculus (invSqrtTruncSymbol A n) x, ?_⟩
      change CFC.sqrt (A : H →L[ℂ] H)
        ((A : H →L[ℂ] H).borelCalculus (invSqrtTruncSymbol A n) x) = _
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
        ← borelCalculus_sqrtSymbol, ← map_mul, mul_comm, invSqrtTruncSymbol_mul_sqrt]
    exact (LinearMap.range ((CFC.sqrt (A : H →L[ℂ] H) : H →L[ℂ] H) :
      H →ₗ[ℂ] H)).isClosed_topologicalClosure.mem_of_tendsto
      (tendsto_approxRangeProj_apply A x) (Eventually.of_forall hmem)

/-- The ranges of `rangeProj A` and `kerProj A` are mutually orthogonal. -/
theorem isOrtho_range_rangeProj_kerProj (A : QuantumEffect H) :
    (LinearMap.range (rangeProj A : H →ₗ[ℂ] H)) ⟂
      (LinearMap.range (kerProj A : H →ₗ[ℂ] H)) := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  have hk_sa : ContinuousLinearMap.adjoint (kerProj A) = kerProj A :=
    (isStarProjection_kerProj A).isSelfAdjoint
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
  nth_rw 1 [← hk_sa]
  rw [ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
    kerProj_comp_rangeProj, zero_apply, inner_zero_left]

end OperatorIdentities

section FiniteDimSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma mem_spectrum_of_apply_eq_smul (T : H →L[ℂ] H) {α : ℂ} {v : H} (hv0 : v ≠ 0)
    (hv : T v = α • v) : α ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  intro hunit
  obtain ⟨u, hu⟩ := hunit.exists_left_inv
  have h1 : (u * (α • (1 : H →L[ℂ] H) - T)) v = v := by rw [hu, one_apply_eq_self]
  have h2 : (u * (α • (1 : H →L[ℂ] H) - T)) v = 0 := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
      one_apply_eq_self, hv, sub_self, map_zero]
  exact hv0 (h1.symm.trans h2)

/-- On a finite-dimensional space `H`, the Borel calculus `T.borelCalculus f` acts on an
eigenvector `v` of a normal operator `T` with eigenvalue `α` by scalar multiplication by `f α`. -/
theorem borelCalculus_apply_of_apply_eq_smul [FiniteDimensional ℂ H]
    (T : H →L[ℂ] H) [IsStarNormal T]
    (f : TauCeti.BoundedBorelFunction (spectrum ℂ T))
    {α : ℂ} (hα : α ∈ spectrum ℂ T) {v : H} (hv : T v = α • v) :
    T.borelCalculus f v = f ⟨α, hα⟩ • v := by
  have hfin : (spectrum ℂ T).Finite := T.finite_spectrum ℂ
  have : Finite (spectrum ℂ T) := hfin.to_subtype
  obtain ⟨M, hM⟩ :=
    (Set.finite_range (fun z : spectrum ℂ T => ‖(f z - f ⟨α, hα⟩) / (z.1 - α)‖)).bddAbove
  let ψ : TauCeti.BoundedBorelFunction (spectrum ℂ T) :=
    TauCeti.BoundedBorelFunction.ofFunction
      (fun z : spectrum ℂ T => (f z - f ⟨α, hα⟩) / (z.1 - α))
      ((f.measurable.sub measurable_const).div
        (continuous_subtype_val.measurable.sub measurable_const))
      ⟨max M 0, le_max_right _ _, fun z => (hM ⟨z, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨idSym, hid, hid_apply⟩ :
      ∃ idSym : TauCeti.BoundedBorelFunction (spectrum ℂ T),
        T.borelCalculus idSym = T ∧ ∀ z, idSym z = z.1 :=
    ⟨TauCeti.BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ T)),
      T.borelCalculus_restrict_id, fun z => by simp⟩
  have hsym : ψ * (idSym - algebraMap ℂ (TauCeti.BoundedBorelFunction (spectrum ℂ T)) α) =
      f - algebraMap ℂ (TauCeti.BoundedBorelFunction (spectrum ℂ T)) (f ⟨α, hα⟩) := by
    ext z
    simp only [TauCeti.BoundedBorelFunction.sub_apply, TauCeti.BoundedBorelFunction.mul_apply,
      TauCeti.BoundedBorelFunction.algebraMap_apply, ψ,
      TauCeti.BoundedBorelFunction.ofFunction_apply, hid_apply]
    by_cases hza : z.1 = α
    · have hz_eq : z = ⟨α, hα⟩ := Subtype.ext hza
      simp [hz_eq]
    · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hza)]
  have hop : T.borelCalculus f - algebraMap ℂ (H →L[ℂ] H) (f ⟨α, hα⟩) =
      T.borelCalculus ψ * (T - algebraMap ℂ (H →L[ℂ] H) α) := by
    symm
    calc
      T.borelCalculus ψ * (T - algebraMap ℂ (H →L[ℂ] H) α)
        = T.borelCalculus ψ *
            (T.borelCalculus idSym -
              T.borelCalculus (algebraMap ℂ (TauCeti.BoundedBorelFunction (spectrum ℂ T)) α)) := by
            rw [hid, ← AlgHomClass.commutes T.borelCalculus α]
      _ = T.borelCalculus (ψ *
            (idSym - algebraMap ℂ (TauCeti.BoundedBorelFunction (spectrum ℂ T)) α)) := by
            rw [← map_sub T.borelCalculus, ← map_mul T.borelCalculus]
      _ = T.borelCalculus (f -
            algebraMap ℂ (TauCeti.BoundedBorelFunction (spectrum ℂ T)) (f ⟨α, hα⟩)) := by
            rw [hsym]
      _ = T.borelCalculus f - algebraMap ℂ (H →L[ℂ] H) (f ⟨α, hα⟩) := by
            rw [map_sub T.borelCalculus, AlgHomClass.commutes T.borelCalculus (f ⟨α, hα⟩)]
  have hpt := DFunLike.congr_fun hop v
  simp only [sub_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, hv, sub_self, map_zero,
    sub_eq_zero] at hpt
  exact hpt

/-- On a finite-dimensional space `H`, if `A v = μ • v` for `μ : ℝ`, then
`complexPower A z v = scalarPowerFun z μ • v` for every `z : ℂ`. -/
theorem complexPower_apply_of_apply_eq_smul [FiniteDimensional ℂ H]
    (A : QuantumEffect H) (μ : ℝ) (v : H) (hAv : (A : H →L[ℂ] H) v = (μ : ℂ) • v)
    (z : ℂ) :
    complexPower A z v = scalarPowerFun z μ • v := by
  have := A.isStarNormal
  by_cases hv : v = 0
  · subst hv
    simp
  · have hμ : (μ : ℂ) ∈ spectrum ℂ (A : H →L[ℂ] H) :=
      mem_spectrum_of_apply_eq_smul (A : H →L[ℂ] H) hv hAv
    rw [complexPower, borelCalculus_apply_of_apply_eq_smul _ _ hμ hAv,
      complexPowerSymbol_apply_of_finiteDimensional]
    simp

/-- On a complex Hilbert space `H`, if `A v = μ • v` with `0 ≤ μ`, then
`CFC.sqrt A v = (Real.sqrt μ : ℂ) • v`. -/
theorem sqrt_apply_of_apply_eq_smul
    (A : QuantumEffect H) (μ : ℝ) (hμ : 0 ≤ μ) (v : H)
    (hAv : (A : H →L[ℂ] H) v = (μ : ℂ) • v) :
    CFC.sqrt (A : H →L[ℂ] H) v = (Real.sqrt μ : ℂ) • v := by
  let s : H →L[ℂ] H := CFC.sqrt (A : H →L[ℂ] H)
  let r : ℝ := Real.sqrt μ
  have hs_nn : 0 ≤ s := CFC.sqrt_nonneg (A : H →L[ℂ] H)
  have hs_sq : s * s = (A : H →L[ℂ] H) := CFC.sqrt_mul_sqrt_self (A : H →L[ℂ] H) A.nonneg
  have hr_sq : r * r = μ := Real.mul_self_sqrt hμ
  let w : H := s v - (r : ℂ) • v
  suffices hw : w = 0 from sub_eq_zero.mp hw
  rcases eq_or_lt_of_le (Real.sqrt_nonneg μ) with hr0 | hr_pos
  · have hr0' : r = 0 := hr0.symm
    have hμ0 : μ = 0 := by rw [← hr_sq, hr0', mul_zero]
    have hs_sa : IsSelfAdjoint s := IsSelfAdjoint.of_nonneg hs_nn
    have hnorm : ‖s v‖ ^ 2 = 0 := by
      have h1 : (‖s v‖ ^ 2 : ℂ) = ⟪s v, s v⟫_ℂ := (inner_self_eq_norm_sq_to_K (s v)).symm
      have h2 : ⟪s v, s v⟫_ℂ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint, hs_sa.star_eq,
          ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hs_sq, hAv, hμ0,
          Complex.ofReal_zero, zero_smul, inner_zero_right]
      exact_mod_cast h1.trans h2
    have hsv : s v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    simp [w, hsv, hr0']
  · have hsw : s w = -(r : ℂ) • w := by
      calc
        s w = s (s v - (r : ℂ) • v) := rfl
        _ = s (s v) - (r : ℂ) • s v := by rw [map_sub, map_smul]
        _ = (s * s) v - (r : ℂ) • s v := by
              rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        _ = (A : H →L[ℂ] H) v - (r : ℂ) • s v := by rw [hs_sq]
        _ = ((r * r : ℝ) : ℂ) • v - (r : ℂ) • s v := by rw [hAv, hr_sq]
        _ = (r : ℂ) • ((r : ℂ) • v - s v) := by
              rw [Complex.ofReal_mul, ← smul_smul, smul_sub]
        _ = -(r : ℂ) • w := by
              rw [neg_smul, ← smul_neg, neg_sub]
    have hpos : 0 ≤ RCLike.re ⟪w, s w⟫_ℂ :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hs_nn).re_inner_nonneg_right w
    have hval : RCLike.re ⟪w, s w⟫_ℂ = -(r * ‖w‖ ^ 2) := by
      rw [hsw, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
    rw [hval, neg_nonneg] at hpos
    have hnorm : ‖w‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hpos hr_pos
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _)))

/-- The product `A ∘L B` of two commuting quantum effects is a quantum effect. -/
noncomputable def mulEffect (A B : QuantumEffect H)
    (hab : Commute (A : H →L[ℂ] H) B) : QuantumEffect H where
  toContinuousLinearMap := (A : H →L[ℂ] H) ∘L B
  nonneg := Commute.mul_nonneg A.nonneg B.nonneg hab
  le_one := by
    have h1B : 0 ≤ (1 : H →L[ℂ] H) - B := sub_nonneg.mpr B.le_one
    have hcomm : Commute (A : H →L[ℂ] H) ((1 : H →L[ℂ] H) - B) :=
      (Commute.one_right (A : H →L[ℂ] H)).sub_right hab
    have hprod : 0 ≤ (A : H →L[ℂ] H) * ((1 : H →L[ℂ] H) - B) :=
      Commute.mul_nonneg A.nonneg h1B hcomm
    have hsub : 0 ≤ (1 : H →L[ℂ] H) - (A : H →L[ℂ] H) ∘L B := by
      have heq : (1 : H →L[ℂ] H) - (A : H →L[ℂ] H) ∘L B =
          ((1 : H →L[ℂ] H) - (A : H →L[ℂ] H)) +
            (A : H →L[ℂ] H) * ((1 : H →L[ℂ] H) - (B : H →L[ℂ] H)) := by
        rw [← ContinuousLinearMap.mul_def]
        simp only [mul_sub, mul_one, sub_add_sub_cancel]
      rw [heq]
      exact add_nonneg (sub_nonneg.mpr A.le_one) hprod
    exact sub_nonneg.mp hsub

@[simp, grind =]
theorem coe_mulEffect (A B : QuantumEffect H) (hab : Commute (A : H →L[ℂ] H) B) :
    ((mulEffect A B hab : QuantumEffect H) : H →L[ℂ] H) = (A : H →L[ℂ] H) ∘L B :=
  rfl

/-- If `A` and `B` are commuting quantum effects, then `0 ≤ A ∘L B ≤ 1`. -/
theorem commute_mul_effect (A B : QuantumEffect H) (hab : Commute (A : H →L[ℂ] H) B) :
    0 ≤ (A : H →L[ℂ] H) ∘L (B : H →L[ℂ] H) ∧ (A : H →L[ℂ] H) ∘L (B : H →L[ℂ] H) ≤ 1 :=
  ⟨(mulEffect A B hab).nonneg, (mulEffect A B hab).le_one⟩

/-- For commuting quantum effects `A` and `B`, `CFC.sqrt (A ∘L B) = CFC.sqrt A ∘L CFC.sqrt B`. -/
theorem sqrt_mul_of_commute (A B : QuantumEffect H)
    (hab : Commute (A : H →L[ℂ] H) B) :
    CFC.sqrt ((A : H →L[ℂ] H) ∘L (B : H →L[ℂ] H)) =
      CFC.sqrt (A : H →L[ℂ] H) ∘L CFC.sqrt (B : H →L[ℂ] H) := by
  have hsa : Commute (CFC.sqrt (A : H →L[ℂ] H)) (B : H →L[ℂ] H) := by
    rw [CFC.sqrt]
    exact Commute.cfcₙ_nnreal hab NNReal.sqrt
  have hst : Commute (CFC.sqrt (A : H →L[ℂ] H)) (CFC.sqrt (B : H →L[ℂ] H)) := by
    rw [CFC.sqrt]
    exact (Commute.cfcₙ_nnreal hsa.symm NNReal.sqrt).symm
  have hst_nn : 0 ≤ CFC.sqrt (A : H →L[ℂ] H) * CFC.sqrt (B : H →L[ℂ] H) :=
    Commute.mul_nonneg (CFC.sqrt_nonneg _) (CFC.sqrt_nonneg _) hst
  have hst_sq : (CFC.sqrt (A : H →L[ℂ] H) * CFC.sqrt (B : H →L[ℂ] H)) *
      (CFC.sqrt (A : H →L[ℂ] H) * CFC.sqrt (B : H →L[ℂ] H)) =
      (A : H →L[ℂ] H) ∘L (B : H →L[ℂ] H) := by
    rw [← ContinuousLinearMap.mul_def]
    calc
      (CFC.sqrt (A : H →L[ℂ] H) * CFC.sqrt (B : H →L[ℂ] H)) *
          (CFC.sqrt (A : H →L[ℂ] H) * CFC.sqrt (B : H →L[ℂ] H))
        = (CFC.sqrt (A : H →L[ℂ] H) * CFC.sqrt (B : H →L[ℂ] H)) *
            (CFC.sqrt (B : H →L[ℂ] H) * CFC.sqrt (A : H →L[ℂ] H)) := by rw [hst.eq]
      _ = CFC.sqrt (A : H →L[ℂ] H) *
            ((CFC.sqrt (B : H →L[ℂ] H) * CFC.sqrt (B : H →L[ℂ] H)) *
              CFC.sqrt (A : H →L[ℂ] H)) := by simp only [mul_assoc]
      _ = CFC.sqrt (A : H →L[ℂ] H) * ((B : H →L[ℂ] H) * CFC.sqrt (A : H →L[ℂ] H)) := by
            rw [CFC.sqrt_mul_sqrt_self _ B.nonneg]
      _ = (CFC.sqrt (A : H →L[ℂ] H) * CFC.sqrt (A : H →L[ℂ] H)) * (B : H →L[ℂ] H) := by
            rw [← hsa.eq, mul_assoc]
      _ = (A : H →L[ℂ] H) * (B : H →L[ℂ] H) := by
            rw [CFC.sqrt_mul_sqrt_self _ A.nonneg]
  exact CFC.sqrt_unique hst_sq hst_nn

/-- On a finite-dimensional space `H`, for commuting quantum effects `A` and `B` and any `z : ℂ`,
`complexPower (mulEffect A B hab) z = complexPower A z ∘L complexPower B z`. -/
theorem complexPower_mul_of_commute [FiniteDimensional ℂ H]
    (A B : QuantumEffect H) (hab : Commute (A : H →L[ℂ] H) B) (z : ℂ) :
    complexPower (mulEffect A B hab) z = complexPower A z ∘L complexPower B z := by
  let T : Bool → H →ₗ[ℂ] H := fun b =>
    if b then ((A : H →L[ℂ] H) : H →ₗ[ℂ] H) else ((B : H →L[ℂ] H) : H →ₗ[ℂ] H)
  have hT : ∀ i, IsStarNormal (T i) := by
    intro i
    cases i
    · exact ((LinearMap.isSymmetric_iff_isSelfAdjoint _).mp
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp B.isSelfAdjoint)).isStarNormal
    · exact ((LinearMap.isSymmetric_iff_isSelfAdjoint _).mp
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp A.isSelfAdjoint)).isStarNormal
  have hC : Pairwise (Commute on T) := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ hne
    · exact absurd rfl hne
    · ext x
      simpa [T] using DFunLike.congr_fun hab.symm.eq x
    · ext x
      simpa [T] using DFunLike.congr_fun hab.eq x
    · exact absurd rfl hne
  obtain ⟨b, μ, hb⟩ := TauCeti.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute
    T hT hC (Fintype.card_fin _)
  apply ContinuousLinearMap.coe_injective
  refine b.toBasis.ext fun j => ?_
  have hAj : (A : H →L[ℂ] H) (b j) = μ true j • b j := hb true j
  have hBj : (B : H →L[ℂ] H) (b j) = μ false j • b j := hb false j
  have hbj_ne : b j ≠ 0 := b.orthonormal.ne_zero j
  have hα_mem : μ true j ∈ spectrum ℂ (A : H →L[ℂ] H) :=
    mem_spectrum_of_apply_eq_smul (A : H →L[ℂ] H) hbj_ne hAj
  have hβ_mem : μ false j ∈ spectrum ℂ (B : H →L[ℂ] H) :=
    mem_spectrum_of_apply_eq_smul (B : H →L[ℂ] H) hbj_ne hBj
  obtain ⟨hα_re, hα0, _⟩ := spectrum_subset_Icc A hα_mem
  obtain ⟨hβ_re, hβ0, _⟩ := spectrum_subset_Icc B hβ_mem
  have hAj' : (A : H →L[ℂ] H) (b j) = ((μ true j).re : ℂ) • b j := by rwa [hα_re]
  have hBj' : (B : H →L[ℂ] H) (b j) = ((μ false j).re : ℂ) • b j := by rwa [hβ_re]
  have hABj : ((mulEffect A B hab : QuantumEffect H) : H →L[ℂ] H) (b j) =
      (((μ true j).re * (μ false j).re : ℝ) : ℂ) • b j := by
    rw [coe_mulEffect, ContinuousLinearMap.comp_apply, hBj', map_smul, hAj', smul_smul,
      ← Complex.ofReal_mul, mul_comm]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    OrthonormalBasis.coe_toBasis]
  rw [complexPower_apply_of_apply_eq_smul (mulEffect A B hab) _ (b j) hABj z,
    complexPower_apply_of_apply_eq_smul B _ (b j) hBj' z, map_smul,
    complexPower_apply_of_apply_eq_smul A _ (b j) hAj' z, smul_smul,
    scalarPowerFun_mul_of_nonneg z hα0 hβ0, mul_comm]

end FiniteDimSpectral

end

end Papers.arxiv_0812_0630
