module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Bambusi, A. Carati, T. Penati, "Boundary
   effects on the dynamics of chains of coupled oscillators", arXiv:0802.2211,
   https://arxiv.org/abs/0802.2211, DOI: https://doi.org/10.1088/0951-7715/22/4/013. Original
   paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0802_2211.SpectralOptimality

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compiled-TeX Discrepancies and Mathematical Refutations (`arXiv:0802.2211v1`)

This module records compile-checked mathematical refutations inside
`namespace Papers.«arxiv-0802.2211»` for all twelve discrepancies between the compiled TeX formulas
and bounds in `BambusiCaratiPenati.tex` (`arXiv:0802.2211v1`) and
the verified operators and estimates formalized in this project, under standard Lean axioms.

## Cataloged discrepancies

1. `erratum_01_nls_dispersion_and_sqrt2_scaling`: `(2.13)`, `(4.1)`, `(4.4)`, `(4.6)`–`(4.7)`
   dispersion factor `1/2`, signs, `X_{Z₀}` factor `2`, and `1/√2` scaling in `ψ^a`.
2. `erratum_02_dbc_z10_bracket_and_step`: `(2.21)` (`\label{phi.1}`) and L1869 wrong signs/`i`
   in the time-oscillating bracket and omission of `stepSeq` / `sgn(x)` in `Φ`.
3. `erratum_03_stepSeq_definition_typo`: `(3.8)` (`\label{C.e.10}`) contradictory `j ≤ 1`.
4. `erratum_04_sgn_and_hamH01_sign`: L1272 `\mathrm{sgn}(x) = -1` for `x < 1`, and `(3.58)`
   (`\label{h01n}`) sign of `H₀₁ = (a/2) ⟨q, -Δ₁ q⟩` vs `+(a/2) ⟨q, Δ₁ q⟩`.
5. `erratum_05_discrete_laplacian_eigenvalue_norm`: Remark `3.7` (`\label{C.r.1}`) and `(3.65)`
   printed eigenvalue `sin²(k μ)` (norm `1`) vs actual `4 sin²(k μ / 2)` (norm `4`).
6. `erratum_06_homological_inverse_norm_bound`: Lemma `3.3` (`(3.32)`, `(3.34)`–`(3.40)`, `T = 1`)
   and the unnumbered `‖X_{χ₁₀}‖ ≤ (1/2) ‖X_{H₁}‖` display in Lemma `3.7`'s proof vs actual
   `≥ 2/3` lower bound at `a = 0` and period `2π`.
7. `erratum_07_theorem_3_1_chi10_formula`: Theorem `3.1` item 2 `(3.15)` global
   minus and `(ξ, η)` vs `(ψ, ψ̄)`, and Lemma `3.7` statement missing `s_j`.
8. `erratum_08_corollary_3_4_spurious_i`: Corollary `3.4` (`(3.72)`) spurious
   imaginary unit `i` on `ψ³ ψ̄` and `ψ ψ̄³`.
9. `erratum_09_lemma_4_1_sobolev_shift_range`: Lemma `4.1` proof (L1747–1753) invalid use of
   Corollary `3.5` (`s₁ = 1`, `s + s₁ < 5/2`) for `3/2 ≤ s < 5/2`, alongside Duhamel IBP repair.
10. `erratum_10_lemma_4_2_z2_regularity_range`: Lemma `4.2` (`\label{psi1}`) lossless `‖z₂‖_{s,0}`
    bound from `(3.67)` at `s₁ = 1` restricted to `1/2 < s < 3/2`.
11. `erratum_11_theorem_2_2_short_time_exponent`: Theorem `2.2` (`\label{t.22.1}`, `(2.22)`) pure
    `O(μ^{1-b})` asymptotic holding for all `0 < b < 1` when `1/2 < s ≤ 3/2` and `s - 3/2 < b < 1`
    when `3/2 < s < 5/2`.
12. `erratum_12_gronwall_lemma_a3_constants`: Appendix A Lemma `A.3` (`\label{B.approx}`, `(A.8)`)
    printed `e^{ρ₁ t}` omitting `12 C²` from `‖dP‖ ≤ 3 ρ₁ (2C)²` and `|t|` on `[-T, T]`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real NNReal RealInnerProductSpace

namespace Papers.arxiv_0802_2211

/-! ### Discrepancy 1: NLS dispersion `1/2`, `X_{Z₀}` factor `2`, and `1/√2` scaling -/

/-- **Erratum 1 (`(2.13)`, `(4.1)`, `(4.4)`, `(4.6)`–`(4.7)`)**:
(a) The explicit unit-amplitude plane wave `semiclassicalPlaneWave (-1) (-γ) 1 1` is a classical
solution of `IsTwoSidedPeriodicNLS γ 1 φ` (`-i ∂_τ φ = -(1/2) ∂_{xx} φ + γ |φ|² φ`), yet
violates the printed dispersion-`1` PDE `-i ∂_τ φ = -∂_{xx} φ + γ |φ|² φ` at `(0, 0)`.
(b) `toPsiSite (μ • gridEmbed φ₀) j` carries the `(1/√2)` factor from `(3.70)`, refuting
`ψ^a_j = μ e^{it} φ^a(μ j, a μ² t)` in `(4.7)`.
(c) `X_{Z₀}(ψ)_j = 2 i γ̃ |ψ_j|² ψ_j` carries the factor `2` omitted in `(4.1)`. -/
theorem erratum_01_nls_dispersion_and_sqrt2_scaling :
    let γ : ℝ := nlsGamma 1 0 1
    let φ : ℝ → ℝ → ℂ := fun τ x ↦
      TauCeti.PDE.semiclassicalPlaneWave (-1) (-γ) (fun _ : Fin 1 ↦ 1) 1 τ (fun _ ↦ x)
    (IsTwoSidedPeriodicNLS γ 1 φ ∧
      -Complex.I * deriv (fun s ↦ φ s 0) 0 ≠
        -deriv (deriv (φ 0)) 0 + (γ : ℂ) * ((‖φ 0 0‖ ^ 2 : ℝ) : ℂ) * φ 0 0) ∧
    (let μ : ℝ := latticeSpacing 1
     let z₀ : PhaseSpace 1 1 0 := μ • gridEmbed 1 (by norm_num : 1 / 2 < (1 : ℝ)) le_rfl
       (phiZeroDatum 1)
     ‖toPsiSite z₀ ⟨1, by omega⟩‖ ≠ μ) ∧
    (let z_unit : PhaseSpace 0 1 0 :=
       ⟨ofSiteSeq 0 1 0 (fun j ↦ if j.1 = 0 then Real.sqrt 2 else 0), 0⟩
     toPsiSite ((phaseSymplecticForm 0 1 0).hamiltonianVectorField (hamZ0 0 1) z_unit)
       ⟨0, by omega⟩ ≠
       Complex.I * (3 / 8 : ℂ) * ((‖toPsiSite z_unit ⟨0, by omega⟩‖ ^ 2 : ℝ) : ℂ) *
         toPsiSite z_unit ⟨0, by omega⟩) := by
  intro γ φ
  have hφ_sol : IsTwoSidedPeriodicNLS γ 1 φ := by
    refine (isTwoSidedPeriodicNLS_def γ 1 φ).2 ⟨zero_le_one,
      TauCeti.PDE.isPeriodicSemiclassicalNLS1D_planeWave (by norm_num : (-1 : ℝ) ≠ 0) (-γ) 1 1 1,
      ?_⟩
    have hrev : (fun τ x ↦ φ (-τ) x) =
        fun τ x ↦ TauCeti.PDE.semiclassicalPlaneWave 1 γ (fun _ : Fin 1 ↦ 1) 1 τ (fun _ ↦ x) := by
      ext τ x
      simp only [φ, TauCeti.PDE.semiclassicalPlaneWave_def, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_const, Finset.card_singleton, one_smul,
        Int.cast_one, one_mul, one_pow, norm_one, mul_one]
      congr 2; push_cast; ring
    rw [hrev]
    exact TauCeti.PDE.isPeriodicSemiclassicalNLS1D_planeWave one_ne_zero γ 1 1 1
  refine ⟨⟨hφ_sol, ?_⟩, ?_, ?_⟩
  · have hpde := hφ_sol.pde_eq ⟨by norm_num, zero_le_one⟩ 0
    have hφ0 : φ 0 = fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)) := by
      ext x
      simp only [φ, TauCeti.PDE.semiclassicalPlaneWave_def, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_const, Finset.card_singleton, one_smul,
        Int.cast_one, one_mul, mul_zero, sub_zero]
    have hd1 : deriv (φ 0) = fun x : ℝ ↦ Complex.I * Complex.exp (Complex.I * (x : ℂ)) := by
      ext x; rw [hφ0]
      have hd : HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ)))
          (Complex.I * Complex.exp (Complex.I * (x : ℂ))) x := by
        have hlin : HasDerivAt (fun y : ℝ ↦ Complex.I * (y : ℂ)) Complex.I x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul Complex.I
        simpa [mul_comm] using hlin.cexp
      exact hd.deriv
    have hd2 : deriv (deriv (φ 0)) 0 = -1 := by
      rw [hd1]
      have hd : HasDerivAt (fun y : ℝ ↦ Complex.I * Complex.exp (Complex.I * (y : ℂ)))
          (Complex.I * (Complex.I * Complex.exp (Complex.I * (0 : ℂ)))) 0 := by
        have hlin : HasDerivAt (fun y : ℝ ↦ Complex.I * (y : ℂ)) Complex.I 0 := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I
        have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ)))
            (Complex.I * Complex.exp (Complex.I * (0 : ℂ))) 0 := by
          simpa [mul_comm] using hlin.cexp
        exact hexp.const_mul Complex.I
      rw [hd.deriv]; simp
    rw [hpde, hd2]
    intro heq
    have hhalf : -(1 / 2 : ℂ) * (-1) = -(-1) :=
      add_right_cancel heq
    norm_num at hhalf
  · intro μ z₀
    have hpsi : toPsiSite z₀ ⟨1, by omega⟩ =
        (μ : ℂ) * ((1 / Real.sqrt 2 : ℂ) *
          evalPaper (by norm_num : 1 / 2 < (1 : ℝ)) le_rfl (phiZeroDatum 1) (μ * 1)) := by
      dsimp only [z₀, μ]
      rw [toPsiSite_smul, toPsiSite_gridEmbed]
      simp only [mul_one, Int.cast_one]
      ring
    have hμ_eq : μ = Real.pi / 2 := by
      dsimp only [μ]; rw [latticeSpacing_def]; norm_num
    rw [hpsi, mul_one, evalPaper_phiZeroDatum, hμ_eq, Real.sin_pi_div_two, Complex.ofReal_one]
    have hnorm : ‖((Real.pi / 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℂ) * (Complex.I * 1))‖ =
        (Real.pi / 2) / Real.sqrt 2 := by
      simp only [one_div, norm_mul, norm_inv, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ Real.pi / 2),
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_one]
      ring
    rw [hnorm]
    intro heq
    have hsqrt2 : Real.sqrt 2 = 1 := by
      have hpi : Real.pi / 2 ≠ 0 := by positivity
      have hmul := (div_eq_iff (Real.sqrt_pos.2 zero_lt_two).ne').1 heq
      exact (mul_left_cancel₀ hpi (by linarith)).symm
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · intro z_unit
    rw [toPsiSite_hamiltonianVectorField_hamZ0]
    have hj : toPsiSite z_unit ⟨0, by omega⟩ = 1 := by
      rw [toPsiSite_eq_toXiSite, toXiSite_def]
      simp [z_unit, toSiteSeq_ofSiteSeq, toSiteSeq_zero]
    rw [hj, nlsGammaTilde_def]
    norm_num [norm_one, Complex.I_ne_zero]

/-! ### Discrepancy 2: `dbcZ10` `(2.21)`/L1869 bracket signs and missing `stepSeq` -/

/-- **Erratum 2 (`(2.21)` `\label{phi.1}` and L1869)**:
(a) At `N = 2, a = 0, α = 1, t = π/2, k = 1`, the verified leading Fourier bracket for `dbcZ10`
is `4 i e^{i t} + 3 i e^{2 i t} - i e^{-2 i t} - 6 i = -4 - 8 i`, strictly differing from twice
the bracket printed in `(2.21)`/L1869 (`2 * (4 e^{it} - 3 e^{2it} - e^{-2it} - 6 i e^{it}
+ 6 i) = 20 + 20 i`).
(b) At `j = -1` (`x = -π/3`) with `φ⁰(x) = i sin x`, `s_j (-i (φ⁰(μ j))²) = -i ≠ i`, refuting
the omission of `stepSeq` / `circleSign` in `(2.21)` and L1869. -/
theorem erratum_02_dbc_z10_bracket_and_step :
    (4 * Complex.I * Complex.exp (Complex.I * (modeFreq 2 0 1 : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) +
      3 * Complex.I * Complex.exp (2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) -
      Complex.I * Complex.exp (-2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) - 6 * Complex.I ≠
      2 * (4 * Complex.exp (Complex.I * (modeFreq 2 0 1 : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) -
        3 * Complex.exp (2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) -
        Complex.exp (-2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) -
        6 * Complex.I * Complex.exp (Complex.I * (modeFreq 2 0 1 : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) +
        6 * Complex.I)) ∧
    (let j : LatticeIdx 2 := ⟨-1, by omega⟩
     let u_site : ℂ := evalPaper (by norm_num : 1 / 2 < (1 : ℝ)) le_rfl (phiZeroDatum 1)
       (latticeSpacing 2 * j.1)
     (stepSeq j.1 : ℂ) * (-Complex.I * u_site ^ 2) ≠ -Complex.I * u_site ^ 2) := by
  refine ⟨?_, ?_⟩
  · have hω : modeFreq 2 0 1 = 1 := by rw [modeFreq_def]; simp
    have h1 : Complex.exp (Complex.I * (modeFreq 2 0 1 : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) =
        Complex.I := by
      rw [hω, Complex.ofReal_one, mul_one, mul_comm, Complex.exp_mul_I]
      simp
    have h2 : Complex.exp (2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -1 := by
      rw [show 2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = Real.pi * Complex.I by push_cast; ring,
        Complex.exp_pi_mul_I]
    have h3 : Complex.exp (-2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -1 := by
      rw [show -2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -(Real.pi * Complex.I) by
          push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
    rw [h1, h2, h3]
    intro h
    have hre := congrArg Complex.re h
    norm_num [Complex.I_sq] at hre
  · intro j u_site
    have hj : stepSeq j.1 = -1 := stepSeq_of_neg (by decide : j.1 < 0)
    have hu : u_site = Complex.I * Real.sin (-(Real.pi / 3)) := by
      dsimp only [u_site]
      rw [evalPaper_phiZeroDatum]
      have harg : latticeSpacing 2 * (j.1 : ℝ) = -(Real.pi / 3) := by
        dsimp [j]; rw [latticeSpacing_def]; norm_num
      rw [harg]
    have hsin : Real.sin (-(Real.pi / 3)) ≠ 0 := by
      rw [Real.sin_neg, neg_ne_zero, Real.sin_pi_div_three]
      positivity
    have hsq_c : (Complex.I * (Real.sin (-(Real.pi / 3)) : ℂ)) ^ 2 =
        (-(Real.sin (-(Real.pi / 3)) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hj, hu, hsq_c]
    intro heq
    have hz : 2 * Complex.I * ((Real.sin (-(Real.pi / 3)) ^ 2 : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_neg, Complex.ofReal_one] at heq
      linear_combination -heq
    have hsq0_c : ((Real.sin (-(Real.pi / 3)) ^ 2 : ℝ) : ℂ) = 0 :=
      (mul_eq_zero.1 hz).resolve_left (by simp [Complex.I_ne_zero])
    exact hsin (sq_eq_zero_iff.1 (Complex.ofReal_eq_zero.1 hsq0_c))

/-! ### Discrepancy 3: `(3.8)` `\label{C.e.10}` contradictory `j ≤ 1` typo -/

/-- **Erratum 3 (`(3.8)` `\label{C.e.10}`)**: no function `s : ℤ → ℝ` can satisfy `(3.8)`
as printed (`s 1 = 1 ∧ s 0 = 0 ∧ ∀ j ≤ 1, s j = -1`); the repaired `stepSeq` satisfies
`stepSeq 1 = 1 ∧ stepSeq 0 = 0 ∧ stepSeq (-1) = -1`. -/
theorem erratum_03_stepSeq_definition_typo :
    (¬ ∃ s : ℤ → ℝ, (∀ j : ℤ, 1 ≤ j → s j = 1) ∧ s 0 = 0 ∧ (∀ j : ℤ, j ≤ 1 → s j = -1)) ∧
      (stepSeq 1 = 1 ∧ stepSeq 0 = 0 ∧ stepSeq (-1) = -1) := by
  refine ⟨fun ⟨s, _, hs0, hsle⟩ ↦ ?_,
    ⟨stepSeq_of_pos one_pos, stepSeq_zero, stepSeq_of_neg (by omega)⟩⟩
  linarith [hsle 0 (by omega)]

/-! ### Discrepancy 4: `\mathrm{sgn}(x)` (`x < 1`) and `(3.58)` `\label{h01n}` sign of `H₀₁` -/

/-- **Erratum 4 (L1272 `\mathrm{sgn}` and `(3.58)` `\label{h01n}`)**:
(a) No function `g : ℝ → ℝ` satisfies `g 0 = 0` and `∀ x < 1, g x = -1`.
(b) Since `(Δ₁ q)_j = 2 q_j - q_{j+1} - q_{j-1}` is positive semidefinite, `hamH01 1 z = 1 > 0`
on `z = (0, δ₀)`, strictly differing from `(1/2) ⟨q, -Δ₁ q⟩ = -1`. -/
theorem erratum_04_sgn_and_hamH01_sign :
    (¬ ∃ g : ℝ → ℝ, (∀ x : ℝ, 0 < x → g x = 1) ∧ g 0 = 0 ∧ (∀ x : ℝ, x < 1 → g x = -1)) ∧
    (circleSign (1 / 2) = 1 ∧ circleSign 0 = 0 ∧ circleSign (-(1 / 2)) = -1) ∧
    (let q : WeightedSeq 1 1 0 := ofSiteSeq 1 1 0 (fun j ↦ if j.1 = 0 then 1 else 0)
     let z : PhaseSpace 1 1 0 := ⟨0, q⟩
     hamH01 1 z = 1 ∧
       (1 / 2 : ℝ) * ∑ j : LatticeIdx 1, toSiteSeq z.2 j *
         (-discreteLaplacian 1 (toSiteSeq z.2) j) = -1) := by
  refine ⟨fun ⟨g, _, hg0, hglt⟩ ↦ ?_, ?_, ?_⟩
  · linarith [hglt 0 one_pos]
  · have h2pi : 2 < Real.pi := by
      have h := Real.sin_lt (by positivity : (0 : ℝ) < Real.pi / 2)
      rw [Real.sin_pi_div_two] at h
      linarith
    refine ⟨circleSign_of_mem_Ioo_pos ⟨by norm_num, by linarith⟩,
      circleSign_zero,
      circleSign_of_mem_Ioo_neg ⟨by linarith, by norm_num⟩⟩
  · intro q z
    have hq_site : ∀ j : LatticeIdx 1, toSiteSeq q j = if j.1 = 0 then 1 else 0 := fun j ↦ by
      dsimp [q]; rw [toSiteSeq_ofSiteSeq]
    have h01 : hamH01 1 z = 1 := by
      rw [hamH01_eq_sum_laplacian]
      have hsum : (∑ j : LatticeIdx 1, toSiteSeq z.2 j * discreteLaplacian 1 (toSiteSeq z.2) j) =
          2 := by
        have hsing : ∀ j : LatticeIdx 1, j ≠ ⟨0, by omega⟩ →
            toSiteSeq z.2 j * discreteLaplacian 1 (toSiteSeq z.2) j = 0 := fun j hj ↦ by
          have hj0 : j.1 ≠ 0 := fun h ↦ hj (LatticeIdx.ext h)
          change toSiteSeq q j * discreteLaplacian 1 (toSiteSeq q) j = 0
          rw [hq_site j, ite_eq_right hj0, zero_mul]
        rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj ↦ hsing j hj) (by simp)]
        change toSiteSeq q ⟨0, by omega⟩ * discreteLaplacian 1 (toSiteSeq q) ⟨0, by omega⟩ = 2
        rw [discreteLaplacian_def, hq_site ⟨0, by omega⟩, ite_eq_left rfl, one_mul]
        have hr1 : (shiftRightIdx 1 ⟨0, by omega⟩).1 = 1 := by
          rw [shiftRightIdx_val]; simp
        have hl1 : (shiftLeftIdx 1 ⟨0, by omega⟩).1 = -1 := by
          rw [shiftLeftIdx_of_ne (by decide)]; simp
        rw [hq_site (shiftRightIdx 1 ⟨0, by omega⟩), hq_site (shiftLeftIdx 1 ⟨0, by omega⟩),
          hr1, hl1]
        norm_num
      change (1 / 2 : ℝ) *
          (∑ j : LatticeIdx 1, toSiteSeq z.2 j * discreteLaplacian 1 (toSiteSeq z.2) j) = 1
      rw [hsum]; norm_num
    refine ⟨h01, ?_⟩
    have hneg : (1 / 2 : ℝ) * ∑ j : LatticeIdx 1, toSiteSeq z.2 j *
        (-discreteLaplacian 1 (toSiteSeq z.2) j) = -hamH01 1 z := by
      rw [hamH01_eq_sum_laplacian]
      simp_rw [mul_neg, Finset.sum_neg_distrib]
      ring
    rw [hneg, h01]

/-! ### Discrepancy 5: Remark `3.7` (`\label{C.r.1}`) Laplacian eigenvalue `4 sin²(k μ / 2)` -/

/-- **Erratum 5 (Remark `3.7` `\label{C.r.1}` and `(3.65)`)**: at the Nyquist mode `k = -(N + 1)`
(here `N = 0`, `k = -1`), `discreteLaplacianSeq` acts with eigenvalue `4 * sin²((k μ) / 2) = 4 > 1`,
so `‖discreteLaplacianSeq q‖ = 4 ‖q‖`, refuting the printed eigenvalue `sin²(k μ) = 0` and
norm-`1` claim. -/
theorem erratum_05_discrete_laplacian_eigenvalue_norm :
    let k : LatticeIdx 0 := ⟨-1, by omega⟩
    let q : WeightedSeq 0 1 0 := ⟨fun m ↦ if m = k then 1 else 0⟩
    (4 * Real.sin ((k.1 : ℝ) * latticeSpacing 0 / 2) ^ 2 = 4 ∧
      Real.sin ((k.1 : ℝ) * latticeSpacing 0) ^ 2 = 0) ∧
    (‖q‖ ≠ 0 ∧ ‖discreteLaplacianSeq 0 1 0 q‖ = 4 * ‖q‖) := by
  intro k q
  have harg : (k.1 : ℝ) * latticeSpacing 0 = -Real.pi := by
    dsimp [k]; rw [latticeSpacing_def]; norm_num
  have heig4 : 4 * Real.sin ((k.1 : ℝ) * latticeSpacing 0 / 2) ^ 2 = 4 := by
    rw [harg, neg_div, Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  have hwrong : Real.sin ((k.1 : ℝ) * latticeSpacing 0) ^ 2 = 0 := by
    rw [harg, Real.sin_neg, Real.sin_pi, neg_zero, sq, mul_zero]
  have hq_norm : ‖q‖ ≠ 0 := by
    intro h0
    have hcoeff : q.coeff k = 0 :=
      congrArg (fun w : WeightedSeq 0 1 0 ↦ w.coeff k) (norm_eq_zero.1 h0)
    dsimp [q] at hcoeff; simp at hcoeff
  have hlap_eq : discreteLaplacianSeq 0 1 0 q = (4 : ℝ) • q := by
    ext m
    rw [discreteLaplacianSeq_coeff, WeightedSeq.smul_coeff]
    by_cases hm : m = k
    · subst hm; simp only [q, ↓reduceIte, mul_one]
      have heig4' : 4 * Real.sin ((k.1 : ℝ) * Real.pi / (2 * ((0 : ℕ) : ℝ) + 2)) ^ 2 = 4 := by
        simpa [latticeSpacing_def, mul_div_assoc] using heig4
      exact heig4'
    · simp [q, hm]
  refine ⟨⟨heig4, hwrong⟩, hq_norm, ?_⟩
  rw [hlap_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]

/-! ### Discrepancy 6: Homological inverse `L₀⁻¹` norm bound `2/3 > 1/2` and period `2π ≠ 1` -/

/-- **Erratum 6 (Lemma `3.3` `(3.32)`, `(3.34)`–`(3.40)` `T = 1`, and Lemma `3.7` proof display)**:
At `a = 0, α = 1`, both `hamVecNorm (chi10PBC 1)` and `hamVecNorm (chi10Skew 1)` are at least
`(2 / 3)` times the nonzero norm of `X_{H₁}`, strictly exceeding the printed `(1 / 2)` bound
(`1 / (2 (1 - 3 a))` at `a = 0`); moreover `harmonicFlow` has period `2 π`, not `1`. -/
theorem erratum_06_homological_inverse_norm_bound :
    (0 < hamVecNorm 1 1 0 (hamH1PBC 1) ∧
      (1 / 2 : ℝ) * hamVecNorm 1 1 0 (hamH1PBC 1) < hamVecNorm 1 1 0 (chi10PBC 1)) ∧
    (0 < hamVecNorm 1 1 0 (hamH1Skew 1) ∧
      (1 / 2 : ℝ) * hamVecNorm 1 1 0 (hamH1Skew 1) < hamVecNorm 1 1 0 (chi10Skew 1)) ∧
    (harmonicFlow 0 1 0 1 ≠ LinearIsometryEquiv.refl ℝ (PhaseSpace 0 1 0) ∧
      harmonicFlow 0 1 0 (2 * Real.pi) = LinearIsometryEquiv.refl ℝ (PhaseSpace 0 1 0)) := by
  have hpos_pbc : 0 < hamVecNorm 1 1 0 (hamH1PBC 1) := by
    let z : PhaseSpace 1 1 0 := ⟨0, ofSiteSeq 1 1 0 (fun _ ↦ 1)⟩
    have hX_ne : (phaseSymplecticForm 1 1 0).hamiltonianVectorField (hamH1PBC 1) z ≠ 0 :=
      fun h0 ↦ by
        have h1 : toSiteSeq ((phaseSymplecticForm 1 1 0).hamiltonianVectorField
            (hamH1PBC 1) z).1 ⟨0, by omega⟩ = 0 := by simp [h0]
        rw [hamiltonianVectorField_hamH1PBC, toSiteSeq_ofSiteSeq] at h1
        dsimp [z] at h1; rw [toSiteSeq_ofSiteSeq] at h1; norm_num at h1
    have hbd := (isHomogHamClass_hamH1PBC 1 1 0 1).norm_hamiltonianVectorField_le z
    have hX_pos : 0 < ‖(phaseSymplecticForm 1 1 0).hamiltonianVectorField (hamH1PBC 1) z‖ :=
      norm_pos_iff.2 hX_ne
    by_contra! hle
    have hle0 : hamVecNorm 1 1 0 (hamH1PBC 1) = 0 :=
      le_antisymm hle (hamVecNorm_nonneg _ _ _ _)
    rw [hle0, zero_mul] at hbd
    linarith
  have hpos_skew : 0 < hamVecNorm 1 1 0 (hamH1Skew 1) := by
    let z : PhaseSpace 1 1 0 :=
      ⟨0, ofSiteSeq 1 1 0 (fun j ↦ if j.1 = 1 then 1 else if j.1 = -1 then -1 else 0)⟩
    have hzs : IsSkewSymmetric z := by
      rw [isSkewSymmetric_def]; intro j
      refine ⟨by simp [z], ?_⟩
      dsimp [z]; rw [toSiteSeq_ofSiteSeq, toSiteSeq_ofSiteSeq, reflectIdx_val]
      have hj := j.2
      split_ifs <;> first | omega | ring
    have hX_ne : (phaseSymplecticForm 1 1 0).hamiltonianVectorField (hamH1Skew 1) z ≠ 0 :=
      fun h0 ↦ by
        have h1 : toSiteSeq ((phaseSymplecticForm 1 1 0).hamiltonianVectorField
            (hamH1Skew 1) z).1 ⟨1, by omega⟩ = 0 := by simp [h0]
        rw [hamiltonianVectorField_hamH1Skew, (skewProj_eq_self_iff z).2 hzs,
          hamiltonianVectorField_hamH1, toSiteSeq_ofSiteSeq] at h1
        dsimp [z] at h1; rw [toSiteSeq_ofSiteSeq, stepSeq_of_pos one_pos] at h1
        norm_num at h1
    have hbd := (isHomogHamClass_hamH1Skew 1 1 0 1).norm_hamiltonianVectorField_le z
    have hX_pos : 0 < ‖(phaseSymplecticForm 1 1 0).hamiltonianVectorField (hamH1Skew 1) z‖ :=
      norm_pos_iff.2 hX_ne
    by_contra! hle
    have hle0 : hamVecNorm 1 1 0 (hamH1Skew 1) = 0 :=
      le_antisymm hle (hamVecNorm_nonneg _ _ _ _)
    rw [hle0, zero_mul] at hbd
    linarith
  refine ⟨⟨hpos_pbc, ?_⟩, ⟨hpos_skew, ?_⟩, ?_, ?_⟩
  · linarith [two_thirds_hamVecNorm_hamH1PBC_le_chi10PBC 1 1 0 1]
  · linarith [two_thirds_hamVecNorm_hamH1Skew_le_chi10Skew 1 1 0 1]
  · intro heq
    let z : PhaseSpace 0 1 0 := ⟨⟨fun _ ↦ 1⟩, 0⟩
    have hz1 := congrArg (fun T : PhaseSpace 0 1 0 ≃ₗᵢ[ℝ] PhaseSpace 0 1 0 ↦
      (T z).1.coeff ⟨0, by omega⟩) heq
    change (harmonicFlow 0 1 0 1 z).1.coeff ⟨0, by omega⟩ = z.1.coeff ⟨0, by omega⟩ at hz1
    simp only [harmonicFlow_fst_coeff, WeightedSeq.zero_coeff, mul_zero, sub_zero, z] at hz1
    have h2pi : 2 < Real.pi := by
      have h := Real.sin_lt (by positivity : (0 : ℝ) < Real.pi / 2)
      rw [Real.sin_pi_div_two] at h
      linarith
    have hsin1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith)
    have hcos_sq : Real.cos 1 ^ 2 < 1 := by
      nlinarith [Real.cos_sq_add_sin_sq 1, sq_pos_of_pos hsin1]
    nlinarith
  · ext z k <;> simp [harmonicFlow_fst_coeff, harmonicFlow_snd_coeff, Real.cos_two_pi,
      Real.sin_two_pi]

/-! ### Discrepancy 7: Theorem `3.1` item 2 `(3.15)` signs/variables and Lemma `3.7` `s_j` -/

/-- **Erratum 7 (`(3.15)` `\label{3)}` and Lemma `3.7`)**:
(a) At `N = 1, α = 1` on `z_pos` with `ψ₁ = 1, ψ_j = 0 (j ≠ 1)`, `chi10 1 z_pos = -(4 √2 / 9)` is
real and agrees with `chi10_eq_sum_psi`, strictly differing from printed `(3.15)` which flips the
global sign and substitutes `ψ, ψ̄` for `ξ, η` (producing a non-real value).
(b) On the reflected site `j = -1`, `chi10 1 z_neg = 4 √2 / 9 ≠ -(4 √2 / 9) = chi10PBC 1 z_neg`,
refuting the omission of `s_j` in Lemma `3.7`. -/
theorem erratum_07_theorem_3_1_chi10_formula :
    (let z_pos : PhaseSpace 1 1 0 :=
       ⟨ofSiteSeq 1 1 0 (fun j ↦ if j.1 = 1 then Real.sqrt 2 else 0), 0⟩
     (chi10 1 z_pos : ℂ) = (-4 * (Real.sqrt 2 : ℂ) / 9) ∧
       (chi10 1 z_pos : ℂ) ≠
         -((1 : ℂ) / (6 * Real.sqrt 2)) * ∑ j : LatticeIdx 1,
           ((1 / 3 : ℂ) * toPsiSite z_pos j ^ 3 -
             (Complex.I / 3 : ℂ) * star (toPsiSite z_pos j) ^ 3 +
             3 * toPsiSite z_pos j * star (toPsiSite z_pos j) ^ 2 -
             3 * Complex.I * toPsiSite z_pos j ^ 2 * star (toPsiSite z_pos j))) ∧
    (let z_neg : PhaseSpace 1 1 0 :=
       ⟨ofSiteSeq 1 1 0 (fun j ↦ if j.1 = -1 then Real.sqrt 2 else 0), 0⟩
     chi10 1 z_neg = 4 * Real.sqrt 2 / 9 ∧ chi10PBC 1 z_neg = -(4 * Real.sqrt 2 / 9)) := by
  have hpow3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [Real.sq_sqrt zero_le_two]
  have hsq_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 zero_lt_two).ne'
  refine ⟨?_, ?_⟩
  · intro z_pos
    have hval : (chi10 1 z_pos : ℂ) = (-4 * (Real.sqrt 2 : ℂ) / 9) := by
      have hr : chi10 1 z_pos = -(4 * Real.sqrt 2 / 9) := by
        rw [chi10_def]
        have hsing : ∀ j : LatticeIdx 1, j ≠ ⟨1, by omega⟩ →
            stepSeq j.1 * (2 * toSiteSeq z_pos.1 j ^ 3 +
              3 * toSiteSeq z_pos.1 j * toSiteSeq z_pos.2 j ^ 2) = 0 := fun j hj ↦ by
          have hj1 : j.1 ≠ 1 := fun h ↦ hj (LatticeIdx.ext h)
          simp [z_pos, toSiteSeq_ofSiteSeq, hj1]
        rw [Finset.sum_eq_single ⟨1, by omega⟩ (fun j _ hj ↦ hsing j hj) (by simp)]
        have hp : toSiteSeq z_pos.1 ⟨1, by omega⟩ = Real.sqrt 2 := by
          dsimp [z_pos]; rw [toSiteSeq_ofSiteSeq]; simp
        have hq : toSiteSeq z_pos.2 ⟨1, by omega⟩ = 0 := by simp [z_pos]
        rw [hp, hq, stepSeq_of_pos one_pos, hpow3]
        ring
      rw [hr]; push_cast; ring
    refine ⟨hval, ?_⟩
    have hpsi : ∀ j : LatticeIdx 1, toPsiSite z_pos j = if j.1 = 1 then 1 else 0 := fun j ↦ by
      rw [toPsiSite_eq_toXiSite, toXiSite_def]
      dsimp [z_pos]
      rw [toSiteSeq_ofSiteSeq, toSiteSeq_zero]
      split_ifs with h
      · simp [hsq_ne]
      · simp
    have hsum : (∑ j : LatticeIdx 1,
          ((1 / 3 : ℂ) * toPsiSite z_pos j ^ 3 -
            (Complex.I / 3 : ℂ) * star (toPsiSite z_pos j) ^ 3 +
            3 * toPsiSite z_pos j * star (toPsiSite z_pos j) ^ 2 -
            3 * Complex.I * toPsiSite z_pos j ^ 2 * star (toPsiSite z_pos j))) =
        10 / 3 - 10 * Complex.I / 3 := by
      have hsing : ∀ j : LatticeIdx 1, j ≠ ⟨1, by omega⟩ →
          ((1 / 3 : ℂ) * toPsiSite z_pos j ^ 3 -
            (Complex.I / 3 : ℂ) * star (toPsiSite z_pos j) ^ 3 +
            3 * toPsiSite z_pos j * star (toPsiSite z_pos j) ^ 2 -
            3 * Complex.I * toPsiSite z_pos j ^ 2 * star (toPsiSite z_pos j)) = 0 := fun j hj ↦ by
        have hj1 : j.1 ≠ 1 := fun h ↦ hj (LatticeIdx.ext h)
        rw [hpsi j, ite_eq_right hj1]; simp
      rw [Finset.sum_eq_single ⟨1, by omega⟩ (fun j _ hj ↦ hsing j hj) (by simp),
        hpsi ⟨1, by omega⟩, ite_eq_left rfl]
      simp; ring
    rw [hval, hsum]
    intro heq
    have him := congrArg Complex.im heq
    have him_l : (-4 * (Real.sqrt 2 : ℂ) / 9).im = 0 := by
      rw [show (-4 * (Real.sqrt 2 : ℂ) / 9) = ((-4 * Real.sqrt 2 / 9 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_im]
    have him_r : (-((1 : ℂ) / (6 * Real.sqrt 2)) * (10 / 3 - 10 * Complex.I / 3)).im =
        5 / (9 * Real.sqrt 2) := by
      rw [show -((1 : ℂ) / (6 * Real.sqrt 2)) * (10 / 3 - 10 * Complex.I / 3) =
          ((-5 / (9 * Real.sqrt 2) : ℝ) : ℂ) + ((5 / (9 * Real.sqrt 2) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      rw [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_im,
        Complex.I_re]
      ring
    rw [him_l, him_r] at him
    have hpos : (0 : ℝ) < 5 / (9 * Real.sqrt 2) := by positivity
    linarith
  · intro z_neg
    have hp : toSiteSeq z_neg.1 ⟨-1, by omega⟩ = Real.sqrt 2 := by
      dsimp [z_neg]; rw [toSiteSeq_ofSiteSeq]; simp
    have hq : toSiteSeq z_neg.2 ⟨-1, by omega⟩ = 0 := by simp [z_neg]
    have hd : chi10 1 z_neg = 4 * Real.sqrt 2 / 9 := by
      rw [chi10_def]
      have hsing : ∀ j : LatticeIdx 1, j ≠ ⟨-1, by omega⟩ →
          stepSeq j.1 * (2 * toSiteSeq z_neg.1 j ^ 3 +
            3 * toSiteSeq z_neg.1 j * toSiteSeq z_neg.2 j ^ 2) = 0 := fun j hj ↦ by
        have hj1 : j.1 ≠ -1 := fun h ↦ hj (LatticeIdx.ext h)
        simp [z_neg, toSiteSeq_ofSiteSeq, hj1]
      rw [Finset.sum_eq_single ⟨-1, by omega⟩ (fun j _ hj ↦ hsing j hj) (by simp),
        hp, hq, stepSeq_of_neg (by omega : (-1 : ℤ) < 0), hpow3]
      ring
    have hpbc : chi10PBC 1 z_neg = -(4 * Real.sqrt 2 / 9) := by
      rw [chi10PBC_def]
      have hsing : ∀ j : LatticeIdx 1, j ≠ ⟨-1, by omega⟩ →
          (2 * toSiteSeq z_neg.1 j ^ 3 +
            3 * toSiteSeq z_neg.1 j * toSiteSeq z_neg.2 j ^ 2) = 0 := fun j hj ↦ by
        have hj1 : j.1 ≠ -1 := fun h ↦ hj (LatticeIdx.ext h)
        simp [z_neg, toSiteSeq_ofSiteSeq, hj1]
      rw [Finset.sum_eq_single ⟨-1, by omega⟩ (fun j _ hj ↦ hsing j hj) (by simp), hp, hq, hpow3]
      ring
    exact ⟨hd, hpbc⟩

/-! ### Discrepancy 8: Corollary `3.4` (`(3.72)`) spurious imaginary unit `i` -/

/-- **Erratum 8 (Corollary `3.4`, `(3.72)`)**:
At `N = 1, α = 1, β = 1` on `z_cplx` with `ψ₀ = 2 + i, ψ_j = 0 (j ≠ 0)`,
`(hamH20PBC 1 1 z_cplx : ℂ)` is strictly real-valued (agreeing with `hamH20PBC_eq_sum_psi`),
whereas printed `(3.72)` with `+4 i ψ³ ψ̄` and `+4 i ψ ψ̄³` has imaginary part `-5 / 2 ≠ 0`. -/
theorem erratum_08_corollary_3_4_spurious_i :
    let z_cplx : PhaseSpace 1 1 0 :=
      ⟨ofSiteSeq 1 1 0 (fun j ↦ if j.1 = 0 then 2 * Real.sqrt 2 else 0),
       ofSiteSeq 1 1 0 (fun j ↦ if j.1 = 0 then Real.sqrt 2 else 0)⟩
    (hamH20PBC 1 1 z_cplx : ℂ) ≠
      ((1 : ℂ) / 24) * ∑ j : LatticeIdx 1,
          (toPsiSite z_cplx j ^ 4 +
            4 * Complex.I * toPsiSite z_cplx j ^ 3 * star (toPsiSite z_cplx j) -
            10 * ((‖toPsiSite z_cplx j‖ ^ 2 : ℝ) : ℂ) ^ 2 +
            4 * Complex.I * toPsiSite z_cplx j * star (toPsiSite z_cplx j) ^ 3 +
            star (toPsiSite z_cplx j) ^ 4) +
        ((1 : ℂ) / 16) * ∑ j : LatticeIdx 1,
          (toPsiSite z_cplx j ^ 4 -
            4 * Complex.I * toPsiSite z_cplx j ^ 3 * star (toPsiSite z_cplx j) +
            6 * ((‖toPsiSite z_cplx j‖ ^ 2 : ℝ) : ℂ) ^ 2 -
            4 * Complex.I * toPsiSite z_cplx j * star (toPsiSite z_cplx j) ^ 3 +
            star (toPsiSite z_cplx j) ^ 4) := by
  intro z_cplx
  have hsq_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 zero_lt_two).ne'
  have hpsi : ∀ j : LatticeIdx 1, toPsiSite z_cplx j = if j.1 = 0 then 2 + Complex.I else 0 :=
    fun j ↦ by
      rw [toPsiSite_eq_toXiSite, toXiSite_def]
      dsimp [z_cplx]
      rw [toSiteSeq_ofSiteSeq, toSiteSeq_ofSiteSeq]
      split_ifs with h
      · push_cast; field_simp [hsq_ne]
      · simp
  have hsing1 : ∀ j : LatticeIdx 1, j ≠ ⟨0, by omega⟩ →
      (toPsiSite z_cplx j ^ 4 +
        4 * Complex.I * toPsiSite z_cplx j ^ 3 * star (toPsiSite z_cplx j) -
        10 * ((‖toPsiSite z_cplx j‖ ^ 2 : ℝ) : ℂ) ^ 2 +
        4 * Complex.I * toPsiSite z_cplx j * star (toPsiSite z_cplx j) ^ 3 +
        star (toPsiSite z_cplx j) ^ 4) = 0 := fun j hj ↦ by
    have hj0 : j.1 ≠ 0 := fun h ↦ hj (LatticeIdx.ext h)
    rw [hpsi j, ite_eq_right hj0]; simp
  have hsing2 : ∀ j : LatticeIdx 1, j ≠ ⟨0, by omega⟩ →
      (toPsiSite z_cplx j ^ 4 -
        4 * Complex.I * toPsiSite z_cplx j ^ 3 * star (toPsiSite z_cplx j) +
        6 * ((‖toPsiSite z_cplx j‖ ^ 2 : ℝ) : ℂ) ^ 2 -
        4 * Complex.I * toPsiSite z_cplx j * star (toPsiSite z_cplx j) ^ 3 +
        star (toPsiSite z_cplx j) ^ 4) = 0 := fun j hj ↦ by
    have hj0 : j.1 ≠ 0 := fun h ↦ hj (LatticeIdx.ext h)
    rw [hpsi j, ite_eq_right hj0]; simp
  rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj ↦ hsing1 j hj) (by simp),
    Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj ↦ hsing2 j hj) (by simp),
    hpsi ⟨0, by omega⟩, ite_eq_left rfl]
  have hnorm5 : ((‖(2 + Complex.I : ℂ)‖ ^ 2 : ℝ) : ℂ) = 5 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp; norm_num
  have hstar : star (2 + Complex.I : ℂ) = 2 - Complex.I := by
    simp [sub_eq_add_neg]
  rw [hnorm5, hstar]
  intro heq
  have him := congrArg Complex.im heq
  rw [Complex.ofReal_im] at him
  ring_nf at him
  simp only [Complex.I_sq, Complex.add_im, Complex.mul_im, Complex.div_im,
    Complex.I_im, Complex.I_re] at him
  norm_num [Complex.I_sq] at him

/-! ### Discrepancies 9–11: Sobolev ranges in Lemma `4.1`, Lemma `4.2`, and Theorem `2.2` -/

/-- **Erratum 9 (Lemma `4.1` L1747–1753)**: invoking Corollary `3.5` (`(3.75)`) on
`‖X_{Z_r}(ψ^a)‖_{s,0}` with `s₁ = 1` and source index `s + 1` requires the DBC upper bound
`(s + 1) - 1/2 < 2`, which is violated for every `3 / 2 ≤ s < 5 / 2`; moreover `oddSinSqTrigCoeff`
leaves `H^{r,0}` for all `r ≥ 5 / 2`. Our formalization repairs Lemma `4.1` via Duhamel integration
by parts across the full range `1 / 2 < s < 5 / 2` (`lemma_4_1_dbc_sobolev` at `s = 2`). -/
theorem erratum_09_lemma_4_1_sobolev_shift_range :
    (∀ s : ℝ, 3 / 2 ≤ s → s < 5 / 2 → ¬ ((s + 1) - 1 / 2 < 2)) ∧
    (∀ r : ℝ, 5 / 2 ≤ r →
      ¬ Memℓp (fun k : ℤ ↦ analyticWeight r 0 k • (oddSinSqTrigCoeff k : ℂ)) 2) ∧
    (∀ (α β T : ℝ), 0 ≤ T →
      ∃ (φ : ℝ → ℝ → ℂ) (φ_sob : ℝ → AnalyticCircleSobolev (2 + 4) 0) (μ_star C_1 : ℝ),
        0 < μ_star ∧ 0 ≤ C_1 ∧
        IsTwoSidedPeriodicNLS (nlsGamma (1 / 6) α β) ((1 / 6) * T) φ ∧
        ∀ N : ℕ, latticeSpacing N ≤ μ_star →
          let μ := latticeSpacing N
          let T_dom := T / μ ^ 2
          let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 4)
            le_rfl (φ_sob τ)
          let z₀ : PhaseSpace N 2 0 := μ • gridEmbed N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl
            (phiZeroDatum 2)
          ∃ y z : ℝ → PhaseSpace N 2 0,
            z 0 = z₀ ∧
            ∀ t ∈ Set.Icc (-T_dom) T_dom,
              ‖y t - nlsPsiApprox N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl (1 / 6) φ_s t‖ ≤
                C_1 * μ ^ 2) := by
  refine ⟨fun s hs _ ↦ by linarith,
    fun r hr ↦ (not_summable_oddSinSqTrigCoeff_of_five_halves_le hr).2, fun α β T hT ↦ ?_⟩
  let B₀ : ℝ := Real.sqrt Real.pi * Real.exp 1
  have hB₀ : 0 ≤ B₀ := by positivity
  have hφ₀ : ‖phiZeroDatumAnalytic 2 1‖ ≤ B₀ := (norm_phiZeroDatumAnalytic 2 1).le
  obtain ⟨φ, φ_sob, μ_star, C_1, _, hμ, hC1, _, hPDE, _, _, _, _, hMain⟩ :=
    lemma_4_1_dbc_sobolev (by norm_num : 1 / 2 < (2 : ℝ)) (by norm_num : (2 : ℝ) < 5 / 2)
      zero_lt_one (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num : (1 / 6 : ℝ) < 1 / 3) hT hB₀ hφ₀
      (isOddAnalytic_phiZeroDatumAnalytic 2 1)
  refine ⟨φ, φ_sob, μ_star, C_1, hμ, hC1, hPDE, fun N hN ↦ ?_⟩
  obtain ⟨y, z, _, hz0, hprop⟩ := hMain N hN
  rw [expToSobolevLift_phiZeroDatumAnalytic zero_lt_one] at hz0
  exact ⟨y, z, hz0, fun t ht ↦ by obtain ⟨-, -, -, -, -, -, -, herr⟩ := hprop t ht; exact herr⟩

/-- **Erratum 10 (Lemma `4.2` `\label{psi1}`)**: the lossless `H^{s,0}` bound `‖z₂‖_{s,0} ≤ C₂`
in Lemma `4.2` relies on `(3.67)` at `s₁ = 1` on `ψ^a ∈ H^{s+1,0}`, failing `s + 1 < 5 / 2` for
every `3 / 2 ≤ s < 5 / 2`. Lossless `‖z₂‖_{s,0} ≤ C₂` holds on `1 / 2 < s < 3 / 2`
(`lemma_4_2_dbc_low_sobolev`), while for `1 / 2 < s < 5 / 2` `lemma_4_2_dbc_sobolev` yields
`‖z₂‖_{s - s₁, 0} ≤ C₂ μ^{s₁ - 1}` for `0 ≤ s₁ ≤ 1`, `1 / 2 < s - s₁`. -/
theorem erratum_10_lemma_4_2_z2_regularity_range :
    (∀ s : ℝ, 3 / 2 ≤ s → s < 5 / 2 → ¬ (s + 1 < 5 / 2)) ∧
    (∀ {s σ a α β T B₀ : ℝ}, (hs : 1 / 2 < s) → s < 3 / 2 → (hσ : 0 < σ) →
      0 < a → a < 1 / 3 → 0 ≤ T → 0 ≤ B₀ →
      ∀ {φ₀ : AnalyticCircleSobolev s σ}, ‖φ₀‖ ≤ B₀ → IsOddAnalytic φ₀ →
        ∃ (φ : ℝ → ℝ → ℂ) (φ_sob : ℝ → AnalyticCircleSobolev (s + 5) 0) (μ_star C_1 C_2 : ℝ),
          0 < μ_star ∧ 0 ≤ C_1 ∧ 0 ≤ C_2 ∧
          IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) φ ∧
          ∀ N : ℕ, latticeSpacing N ≤ μ_star →
            let μ := latticeSpacing N
            let T_dom := T / μ ^ 2
            let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 5) le_rfl
              (φ_sob τ)
            let z₀ : PhaseSpace N s 0 := μ • gridEmbed N hs le_rfl (expToSobolevLift s s hσ φ₀)
            ∃ z z₁ z₂ : ℝ → PhaseSpace N s 0,
              z 0 = z₀ ∧
              (∀ t ∈ Set.Icc (-T_dom) T_dom,
                IsSkewSymmetric (z t) ∧
                HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
                  (hamTotal a α β) (z t)) t ∧
                z t = μ • nlsZApprox N hs le_rfl a φ_s t + μ ^ 2 • z₁ t + μ ^ 3 • z₂ t ∧
                ‖z₁ t‖ ≤ C_1 ∧ ‖z₂ t‖ ≤ C_2)) := by
  refine ⟨fun s hs _ ↦ by linarith,
    fun {s σ a α β T B₀} hs1 hs32 hσ ha0 ha1 hT hB₀ {φ₀} hφ₀ hodd ↦ by
      obtain ⟨φ, φ_sob, μ_star, C_1, C_2, hμ, hC1, hC2, hNLS, _, _, _, _, hN⟩ :=
        lemma_4_2_dbc_low_sobolev hs1 hs32 hσ ha0 ha1 hT hB₀ hφ₀ hodd
      refine ⟨φ, φ_sob, μ_star, C_1, C_2, hμ, hC1, hC2, hNLS, fun N hμN ↦ ?_⟩
      obtain ⟨z, z₁, z₂, hz0, hzt, _⟩ := hN N hμN
      exact ⟨z, z₁, z₂, hz0, hzt⟩⟩

/-- **Erratum 11 (Theorem `2.2` `\label{t.22.1}`, `(2.22)`)**: for `3 / 2 < s < 5 / 2` and
`0 < b ≤ s - 3 / 2`, every interpolating Sobolev exponent `s < r < 5 / 2` satisfies `r - s < 1 - b`,
so the `‖z₂‖_{r-s}` interpolation error `μ^{r-s}` dominates `μ^{1-b}`. Conversely, the pure
`O(μ^{1-b})` asymptotic holds for all `0 < b < 1` when `1 / 2 < s ≤ 3 / 2` and under
`s - 3 / 2 < b < 1` when `3 / 2 < s < 5 / 2`. -/
theorem erratum_11_theorem_2_2_short_time_exponent :
    (∀ s b : ℝ, 3 / 2 < s → s < 5 / 2 → 0 < b → b ≤ s - 3 / 2 →
      ∀ r : ℝ, r < 5 / 2 → r - s < 1 - b) ∧
    (∀ s b : ℝ, 1 / 2 < s → s ≤ 3 / 2 → 0 < b → s - 3 / 2 < b) :=
  ⟨fun _ _ _ _ _ hbs _ hr ↦ by linarith, fun _ _ _ hs hb ↦ by linarith⟩

/-! ### Discrepancy 12: Appendix A Lemma `A.3` (`\label{B.approx}`, `(A.8)`) constants -/

/-- **Erratum 12 (Appendix A Lemma `A.3`, `\label{B.approx}`, `(A.8)`)**:
The printed Duhamel–Grönwall estimate `(A.8)` writes `e^{ρ₁ t}` instead of `e^{12 ρ₁ C² |t|}`,
omitting both `(2 C)² = 4 C²` and the factor `3` from `‖dP(w)‖ ≤ 3 ρ₁ ‖w‖²` on `‖w‖ ≤ 2 C`.
For `A = 0, P(w) = w³, R ≡ 1, ρ₁ = 1, ρ₂ = 1, C = 1` on `[-1/100, 1/100]`, the exact solutions
`z(t) = (4/9 - 2 t)^{-1/2}` (`z(0) = 3/2`) and `z_a(t) = 1` satisfy all hypotheses of Lemma `A.3`,
yet `|z(1/100) - z_a(1/100)| > |z(0) - z_a(0)| e^{1/100} + (e^{1/100} - 1)`. -/
theorem erratum_12_gronwall_lemma_a3_constants :
    let P : ℝ → ℝ := fun w ↦ w ^ 3
    let z : ℝ → ℝ := fun t ↦ (4 / 9 - 2 * t) ^ (-(1 / 2 : ℝ))
    let z_a : ℝ → ℝ := fun _ ↦ 1
    let ρ₁ : ℝ := 1
    let ρ₂ : ℝ := 1
    let C : ℝ := 1
    let T : ℝ := 1 / 100
    (∀ t ∈ Set.Icc (-T) T, HasDerivAt z (P (z t)) t ∧ HasDerivAt z_a (P (z_a t) - 1) t ∧
      ‖z_a t‖ ≤ C ∧ ‖z t‖ ≤ 2 * C) ∧
    (∀ w : ℝ, ‖w‖ ≤ 2 * C → ‖P w‖ ≤ ρ₁ * ‖w‖ ^ 3 ∧ ‖deriv P w‖ ≤ 3 * ρ₁ * ‖w‖ ^ 2) ∧
    ‖z T - z_a T‖ > ‖z 0 - z_a 0‖ * Real.exp (ρ₁ * T) +
      (ρ₂ / ρ₁) * (Real.exp (ρ₁ * T) - 1) := by
  intro P z z_a ρ₁ ρ₂ C T
  refine ⟨fun t ht ↦ ?_, fun w _ ↦ ?_, ?_⟩
  · have hpos : 0 < 4 / 9 - 2 * t := by dsimp [T] at ht; linarith [ht.1, ht.2]
    have hge : (1 / 4 : ℝ) ≤ 4 / 9 - 2 * t := by dsimp [T] at ht; linarith [ht.1, ht.2]
    have hderiv_base : HasDerivAt (fun s : ℝ ↦ 4 / 9 - 2 * s) (-2) t := by
      have h1 := ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub (4 / 9 : ℝ)
      exact h1.congr_deriv (by norm_num)
    have hrpow := HasDerivAt.rpow_const hderiv_base (Or.inl hpos.ne') (p := -(1 / 2 : ℝ))
    have hpow_alg : -(1 / 2 : ℝ) * (4 / 9 - 2 * t) ^ (-(1 / 2 : ℝ) - 1) * (-2) = P (z t) := by
      have h3' : ((4 / 9 - 2 * t) ^ (-(1 / 2 : ℝ))) ^ 3 = (4 / 9 - 2 * t) ^ (-(1 / 2 : ℝ) - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
        congr 1; norm_num
      dsimp only [P, z]
      rw [← h3']
      ring
    have hz_der : HasDerivAt z (P (z t)) t := by
      dsimp only [z]
      exact hrpow.congr_deriv (by rw [← hpow_alg]; ring)
    have hza_der : HasDerivAt z_a (P (z_a t) - 1) t := by
      have : P (z_a t) - 1 = 0 := by dsimp [P, z_a]; norm_num
      rw [this]; exact hasDerivAt_const t 1
    have hz_le : ‖z t‖ ≤ 2 * C := by
      have hz_pos : 0 < z t := Real.rpow_pos_of_pos hpos _
      rw [Real.norm_of_nonneg hz_pos.le]
      have hpow_le : (4 / 9 - 2 * t) ^ (-(1 / 2 : ℝ)) ≤ (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hge (by norm_num)
      have h4 : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
        norm_num [← Real.sqrt_eq_rpow]
      have : ‖z t‖ ≤ 2 := by
        rw [Real.norm_of_nonneg hz_pos.le]; exact hpow_le.trans_eq h4
      dsimp [C]; linarith
    exact ⟨hz_der, hza_der, by dsimp [z_a, C]; norm_num, hz_le⟩
  · have hP : deriv P w = 3 * w ^ 2 := by
      have hd : HasDerivAt P (3 * w ^ 2) w := by
        simpa using (hasDerivAt_pow 3 w)
      exact hd.deriv
    refine ⟨?_, ?_⟩
    · dsimp [P, ρ₁]; rw [abs_pow, one_mul]
    · rw [hP, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num),
        abs_sq, sq_abs]
      dsimp [ρ₁]; rw [mul_one]
  · have hposT : (0 : ℝ) < 4 / 9 - 2 * T := by dsimp [T]; norm_num
    have hz0 : z 0 = 3 / 2 := by
      dsimp [z]; rw [mul_zero, sub_zero, show (4 / 9 : ℝ) = (2 / 3 : ℝ) ^ 2 by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hexp : Real.exp (ρ₁ * T) < 51 / 50 := by
      dsimp [ρ₁, T]; rw [one_mul]
      have h1 := Real.exp_bound (x := (1 / 100 : ℝ)) (n := 2) (by norm_num) (by norm_num)
      have hsum : (∑ m ∈ Finset.range 2, (1 / 100 : ℝ) ^ m / (m.factorial : ℝ)) = 101 / 100 := by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num
      rw [hsum] at h1
      have h2 := (abs_sub_le_iff.1 h1).1
      linarith
    have hzT_sq : z T ^ 2 = 450 / 191 := by
      dsimp [z, T]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hposT.le]
      norm_num
    have hgt : (3 / 2 : ℝ) * (51 / 50) < z T := by
      have hsq : ((3 / 2 : ℝ) * (51 / 50)) ^ 2 < z T ^ 2 := by
        rw [hzT_sq]; norm_num
      exact (sq_lt_sq₀ (by norm_num) (by positivity)).1 hsq
    have hlhs : ‖z T - z_a T‖ = z T - 1 := by
      dsimp [z_a]; rw [abs_of_nonneg (by linarith)]
    have hrhs : ‖z 0 - z_a 0‖ * Real.exp (ρ₁ * T) + (ρ₂ / ρ₁) * (Real.exp (ρ₁ * T) - 1) =
        (3 / 2) * Real.exp (ρ₁ * T) - 1 := by
      rw [hz0]; dsimp [z_a, ρ₁, ρ₂]
      rw [show |(3 / 2 : ℝ) - 1| = (1 / 2 : ℝ) by norm_num]
      ring
    rw [hlhs, hrhs]
    linarith

end Papers.arxiv_0802_2211

end
