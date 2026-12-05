module

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_0804_0248.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Tolerance in Linear Planar ODE Systems (`arXiv:0804.0248v1`, Sections 4.1–4.2)

Formalization of Sections 4.1–4.2 (`\label{Section: 2DLinear}`, lines 925–1134) of Judy Day,
Jonathan Rubin, and Carson C. Chow, *Competition between transients in the rate of approach to a
fixed point* (`arXiv:0804.0248v1`, DOI `10.1137/080718929`,
`Day_Article.tex`, `CC-PDDC`), proved under standard Lean axioms:

1. **Linear planar system carrier and node stability** (Equation (4.1), `(A1)`):
   - `linearF`, `linearG`, `linear_planarField_eq_prodMatrixCLM`, `linear_locallyLipschitzOn`,
     and `linear_isStableRealNodeAtZero`.
2. **Case 1: Distinct negative real eigenvalues** ($\lambda_2 < \lambda_1 < 0$):
   - Linear independence and unique basis expansion for eigenvectors
     (`eigenvectors_linearIndependent`, `eigenvectors_existsUnique_expansion`), and closed-form
     solution formula `linear_eqOn_Ici_eigenComb`.
   - Case 1a ($v_1 = 0, w_1 = 1$, Proposition 4.1, `linear_case1a_notExhibitsTolerance`) and
     Case 1b ($v_1 = 1, w_1 = 0$, Proposition 4.2, `linear_case1b_notExhibitsTolerance`).
   - Case 1c ($v_1 = w_1 = 1$, Proposition 4.3, `\label{THM: Linear Tol 3}`): sharp
     characterizations `linear_case1c_exhibitsTolerance_iff`, `linear_case1c_eventually_lt_iff`,
     threshold formula `T = Real.log ((d₂ - c₂) / (c₁ - d₁)) / (lam₁ - lam₂)`
     (`linear_case1c_threshold_iff`, `linear_case1c_threshold_props`), and the $x_p = x_r$
     ($T = 0$) witness `linear_case1c_zero_threshold_witness`.
3. **Case 2: Repeated negative real eigenvalue** ($\lambda_1 = \lambda_2 = \lambda < 0$):
   - Case 2a (2D eigenspace, Proposition 4.4, `linear_case2a_solution_eq`,
     `linear_case2a_notExhibitsTolerance`).
   - Case 2b (1D eigenspace, generalized eigenvector $(A - \lambda I)\bar{v} = v$): linear
     independence (`genEigenvectors_linearIndependent`), unique basis expansion, and closed-form
     solution `linear_eqOn_Ici_genEigenComb`.
   - Case 2b(i) ($v_1 = 1, \bar{v}_1 = 0$, Proposition 4.5(i), `\label{THM: Case2b}`(i)): sharp
     equivalences (`linear_case2bi_exhibitsTolerance_iff`, `linear_case2bi_eventually_lt_iff`),
     threshold $T = (d_1 - c_1)/(c_2 - d_2)$ and degree bound $\frac{d_2 - c_2}{\lambda e}$
     (`linear_case2bi_threshold_and_degree`), plus the $T \ge -1/\lambda$ witness where the bound
     is not attained on $(T, \infty)$ (`linear_case2bi_max_not_attained_counterexample`).
   - Case 2b(ii) ($\bar{v}_1 \neq 0$, Proposition 4.5(ii), `\label{THM: Case2b}`(ii)): sharp
     characterization when $v_1 = 0$ (`linear_case2bii_notExhibitsTolerance_of_fst_eq_zero`) vs.
     $v_1 \neq 0$ (`linear_case2bii_exhibitsTolerance_iff`), and an explicit counterexample
     disproving the unqualified $\bar{v}_1 \neq 0$ exclusion (`linear_case2bii_counterexample`).

## Main declarations

- `Papers.«arxiv-0804.0248».linearF`, `Papers.«arxiv-0804.0248».linearG`
- `Papers.«arxiv-0804.0248».linear_isStableRealNodeAtZero`
- `Papers.«arxiv-0804.0248».linear_case1a_notExhibitsTolerance`,
  `Papers.«arxiv-0804.0248».linear_case1b_notExhibitsTolerance`,
  `Papers.«arxiv-0804.0248».linear_case1c_exhibitsTolerance_iff`,
  `Papers.«arxiv-0804.0248».linear_case1c_eventually_lt_iff`,
  `Papers.«arxiv-0804.0248».linear_case1c_threshold_props`
- `Papers.«arxiv-0804.0248».linear_case2a_notExhibitsTolerance`,
  `Papers.«arxiv-0804.0248».linear_case2bi_exhibitsTolerance_iff`,
  `Papers.«arxiv-0804.0248».linear_case2bi_threshold_and_degree`,
  `Papers.«arxiv-0804.0248».linear_case2bi_max_not_attained_counterexample`,
  `Papers.«arxiv-0804.0248».linear_case2bii_notExhibitsTolerance_of_fst_eq_zero`,
  `Papers.«arxiv-0804.0248».linear_case2bii_exhibitsTolerance_iff`,
  `Papers.«arxiv-0804.0248».linear_case2bii_counterexample`

## Formalization notes

- Proposition 4.3 (`\label{THM: Linear Tol 3}`, `Day_Article.tex` lines 1020–1025) and
  Proposition 4.5(i) (`\label{THM: Case2b}`(i), lines 1125–1130): `∃ T' > 0` holds, whereas the
  explicit threshold formula `T` equals `0` (not `> 0`) whenever `x_p = x_r` (`T > 0 ↔ x_p > x_r`);
  in Proposition 4.5(i), the maximum `(d₂ - c₂) / (λ * Real.exp 1)` at `t = -1 / λ` is attained on
  `(T, ∞)` iff `T < -1 / λ` (and strictly unattained when `T ≥ -1 / λ`).
- Proposition 4.5(ii) (`\label{THM: Case2b}`(ii), line 1131): false as stated when `v₁ ≠ 0` and
  `v̄₁ ≠ 0`; tolerance holds iff `(c₂ - d₂) * v₁ > 0` (and is ruled out when `v₁ = 0`).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_0804_0248

/-! ### 1. Linear Planar System Carrier and Stability -/

section LinearCarrier

/-- First coordinate component `(x, y) ↦ A 0 0 * x + A 0 1 * y` of `ẋ = A x`. -/
def linearF (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) : ℝ :=
  A 0 0 * x + A 0 1 * y

/-- Explicit defining formula for `linearF`. -/
theorem linearF_def (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    linearF A x y = A 0 0 * x + A 0 1 * y := by rfl

/-- Evaluation of `linearF`. -/
@[simp, grind =]
theorem linearF_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    linearF A x y = A 0 0 * x + A 0 1 * y := by rfl

/-- Second coordinate component `(x, y) ↦ A 1 0 * x + A 1 1 * y` of `ẋ = A x`. -/
def linearG (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) : ℝ :=
  A 1 0 * x + A 1 1 * y

/-- Explicit defining formula for `linearG`. -/
theorem linearG_def (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    linearG A x y = A 1 0 * x + A 1 1 * y := by rfl

/-- Evaluation of `linearG`. -/
@[simp, grind =]
theorem linearG_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    linearG A x y = A 1 0 * x + A 1 1 * y := by rfl

/-- The planar vector field `(linearF A, linearG A)` equals `ODE.prodMatrixCLM A`. -/
theorem linear_planarField_eq_prodMatrixCLM (A : Matrix (Fin 2) (Fin 2) ℝ) :
    planarField (linearF A) (linearG A) = ODE.prodMatrixCLM A := by
  funext p
  simp [planarField_apply, linearF_apply, linearG_apply, ODE.prodMatrixCLM_apply]

/-- The linear vector field `planarField (linearF A) (linearG A)` is locally Lipschitz on
`ℝ × ℝ`. -/
theorem linear_locallyLipschitzOn_univ (A : Matrix (Fin 2) (Fin 2) ℝ) :
    LocallyLipschitzOn univ (planarField (linearF A) (linearG A)) := by
  rw [linear_planarField_eq_prodMatrixCLM]
  exact (ODE.prodMatrixCLM A).lipschitzWith.locallyLipschitz.locallyLipschitzOn

/-- The linear vector field `planarField (linearF A) (linearG A)` is locally Lipschitz on
`nonnegQuad`. -/
theorem linear_locallyLipschitzOn (A : Matrix (Fin 2) (Fin 2) ℝ) :
    LocallyLipschitzOn nonnegQuad (planarField (linearF A) (linearG A)) :=
  (linear_locallyLipschitzOn_univ A).mono (subset_univ _)

/-- Every `2 × 2` real matrix with `A.trace < 0`, `0 < A.det`, and `4 * A.det ≤ A.trace ^ 2`
satisfies `(A1)` (`IsStableRealNodeAtZero`) for `(linearF A, linearG A)`. -/
theorem linear_isStableRealNodeAtZero {A : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : A.trace < 0) (hdet : 0 < A.det) (hdisc : 4 * A.det ≤ A.trace ^ 2) :
    IsStableRealNodeAtZero (linearF A) (linearG A) := by
  rw [isStableRealNodeAtZero_iff, linear_planarField_eq_prodMatrixCLM]
  refine ⟨(ODE.isGloballyAsymptoticallyStableIn_prodMatrixCLM htr hdet).isLyapunovStable,
    A, (ODE.prodMatrixCLM A).hasFDerivAt, fun μ hμ ↦ ?_⟩
  rcases lt_or_eq_of_le hdisc with hlt | heq
  · have hnode := ODE.charpoly_finTwo_stableNode htr hdet hlt
    dsimp only at hnode
    rcases hnode.2.2.2 μ |>.mp hμ with rfl | rfl
    · exact ⟨Complex.ofReal_im _, by simpa using hnode.2.1⟩
    · exact ⟨Complex.ofReal_im _, by simpa using hnode.2.2.1⟩
  · have hdeg := ODE.charpoly_finTwo_degenerateStableNode htr heq.symm
    rw [hdeg.2 μ |>.mp hμ]
    exact ⟨Complex.ofReal_im _, by simpa using hdeg.1⟩

/-- Every forward solution of a Hurwitz linear planar system (`A.trace < 0`, `0 < A.det`)
converges to `(0, 0)` as `t → +∞`. -/
theorem linear_tendsto_zero {A : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : A.trace < 0) (hdet : 0 < A.det) {φ : ℝ → ℝ × ℝ}
    (hφ : IsForwardSol (linearF A) (linearG A) φ) :
    Tendsto φ atTop (𝓝 (0, 0)) := by
  have hgas := ODE.isGloballyAsymptoticallyStableIn_prodMatrixCLM htr hdet
  have hφ' : ODE.IsGlobalForwardODESol (ODE.prodMatrixCLM A) univ (φ 0) φ := by
    rw [← linear_planarField_eq_prodMatrixCLM]
    exact hφ.to_isGlobalForwardODESol
  exact hgas.2.2 φ hφ' (mem_univ _)

end LinearCarrier

/-! ### 2. Linear Independence, Unique Basis Expansion, and Solution Formulas -/

section LinearAlgebraAndSolutions

private lemma hasDerivAt_exp_const_mul (lam t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (Real.exp (lam * t) * lam) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
    simpa using (hasDerivAt_id t).const_mul lam
  exact (Real.hasDerivAt_exp (lam * t)).comp t hlin

private lemma det_ne_zero_of_comb_eq_zero {v w : ℝ × ℝ}
    (h : ∀ a b : ℝ, a • v + b • w = 0 → a = 0 ∧ b = 0) (hv0 : v ≠ 0) :
    v.1 * w.2 - w.1 * v.2 ≠ 0 := by
  intro hdet
  have h1 : w.2 • v + (-v.2) • w = 0 := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Prod.fst_zero, Prod.snd_zero] <;> linarith
  have h2 : (-w.1) • v + v.1 • w = 0 := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Prod.fst_zero, Prod.snd_zero] <;> linarith
  have ⟨_, hv2⟩ := h w.2 (-v.2) h1
  have ⟨_, hv1⟩ := h (-w.1) v.1 h2
  exact hv0 (Prod.ext hv1 (neg_eq_zero.mp hv2))

private lemma existsUnique_linearComb_of_det_ne_zero {v w : ℝ × ℝ}
    (hdet : v.1 * w.2 - w.1 * v.2 ≠ 0) (z : ℝ × ℝ) :
    ∃! c : ℝ × ℝ, z = c.1 • v + c.2 • w := by
  let D : ℝ := v.1 * w.2 - w.1 * v.2
  have hD : D ≠ 0 := hdet
  refine ⟨((z.1 * w.2 - w.1 * z.2) / D, (v.1 * z.2 - z.1 * v.2) / D), ?_, ?_⟩
  · ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> field_simp [hD] <;> dsimp [D] <;> ring
  · rintro ⟨c₁, c₂⟩ hc
    have hfst : z.1 = c₁ * v.1 + c₂ * w.1 := by
      simpa [smul_eq_mul] using congrArg Prod.fst hc
    have hsnd : z.2 = c₁ * v.2 + c₂ * w.2 := by
      simpa [smul_eq_mul] using congrArg Prod.snd hc
    ext <;> dsimp only <;> rw [eq_div_iff hD] <;> dsimp [D]
    · linear_combination -w.2 * hfst + w.1 * hsnd
    · linear_combination -v.1 * hsnd + v.2 * hfst

/-- Two nonzero eigenvectors for distinct eigenvalues of `ODE.prodMatrixCLM A` are linearly
independent. -/
theorem eigenvectors_linearIndependent {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ : ℝ} {v w : ℝ × ℝ} (hne : lam₁ ≠ lam₂)
    (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hv : ODE.prodMatrixCLM A v = lam₁ • v)
    (hw : ODE.prodMatrixCLM A w = lam₂ • w) :
    LinearIndependent ℝ ![v, w] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hcomb : g 0 • v + g 1 • w = 0 := by simpa [Fin.sum_univ_two] using hg
  have hmap : ODE.prodMatrixCLM A (g 0 • v + g 1 • w) = 0 := by rw [hcomb, map_zero]
  rw [map_add, map_smul, map_smul, hv, hw] at hmap
  have h1 := congrArg Prod.fst hmap
  have h2 := congrArg Prod.fst hcomb
  have h3 := congrArg Prod.snd hmap
  have h4 := congrArg Prod.snd hcomb
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at h1 h2 h3 h4
  have hsub : ((lam₁ - lam₂) * g 0) • v = 0 := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero]
    · linear_combination h1 - lam₂ * h2
    · linear_combination h3 - lam₂ * h4
  have hg0 : g 0 = 0 := by
    rcases smul_eq_zero.mp hsub with h | h
    · exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
    · exact absurd h hv0
  have hg1 : g 1 = 0 := by
    rw [hg0, zero_smul, zero_add] at hcomb
    exact (smul_eq_zero.mp hcomb).resolve_right hw0
  fin_cases i <;> assumption

/-- Any pair of linearly independent vectors in `ℝ × ℝ` has nonzero `2 × 2` determinant. -/
theorem det_ne_zero_of_linearIndependent_pair {v w : ℝ × ℝ}
    (hlin : LinearIndependent ℝ ![v, w]) :
    v.1 * w.2 - w.1 * v.2 ≠ 0 := by
  have hcomb : ∀ a b : ℝ, a • v + b • w = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
    have hg := Fintype.linearIndependent_iff.mp hlin ![a, b]
      (by simpa [Fin.sum_univ_two] using hab)
    exact ⟨hg 0, hg 1⟩
  have hv0 : v ≠ 0 := fun hv ↦ by
    have := hcomb 1 0 (by simp [hv])
    linarith [this.1]
  exact det_ne_zero_of_comb_eq_zero hcomb hv0

/-- Unique expansion in any linearly independent pair `{v, w}` in `ℝ × ℝ`. -/
theorem existsUnique_linearComb_of_linearIndependent {v w : ℝ × ℝ}
    (hlin : LinearIndependent ℝ ![v, w]) (z : ℝ × ℝ) :
    ∃! c : ℝ × ℝ, z = c.1 • v + c.2 • w :=
  existsUnique_linearComb_of_det_ne_zero (det_ne_zero_of_linearIndependent_pair hlin) z

/-- Unique basis expansion for distinct-eigenvalue eigenvectors (`Day_Article.tex` L952–962). -/
theorem eigenvectors_existsUnique_expansion {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ : ℝ} {v w : ℝ × ℝ} (hne : lam₁ ≠ lam₂)
    (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hv : ODE.prodMatrixCLM A v = lam₁ • v)
    (hw : ODE.prodMatrixCLM A w = lam₂ • w) (z : ℝ × ℝ) :
    ∃! c : ℝ × ℝ, z = c.1 • v + c.2 • w :=
  existsUnique_linearComb_of_linearIndependent
    (eigenvectors_linearIndependent hne hv0 hw0 hv hw) z

/-- Verification that `t ↦ (c₁ * exp (lam₁ * t)) • v + (c₂ * exp (lam₂ * t)) • w` is a forward
solution of `ẋ = A x`. -/
theorem linear_isForwardSol_eigenComb {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ : ℝ} {v w : ℝ × ℝ}
    (hv : ODE.prodMatrixCLM A v = lam₁ • v)
    (hw : ODE.prodMatrixCLM A w = lam₂ • w) (c₁ c₂ : ℝ) :
    IsForwardSol (linearF A) (linearG A)
      (fun t ↦ (c₁ * Real.exp (lam₁ * t)) • v + (c₂ * Real.exp (lam₂ * t)) • w) := by
  rw [isForwardSol_iff]
  intro t _
  have hd1 : HasDerivAt (fun s ↦ c₁ * Real.exp (lam₁ * s))
      (c₁ * (Real.exp (lam₁ * t) * lam₁)) t :=
    (hasDerivAt_exp_const_mul lam₁ t).const_mul c₁
  have hd2 : HasDerivAt (fun s ↦ c₂ * Real.exp (lam₂ * s))
      (c₂ * (Real.exp (lam₂ * t) * lam₂)) t :=
    (hasDerivAt_exp_const_mul lam₂ t).const_mul c₂
  have hsum := (hd1.smul_const v).add (hd2.smul_const w)
  refine hsum.hasDerivWithinAt.congr_deriv ?_
  rw [linear_planarField_eq_prodMatrixCLM, map_add, map_smul, map_smul, hv, hw, smul_smul,
    smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- Explicit closed-form trajectory (Equations (4.2)–(4.3)) for any forward solution of
`ẋ = A x` starting at `c₁ • v + c₂ • w`. -/
theorem linear_eqOn_Ici_eigenComb {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ : ℝ} {v w : ℝ × ℝ}
    (hv : ODE.prodMatrixCLM A v = lam₁ • v)
    (hw : ODE.prodMatrixCLM A w = lam₂ • w)
    {φ : ℝ → ℝ × ℝ} (hφ : IsForwardSol (linearF A) (linearG A) φ)
    {c₁ c₂ : ℝ} (hφ0 : φ 0 = c₁ • v + c₂ • w) :
    ∀ t ≥ 0, φ t = (c₁ * Real.exp (lam₁ * t)) • v + (c₂ * Real.exp (lam₂ * t)) • w := by
  let χ : ℝ → ℝ × ℝ := fun t ↦ (c₁ * Real.exp (lam₁ * t)) • v + (c₂ * Real.exp (lam₂ * t)) • w
  have hχ : IsForwardSol (linearF A) (linearG A) χ :=
    linear_isForwardSol_eigenComb hv hw c₁ c₂
  have hχ0 : χ 0 = φ 0 := by simp [χ, hφ0]
  have hχ_glob :
      ODE.IsGlobalForwardODESol (planarField (linearF A) (linearG A)) univ (φ 0) χ := by
    rw [← hχ0]
    exact hχ.to_isGlobalForwardODESol
  intro t ht
  exact ODE.eqOn_Ici_of_locallyLipschitzOn (linear_locallyLipschitzOn_univ A)
    hφ.to_isGlobalForwardODESol hχ_glob ht

private lemma linear_eqOn_Ici_eigenComb_of_coords {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ : ℝ} {v w : ℝ × ℝ} (hne : lam₁ ≠ lam₂) (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hv : ODE.prodMatrixCLM A v = lam₁ • v) (hw : ODE.prodMatrixCLM A w = lam₂ • w)
    {φ : ℝ → ℝ × ℝ} (hφ : IsForwardSol (linearF A) (linearG A) φ) :
    ∃ c₁ c₂ : ℝ, φ 0 = c₁ • v + c₂ • w ∧
      ∀ t ≥ 0, φ t = (c₁ * Real.exp (lam₁ * t)) • v + (c₂ * Real.exp (lam₂ * t)) • w := by
  obtain ⟨⟨c₁, c₂⟩, hφ0, _⟩ := eigenvectors_existsUnique_expansion hne hv0 hw0 hv hw (φ 0)
  exact ⟨c₁, c₂, hφ0, linear_eqOn_Ici_eigenComb hv hw hφ hφ0⟩

end LinearAlgebraAndSolutions

/-! ### 3. Case 1: Distinct Negative Real Eigenvalues (`λ₂ < λ₁ < 0`) -/

section Case1

/-- **Case 1a (Proposition 4.1, `Day_Article.tex` lines 992–994)**: under `(A1)–(A3)` (so real
eigenvalues satisfy `λ₂ < λ₁ < 0`) and eigenvectors `v, w` with `v₁ = 0` and `w₁ = 1`,
`NotExhibitsTolerance φ ψ` holds (valid for all `λ₂ < λ₁`). -/
theorem linear_case1a_notExhibitsTolerance {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ : ℝ} {v w : ℝ × ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam₂ < lam₁)
    (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hv : ODE.prodMatrixCLM A v = lam₁ • v)
    (hw : ODE.prodMatrixCLM A w = lam₂ • w)
    (hv1 : v.1 = 0) (hw1 : w.1 = 1) :
    NotExhibitsTolerance φ ψ := by
  obtain ⟨c₁, c₂, hφ0, hφ_eq⟩ :=
    linear_eqOn_Ici_eigenComb_of_coords hlam.ne' hv0 hw0 hv hw h.phi_sol
  obtain ⟨d₁, d₂, hψ0, hψ_eq⟩ :=
    linear_eqOn_Ici_eigenComb_of_coords hlam.ne' hv0 hw0 hv hw h.psi_sol
  have ha3 : c₂ ≤ d₂ := by
    have h0 := h.a3
    rw [hφ0, hψ0] at h0
    simpa [hv1, hw1] using h0
  rw [notExhibitsTolerance_iff]
  intro t ht
  rw [hφ_eq t ht, hψ_eq t ht]
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hv1, hw1, mul_zero, zero_add, mul_one]
  exact mul_le_mul_of_nonneg_right ha3 (Real.exp_pos _).le

/-- **Case 1b (Proposition 4.2, `Day_Article.tex` lines 1012–1014)**: under `(A1)–(A3)` (so real
eigenvalues satisfy `λ₂ < λ₁ < 0`) and eigenvectors `v, w` with `v₁ = 1` and `w₁ = 0`,
`NotExhibitsTolerance φ ψ` holds (valid for all `λ₂ < λ₁`). -/
theorem linear_case1b_notExhibitsTolerance {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ : ℝ} {v w : ℝ × ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam₂ < lam₁)
    (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hv : ODE.prodMatrixCLM A v = lam₁ • v)
    (hw : ODE.prodMatrixCLM A w = lam₂ • w)
    (hv1 : v.1 = 1) (hw1 : w.1 = 0) :
    NotExhibitsTolerance φ ψ := by
  obtain ⟨c₁, c₂, hφ0, hφ_eq⟩ :=
    linear_eqOn_Ici_eigenComb_of_coords hlam.ne' hv0 hw0 hv hw h.phi_sol
  obtain ⟨d₁, d₂, hψ0, hψ_eq⟩ :=
    linear_eqOn_Ici_eigenComb_of_coords hlam.ne' hv0 hw0 hv hw h.psi_sol
  have ha3 : c₁ ≤ d₁ := by
    have h0 := h.a3
    rw [hφ0, hψ0] at h0
    simpa [hv1, hw1] using h0
  rw [notExhibitsTolerance_iff]
  intro t ht
  rw [hφ_eq t ht, hψ_eq t ht]
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hv1, hw1, mul_zero, add_zero, mul_one]
  exact mul_le_mul_of_nonneg_right ha3 (Real.exp_pos _).le

private lemma case1c_fst_sub_eq {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ : ℝ} {v w : ℝ × ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (hφ : IsForwardSol (linearF A) (linearG A) φ)
    (hψ : IsForwardSol (linearF A) (linearG A) ψ)
    (hv : ODE.prodMatrixCLM A v = lam₁ • v)
    (hw : ODE.prodMatrixCLM A w = lam₂ • w)
    (hv1 : v.1 = 1) (hw1 : w.1 = 1) {c₁ c₂ d₁ d₂ : ℝ}
    (hφ0 : φ 0 = c₁ • v + c₂ • w) (hψ0 : ψ 0 = d₁ • v + d₂ • w)
    {t : ℝ} (ht : 0 ≤ t) :
    (φ t).1 - (ψ t).1 =
      (c₁ - d₁) * Real.exp (lam₁ * t) + (c₂ - d₂) * Real.exp (lam₂ * t) := by
  rw [linear_eqOn_Ici_eigenComb hv hw hφ hφ0 t ht,
    linear_eqOn_Ici_eigenComb hv hw hψ hψ0 t ht]
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hv1, hw1, mul_one]
  ring

private lemma case1c_notExhibits_of_not_cond {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ : ℝ} {v w : ℝ × ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam₂ < lam₁)
    (hv : ODE.prodMatrixCLM A v = lam₁ • v) (hw : ODE.prodMatrixCLM A w = lam₂ • w)
    (hv1 : v.1 = 1) (hw1 : w.1 = 1) {c₁ c₂ d₁ d₂ : ℝ}
    (hφ0 : φ 0 = c₁ • v + c₂ • w) (hψ0 : ψ 0 = d₁ • v + d₂ • w)
    (hnot : ¬ (c₁ > d₁ ∧ c₂ < d₂)) :
    NotExhibitsTolerance φ ψ := by
  have ha3 : c₁ + c₂ ≤ d₁ + d₂ := by
    have h0 := h.a3
    rw [hφ0, hψ0] at h0
    simpa [hv1, hw1] using h0
  rw [notExhibitsTolerance_iff]
  intro t ht
  have hexp_le : Real.exp (lam₂ * t) ≤ Real.exp (lam₁ * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlam.le ht)
  have hdiff := case1c_fst_sub_eq h.phi_sol h.psi_sol hv hw hv1 hw1 hφ0 hψ0 ht
  rw [← sub_nonpos, hdiff]
  rcases le_or_gt c₁ d₁ with hc₁ | hc₁
  · have hc₂ : c₂ - d₂ ≤ d₁ - c₁ := by linarith
    have h1 : (c₂ - d₂) * Real.exp (lam₂ * t) ≤ (d₁ - c₁) * Real.exp (lam₂ * t) :=
      mul_le_mul_of_nonneg_right hc₂ (Real.exp_pos _).le
    have h2 : (c₁ - d₁) * (Real.exp (lam₁ * t) - Real.exp (lam₂ * t)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc₁) (sub_nonneg.mpr hexp_le)
    linarith
  · have hc₂ : d₂ ≤ c₂ := by
      by_contra hlt
      exact hnot ⟨hc₁, not_le.mp hlt⟩
    have hc₁' : c₁ - d₁ ≤ d₂ - c₂ := by linarith
    have h1 : (c₁ - d₁) * Real.exp (lam₁ * t) ≤ (d₂ - c₂) * Real.exp (lam₁ * t) :=
      mul_le_mul_of_nonneg_right hc₁' (Real.exp_pos _).le
    have h2 : (c₂ - d₂) * (Real.exp (lam₂ * t) - Real.exp (lam₁ * t)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc₂) (sub_nonpos.mpr hexp_le)
    linarith

/-- Properties of the Case 1c threshold time
`T = Real.log ((d₂ - c₂) / (c₁ - d₁)) / (lam₁ - lam₂)` (Proposition 4.3):
when `c₁ > d₁` and `c₂ < d₂`, `T ≥ 0`, `0 < T ↔ (φ 0).1 < (ψ 0).1`, `T = 0 ↔ (φ 0).1 = (ψ 0).1`,
and `(ψ t).1 < (φ t).1 ↔ T < t` for all `t ≥ 0`. -/
theorem linear_case1c_threshold_props {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ : ℝ} {v w : ℝ × ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam₂ < lam₁)
    (hv : ODE.prodMatrixCLM A v = lam₁ • v) (hw : ODE.prodMatrixCLM A w = lam₂ • w)
    (hv1 : v.1 = 1) (hw1 : w.1 = 1) {c₁ c₂ d₁ d₂ : ℝ}
    (hφ0 : φ 0 = c₁ • v + c₂ • w) (hψ0 : ψ 0 = d₁ • v + d₂ • w)
    (hc₁ : d₁ < c₁) (hc₂ : c₂ < d₂) :
    let T : ℝ := Real.log ((d₂ - c₂) / (c₁ - d₁)) / (lam₁ - lam₂)
    0 ≤ T ∧
      (0 < T ↔ (φ 0).1 < (ψ 0).1) ∧
      (T = 0 ↔ (φ 0).1 = (ψ 0).1) ∧
      (∀ t ≥ 0, (ψ t).1 < (φ t).1 ↔ T < t) := by
  intro T
  have hc₁_pos : 0 < c₁ - d₁ := sub_pos.mpr hc₁
  have hc₂_pos : 0 < d₂ - c₂ := sub_pos.mpr hc₂
  have hrat_pos : 0 < (d₂ - c₂) / (c₁ - d₁) := div_pos hc₂_pos hc₁_pos
  have hlam_pos : 0 < lam₁ - lam₂ := sub_pos.mpr hlam
  have hφ0_fst : (φ 0).1 = c₁ + c₂ := by simp [hφ0, hv1, hw1]
  have hψ0_fst : (ψ 0).1 = d₁ + d₂ := by simp [hψ0, hv1, hw1]
  have ha3 : c₁ + c₂ ≤ d₁ + d₂ := by linarith [h.a3, hφ0_fst, hψ0_fst]
  have hrat_ge_one : 1 ≤ (d₂ - c₂) / (c₁ - d₁) := (one_le_div hc₁_pos).mpr (by linarith)
  have hT_nonneg : 0 ≤ T := div_nonneg (Real.log_nonneg hrat_ge_one) hlam_pos.le
  refine ⟨hT_nonneg, ?_, ?_, ?_⟩
  · rw [div_pos_iff_of_pos_right hlam_pos, Real.log_pos_iff hrat_pos.le,
      one_lt_div hc₁_pos, hφ0_fst, hψ0_fst]
    constructor <;> intro hlt <;> linarith
  · rw [div_eq_zero_iff, or_iff_left hlam_pos.ne', Real.log_eq_zero,
      or_iff_right hrat_pos.ne', or_iff_left (by linarith), div_eq_one_iff_eq hc₁_pos.ne',
      hφ0_fst, hψ0_fst]
    constructor <;> intro heq <;> linarith
  · intro t ht
    rw [← sub_pos, case1c_fst_sub_eq h.phi_sol h.psi_sol hv hw hv1 hw1 hφ0 hψ0 ht]
    have hexp_split :
        Real.exp (lam₁ * t) = Real.exp ((lam₁ - lam₂) * t) * Real.exp (lam₂ * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_split]
    calc 0 < (c₁ - d₁) * (Real.exp ((lam₁ - lam₂) * t) * Real.exp (lam₂ * t)) +
            (c₂ - d₂) * Real.exp (lam₂ * t)
        ↔ (d₂ - c₂) * Real.exp (lam₂ * t) <
            ((c₁ - d₁) * Real.exp ((lam₁ - lam₂) * t)) * Real.exp (lam₂ * t) := by
          constructor <;> intro hlt <;> linarith
      _ ↔ d₂ - c₂ < (c₁ - d₁) * Real.exp ((lam₁ - lam₂) * t) :=
          mul_lt_mul_iff_left₀ (Real.exp_pos _)
      _ ↔ (d₂ - c₂) / (c₁ - d₁) < Real.exp ((lam₁ - lam₂) * t) := by
          rw [div_lt_iff₀' hc₁_pos]
      _ ↔ Real.log ((d₂ - c₂) / (c₁ - d₁)) < (lam₁ - lam₂) * t :=
          (Real.log_lt_iff_lt_exp hrat_pos).symm
      _ ↔ T < t := by
          dsimp [T]
          rw [div_lt_iff₀' hlam_pos]

/-- **Case 1c (Proposition 4.3, `\label{THM: Linear Tol 3}`, `Day_Article.tex` lines 1020–1025)**:
under `(A1)–(A3)`, `λ₂ < λ₁`, and `v₁ = w₁ = 1`, `φ` and `ψ` exhibit tolerance iff
`c₁ > d₁ ∧ c₂ < d₂`. -/
theorem linear_case1c_exhibitsTolerance_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ : ℝ} {v w : ℝ × ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam₂ < lam₁)
    (hv : ODE.prodMatrixCLM A v = lam₁ • v) (hw : ODE.prodMatrixCLM A w = lam₂ • w)
    (hv1 : v.1 = 1) (hw1 : w.1 = 1) {c₁ c₂ d₁ d₂ : ℝ}
    (hφ0 : φ 0 = c₁ • v + c₂ • w) (hψ0 : ψ 0 = d₁ • v + d₂ • w) :
    ExhibitsTolerance φ ψ ↔ c₁ > d₁ ∧ c₂ < d₂ := by
  constructor
  · intro htol
    by_contra hnot
    exact (notExhibitsTolerance_iff_not h.a3).mp
      (case1c_notExhibits_of_not_cond h hlam hv hw hv1 hw1 hφ0 hψ0 hnot) htol
  · rintro ⟨hc₁, hc₂⟩
    have hprops := linear_case1c_threshold_props h hlam hv hw hv1 hw1 hφ0 hψ0 hc₁ hc₂
    dsimp only at hprops
    let T : ℝ := Real.log ((d₂ - c₂) / (c₁ - d₁)) / (lam₁ - lam₂)
    have hT_pos : 0 < T + 1 := by linarith [hprops.1]
    rw [exhibitsTolerance_iff]
    exact ⟨T + 1, hT_pos, (hprops.2.2.2 (T + 1) hT_pos.le).mpr (by linarith)⟩

/-- **Case 1c eventual tolerance equivalence**: under `(A1)–(A3)`, `λ₂ < λ₁`, and
`v₁ = w₁ = 1`, there exists `T' > 0` such that `(ψ t).1 < (φ t).1` for all `t > T'` iff
`c₁ > d₁ ∧ c₂ < d₂`. -/
theorem linear_case1c_eventually_lt_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ : ℝ} {v w : ℝ × ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam₂ < lam₁)
    (hv : ODE.prodMatrixCLM A v = lam₁ • v) (hw : ODE.prodMatrixCLM A w = lam₂ • w)
    (hv1 : v.1 = 1) (hw1 : w.1 = 1) {c₁ c₂ d₁ d₂ : ℝ}
    (hφ0 : φ 0 = c₁ • v + c₂ • w) (hψ0 : ψ 0 = d₁ • v + d₂ • w) :
    (∃ T' > 0, ∀ t > T', (ψ t).1 < (φ t).1) ↔ c₁ > d₁ ∧ c₂ < d₂ := by
  constructor
  · rintro ⟨T', hT', hlt⟩
    refine (linear_case1c_exhibitsTolerance_iff h hlam hv hw hv1 hw1 hφ0 hψ0).mp ?_
    rw [exhibitsTolerance_iff]
    exact ⟨T' + 1, by linarith, hlt (T' + 1) (by linarith)⟩
  · rintro ⟨hc₁, hc₂⟩
    have hprops := linear_case1c_threshold_props h hlam hv hw hv1 hw1 hφ0 hψ0 hc₁ hc₂
    dsimp only at hprops
    let T : ℝ := Real.log ((d₂ - c₂) / (c₁ - d₁)) / (lam₁ - lam₂)
    refine ⟨T + 1, by linarith [hprops.1], fun t ht ↦ ?_⟩
    exact (hprops.2.2.2 t (by linarith [hprops.1])).mpr (by linarith)

/-- **Case 1c exact threshold formula**: when `d₁ < c₁` and `c₂ < d₂`, for every `t ≥ 0` we have
`(ψ t).1 < (φ t).1 ↔ Real.log ((d₂ - c₂) / (c₁ - d₁)) / (lam₁ - lam₂) < t`. -/
theorem linear_case1c_threshold_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam₁ lam₂ : ℝ} {v w : ℝ × ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam₂ < lam₁)
    (hv : ODE.prodMatrixCLM A v = lam₁ • v) (hw : ODE.prodMatrixCLM A w = lam₂ • w)
    (hv1 : v.1 = 1) (hw1 : w.1 = 1) {c₁ c₂ d₁ d₂ : ℝ}
    (hφ0 : φ 0 = c₁ • v + c₂ • w) (hψ0 : ψ 0 = d₁ • v + d₂ • w)
    (hc₁ : d₁ < c₁) (hc₂ : c₂ < d₂) {t : ℝ} (ht : 0 ≤ t) :
    (ψ t).1 < (φ t).1 ↔ Real.log ((d₂ - c₂) / (c₁ - d₁)) / (lam₁ - lam₂) < t := by
  have hprops := linear_case1c_threshold_props h hlam hv hw hv1 hw1 hφ0 hψ0 hc₁ hc₂
  dsimp only at hprops
  exact hprops.2.2.2 t ht

private lemma linear_standingAssumptions_of_nonneg {A : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : A.trace < 0) (hdet : 0 < A.det) (hdisc : 4 * A.det ≤ A.trace ^ 2)
    {φ ψ : ℝ → ℝ × ℝ}
    (hφ_sol : IsForwardSol (linearF A) (linearG A) φ)
    (hψ_sol : IsForwardSol (linearF A) (linearG A) ψ)
    (hφ_pos : 0 < (φ 0).1) (hψ_pos : 0 < (ψ 0).1)
    (hφ_nn : ∀ t ≥ 0, φ t ∈ nonnegQuad) (hψ_nn : ∀ t ≥ 0, ψ t ∈ nonnegQuad)
    (ha3 : (φ 0).1 ≤ (ψ 0).1) :
    StandingAssumptions (linearF A) (linearG A) φ ψ :=
  { locLip := linear_locallyLipschitzOn A
    a1 := linear_isStableRealNodeAtZero htr hdet hdisc
    phi_sol := hφ_sol
    psi_sol := hψ_sol
    phi_init_pos := hφ_pos
    psi_init_pos := hψ_pos
    phi_nonneg := hφ_nn
    psi_nonneg := hψ_nn
    phi_tendsto := linear_tendsto_zero htr hdet hφ_sol
    psi_tendsto := linear_tendsto_zero htr hdet hψ_sol
    a3 := ha3 }

/-- Boundary witness for Proposition 4.3 (`\label{THM: Linear Tol 3}`): when `x_p = x_r`
(`(ψ 0).1 = (φ 0).1`) and `c₁ > d₁`, `c₂ < d₂`, `StandingAssumptions` and `ExhibitsTolerance` hold,
yet the threshold formula `T = Real.log ((d₂ - c₂) / (c₁ - d₁)) / (lam₁ - lam₂)` equals `0`
(not `> 0`), with `(ψ t).1 < (φ t).1` for all `t > 0`. -/
theorem linear_case1c_zero_threshold_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (-1 : ℝ) else if j = 0 then 0 else -2
    let v : ℝ × ℝ := (1, 0)
    let w : ℝ × ℝ := (1, 1)
    let φ : ℝ → ℝ × ℝ := fun t ↦ (2 * Real.exp (-t) + Real.exp (-2 * t), Real.exp (-2 * t))
    let ψ : ℝ → ℝ × ℝ := fun t ↦ (Real.exp (-t) + 2 * Real.exp (-2 * t), 2 * Real.exp (-2 * t))
    StandingAssumptions (linearF A) (linearG A) φ ψ ∧
      ODE.prodMatrixCLM A v = (-1 : ℝ) • v ∧
      ODE.prodMatrixCLM A w = (-2 : ℝ) • w ∧
      v.1 = 1 ∧ w.1 = 1 ∧
      φ 0 = (2 : ℝ) • v + (1 : ℝ) • w ∧
      ψ 0 = (1 : ℝ) • v + (2 : ℝ) • w ∧
      Real.log (((2 : ℝ) - 1) / (2 - 1)) / (-1 - (-2)) = 0 ∧
      ExhibitsTolerance φ ψ ∧
      (∀ t > 0, (ψ t).1 < (φ t).1) := by
  intro A v w φ ψ
  have htr : A.trace < 0 := by simp [A, Matrix.trace_fin_two]; norm_num
  have hdet : 0 < A.det := by simp [A, Matrix.det_fin_two]
  have hdisc : 4 * A.det ≤ A.trace ^ 2 := by
    simp [A, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num
  have hv : ODE.prodMatrixCLM A v = (-1 : ℝ) • v := by
    ext <;> simp [A, v, ODE.prodMatrixCLM_apply]
  have hw : ODE.prodMatrixCLM A w = (-2 : ℝ) • w := by
    ext
    · simp [A, w, ODE.prodMatrixCLM_apply]; ring
    · simp [A, w, ODE.prodMatrixCLM_apply]
  have hφ_eq : φ = fun t ↦ ((2 : ℝ) * Real.exp (-1 * t)) • v +
      ((1 : ℝ) * Real.exp (-2 * t)) • w := by
    funext t; ext <;> simp [φ, v, w]
  have hψ_eq : ψ = fun t ↦ ((1 : ℝ) * Real.exp (-1 * t)) • v +
      ((2 : ℝ) * Real.exp (-2 * t)) • w := by
    funext t; ext <;> simp [ψ, v, w]
  have hφ_sol : IsForwardSol (linearF A) (linearG A) φ := by
    rw [hφ_eq]; exact linear_isForwardSol_eigenComb hv hw 2 1
  have hψ_sol : IsForwardSol (linearF A) (linearG A) ψ := by
    rw [hψ_eq]; exact linear_isForwardSol_eigenComb hv hw 1 2
  have hst := linear_standingAssumptions_of_nonneg htr hdet hdisc hφ_sol hψ_sol
    (by simp [φ]; norm_num) (by simp [ψ]; norm_num)
    (fun t _ ↦ by rw [mem_nonnegQuad_iff]; constructor <;> positivity)
    (fun t _ ↦ by rw [mem_nonnegQuad_iff]; constructor <;> positivity)
    (by simp [φ, ψ]; norm_num)
  have hT : Real.log (((2 : ℝ) - 1) / (2 - 1)) / (-1 - (-2)) = 0 := by norm_num
  have hpos : ∀ t > 0, (ψ t).1 < (φ t).1 := fun t ht ↦ by
    have hexp : Real.exp (-2 * t) < Real.exp (-t) := Real.exp_lt_exp.mpr (by linarith)
    dsimp [φ, ψ]
    linarith
  have htol : ExhibitsTolerance φ ψ := by
    rw [exhibitsTolerance_iff]
    exact ⟨1, zero_lt_one, hpos 1 zero_lt_one⟩
  exact ⟨hst, hv, hw, rfl, rfl, by ext <;> simp [φ, v, w],
    by ext <;> simp [ψ, v, w], hT, htol, hpos⟩

end Case1

/-! ### 4. Case 2: Repeated Negative Real Eigenvalue (`λ₁ = λ₂ = λ < 0`) -/

section Case2

/-- Closed-form solution (Equations (4.9)–(4.10)) for Case 2a (`2`-dimensional
eigenspace for `lam`). -/
theorem linear_case2a_solution_eq {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam : ℝ} {v w : ℝ × ℝ}
    (hv : ODE.prodMatrixCLM A v = lam • v)
    (hw : ODE.prodMatrixCLM A w = lam • w)
    (hlin : LinearIndependent ℝ ![v, w])
    {φ : ℝ → ℝ × ℝ} (hφ : IsForwardSol (linearF A) (linearG A) φ) :
    ∀ t ≥ 0, φ t = Real.exp (lam * t) • φ 0 := by
  obtain ⟨⟨c₁, c₂⟩, hφ0, _⟩ := existsUnique_linearComb_of_linearIndependent hlin (φ 0)
  have h_eq := linear_eqOn_Ici_eigenComb hv hw hφ hφ0
  intro t ht
  rw [h_eq t ht, hφ0, smul_add, smul_smul, smul_smul]
  congr 1 <;> ring_nf

/-- **Case 2a (Proposition 4.4, `Day_Article.tex` lines 1094–1096)**: if `λ` (with `λ < 0` under
`(A1)`) has two linearly independent eigenvectors `v, w`, then `(A1)`, `(A2)`, `(A3)` imply
`NotExhibitsTolerance φ ψ`. -/
theorem linear_case2a_notExhibitsTolerance {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam : ℝ} {v w : ℝ × ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hv : ODE.prodMatrixCLM A v = lam • v)
    (hw : ODE.prodMatrixCLM A w = lam • w)
    (hlin : LinearIndependent ℝ ![v, w]) :
    NotExhibitsTolerance φ ψ := by
  rw [notExhibitsTolerance_iff]
  intro t ht
  rw [linear_case2a_solution_eq hv hw hlin h.phi_sol t ht,
    linear_case2a_solution_eq hv hw hlin h.psi_sol t ht]
  simp only [Prod.smul_fst, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left h.a3 (Real.exp_pos _).le

/-- Linear independence of an eigenvector `v ≠ 0` and generalized eigenvector `vBar` satisfying
`(A - λ I) vBar = v`. -/
theorem genEigenvectors_linearIndependent {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam : ℝ} {v vBar : ℝ × ℝ} (hv0 : v ≠ 0)
    (hv : ODE.prodMatrixCLM A v = lam • v)
    (hvbar : ODE.prodMatrixCLM A vBar - lam • vBar = v) :
    LinearIndependent ℝ ![v, vBar] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hcomb : g 0 • v + g 1 • vBar = 0 := by simpa [Fin.sum_univ_two] using hg
  have hmap : ODE.prodMatrixCLM A (g 0 • v + g 1 • vBar) - lam • (g 0 • v + g 1 • vBar) = 0 := by
    rw [hcomb, map_zero, smul_zero, sub_zero]
  have hvbar' : ODE.prodMatrixCLM A vBar = lam • vBar + v := sub_eq_iff_eq_add'.mp hvbar
  rw [map_add, map_smul, map_smul, hv, hvbar'] at hmap
  have hg1v : g 1 • v = 0 := by
    convert hmap using 1
    ext <;> simp [smul_eq_mul] <;> ring
  have hg1 : g 1 = 0 := (smul_eq_zero.mp hg1v).resolve_right hv0
  have hg0 : g 0 = 0 := by
    rw [hg1, zero_smul, add_zero] at hcomb
    exact (smul_eq_zero.mp hcomb).resolve_right hv0
  fin_cases i <;> assumption

/-- Unique expansion in `{v, vBar}` for an eigenvector `v` and generalized eigenvector `vBar`. -/
theorem genEigenvectors_existsUnique_expansion {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam : ℝ} {v vBar : ℝ × ℝ} (hv0 : v ≠ 0)
    (hv : ODE.prodMatrixCLM A v = lam • v)
    (hvbar : ODE.prodMatrixCLM A vBar - lam • vBar = v) (z : ℝ × ℝ) :
    ∃! c : ℝ × ℝ, z = c.1 • v + c.2 • vBar :=
  existsUnique_linearComb_of_linearIndependent (genEigenvectors_linearIndependent hv0 hv hvbar) z

/-- If `v ≠ 0`, `(A - λ I) v = 0`, `(A - λ I) vBar = v`, and `v.1 = 0`, then necessarily
`vBar.1 ≠ 0`. -/
theorem genEigenvector_fst_ne_zero_of_fst_eq_zero {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam : ℝ} {v vBar : ℝ × ℝ} (hv0 : v ≠ 0)
    (hv : ODE.prodMatrixCLM A v = lam • v)
    (hvbar : ODE.prodMatrixCLM A vBar - lam • vBar = v)
    (hv1 : v.1 = 0) : vBar.1 ≠ 0 := by
  have hdet := det_ne_zero_of_linearIndependent_pair
    (genEigenvectors_linearIndependent hv0 hv hvbar)
  intro hvbar1
  apply hdet
  rw [hv1, hvbar1]
  ring

/-- Verification that
`t ↦ (c₁ * exp (λ t)) • v + (c₂ * t * exp (λ t)) • v + (c₂ * exp (λ t)) • vBar`
is a forward solution of `ẋ = A x`. -/
theorem linear_isForwardSol_genEigenComb {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam : ℝ} {v vBar : ℝ × ℝ}
    (hv : ODE.prodMatrixCLM A v = lam • v)
    (hvbar : ODE.prodMatrixCLM A vBar - lam • vBar = v) (c₁ c₂ : ℝ) :
    IsForwardSol (linearF A) (linearG A)
      (fun t ↦ (c₁ * Real.exp (lam * t)) • v + (c₂ * t * Real.exp (lam * t)) • v +
        (c₂ * Real.exp (lam * t)) • vBar) := by
  rw [isForwardSol_iff]
  intro t _
  have hexp : HasDerivAt (fun s ↦ Real.exp (lam * s)) (Real.exp (lam * t) * lam) t :=
    hasDerivAt_exp_const_mul lam t
  have hd1 : HasDerivAt (fun s ↦ c₁ * Real.exp (lam * s))
      (c₁ * (Real.exp (lam * t) * lam)) t := hexp.const_mul c₁
  have hd2 : HasDerivAt (fun s ↦ c₂ * s * Real.exp (lam * s))
      (c₂ * Real.exp (lam * t) + c₂ * t * (Real.exp (lam * t) * lam)) t := by
    have hmul : HasDerivAt (fun s ↦ (c₂ * s) * Real.exp (lam * s))
        (c₂ * Real.exp (lam * t) + (c₂ * t) * (Real.exp (lam * t) * lam)) t := by
      have hlin : HasDerivAt (fun s ↦ c₂ * s) c₂ t := by
        simpa using (hasDerivAt_id t).const_mul c₂
      exact hlin.mul hexp
    simpa only [mul_assoc] using hmul
  have hd3 : HasDerivAt (fun s ↦ c₂ * Real.exp (lam * s))
      (c₂ * (Real.exp (lam * t) * lam)) t := hexp.const_mul c₂
  have hsum := ((hd1.smul_const v).add (hd2.smul_const v)).add (hd3.smul_const vBar)
  refine hsum.hasDerivWithinAt.congr_deriv ?_
  have hvbar' : ODE.prodMatrixCLM A vBar = lam • vBar + v := sub_eq_iff_eq_add'.mp hvbar
  rw [linear_planarField_eq_prodMatrixCLM, map_add, map_add, map_smul, map_smul, map_smul,
    hv, hvbar']
  ext <;> simp [smul_eq_mul] <;> ring

/-- Closed-form trajectory (Equations (4.11)–(4.12)) for any forward solution
of `ẋ = A x` starting at `c₁ • v + c₂ • vBar`. -/
theorem linear_eqOn_Ici_genEigenComb {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam : ℝ} {v vBar : ℝ × ℝ}
    (hv : ODE.prodMatrixCLM A v = lam • v)
    (hvbar : ODE.prodMatrixCLM A vBar - lam • vBar = v)
    {φ : ℝ → ℝ × ℝ} (hφ : IsForwardSol (linearF A) (linearG A) φ)
    {c₁ c₂ : ℝ} (hφ0 : φ 0 = c₁ • v + c₂ • vBar) :
    ∀ t ≥ 0, φ t = (c₁ * Real.exp (lam * t)) • v + (c₂ * t * Real.exp (lam * t)) • v +
      (c₂ * Real.exp (lam * t)) • vBar := by
  let χ : ℝ → ℝ × ℝ := fun t ↦
    (c₁ * Real.exp (lam * t)) • v + (c₂ * t * Real.exp (lam * t)) • v +
      (c₂ * Real.exp (lam * t)) • vBar
  have hχ : IsForwardSol (linearF A) (linearG A) χ :=
    linear_isForwardSol_genEigenComb hv hvbar c₁ c₂
  have hχ0 : χ 0 = φ 0 := by simp [χ, hφ0]
  have hχ_glob :
      ODE.IsGlobalForwardODESol (planarField (linearF A) (linearG A)) univ (φ 0) χ := by
    rw [← hχ0]
    exact hχ.to_isGlobalForwardODESol
  intro t ht
  exact ODE.eqOn_Ici_of_locallyLipschitzOn (linear_locallyLipschitzOn_univ A)
    hφ.to_isGlobalForwardODESol hχ_glob ht

private lemma case2b_fst_sub_eq {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam : ℝ} {v vBar : ℝ × ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (hφ : IsForwardSol (linearF A) (linearG A) φ)
    (hψ : IsForwardSol (linearF A) (linearG A) ψ)
    (hv : ODE.prodMatrixCLM A v = lam • v)
    (hvbar : ODE.prodMatrixCLM A vBar - lam • vBar = v)
    {c₁ c₂ d₁ d₂ : ℝ} (hφ0 : φ 0 = c₁ • v + c₂ • vBar) (hψ0 : ψ 0 = d₁ • v + d₂ • vBar)
    {t : ℝ} (ht : 0 ≤ t) :
    (φ t).1 - (ψ t).1 =
      (((c₁ - d₁) * v.1 + (c₂ - d₂) * vBar.1) + (c₂ - d₂) * v.1 * t) * Real.exp (lam * t) := by
  rw [linear_eqOn_Ici_genEigenComb hv hvbar hφ hφ0 t ht,
    linear_eqOn_Ici_genEigenComb hv hvbar hψ hψ0 t ht]
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  ring

private lemma exp_degree_bound {lam t : ℝ} (hlam : lam < 0) :
    t * Real.exp (lam * t) ≤ -1 / (lam * Real.exp 1) := by
  have h1 : (-lam * t - 1) + 1 ≤ Real.exp (-lam * t - 1) := Real.add_one_le_exp _
  have hexp_split : Real.exp (-lam * t - 1) = Real.exp (-(lam * t)) / Real.exp 1 := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, ← div_eq_mul_inv, neg_mul]
  rw [hexp_split, sub_add_cancel, Real.exp_neg] at h1
  have h2 : (-lam) * (t * Real.exp (lam * t)) ≤ (Real.exp 1)⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (lam * t)).le
    have hlhs : -lam * t * Real.exp (lam * t) = (-lam) * (t * Real.exp (lam * t)) := by ring
    have hrhs : (Real.exp (lam * t))⁻¹ / Real.exp 1 * Real.exp (lam * t) = (Real.exp 1)⁻¹ := by
      field_simp [(Real.exp_pos (lam * t)).ne']
    linarith [hlhs, hrhs]
  have hneg_lam : 0 < -lam := neg_pos.mpr hlam
  have h3 := div_le_div_of_nonneg_right h2 hneg_lam.le
  rw [mul_div_cancel_left₀ _ hneg_lam.ne'] at h3
  have hrhs_eq : (Real.exp 1)⁻¹ / (-lam) = -1 / (lam * Real.exp 1) := by
    field_simp [hlam.ne', (Real.exp_pos 1).ne']
  linarith [hrhs_eq]

private lemma exp_degree_strict_bound {lam t : ℝ} (hlam : lam < 0) (hne : t ≠ -1 / lam) :
    t * Real.exp (lam * t) < -1 / (lam * Real.exp 1) := by
  have hnz : -lam * t - 1 ≠ 0 := by
    intro heq
    exact hne (eq_div_of_mul_eq hlam.ne (by linarith))
  have h1 : (-lam * t - 1) + 1 < Real.exp (-lam * t - 1) := Real.add_one_lt_exp hnz
  have hexp_split : Real.exp (-lam * t - 1) = Real.exp (-(lam * t)) / Real.exp 1 := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, ← div_eq_mul_inv, neg_mul]
  rw [hexp_split, sub_add_cancel, Real.exp_neg] at h1
  have h2 : (-lam) * (t * Real.exp (lam * t)) < (Real.exp 1)⁻¹ := by
    have hmul := mul_lt_mul_of_pos_right h1 (Real.exp_pos (lam * t))
    have hlhs : -lam * t * Real.exp (lam * t) = (-lam) * (t * Real.exp (lam * t)) := by ring
    have hrhs : (Real.exp (lam * t))⁻¹ / Real.exp 1 * Real.exp (lam * t) = (Real.exp 1)⁻¹ := by
      field_simp [(Real.exp_pos (lam * t)).ne']
    linarith [hlhs, hrhs]
  have hneg_lam : 0 < -lam := neg_pos.mpr hlam
  have h3 := div_lt_div_of_pos_right h2 hneg_lam
  rw [mul_div_cancel_left₀ _ hneg_lam.ne'] at h3
  have hrhs_eq : (Real.exp 1)⁻¹ / (-lam) = -1 / (lam * Real.exp 1) := by
    field_simp [hlam.ne', (Real.exp_pos 1).ne']
  linarith [hrhs_eq]

/-- **Case 2b(i) threshold and sharp degree bound (Proposition 4.5(i), `\label{THM: Case2b}`(i))**:
when `v₁ = 1`, `v̄₁ = 0`, `c₁ ≤ d₁`, and `c₂ > d₂`, `T = (d₁ - c₁) / (c₂ - d₂) ≥ 0` satisfies
`0 < T ↔ c₁ < d₁`, `(ψ t).1 < (φ t).1 ↔ T < t` for `t ≥ 0`,
`(φ t).1 - (ψ t).1 ≤ (c₂ - d₂) * t * exp (λ t)` for `t > T`, and the sharp degree bound
`(c₂ - d₂) * t * exp (λ t) ≤ (d₂ - c₂) / (λ * exp 1)` holds for all `t ≥ 0` (attained at
`t = -1 / λ`, which lies in `(T, ∞)` iff `T < -1 / λ`). -/
theorem linear_case2bi_threshold_and_degree {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam : ℝ} {v vBar : ℝ × ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam < 0)
    (hv : ODE.prodMatrixCLM A v = lam • v)
    (hvbar : ODE.prodMatrixCLM A vBar - lam • vBar = v)
    (hv1 : v.1 = 1) (hvbar1 : vBar.1 = 0) {c₁ c₂ d₁ d₂ : ℝ}
    (hφ0 : φ 0 = c₁ • v + c₂ • vBar) (hψ0 : ψ 0 = d₁ • v + d₂ • vBar)
    (hc₁ : c₁ ≤ d₁) (hc₂ : d₂ < c₂) :
    let T : ℝ := (d₁ - c₁) / (c₂ - d₂)
    0 ≤ T ∧
      (0 < T ↔ c₁ < d₁) ∧
      (T = 0 ↔ c₁ = d₁) ∧
      (∀ t ≥ 0, (ψ t).1 < (φ t).1 ↔ T < t) ∧
      (∀ t > T, (φ t).1 - (ψ t).1 ≤ (c₂ - d₂) * t * Real.exp (lam * t)) ∧
      (∀ t ≥ 0, (c₂ - d₂) * t * Real.exp (lam * t) ≤ (d₂ - c₂) / (lam * Real.exp 1)) ∧
      ((c₂ - d₂) * (-1 / lam) * Real.exp (lam * (-1 / lam)) = (d₂ - c₂) / (lam * Real.exp 1)) ∧
      (T < -1 / lam →
        ∃ t > T, (c₂ - d₂) * t * Real.exp (lam * t) = (d₂ - c₂) / (lam * Real.exp 1)) ∧
      (∀ t > T, -1 / lam ≤ T →
        (c₂ - d₂) * t * Real.exp (lam * t) < (d₂ - c₂) / (lam * Real.exp 1)) := by
  intro T
  have hc₂_pos : 0 < c₂ - d₂ := sub_pos.mpr hc₂
  have hc₁_nonneg : 0 ≤ d₁ - c₁ := sub_nonneg.mpr hc₁
  have hT_nonneg : 0 ≤ T := div_nonneg hc₁_nonneg hc₂_pos.le
  have hmax_eq : (c₂ - d₂) * (-1 / (lam * Real.exp 1)) = (d₂ - c₂) / (lam * Real.exp 1) := by
    ring
  have heq_peak :
      (c₂ - d₂) * (-1 / lam) * Real.exp (lam * (-1 / lam)) = (d₂ - c₂) / (lam * Real.exp 1) := by
    have hlam_ne : lam ≠ 0 := hlam.ne
    rw [mul_div_cancel₀ (-1 : ℝ) hlam_ne, Real.exp_neg]
    field_simp [hlam_ne, (Real.exp_pos 1).ne']
    ring
  refine ⟨hT_nonneg, ?_, ?_, ?_, ?_, ?_, heq_peak, fun hlt ↦ ⟨-1 / lam, hlt, heq_peak⟩, ?_⟩
  · rw [div_pos_iff_of_pos_right hc₂_pos, sub_pos]
  · rw [div_eq_zero_iff, or_iff_left hc₂_pos.ne', sub_eq_zero, eq_comm]
  · intro t ht
    rw [← sub_pos, case2b_fst_sub_eq h.phi_sol h.psi_sol hv hvbar hφ0 hψ0 ht]
    simp only [hv1, hvbar1, mul_one, mul_zero, add_zero]
    rw [mul_pos_iff_of_pos_right (Real.exp_pos _)]
    dsimp [T]
    rw [div_lt_iff₀ hc₂_pos]
    constructor <;> intro hlt <;> linarith
  · intro t ht
    have ht0 : 0 ≤ t := hT_nonneg.trans ht.le
    rw [case2b_fst_sub_eq h.phi_sol h.psi_sol hv hvbar hφ0 hψ0 ht0]
    simp only [hv1, hvbar1, mul_one, mul_zero, add_zero]
    have hmul : (c₁ - d₁ + (c₂ - d₂) * t) * Real.exp (lam * t) ≤
        ((c₂ - d₂) * t) * Real.exp (lam * t) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    simpa [mul_assoc] using hmul
  · intro t _
    have hb := mul_le_mul_of_nonneg_left (exp_degree_bound hlam (t := t)) hc₂_pos.le
    rw [← mul_assoc] at hb
    exact hb.trans_eq hmax_eq
  · intro t ht hge
    have hne : t ≠ -1 / lam := ne_of_gt (hge.trans_lt ht)
    have hb := mul_lt_mul_of_pos_left (exp_degree_strict_bound hlam hne) hc₂_pos
    rw [← mul_assoc] at hb
    exact hb.trans_eq hmax_eq

/-- **Case 2b(i) (Proposition 4.5(i), `\label{THM: Case2b}`(i), `Day_Article.tex` L1125–1130)**:
under `(A1)–(A3)`, repeated eigenvalue `λ < 0`, and `v₁ = 1`, `v̄₁ = 0`, `ExhibitsTolerance φ ψ`
holds iff `c₁ ≤ d₁ ∧ c₂ > d₂`. -/
theorem linear_case2bi_exhibitsTolerance_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam : ℝ} {v vBar : ℝ × ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam < 0)
    (hv : ODE.prodMatrixCLM A v = lam • v)
    (hvbar : ODE.prodMatrixCLM A vBar - lam • vBar = v)
    (hv1 : v.1 = 1) (hvbar1 : vBar.1 = 0) {c₁ c₂ d₁ d₂ : ℝ}
    (hφ0 : φ 0 = c₁ • v + c₂ • vBar) (hψ0 : ψ 0 = d₁ • v + d₂ • vBar) :
    ExhibitsTolerance φ ψ ↔ c₁ ≤ d₁ ∧ c₂ > d₂ := by
  have ha3 : c₁ ≤ d₁ := by
    have h0 := h.a3
    rw [hφ0, hψ0] at h0
    simpa [hv1, hvbar1] using h0
  constructor
  · intro htol
    refine ⟨ha3, ?_⟩
    by_contra hc₂
    push Not at hc₂
    refine (notExhibitsTolerance_iff_not h.a3).mp ?_ htol
    rw [notExhibitsTolerance_iff]
    intro t ht
    rw [← sub_nonpos, case2b_fst_sub_eq h.phi_sol h.psi_sol hv hvbar hφ0 hψ0 ht]
    simp only [hv1, hvbar1, mul_one, mul_zero, add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.exp_pos _).le
  · rintro ⟨hc₁, hc₂⟩
    have hdeg := linear_case2bi_threshold_and_degree h hlam hv hvbar hv1 hvbar1 hφ0 hψ0 hc₁ hc₂
    dsimp only at hdeg
    let T : ℝ := (d₁ - c₁) / (c₂ - d₂)
    rw [exhibitsTolerance_iff]
    exact ⟨T + 1, by linarith [hdeg.1], (hdeg.2.2.2.1 (T + 1) (by linarith [hdeg.1])).mpr
      (by linarith)⟩

/-- **Case 2b(i) eventual tolerance equivalence**: under `(A1)–(A3)`, repeated eigenvalue `λ < 0`,
and `v₁ = 1`, `v̄₁ = 0`, there exists `T' > 0` such that `(ψ t).1 < (φ t).1` for all `t > T'` iff
`c₁ ≤ d₁ ∧ c₂ > d₂`. -/
theorem linear_case2bi_eventually_lt_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam : ℝ} {v vBar : ℝ × ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam < 0)
    (hv : ODE.prodMatrixCLM A v = lam • v)
    (hvbar : ODE.prodMatrixCLM A vBar - lam • vBar = v)
    (hv1 : v.1 = 1) (hvbar1 : vBar.1 = 0) {c₁ c₂ d₁ d₂ : ℝ}
    (hφ0 : φ 0 = c₁ • v + c₂ • vBar) (hψ0 : ψ 0 = d₁ • v + d₂ • vBar) :
    (∃ T' > 0, ∀ t > T', (ψ t).1 < (φ t).1) ↔ c₁ ≤ d₁ ∧ c₂ > d₂ := by
  constructor
  · rintro ⟨T', hT', hlt⟩
    refine (linear_case2bi_exhibitsTolerance_iff h hlam hv hvbar hv1 hvbar1 hφ0 hψ0).mp ?_
    rw [exhibitsTolerance_iff]
    exact ⟨T' + 1, by linarith, hlt (T' + 1) (by linarith)⟩
  · rintro ⟨hc₁, hc₂⟩
    have hdeg := linear_case2bi_threshold_and_degree h hlam hv hvbar hv1 hvbar1 hφ0 hψ0 hc₁ hc₂
    dsimp only at hdeg
    let T : ℝ := (d₁ - c₁) / (c₂ - d₂)
    refine ⟨T + 1, by linarith [hdeg.1], fun t ht ↦ ?_⟩
    exact (hdeg.2.2.2.1 t (by linarith [hdeg.1])).mpr (by linarith)

/-- **Case 2b(i) exact threshold formula**: when `c₁ ≤ d₁` and `d₂ < c₂`, for every `t ≥ 0` we
have `(ψ t).1 < (φ t).1 ↔ (d₁ - c₁) / (c₂ - d₂) < t`. -/
theorem linear_case2bi_threshold_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam : ℝ} {v vBar : ℝ × ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hlam : lam < 0)
    (hv : ODE.prodMatrixCLM A v = lam • v)
    (hvbar : ODE.prodMatrixCLM A vBar - lam • vBar = v)
    (hv1 : v.1 = 1) (hvbar1 : vBar.1 = 0) {c₁ c₂ d₁ d₂ : ℝ}
    (hφ0 : φ 0 = c₁ • v + c₂ • vBar) (hψ0 : ψ 0 = d₁ • v + d₂ • vBar)
    (hc₁ : c₁ ≤ d₁) (hc₂ : d₂ < c₂) {t : ℝ} (ht : 0 ≤ t) :
    (ψ t).1 < (φ t).1 ↔ (d₁ - c₁) / (c₂ - d₂) < t := by
  have hdeg := linear_case2bi_threshold_and_degree h hlam hv hvbar hv1 hvbar1 hφ0 hψ0 hc₁ hc₂
  dsimp only at hdeg
  exact hdeg.2.2.2.1 t ht

/-- Counterexample for the unqualified maximum claim in Proposition 4.5(i) (`\label{THM: Case2b}`):
for `A = [[-1, 1], [0, -1]]` (`λ = -1`, 1D eigenspace spanned by `v = (1, 0)`, `v̄ = (0, 1)`),
`φ(0) = (1, 2)`, and `ψ(0) = (10, 1)`, `StandingAssumptions` holds and `T = 9 ≥ 1 = -1 / λ`, so
no `t > T` attains `(d₂ - c₂) / (λ * Real.exp 1) = 1 / Real.exp 1`. -/
theorem linear_case2bi_max_not_attained_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = j then (-1 : ℝ) else if i = 0 then 1 else 0
    let v : ℝ × ℝ := (1, 0)
    let vBar : ℝ × ℝ := (0, 1)
    let φ : ℝ → ℝ × ℝ := fun t ↦ ((1 + 2 * t) * Real.exp (-t), 2 * Real.exp (-t))
    let ψ : ℝ → ℝ × ℝ := fun t ↦ ((10 + t) * Real.exp (-t), Real.exp (-t))
    StandingAssumptions (linearF A) (linearG A) φ ψ ∧
      ODE.prodMatrixCLM A v = (-1 : ℝ) • v ∧
      ODE.prodMatrixCLM A vBar - (-1 : ℝ) • vBar = v ∧
      (∀ u : ℝ × ℝ, ODE.prodMatrixCLM A u = (-1 : ℝ) • u → ∃ k : ℝ, u = k • v) ∧
      v.1 = 1 ∧ vBar.1 = 0 ∧
      φ 0 = (1 : ℝ) • v + (2 : ℝ) • vBar ∧
      ψ 0 = (10 : ℝ) • v + (1 : ℝ) • vBar ∧
      ((10 : ℝ) - 1) / (2 - 1) = 9 ∧
      (-(1 : ℝ) / (-1 : ℝ)) ≤ 9 ∧
      (∀ t > (9 : ℝ), ((2 : ℝ) - 1) * t * Real.exp (-1 * t) <
        ((1 : ℝ) - 2) / (-1 * Real.exp 1)) := by
  intro A v vBar φ ψ
  have htr : A.trace < 0 := by simp [A, Matrix.trace_fin_two]
  have hdet : 0 < A.det := by simp [A, Matrix.det_fin_two]
  have hdisc : 4 * A.det ≤ A.trace ^ 2 := by
    simp [A, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num
  have hv : ODE.prodMatrixCLM A v = (-1 : ℝ) • v := by
    ext <;> simp [A, v, ODE.prodMatrixCLM_apply]
  have hvbar : ODE.prodMatrixCLM A vBar - (-1 : ℝ) • vBar = v := by
    ext <;> simp [A, v, vBar, ODE.prodMatrixCLM_apply]
  have heig1D : ∀ u : ℝ × ℝ, ODE.prodMatrixCLM A u = (-1 : ℝ) • u → ∃ k : ℝ, u = k • v := by
    intro u hu
    have hu1 := congrArg Prod.fst hu
    simp only [A, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one,
      ODE.prodMatrixCLM_apply, Prod.smul_fst, smul_eq_mul] at hu1
    refine ⟨u.1, Prod.ext (by simp [v]) (by simp [v]; linarith)⟩
  have hφ_eq : φ = fun t ↦ ((1 : ℝ) * Real.exp (-1 * t)) • v +
      ((2 : ℝ) * t * Real.exp (-1 * t)) • v + ((2 : ℝ) * Real.exp (-1 * t)) • vBar := by
    funext t; ext <;> simp [φ, v, vBar]; ring
  have hψ_eq : ψ = fun t ↦ ((10 : ℝ) * Real.exp (-1 * t)) • v +
      ((1 : ℝ) * t * Real.exp (-1 * t)) • v + ((1 : ℝ) * Real.exp (-1 * t)) • vBar := by
    funext t; ext <;> simp [ψ, v, vBar]; ring
  have hφ_sol : IsForwardSol (linearF A) (linearG A) φ := by
    rw [hφ_eq]; exact linear_isForwardSol_genEigenComb hv hvbar 1 2
  have hψ_sol : IsForwardSol (linearF A) (linearG A) ψ := by
    rw [hψ_eq]; exact linear_isForwardSol_genEigenComb hv hvbar 10 1
  have hφ0 : φ 0 = (1 : ℝ) • v + (2 : ℝ) • vBar := by ext <;> simp [φ, v, vBar]
  have hψ0 : ψ 0 = (10 : ℝ) • v + (1 : ℝ) • vBar := by ext <;> simp [ψ, v, vBar]
  have hst := linear_standingAssumptions_of_nonneg htr hdet hdisc hφ_sol hψ_sol
    (by simp [φ]) (by simp [ψ])
    (fun t ht ↦ by rw [mem_nonnegQuad_iff]; constructor <;> positivity)
    (fun t ht ↦ by rw [mem_nonnegQuad_iff]; constructor <;> positivity)
    (by simp [φ, ψ])
  have hdeg := linear_case2bi_threshold_and_degree hst (show (-1 : ℝ) < 0 by norm_num)
    hv hvbar rfl rfl hφ0 hψ0 (by norm_num) (by norm_num)
  dsimp only at hdeg
  have hT9 : ((10 : ℝ) - 1) / (2 - 1) = 9 := by norm_num
  have hstrict : ∀ t > (9 : ℝ), ((2 : ℝ) - 1) * t * Real.exp (-1 * t) <
      ((1 : ℝ) - 2) / (-1 * Real.exp 1) := fun t ht ↦
    hdeg.2.2.2.2.2.2.2.2 t (by linarith [hT9]) (by linarith [hT9])
  exact ⟨hst, hv, hvbar, heig1D, rfl, rfl, hφ0, hψ0, hT9, by norm_num, hstrict⟩

/-- **Case 2b(ii) true branch (Proposition 4.5(ii) when `v₁ = 0`)**:
when `v₁ = 0` (which automatically forces `v̄₁ ≠ 0` by
`genEigenvector_fst_ne_zero_of_fst_eq_zero`), `NotExhibitsTolerance φ ψ` holds. -/
theorem linear_case2bii_notExhibitsTolerance_of_fst_eq_zero {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam : ℝ} {v vBar : ℝ × ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hv0 : v ≠ 0)
    (hv : ODE.prodMatrixCLM A v = lam • v)
    (hvbar : ODE.prodMatrixCLM A vBar - lam • vBar = v)
    (hv1 : v.1 = 0) :
    NotExhibitsTolerance φ ψ := by
  obtain ⟨⟨c₁, c₂⟩, hφ0, _⟩ := genEigenvectors_existsUnique_expansion hv0 hv hvbar (φ 0)
  obtain ⟨⟨d₁, d₂⟩, hψ0, _⟩ := genEigenvectors_existsUnique_expansion hv0 hv hvbar (ψ 0)
  have ha0 : (c₁ - d₁) * v.1 + (c₂ - d₂) * vBar.1 ≤ 0 := by
    have h0 := h.a3
    rw [hφ0, hψ0] at h0
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h0
    linarith
  rw [notExhibitsTolerance_iff]
  intro t ht
  rw [← sub_nonpos, case2b_fst_sub_eq h.phi_sol h.psi_sol hv hvbar hφ0 hψ0 ht]
  simp only [hv1, mul_zero, zero_mul, zero_add, add_zero]
  have ha0' : (c₂ - d₂) * vBar.1 ≤ 0 := by simpa [hv1] using ha0
  exact mul_nonpos_of_nonpos_of_nonneg ha0' (Real.exp_pos _).le

/-- **Case 2b(ii) sharp characterization (for arbitrary `v`, including `v₁ ≠ 0` and `v̄₁ ≠ 0`)**:
`ExhibitsTolerance φ ψ ↔ 0 < (c₂ - d₂) * v₁` (when `v₁ = 0`, the right-hand side is `False`,
matching `linear_case2bii_notExhibitsTolerance_of_fst_eq_zero`). -/
theorem linear_case2bii_exhibitsTolerance_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    {lam : ℝ} {v vBar : ℝ × ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions (linearF A) (linearG A) φ ψ)
    (hv : ODE.prodMatrixCLM A v = lam • v)
    (hvbar : ODE.prodMatrixCLM A vBar - lam • vBar = v)
    {c₁ c₂ d₁ d₂ : ℝ}
    (hφ0 : φ 0 = c₁ • v + c₂ • vBar) (hψ0 : ψ 0 = d₁ • v + d₂ • vBar) :
    ExhibitsTolerance φ ψ ↔ 0 < (c₂ - d₂) * v.1 := by
  have ha0 : (c₁ - d₁) * v.1 + (c₂ - d₂) * vBar.1 ≤ 0 := by
    have h0 := h.a3
    rw [hφ0, hψ0] at h0
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h0
    linarith
  let a₀ : ℝ := (c₁ - d₁) * v.1 + (c₂ - d₂) * vBar.1
  let a₁ : ℝ := (c₂ - d₂) * v.1
  constructor
  · intro htol
    by_contra ha1
    push Not at ha1
    refine (notExhibitsTolerance_iff_not h.a3).mp ?_ htol
    rw [notExhibitsTolerance_iff]
    intro t ht
    rw [← sub_nonpos, case2b_fst_sub_eq h.phi_sol h.psi_sol hv hvbar hφ0 hψ0 ht]
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.exp_pos _).le
  · intro ha1
    let t : ℝ := (-a₀) / a₁ + 1
    have ht_pos : 0 < t := by
      have hdiv : 0 ≤ (-a₀) / a₁ := div_nonneg (neg_nonneg.mpr ha0) ha1.le
      linarith
    rw [exhibitsTolerance_iff]
    refine ⟨t, ht_pos, ?_⟩
    rw [← sub_pos, case2b_fst_sub_eq h.phi_sol h.psi_sol hv hvbar hφ0 hψ0 ht_pos.le]
    have hlin : 0 < a₀ + a₁ * t := by
      dsimp [t]
      rw [mul_add, mul_div_cancel₀ (-a₀) ha1.ne']
      linarith
    exact mul_pos hlin (Real.exp_pos _)

/-- Counterexample disproving literal Proposition 4.5(ii) (`\label{THM: Case2b}`(ii)):
for `A = [[0, -1], [1, -2]]` (`λ = -1`, 1D eigenspace spanned by `v = (1, 1)` and generalized
eigenvector `v̄ = (1, 0)` with `v̄₁ = 1 ≠ 0`), `φ(0) = (3, 1)`, and `ψ(0) = (4, 3)`,
`StandingAssumptions` holds and `ExhibitsTolerance φ ψ` holds (at `t = 2`). -/
theorem linear_case2bii_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (0 : ℝ) else -1) else (if j = 0 then 1 else -2)
    let v : ℝ × ℝ := (1, 1)
    let vBar : ℝ × ℝ := (1, 0)
    let φ : ℝ → ℝ × ℝ := fun t ↦
      ((3 + 2 * t) * Real.exp (-t), (1 + 2 * t) * Real.exp (-t))
    let ψ : ℝ → ℝ × ℝ := fun t ↦
      ((4 + t) * Real.exp (-t), (3 + t) * Real.exp (-t))
    StandingAssumptions (linearF A) (linearG A) φ ψ ∧
      ODE.prodMatrixCLM A v = (-1 : ℝ) • v ∧
      ODE.prodMatrixCLM A vBar - (-1 : ℝ) • vBar = v ∧
      (∀ u : ℝ × ℝ, ODE.prodMatrixCLM A u = (-1 : ℝ) • u → ∃ k : ℝ, u = k • v) ∧
      vBar.1 = 1 ∧ vBar.1 ≠ 0 ∧
      ExhibitsTolerance φ ψ := by
  intro A v vBar φ ψ
  have htr : A.trace < 0 := by simp [A, Matrix.trace_fin_two]
  have hdet : 0 < A.det := by simp [A, Matrix.det_fin_two]
  have hdisc : 4 * A.det ≤ A.trace ^ 2 := by
    simp [A, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num
  have hv : ODE.prodMatrixCLM A v = (-1 : ℝ) • v := by
    ext
    · simp [A, v, ODE.prodMatrixCLM_apply]
    · simp [A, v, ODE.prodMatrixCLM_apply]; norm_num
  have hvbar : ODE.prodMatrixCLM A vBar - (-1 : ℝ) • vBar = v := by
    ext <;> simp [A, v, vBar, ODE.prodMatrixCLM_apply]
  have heig1D : ∀ u : ℝ × ℝ, ODE.prodMatrixCLM A u = (-1 : ℝ) • u → ∃ k : ℝ, u = k • v := by
    intro u hu
    have hu1 := congrArg Prod.fst hu
    simp only [A, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
      ODE.prodMatrixCLM_apply, Prod.smul_fst, smul_eq_mul, zero_mul, zero_add] at hu1
    refine ⟨u.1, Prod.ext (by simp [v]) (by simp [v]; linarith)⟩
  have hφ_eq : φ = fun t ↦ ((1 : ℝ) * Real.exp (-1 * t)) • v +
      ((2 : ℝ) * t * Real.exp (-1 * t)) • v + ((2 : ℝ) * Real.exp (-1 * t)) • vBar := by
    funext t; ext <;> simp [φ, v, vBar] <;> ring
  have hψ_eq : ψ = fun t ↦ ((3 : ℝ) * Real.exp (-1 * t)) • v +
      ((1 : ℝ) * t * Real.exp (-1 * t)) • v + ((1 : ℝ) * Real.exp (-1 * t)) • vBar := by
    funext t; ext <;> simp [ψ, v, vBar] <;> ring
  have hφ_sol : IsForwardSol (linearF A) (linearG A) φ := by
    rw [hφ_eq]; exact linear_isForwardSol_genEigenComb hv hvbar 1 2
  have hψ_sol : IsForwardSol (linearF A) (linearG A) ψ := by
    rw [hψ_eq]; exact linear_isForwardSol_genEigenComb hv hvbar 3 1
  have hst := linear_standingAssumptions_of_nonneg htr hdet hdisc hφ_sol hψ_sol
    (by simp [φ]) (by simp [ψ])
    (fun t ht ↦ by rw [mem_nonnegQuad_iff]; constructor <;> positivity)
    (fun t ht ↦ by rw [mem_nonnegQuad_iff]; constructor <;> positivity)
    (by simp [φ, ψ]; norm_num)
  have htol : ExhibitsTolerance φ ψ := by
    rw [exhibitsTolerance_iff]
    refine ⟨2, by norm_num, ?_⟩
    dsimp [φ, ψ]
    have hexp : 0 < Real.exp (-2 : ℝ) := Real.exp_pos _
    linarith
  exact ⟨hst, hv, hvbar, heig1D, rfl, one_ne_zero, htol⟩

end Case2

end Papers.arxiv_0804_0248
