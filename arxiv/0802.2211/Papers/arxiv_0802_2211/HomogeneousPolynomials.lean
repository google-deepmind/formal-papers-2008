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

public import PaperLib.Algebra.Group.SymmetricMultilinear
public import Papers.arxiv_0802_2211.KleinGordonHamiltonian

import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Normal-Form Predicate, Homogeneous Polynomial Hamiltonians, and Banach Polarization

This module formalizes the algebraic and functional-analytic normal-form preliminaries from
Section 3.1–3.2 of Bambusi, Carati, and Penati (`arXiv:0802.2211v1`), under standard Lean axioms:

1. **Normal-form predicate** (`IsInNormalForm`): Poisson commutation `{H₀₀, Z} = 0` with the
   unperturbed harmonic Hamiltonian `H₀₀`, together with linearity properties.
2. **Homogeneous polynomial vector fields and Hamiltonians** (`homogPolyNorm`, `hamVecNorm`,
   `IsHomogHamClass`, `HomogHamSpace`): unit-sphere operator norm on `PhaseSpace N s σ`,
   smoothness, unique symmetric multilinear representations, best-constant norm characterization,
   and the Banach space `HomogHamSpace N s σ r` of homogeneous polynomial Hamiltonians.
3. **Banach's Hilbert polarization inequality and Poisson bracket estimate**
   (`norm_symmMultilinear_le_homogPolyNorm`, `hamiltonianVectorField_poissonBracket_eq`,
   `IsHomogHamClass.poissonBracket`, `hamVecNorm_poissonBracket_le`): constant-`1` multilinear
   polarization on the real Hilbert space `PhaseSpace N s σ` and the vector-field norm estimate for
   `{f, g}`, together with linear symplectomorphism pullback formulas.

## Main declarations

* `Papers.«arxiv-0802.2211».IsInNormalForm`, `homogPolyNorm`, `hamVecNorm`, `IsHomogHamClass`,
  `HomogHamSpace`: normal-form predicate, homogeneous polynomial norms, polynomial Hamiltonian
  classes `H^r_{s,σ}`, and their normed Banach space structure.
* `Papers.«arxiv-0802.2211».norm_symmMultilinear_le_homogPolyNorm`,
  `opNorm_symmMultilinear_eq_homogPolyNorm`, `hamiltonianVectorField_poissonBracket_eq`,
  `IsHomogHamClass.poissonBracket`, `hamVecNorm_poissonBracket_le`: Banach's Hilbert polarization
  theorem and Poisson bracket vector-field estimate.
* `Papers.«arxiv-0802.2211».hamiltonianVectorField_comp_linearSymplectomorphism`,
  `poissonBracket_comp_linearSymplectomorphism`: pullback identities for exact linear
  symplectomorphisms.

## Source correspondence

* Normal-form definition `\label{def.nor.for}` / `(3.8)` in Section 3.1.
* Homogeneous polynomial norm `\label{poly}` / `(3.15)` and Hamiltonian class `\label{p.d.2}` in
  Section 3.2.
* Poisson bracket vector-field commutator `(3.17)`–`(3.18)`, Banach polarization `(3.20)`
  `\label{p.c.4}`, and Poisson bracket estimate `\label{p.c.1}` / `(3.16)` in Section 3.2.
-/

public section

namespace Papers.arxiv_0802_2211

open Set Filter Topology
open scoped RealInnerProductSpace

/-! ### 1. Normal-Form Predicate -/

section NormalForm
variable {N : ℕ} {s σ : ℝ}

/-- A function `Z : PhaseSpace N s σ → ℝ` is in normal form if `{H₀₀, Z}(z) = 0` for all `z`. -/
def IsInNormalForm (Z : PhaseSpace N s σ → ℝ) : Prop :=
  ∀ z : PhaseSpace N s σ, (phaseSymplecticForm N s σ).poissonBracket hamH00 Z z = 0

lemma isInNormalForm_def (Z : PhaseSpace N s σ → ℝ) : IsInNormalForm Z =
    ∀ z : PhaseSpace N s σ, (phaseSymplecticForm N s σ).poissonBracket hamH00 Z z = 0 := by rfl

@[simp] lemma isInNormalForm_zero : IsInNormalForm (0 : PhaseSpace N s σ → ℝ) :=
  fun z ↦ (phaseSymplecticForm N s σ).poissonBracket_const_right hamH00 0 z

lemma isInNormalForm_const (c : ℝ) : IsInNormalForm (fun _ : PhaseSpace N s σ ↦ c) :=
  fun z ↦ (phaseSymplecticForm N s σ).poissonBracket_const_right hamH00 c z

lemma IsInNormalForm.neg {Z : PhaseSpace N s σ → ℝ} (hZ : IsInNormalForm Z) :
    IsInNormalForm (-Z) := fun z ↦ by
  rw [(phaseSymplecticForm N s σ).poissonBracket_neg_right, hZ z, neg_zero]

lemma IsInNormalForm.const_mul {Z : PhaseSpace N s σ → ℝ} (hZ : IsInNormalForm Z) (c : ℝ) :
    IsInNormalForm (fun z ↦ c * Z z) := fun z ↦ by
  rw [(phaseSymplecticForm N s σ).poissonBracket_const_mul_right, hZ z, mul_zero]

lemma IsInNormalForm.smul {Z : PhaseSpace N s σ → ℝ} (hZ : IsInNormalForm Z) (c : ℝ) :
    IsInNormalForm (c • Z) := hZ.const_mul c

lemma IsInNormalForm.add {Z₁ Z₂ : PhaseSpace N s σ → ℝ}
    (h₁ : Differentiable ℝ Z₁) (h₂ : Differentiable ℝ Z₂)
    (hZ₁ : IsInNormalForm Z₁) (hZ₂ : IsInNormalForm Z₂) : IsInNormalForm (Z₁ + Z₂) := fun z ↦ by
  have hd := ((h₁ z).hasFDerivAt.add (h₂ z).hasFDerivAt).fderiv
  rw [(phaseSymplecticForm N s σ).poissonBracket_eq_neg_fderiv, hd, add_apply, neg_add,
    ← (phaseSymplecticForm N s σ).poissonBracket_eq_neg_fderiv,
    ← (phaseSymplecticForm N s σ).poissonBracket_eq_neg_fderiv, hZ₁ z, hZ₂ z, add_zero]

lemma IsInNormalForm.sub {Z₁ Z₂ : PhaseSpace N s σ → ℝ}
    (h₁ : Differentiable ℝ Z₁) (h₂ : Differentiable ℝ Z₂)
    (hZ₁ : IsInNormalForm Z₁) (hZ₂ : IsInNormalForm Z₂) : IsInNormalForm (Z₁ - Z₂) := fun z ↦ by
  rw [(phaseSymplecticForm N s σ).poissonBracket_sub_right hamH00 (h₁ z) (h₂ z),
    hZ₁ z, hZ₂ z, sub_zero]

end NormalForm

/-! ### 2. Homogeneous Polynomial Vector Fields, Norms, and Class `H^r_{s,σ}` -/

section HomogeneousPolynomials

/-- `PhaseSpace N s σ` is nontrivial for every `N, s, σ`. -/
instance instNontrivialPhaseSpace (N : ℕ) (s σ : ℝ) : Nontrivial (PhaseSpace N s σ) := by
  refine ⟨0, ⟨⟨fun _ ↦ 1⟩, 0⟩, fun h ↦ ?_⟩
  have hc := congrArg (fun z : PhaseSpace N s σ ↦ z.1.coeff ⟨0, by omega⟩) h
  simp at hc

/-- The unit sphere in `PhaseSpace N s σ` is compact for every `N, s, σ`. -/
theorem isCompact_phaseSphere (N : ℕ) (s σ : ℝ) :
    IsCompact (Metric.sphere (0 : PhaseSpace N s σ) 1) := by
  have : ProperSpace (PhaseSpace N s σ) := FiniteDimensional.proper ℝ (PhaseSpace N s σ)
  exact isCompact_sphere (0 : PhaseSpace N s σ) 1

/-- The unit sphere in `PhaseSpace N s σ` is nonempty for every `N, s, σ`. -/
theorem nonempty_phaseSphere (N : ℕ) (s σ : ℝ) :
    (Metric.sphere (0 : PhaseSpace N s σ) 1).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : PhaseSpace N s σ)
  refine ⟨‖v‖⁻¹ • v, ?_⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Unit-sphere homogeneous polynomial norm `‖F‖_{s,σ} = sup_{‖z‖ = 1} ‖F(z)‖` from `(3.15)`. -/
noncomputable def homogPolyNorm {N : ℕ} {s σ : ℝ}
    (F : PhaseSpace N s σ → PhaseSpace N s σ) : ℝ :=
  sSup ((fun z ↦ ‖F z‖) '' Metric.sphere (0 : PhaseSpace N s σ) 1)

lemma homogPolyNorm_def {N : ℕ} {s σ : ℝ} (F : PhaseSpace N s σ → PhaseSpace N s σ) :
    homogPolyNorm F = sSup ((fun z ↦ ‖F z‖) '' Metric.sphere (0 : PhaseSpace N s σ) 1) := by rfl

/-- `homogPolyNorm F` is nonnegative for every map `F`. -/
theorem homogPolyNorm_nonneg {N : ℕ} {s σ : ℝ} (F : PhaseSpace N s σ → PhaseSpace N s σ) :
    0 ≤ homogPolyNorm F := by
  rw [homogPolyNorm_def]
  by_cases hbdd : BddAbove ((fun z ↦ ‖F z‖) '' Metric.sphere (0 : PhaseSpace N s σ) 1)
  · obtain ⟨z₀, hz₀⟩ := nonempty_phaseSphere N s σ
    exact (norm_nonneg (F z₀)).trans (le_csSup hbdd ⟨z₀, hz₀, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

private lemma bddAbove_norm_image_sphere {N : ℕ} {s σ : ℝ}
    {F : PhaseSpace N s σ → PhaseSpace N s σ} (hF : Continuous F) :
    BddAbove ((fun z ↦ ‖F z‖) '' Metric.sphere (0 : PhaseSpace N s σ) 1) :=
  ((isCompact_phaseSphere N s σ).image hF.norm).bddAbove

/-- On the unit sphere, `‖F z‖ ≤ homogPolyNorm F` for continuous `F`. -/
theorem norm_le_homogPolyNorm_of_mem_sphere {N : ℕ} {s σ : ℝ}
    {F : PhaseSpace N s σ → PhaseSpace N s σ} (hF : Continuous F)
    {z : PhaseSpace N s σ} (hz : z ∈ Metric.sphere (0 : PhaseSpace N s σ) 1) :
    ‖F z‖ ≤ homogPolyNorm F := le_csSup (bddAbove_norm_image_sphere hF) ⟨z, hz, rfl⟩

/-- Homogeneous polynomial bound `‖F z‖ ≤ homogPolyNorm F * ‖z‖ ^ d` for `d ≥ 1`. -/
theorem norm_le_homogPolyNorm_mul_pow {N : ℕ} {s σ : ℝ}
    {F : PhaseSpace N s σ → PhaseSpace N s σ} (hF : Continuous F) {d : ℕ} (hd : 1 ≤ d)
    (hhom : ∀ (c : ℝ) (z : PhaseSpace N s σ), F (c • z) = c ^ d • F z) (z : PhaseSpace N s σ) :
    ‖F z‖ ≤ homogPolyNorm F * ‖z‖ ^ d := by
  by_cases hz : z = 0
  · subst hz
    have h0 : F 0 = 0 := by simpa [zero_pow (by omega : d ≠ 0)] using hhom 0 0
    simp [h0, zero_pow (by omega : d ≠ 0)]
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    let u : PhaseSpace N s σ := ‖z‖⁻¹ • z
    have hu : u ∈ Metric.sphere (0 : PhaseSpace N s σ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hn]
    calc ‖F z‖ = ‖F (‖z‖ • u)‖ := by simp [u, smul_smul, mul_inv_cancel₀ hn]
      _ = ‖z‖ ^ d * ‖F u‖ := by
        rw [hhom, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg z) d)]
      _ ≤ homogPolyNorm F * ‖z‖ ^ d := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_le_homogPolyNorm_of_mem_sphere hF hu)
          (pow_nonneg (norm_nonneg z) d)

/-- Best-constant characterization of `homogPolyNorm F` for `d`-homogeneous continuous maps. -/
theorem homogPolyNorm_le_iff {N : ℕ} {s σ : ℝ}
    {F : PhaseSpace N s σ → PhaseSpace N s σ} (hF : Continuous F) {d : ℕ} (hd : 1 ≤ d)
    (hhom : ∀ (c : ℝ) (z : PhaseSpace N s σ), F (c • z) = c ^ d • F z) (C : ℝ) :
    homogPolyNorm F ≤ C ↔ ∀ z : PhaseSpace N s σ, ‖F z‖ ≤ C * ‖z‖ ^ d := by
  refine ⟨fun hC z ↦ (norm_le_homogPolyNorm_mul_pow hF hd hhom z).trans
    (mul_le_mul_of_nonneg_right hC (pow_nonneg (norm_nonneg z) d)), fun hC ↦ ?_⟩
  rw [homogPolyNorm_def]
  refine csSup_le ((nonempty_phaseSphere N s σ).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_sphere_zero_iff_norm] at hz
  simpa [hz] using hC z

/-- Norm `‖X_f‖_{s,σ}` of the Hamiltonian vector field of `f` on `PhaseSpace N s σ`. -/
noncomputable def hamVecNorm (N : ℕ) (s σ : ℝ) (f : PhaseSpace N s σ → ℝ) : ℝ :=
  homogPolyNorm ((phaseSymplecticForm N s σ).hamiltonianVectorField f)

lemma hamVecNorm_def (N : ℕ) (s σ : ℝ) (f : PhaseSpace N s σ → ℝ) :
    hamVecNorm N s σ f = homogPolyNorm ((phaseSymplecticForm N s σ).hamiltonianVectorField f) := by
  rfl

theorem hamVecNorm_nonneg (N : ℕ) (s σ : ℝ) (f : PhaseSpace N s σ → ℝ) :
    0 ≤ hamVecNorm N s σ f := homogPolyNorm_nonneg _

private noncomputable def multilinearToContinuous {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ∀ {d : ℕ} (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin d ↦ V) W),
      { CM : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ V) W // CM.toMultilinearMap = M }
  | 0, M => ⟨ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 ↦ V) (M 0), by
      ext v; simp [Subsingleton.elim v 0]⟩
  | d + 1, M =>
    let M' := M.curryLeft
    let L : V →ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ V) W :=
      { toFun := fun x ↦ (multilinearToContinuous (M' x)).1
        map_add' := fun x y ↦ by
          ext v
          have hx := DFunLike.congr_fun (multilinearToContinuous (M' x)).2 v
          have hy := DFunLike.congr_fun (multilinearToContinuous (M' y)).2 v
          have hxy := DFunLike.congr_fun (multilinearToContinuous (M' (x + y))).2 v
          simp only [ContinuousMultilinearMap.coe_coe] at hx hy hxy
          simp [hxy, hx, hy, map_add]
        map_smul' := fun c x ↦ by
          ext v
          have hcx := DFunLike.congr_fun (multilinearToContinuous (M' (c • x))).2 v
          have hx := DFunLike.congr_fun (multilinearToContinuous (M' x)).2 v
          simp only [ContinuousMultilinearMap.coe_coe] at hcx hx
          simp [hcx, hx, map_smul] }
    ⟨L.toContinuousLinearMap.uncurryLeft, by
      ext v
      have hv := DFunLike.congr_fun (multilinearToContinuous (M' (v 0))).2 (Fin.tail v)
      simp only [ContinuousMultilinearMap.coe_coe] at hv
      change (multilinearToContinuous (M' (v 0))).1 (Fin.tail v) = M v
      rw [hv]
      simp [M']⟩

/-- Homogeneous polynomial Hamiltonian class `H^r_{s,σ}` (total degree `r + 2`) on
`PhaseSpace N s σ`, represented by a symmetric continuous `(r + 2)`-multilinear form. -/
def IsHomogHamClass (N : ℕ) (s σ : ℝ) (r : ℕ) (f : PhaseSpace N s σ → ℝ) : Prop :=
  ∃ S : ContinuousMultilinearMap ℝ (fun _ : Fin (r + 2) ↦ PhaseSpace N s σ) ℝ,
    S.toMultilinearMap.IsSymmetric ∧ ∀ z, f z = S (fun _ ↦ z)

lemma isHomogHamClass_def (N : ℕ) (s σ : ℝ) (r : ℕ) (f : PhaseSpace N s σ → ℝ) :
    IsHomogHamClass N s σ r f =
      ∃ S : ContinuousMultilinearMap ℝ (fun _ : Fin (r + 2) ↦ PhaseSpace N s σ) ℝ,
        S.toMultilinearMap.IsSymmetric ∧ ∀ z, f z = S (fun _ ↦ z) := by rfl

/-- Symmetrization turns any `(r + 2)`-multilinear diagonal representation into
`IsHomogHamClass`. -/
theorem IsHomogHamClass.of_multilinear {N : ℕ} {s σ : ℝ} {r : ℕ} {f : PhaseSpace N s σ → ℝ}
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (r + 2) ↦ PhaseSpace N s σ) ℝ)
    (hf : ∀ z, f z = M (fun _ ↦ z)) : IsHomogHamClass N s σ r f := by
  let S₀ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (r + 2) ↦ PhaseSpace N s σ) ℝ :=
    ((Fintype.card (Equiv.Perm (Fin (r + 2))) : ℝ)⁻¹) •
      ∑ π : Equiv.Perm (Fin (r + 2)), M.domDomCongr π
  have hsymm : S₀.IsSymmetric := by
    rw [MultilinearMap.isSymmetric_iff]; intro τ v
    simp only [S₀, smul_apply, sum_apply, MultilinearMap.domDomCongr_apply, smul_eq_mul]
    exact congrArg _ (Equiv.sum_comp (Equiv.mulLeft τ) (fun π ↦ M (v ∘ π)))
  obtain ⟨S, hS⟩ := multilinearToContinuous S₀
  refine ⟨S, hS.symm ▸ hsymm, fun z ↦ ?_⟩
  have hval := DFunLike.congr_fun hS (fun _ ↦ z)
  simp only [ContinuousMultilinearMap.coe_coe, S₀, smul_apply, sum_apply,
    MultilinearMap.domDomCongr_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, smul_eq_mul] at hval
  rw [hf z, hval, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Any continuous `(r + 2)`-multilinear diagonal representation yields `IsHomogHamClass`. -/
theorem IsHomogHamClass.of_continuousMultilinear {N : ℕ} {s σ : ℝ} {r : ℕ}
    {f : PhaseSpace N s σ → ℝ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin (r + 2) ↦ PhaseSpace N s σ) ℝ)
    (hf : ∀ z, f z = M (fun _ ↦ z)) : IsHomogHamClass N s σ r f :=
  IsHomogHamClass.of_multilinear M.toMultilinearMap hf

private noncomputable def diagCLM (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (d : ℕ) :
    V →L[ℝ] (Fin d → V) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ V

/-- Evaluation on the diagonal `z ↦ M (fun _ ↦ z)` of a continuous multilinear map is `C^∞`. -/
theorem contDiff_multilinear_diag {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {d : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ V) W) :
    ContDiff ℝ ⊤ (fun z ↦ M (fun _ ↦ z)) := M.contDiff.comp (diagCLM V d).contDiff

/-- Fréchet derivative of the diagonal `z ↦ M (fun _ ↦ z)` of a symmetric `(d + 1)`-multilinear
map: `D(z ↦ M(z, ..., z))(z)(w) = (d + 1) M(w, z, ..., z)`. -/
theorem hasFDerivAt_symmMultilinear_diag {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {d : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin (d + 1) ↦ V) W)
    (hM : M.toMultilinearMap.IsSymmetric) (z : V) :
    HasFDerivAt (fun y ↦ M (fun _ ↦ y))
      (((d + 1 : ℕ) : ℝ) •
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin d ↦ V) W (fun _ ↦ z)).comp
          M.curryLeft)) z := by
  have hd := (M.hasFDerivAt (diagCLM V (d + 1) z)).comp z (diagCLM V (d + 1)).hasFDerivAt
  refine hd.congr_fderiv ?_; ext w
  simp only [ContinuousLinearMap.comp_apply, diagCLM, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.coe_id', id_eq, ContinuousMultilinearMap.linearDeriv_apply, smul_apply,
    ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.curryLeft_apply]
  have hterm : ∀ i : Fin (d + 1),
      M (Function.update (fun _ : Fin (d + 1) ↦ z) i w) = M (Fin.cons w (fun _ : Fin d ↦ z)) := by
    intro i
    have hupd : Function.update (fun _ : Fin (d + 1) ↦ z) i w =
        Fin.cons w (fun _ : Fin d ↦ z) ∘ Equiv.swap (0 : Fin (d + 1)) i := by
      ext j; simp only [Function.comp_apply]
      by_cases hji : j = i
      · subst hji; simp
      · have hne0 : Equiv.swap (0 : Fin (d + 1)) i j ≠ 0 := fun h0 ↦ hji <| by
          simpa using congrArg (Equiv.swap (0 : Fin (d + 1)) i) h0
        rw [Function.update_of_ne hji]
        rcases Fin.exists_succ_eq.mpr hne0 with ⟨k, hk⟩; rw [← hk, Fin.cons_succ]
    rw [hupd]; exact hM.apply_comp (Equiv.swap (0 : Fin (d + 1)) i) _
  simp [hterm, ← Nat.cast_smul_eq_nsmul ℝ]

/-- Every Hamiltonian in `IsHomogHamClass N s σ r` has a unique symmetric `(r + 2)`-multilinear
scalar form. -/
theorem IsHomogHamClass.existsUnique_symmForm {N : ℕ} {s σ : ℝ} {r : ℕ}
    {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ r f) :
    ∃! S : ContinuousMultilinearMap ℝ (fun _ : Fin (r + 2) ↦ PhaseSpace N s σ) ℝ,
      S.toMultilinearMap.IsSymmetric ∧ ∀ z, f z = S (fun _ ↦ z) := by
  obtain ⟨S, hSsymm, hSf⟩ := hf
  refine ⟨S, ⟨hSsymm, hSf⟩, fun S' ⟨hS'symm, hS'f⟩ ↦ ?_⟩
  have hdiag : S'.toMultilinearMap.evalDiag = S.toMultilinearMap.evalDiag := by
    ext z; simp [MultilinearMap.evalDiag_apply, ← hSf z, ← hS'f z]
  ext v; exact DFunLike.congr_fun (hS'symm.eq_of_evalDiag_eq hSsymm hdiag) v

/-- Every Hamiltonian in `IsHomogHamClass N s σ r` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem IsHomogHamClass.contDiff {N : ℕ} {s σ : ℝ} {r : ℕ} {f : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ r f) : ContDiff ℝ ⊤ f := by
  obtain ⟨S, -, hSf⟩ := hf
  rw [show f = fun z ↦ S (fun _ ↦ z) from funext hSf]; exact contDiff_multilinear_diag S

theorem IsHomogHamClass.differentiable {N : ℕ} {s σ : ℝ} {r : ℕ} {f : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ r f) : Differentiable ℝ f :=
  hf.contDiff.differentiable (by simp)

theorem IsHomogHamClass.apply_zero {N : ℕ} {s σ : ℝ} {r : ℕ} {f : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ r f) : f 0 = 0 := by
  obtain ⟨S, -, hSf⟩ := hf; rw [hSf 0]; exact S.map_coord_zero (0 : Fin (r + 2)) rfl

theorem IsHomogHamClass.map_smul {N : ℕ} {s σ : ℝ} {r : ℕ} {f : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ r f) (c : ℝ) (z : PhaseSpace N s σ) :
    f (c • z) = c ^ (r + 2) * f z := by
  obtain ⟨S, -, hSf⟩ := hf; rw [hSf (c • z), hSf z]
  simpa [smul_eq_mul] using S.toMultilinearMap.evalDiag_smul_arg_fin c z

theorem IsHomogHamClass.map_neg {N : ℕ} {s σ : ℝ} {r : ℕ} {f : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ r f) (z : PhaseSpace N s σ) :
    f (-z) = (-1 : ℝ) ^ (r + 2) * f z := by simpa using hf.map_smul (-1) z

/-- Every Hamiltonian `f` in `IsHomogHamClass N s σ r` has a unique symmetric `(r + 1)`-multilinear
Hamiltonian vector field representation `X_f(z) = M(z, ..., z)`. -/
theorem IsHomogHamClass.existsUnique_symmVecField {N : ℕ} {s σ : ℝ} {r : ℕ}
    {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ r f) :
    ∃! M : ContinuousMultilinearMap ℝ (fun _ : Fin (r + 1) ↦ PhaseSpace N s σ) (PhaseSpace N s σ),
      M.toMultilinearMap.IsSymmetric ∧
        ∀ z, (phaseSymplecticForm N s σ).hamiltonianVectorField f z = M (fun _ ↦ z) := by
  obtain ⟨S, hSsymm, hSf⟩ := hf; let ω := phaseSymplecticForm N s σ
  let linFn : (Fin (r + 1) → PhaseSpace N s σ) → PhaseSpace N s σ →L[ℝ] ℝ :=
    fun v ↦ ((r + 1 + 1 : ℕ) : ℝ) •
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (r + 1) ↦ PhaseSpace N s σ) ℝ v).comp
        S.curryLeft)
  let rawFn := fun v ↦ ω.hamiltonianVectorField (fun y ↦ linFn v y) 0
  have hraw : ∀ v w, ω (rawFn v) w =
      ((r + 1 + 1 : ℕ) : ℝ) * S (@Fin.cons (r + 1) (fun _ ↦ PhaseSpace N s σ) w v) := fun v w ↦ by
    rw [ω.apply_hamiltonianVectorField, (linFn v).fderiv]; simp [linFn]
  have hsep : ∀ u₁ u₂ : PhaseSpace N s σ, (∀ w, ω u₁ w = ω u₂ w) → u₁ = u₂ := fun u₁ u₂ h ↦ by
    refine sub_eq_zero.mp (((LinearMap.IsAlt.isRefl ω.isAlt).nondegenerate_iff_separatingLeft.mp
      ω.nondegenerate) (u₁ - u₂) fun w ↦ ?_)
    rw [map_sub, LinearMap.sub_apply]; exact sub_eq_zero.mpr (h w)
  have hcons_upd : ∀ [DecidableEq (Fin (r + 1))]
      (w : PhaseSpace N s σ) (v : Fin (r + 1) → PhaseSpace N s σ)
      (i : Fin (r + 1)) (x : PhaseSpace N s σ),
      @Fin.cons (r + 1) (fun _ ↦ PhaseSpace N s σ) w (Function.update v i x) =
        Function.update (@Fin.cons (r + 1) (fun _ ↦ PhaseSpace N s σ) w v) i.succ x := by
    intro _ w v i x; funext j; cases j using Fin.cases with
    | zero => rw [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.cons_zero]
    | succ k => simp [Function.update_apply]
  let M₀ : MultilinearMap (RingHom.id ℝ)
      (fun _ : Fin (r + 1) ↦ PhaseSpace N s σ) (PhaseSpace N s σ) :=
    { toFun := rawFn
      map_update_add' := fun v i a b ↦ hsep _ _ fun w ↦ by
        have hadd : ω (rawFn (Function.update v i a) + rawFn (Function.update v i b)) w =
            ω (rawFn (Function.update v i a)) w + ω (rawFn (Function.update v i b)) w := by
          change ω.toBilinForm _ w = _; rw [map_add, LinearMap.add_apply]
        rw [hadd, hraw, hraw, hraw, hcons_upd, hcons_upd, hcons_upd, S.map_update_add, mul_add]
      map_update_smul' := fun v i c a ↦ hsep _ _ fun w ↦ by
        have hsm : ω (c • rawFn (Function.update v i a)) w =
            c * ω (rawFn (Function.update v i a)) w := by
          change ω.toBilinForm _ w = _; rw [_root_.map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [RingHom.id_apply, hsm, hraw, hraw, hcons_upd, hcons_upd, S.map_update_smul,
          smul_eq_mul, mul_left_comm] }
  have hMsymm : M₀.IsSymmetric := by
    rw [MultilinearMap.isSymmetric_iff]; intro τ v; refine hsep _ _ fun w ↦ ?_
    change ω (rawFn (v ∘ τ)) w = ω (rawFn v) w; rw [hraw, hraw]; congr 1
    let τ' : Equiv.Perm (Fin (r + 2)) :=
      ⟨Fin.cases 0 (fun j ↦ (τ j).succ), Fin.cases 0 (fun j ↦ (τ.symm j).succ),
        fun j ↦ by cases j using Fin.cases <;> simp, fun j ↦ by cases j using Fin.cases <;> simp⟩
    rw [show @Fin.cons (r + 1) (fun _ ↦ PhaseSpace N s σ) w (v ∘ τ) =
        @Fin.cons (r + 1) (fun _ ↦ PhaseSpace N s σ) w v ∘ τ' from
      funext fun j ↦ by cases j using Fin.cases <;> rfl]
    exact hSsymm.apply_comp τ' (@Fin.cons (r + 1) (fun _ ↦ PhaseSpace N s σ) w v)
  obtain ⟨M, hM⟩ := multilinearToContinuous M₀
  have hMdiag : ∀ z, ω.hamiltonianVectorField f z = M (fun _ ↦ z) := fun z ↦ by
    have hMz : M (fun _ ↦ z) = rawFn (fun _ ↦ z) := DFunLike.congr_fun hM (fun _ ↦ z)
    rw [hMz]; symm; rw [ω.eq_hamiltonianVectorField_iff]; intro w
    have hfd : HasFDerivAt f (linFn (fun _ ↦ z)) z := by
      rw [show f = fun y ↦ S (fun _ ↦ y) from funext hSf]
      exact hasFDerivAt_symmMultilinear_diag (d := r + 1) S hSsymm z
    rw [hraw, hfd.fderiv]; simp [linFn]
  refine ⟨M, ⟨hM.symm ▸ hMsymm, hMdiag⟩, fun M' ⟨hM'symm, hM'⟩ ↦
    ContinuousMultilinearMap.ext fun v ↦ hsep _ _ fun w ↦ ?_⟩
  let Lw : PhaseSpace N s σ →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ω u w
      map_add' := fun u₁ u₂ ↦ by change ω.toBilinForm _ w = _; rw [map_add, LinearMap.add_apply]
      map_smul' := fun c u ↦ by
        change ω.toBilinForm _ w = c • _; rw [_root_.map_smul, LinearMap.smul_apply] }
  have hdiagw : (Lw.compMultilinearMap M'.toMultilinearMap).evalDiag =
      (Lw.compMultilinearMap M.toMultilinearMap).evalDiag := by
    ext z; simp only [MultilinearMap.evalDiag_apply, LinearMap.compMultilinearMap_apply]
    change Lw (M' (fun _ ↦ z)) = Lw (M (fun _ ↦ z)); rw [← hM' z, ← hMdiag z]
  have hs1 : (Lw.compMultilinearMap M'.toMultilinearMap).IsSymmetric := by
    rw [MultilinearMap.isSymmetric_iff]; intro τ u; simp [hM'symm.apply_comp τ u]
  have hs2 : (Lw.compMultilinearMap M.toMultilinearMap).IsSymmetric := by
    rw [MultilinearMap.isSymmetric_iff]; intro τ u
    simp [(hM.symm ▸ hMsymm : M.toMultilinearMap.IsSymmetric).apply_comp τ u]
  exact DFunLike.congr_fun (hs1.eq_of_evalDiag_eq hs2 hdiagw) v

/-- The Hamiltonian vector field of `f ∈ H^r_{s,σ}` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem IsHomogHamClass.contDiff_hamiltonianVectorField {N : ℕ} {s σ : ℝ} {r : ℕ}
    {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ r f) :
    ContDiff ℝ ⊤ ((phaseSymplecticForm N s σ).hamiltonianVectorField f) := by
  obtain ⟨M, ⟨-, hMf⟩, -⟩ := hf.existsUnique_symmVecField
  rw [show (phaseSymplecticForm N s σ).hamiltonianVectorField f = fun z ↦ M (fun _ ↦ z) from
    funext hMf]
  exact contDiff_multilinear_diag M

theorem IsHomogHamClass.hamiltonianVectorField_smul {N : ℕ} {s σ : ℝ} {r : ℕ}
    {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ r f) (c : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField f (c • z) =
      c ^ (r + 1) • (phaseSymplecticForm N s σ).hamiltonianVectorField f z := by
  obtain ⟨M, ⟨-, hMf⟩, -⟩ := hf.existsUnique_symmVecField
  rw [hMf (c • z), hMf z]; exact M.toMultilinearMap.evalDiag_smul_arg_fin c z

theorem IsHomogHamClass.hamiltonianVectorField_zero {N : ℕ} {s σ : ℝ} {r : ℕ}
    {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ r f) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField f 0 = 0 := by
  simpa using hf.hamiltonianVectorField_smul 0 0

/-- Polynomial vector-field norm bound `‖X_f(z)‖ ≤ hamVecNorm N s σ f * ‖z‖ ^ (r + 1)`. -/
theorem IsHomogHamClass.norm_hamiltonianVectorField_le {N : ℕ} {s σ : ℝ} {r : ℕ}
    {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ r f) (z : PhaseSpace N s σ) :
    ‖(phaseSymplecticForm N s σ).hamiltonianVectorField f z‖ ≤
      hamVecNorm N s σ f * ‖z‖ ^ (r + 1) :=
  norm_le_homogPolyNorm_mul_pow hf.contDiff_hamiltonianVectorField.continuous (by omega)
    hf.hamiltonianVectorField_smul z

/-- Best-constant characterization of `hamVecNorm N s σ f` for `f ∈ H^r_{s,σ}`. -/
theorem IsHomogHamClass.hamVecNorm_le_iff {N : ℕ} {s σ : ℝ} {r : ℕ}
    {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ r f) (C : ℝ) :
    hamVecNorm N s σ f ≤ C ↔ ∀ z : PhaseSpace N s σ,
      ‖(phaseSymplecticForm N s σ).hamiltonianVectorField f z‖ ≤ C * ‖z‖ ^ (r + 1) :=
  homogPolyNorm_le_iff hf.contDiff_hamiltonianVectorField.continuous (by omega)
    hf.hamiltonianVectorField_smul C

@[simp] theorem isHomogHamClass_zero (N : ℕ) (s σ : ℝ) (r : ℕ) :
    IsHomogHamClass N s σ r (0 : PhaseSpace N s σ → ℝ) :=
  ⟨0, MultilinearMap.IsSymmetric.zero, fun _ ↦ rfl⟩

theorem IsHomogHamClass.add {N : ℕ} {s σ : ℝ} {r : ℕ} {f g : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ r f) (hg : IsHomogHamClass N s σ r g) :
    IsHomogHamClass N s σ r (f + g) := by
  obtain ⟨Sf, hSf, hfe⟩ := hf; obtain ⟨Sg, hSg, hge⟩ := hg
  exact ⟨Sf + Sg, hSf.add hSg, fun z ↦ by simp [hfe z, hge z]⟩

theorem IsHomogHamClass.neg {N : ℕ} {s σ : ℝ} {r : ℕ} {f : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ r f) : IsHomogHamClass N s σ r (-f) := by
  obtain ⟨S, hS, hfe⟩ := hf; exact ⟨-S, hS.neg, fun z ↦ by simp [hfe z]⟩

theorem IsHomogHamClass.sub {N : ℕ} {s σ : ℝ} {r : ℕ} {f g : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ r f) (hg : IsHomogHamClass N s σ r g) :
    IsHomogHamClass N s σ r (f - g) := by
  obtain ⟨Sf, hSf, hfe⟩ := hf; obtain ⟨Sg, hSg, hge⟩ := hg
  exact ⟨Sf - Sg, hSf.sub hSg, fun z ↦ by simp [hfe z, hge z]⟩

theorem IsHomogHamClass.const_mul {N : ℕ} {s σ : ℝ} {r : ℕ} {f : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ r f) (c : ℝ) :
    IsHomogHamClass N s σ r (fun z ↦ c * f z) := by
  obtain ⟨S, hS, hfe⟩ := hf; exact ⟨c • S, hS.smul c, fun z ↦ by simp [hfe z]⟩

theorem IsHomogHamClass.smul {N : ℕ} {s σ : ℝ} {r : ℕ} {f : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ r f) (c : ℝ) : IsHomogHamClass N s σ r (c • f) := hf.const_mul c

/-- Precomposition with any continuous linear map preserves `IsHomogHamClass N s σ r`. -/
theorem IsHomogHamClass.comp_clm {N : ℕ} {s σ : ℝ} {r : ℕ} {f : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ r f) (L : PhaseSpace N s σ →L[ℝ] PhaseSpace N s σ) :
    IsHomogHamClass N s σ r (fun z ↦ f (L z)) := by
  obtain ⟨S, hS, hfe⟩ := hf
  refine ⟨S.compContinuousLinearMap (fun _ ↦ L), ?_, fun z ↦ by simp [hfe (L z)]⟩
  rw [MultilinearMap.isSymmetric_iff]; intro τ v
  simpa [Function.comp_def] using hS.apply_comp τ (fun i ↦ L (v i))

/-- Two homogeneous polynomial Hamiltonians in `H^r_{s,σ}` with identical Hamiltonian vector fields
are equal everywhere. -/
theorem IsHomogHamClass.eq_of_hamiltonianVectorField_eq {N : ℕ} {s σ : ℝ} {r : ℕ}
    {f g : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ r f) (hg : IsHomogHamClass N s σ r g)
    (hX : ∀ z, (phaseSymplecticForm N s σ).hamiltonianVectorField f z =
      (phaseSymplecticForm N s σ).hamiltonianVectorField g z) : f = g := by
  have hfd : ∀ z, fderiv ℝ (f - g) z = 0 := fun z ↦ by
    rw [← (phaseSymplecticForm N s σ).hamiltonianVectorField_eq_zero_iff,
      (phaseSymplecticForm N s σ).hamiltonianVectorField_sub (hf.differentiable z)
        (hg.differentiable z), hX z, sub_self]
  have hc := is_const_of_fderiv_eq_zero (hf.sub hg).differentiable hfd
  ext z; have hz := hc z 0
  simp only [Pi.sub_apply, hf.apply_zero, hg.apply_zero, sub_self] at hz; exact sub_eq_zero.mp hz

end HomogeneousPolynomials

/-! ### 3. Banach's Hilbert Polarization Inequality and Poisson Bracket Estimate -/

section BanachPolarization

private lemma banach_polarization_step {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {d : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ H) ℝ) (hL : L.toMultilinearMap.IsSymmetric)
    (w : Fin d → Metric.sphere (0 : H) 1)
    (hw_max : ∀ w' : Fin d → Metric.sphere (0 : H) 1,
      |L (fun k ↦ (w' k : H))| ≤ |L (fun k ↦ (w k : H))|)
    (hg_pos : 0 < |L (fun k ↦ (w k : H))|) {i j : Fin d} (hlt : |⟪(w i : H), (w j : H)⟫| < 1) :
    ∃ w' : Fin d → Metric.sphere (0 : H) 1,
      |L (fun k ↦ (w' k : H))| = |L (fun k ↦ (w k : H))| ∧
      (∑ k : Fin d, ∑ l : Fin d, ⟪(w k : H), (w l : H)⟫ ^ 2) <
        ∑ k : Fin d, ∑ l : Fin d, ⟪(w' k : H), (w' l : H)⟫ ^ 2 := by
  let x : H := w i; let y : H := w j
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (w i).2
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp (w j).2
  have hxy_abs := abs_lt.mp hlt
  have hxy_sq : ⟪x, y⟫ ^ 2 < 1 := by nlinarith
  have hij : i ≠ j := by
    rintro rfl
    have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx1, one_pow]
    linarith [show ⟪x, x⟫ ^ 2 = 1 by rw [hxx]; ring]
  have hadd_sq : ‖x + y‖ ^ 2 = 2 + 2 * ⟪x, y⟫ := by rw [norm_add_sq_real, hx1, hy1]; ring
  have hsub_sq : ‖x - y‖ ^ 2 = 2 - 2 * ⟪x, y⟫ := by rw [norm_sub_sq_real, hx1, hy1]; ring
  have hadd_pos : 0 < ‖x + y‖ := by nlinarith [norm_nonneg (x + y)]
  have hsub_pos : 0 < ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
  let uP : Metric.sphere (0 : H) 1 := ⟨‖x + y‖⁻¹ • (x + y), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hadd_pos.ne']⟩
  let uM : Metric.sphere (0 : H) 1 := ⟨‖x - y‖⁻¹ • (x - y), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hsub_pos.ne']⟩
  let wP := Function.update (Function.update w i uP) j uP
  let wM := Function.update (Function.update w i uM) j uM
  let base : Fin d → H := fun k ↦ (w k : H)
  let Bform : H → H → ℝ := fun a b ↦ L (Function.update (Function.update base i a) j b)
  have hB_xy : Bform x y = L base := by
    dsimp [Bform, base, x, y]; rw [Function.update_eq_self, Function.update_eq_self]
  have hB_yx : Bform y x = L base := by
    have hperm : Function.update (Function.update base i y) j x = base ∘ Equiv.swap i j := by
      ext k; simp only [Function.comp_apply]
      by_cases hkj : k = j
      · subst hkj; simp [base, x]
      · rw [Function.update_of_ne hkj]
        by_cases hki : k = i
        · subst hki; simp [base, y]
        · rw [Function.update_of_ne hki, Equiv.swap_apply_of_ne_of_ne hki hkj]
    dsimp [Bform]; rw [hperm]; exact hL.apply_comp (Equiv.swap i j) base
  have hB_diff : Bform (x + y) (x + y) - Bform (x - y) (x - y) = 4 * L base := by
    have h1 : Bform (x + y) (x + y) = Bform x x + Bform x y + Bform y x + Bform y y := by
      dsimp [Bform]
      rw [L.map_update_add, Function.update_comm hij, L.map_update_add,
        Function.update_comm hij, L.map_update_add]
      simp only [Function.update_comm hij.symm]; ring
    have h2 : Bform (x - y) (x - y) = Bform x x - Bform x y - Bform y x + Bform y y := by
      dsimp [Bform]
      rw [L.map_update_sub, Function.update_comm hij, L.map_update_sub,
        Function.update_comm hij, L.map_update_sub]
      simp only [Function.update_comm hij.symm]; ring
    linarith [h1, h2, hB_xy, hB_yx]
  have hBP : Bform (x + y) (x + y) = ‖x + y‖ ^ 2 * L (fun k ↦ (wP k : H)) := by
    have hxyp : x + y = ‖x + y‖ • (uP : H) := by
      simp [uP, smul_smul, mul_inv_cancel₀ hadd_pos.ne']
    have hwPc : (fun k ↦ (wP k : H)) =
        Function.update (Function.update base i (uP : H)) j (uP : H) := by
      ext k
      by_cases hkj : k = j
      · subst hkj; simp [wP]
      · by_cases hki : k = i
        · subst hki; simp [wP, hkj]
        · simp [wP, base, hkj, hki]
    dsimp [Bform]
    conv_lhs => rw [hxyp]
    rw [L.map_update_smul, Function.update_comm hij, L.map_update_smul,
      Function.update_comm hij.symm, ← hwPc]
    simp [sq, mul_assoc]
  have hBM : Bform (x - y) (x - y) = ‖x - y‖ ^ 2 * L (fun k ↦ (wM k : H)) := by
    have hxym : x - y = ‖x - y‖ • (uM : H) := by
      simp [uM, smul_smul, mul_inv_cancel₀ hsub_pos.ne']
    have hwMc : (fun k ↦ (wM k : H)) =
        Function.update (Function.update base i (uM : H)) j (uM : H) := by
      ext k
      by_cases hkj : k = j
      · subst hkj; simp [wM]
      · by_cases hki : k = i
        · subst hki; simp [wM, hkj]
        · simp [wM, base, hkj, hki]
    dsimp [Bform]
    conv_lhs => rw [hxym]
    rw [L.map_update_smul, Function.update_comm hij, L.map_update_smul,
      Function.update_comm hij.symm, ← hwMc]
    simp [sq, mul_assoc]
  have h4g : 4 * |L base| ≤
      ‖x + y‖ ^ 2 * |L (fun k ↦ (wP k : H))| + ‖x - y‖ ^ 2 * |L (fun k ↦ (wM k : H))| := by
    have habs := congrArg abs hB_diff
    rw [hBP, hBM, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at habs
    have haP : |‖x + y‖ ^ 2 * L (fun k ↦ (wP k : H))| = ‖x + y‖ ^ 2 * |L (fun k ↦ (wP k : H))| :=
      by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have haM : |‖x - y‖ ^ 2 * L (fun k ↦ (wM k : H))| = ‖x - y‖ ^ 2 * |L (fun k ↦ (wM k : H))| :=
      by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    linarith [abs_sub (‖x + y‖ ^ 2 * L (fun k ↦ (wP k : H)))
      (‖x - y‖ ^ 2 * L (fun k ↦ (wM k : H))), habs, haP, haM]
  have hgP_le := hw_max wP
  have hgM_le := hw_max wM
  have hsqP_pos : 0 < ‖x + y‖ ^ 2 := sq_pos_of_pos hadd_pos
  have hsqM_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos hsub_pos
  have hgP_eq : |L (fun k ↦ (wP k : H))| = |L base| := by nlinarith
  have hgM_eq : |L (fun k ↦ (wM k : H))| = |L base| := by nlinarith
  let Φ : (Fin d → Metric.sphere (0 : H) 1) → ℝ :=
    fun v ↦ ∑ k : Fin d, ∑ l : Fin d, ⟪(v k : H), (v l : H)⟫ ^ 2
  let pP : ℝ := ‖x + y‖ ^ 2 / 4
  let pM : ℝ := ‖x - y‖ ^ 2 / 4
  have hp_sum : pP + pM = 1 := by dsimp [pP, pM]; linarith
  have hwPj : wP j = uP := by simp [wP]
  have hwMj : wM j = uM := by simp [wM]
  have hwPi : wP i = uP := by simp [wP, hij]
  have hwMi : wM i = uM := by simp [wM, hij]
  have hpair : ∀ a : H,
      2 * (pP * ⟪a, (uP : H)⟫ ^ 2 + pM * ⟪a, (uM : H)⟫ ^ 2) = ⟪a, x⟫ ^ 2 + ⟪a, y⟫ ^ 2 := fun a ↦ by
    have h1 : pP * ⟪a, (uP : H)⟫ ^ 2 = ⟪a, x + y⟫ ^ 2 / 4 := by
      dsimp [pP, uP]; rw [real_inner_smul_right, mul_pow, inv_pow]; field_simp [hsqP_pos.ne']
    have h2 : pM * ⟪a, (uM : H)⟫ ^ 2 = ⟪a, x - y⟫ ^ 2 / 4 := by
      dsimp [pM, uM]; rw [real_inner_smul_right, mul_pow, inv_pow]; field_simp [hsqM_pos.ne']
    rw [h1, h2, inner_add_right, inner_sub_right]; ring
  let s₀ := (Finset.univ.erase j).erase i
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hrow : ∀ a : H, ∑ l : Fin d, (pP * ⟪a, (wP l : H)⟫ ^ 2 + pM * ⟪a, (wM l : H)⟫ ^ 2 -
      ⟪a, (w l : H)⟫ ^ 2) = 0 := fun a ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase (Finset.univ.erase j) _ hi_mem]
    have hrest : ∑ l ∈ s₀, (pP * ⟪a, (wP l : H)⟫ ^ 2 + pM * ⟪a, (wM l : H)⟫ ^ 2 -
        ⟪a, (w l : H)⟫ ^ 2) = 0 := Finset.sum_eq_zero fun l hl ↦ by
      have hli := (Finset.mem_erase.mp hl).1
      have hlj := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      rw [show wP l = w l by simp [wP, Function.update_of_ne hlj, Function.update_of_ne hli],
        show wM l = w l by simp [wM, Function.update_of_ne hlj, Function.update_of_ne hli]]
      linear_combination ⟪a, (w l : H)⟫ ^ 2 * hp_sum
    rw [hrest, add_zero, hwPj, hwMj, hwPi, hwMi]; dsimp [x, y] at hpair; linarith [hpair a]
  have hΦ_avg : pP * Φ wP + pM * Φ wM - Φ w = 2 * (1 - ⟪x, y⟫ ^ 2) := by
    have hrew : pP * Φ wP + pM * Φ wM - Φ w = ∑ k : Fin d, ∑ l : Fin d,
        (pP * ⟪(wP k : H), (wP l : H)⟫ ^ 2 + pM * ⟪(wM k : H), (wM l : H)⟫ ^ 2 -
          ⟪(w k : H), (w l : H)⟫ ^ 2) := by
      simp only [Φ, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [hrew, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase (Finset.univ.erase j) _ hi_mem]
    have hk_rest : ∑ k ∈ s₀, ∑ l : Fin d, (pP * ⟪(wP k : H), (wP l : H)⟫ ^ 2 +
        pM * ⟪(wM k : H), (wM l : H)⟫ ^ 2 - ⟪(w k : H), (w l : H)⟫ ^ 2) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hki := (Finset.mem_erase.mp hk).1
        have hkj := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rw [show wP k = w k by simp [wP, Function.update_of_ne hkj, Function.update_of_ne hki],
          show wM k = w k by simp [wM, Function.update_of_ne hkj, Function.update_of_ne hki]]
        exact hrow (w k : H)
    rw [hk_rest, add_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase (Finset.univ.erase j) _ hi_mem,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase (Finset.univ.erase j) _ hi_mem]
    have hcol : (∑ l ∈ s₀, (pP * ⟪(wP j : H), (wP l : H)⟫ ^ 2 +
        pM * ⟪(wM j : H), (wM l : H)⟫ ^ 2 - ⟪(w j : H), (w l : H)⟫ ^ 2)) +
        (∑ l ∈ s₀, (pP * ⟪(wP i : H), (wP l : H)⟫ ^ 2 +
        pM * ⟪(wM i : H), (wM l : H)⟫ ^ 2 - ⟪(w i : H), (w l : H)⟫ ^ 2)) = 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hli := (Finset.mem_erase.mp hl).1
      have hlj := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      rw [hwPj, hwMj, hwPi, hwMi,
        show wP l = w l by simp [wP, Function.update_of_ne hlj, Function.update_of_ne hli],
        show wM l = w l by simp [wM, Function.update_of_ne hlj, Function.update_of_ne hli],
        real_inner_comm (w l : H) (uP : H), real_inner_comm (w l : H) (uM : H),
        real_inner_comm (w l : H) (w j : H), real_inner_comm (w l : H) (w i : H)]
      have hp := hpair (w l : H); dsimp [x, y] at hp; linarith [hp]
    have huP1 : ⟪(uP : H), (uP : H)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp uP.2, one_pow]
    have huM1 : ⟪(uM : H), (uM : H)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp uM.2, one_pow]
    have hxx : ⟪(w i : H), (w i : H)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx1, one_pow]
    have hyy : ⟪(w j : H), (w j : H)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy1, one_pow]
    have hyx : ⟪(w j : H), (w i : H)⟫ = ⟪(w i : H), (w j : H)⟫ := real_inner_comm _ _
    linarith [hcol, hp_sum,
      show pP * ⟪(wP j : H), (wP j : H)⟫ ^ 2 + pM * ⟪(wM j : H), (wM j : H)⟫ ^ 2 -
        ⟪(w j : H), (w j : H)⟫ ^ 2 = 0 by rw [hwPj, hwMj, huP1, huM1, hyy]; linarith [hp_sum],
      show pP * ⟪(wP j : H), (wP i : H)⟫ ^ 2 + pM * ⟪(wM j : H), (wM i : H)⟫ ^ 2 -
        ⟪(w j : H), (w i : H)⟫ ^ 2 = 1 - ⟪x, y⟫ ^ 2 by
        rw [hwPj, hwPi, hwMj, hwMi, huP1, huM1, hyx]; dsimp [x, y]; linarith [hp_sum],
      show pP * ⟪(wP i : H), (wP j : H)⟫ ^ 2 + pM * ⟪(wM i : H), (wM j : H)⟫ ^ 2 -
        ⟪(w i : H), (w j : H)⟫ ^ 2 = 1 - ⟪x, y⟫ ^ 2 by
        rw [hwPi, hwPj, hwMi, hwMj, huP1, huM1]; dsimp [x, y]; linarith [hp_sum],
      show pP * ⟪(wP i : H), (wP i : H)⟫ ^ 2 + pM * ⟪(wM i : H), (wM i : H)⟫ ^ 2 -
        ⟪(w i : H), (w i : H)⟫ ^ 2 = 0 by rw [hwPi, hwMi, huP1, huM1, hxx]; linarith [hp_sum]]
  have hpP_pos : 0 < pP := by dsimp [pP]; positivity
  have hpM_pos : 0 < pM := by dsimp [pM]; positivity
  by_contra hno; push Not at hno
  have havg : pP * Φ wP + pM * Φ wM ≤ (pP + pM) * Φ w := by
    nlinarith [mul_le_mul_of_nonneg_left (hno wP hgP_eq) hpP_pos.le,
      mul_le_mul_of_nonneg_left (hno wM hgM_eq) hpM_pos.le]
  linarith [hp_sum ▸ havg, hΦ_avg, hxy_sq]

private theorem abs_symmMultilinear_le_of_sphere {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {d : ℕ} (hd : 1 ≤ d) (L : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ H) ℝ)
    (hL : L.toMultilinearMap.IsSymmetric) {B : ℝ} (hB0 : 0 ≤ B)
    (hBsphere : ∀ u ∈ Metric.sphere (0 : H) 1, |L (fun _ ↦ u)| ≤ B) (v : Fin d → H) :
    |L v| ≤ B * ∏ i : Fin d, ‖v i‖ := by
  by_cases hv0 : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := hv0; rw [L.map_coord_zero i hi, abs_zero]
    exact mul_nonneg hB0 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  push Not at hv0
  have : ProperSpace H := FiniteDimensional.proper ℝ H
  let S := Metric.sphere (0 : H) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : H) 1)
  let i₀ : Fin d := ⟨0, hd⟩
  let u₀ : Fin d → S := fun i ↦ ⟨‖v i‖⁻¹ • v i, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv0 i))]⟩
  have : Nonempty S := ⟨u₀ i₀⟩
  suffices hU : ∀ w : Fin d → S, |L (fun i ↦ (w i : H))| ≤ B by
    have hv_eq : v = fun i ↦ ‖v i‖ • (u₀ i : H) := by
      ext i; simp [u₀, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hv0 i))]
    have hsm : L v = (∏ i : Fin d, ‖v i‖) * L (fun i ↦ (u₀ i : H)) := by
      conv_lhs => rw [hv_eq]
      exact L.toMultilinearMap.map_smul_univ (fun i ↦ ‖v i‖) (fun i ↦ (u₀ i : H))
    rw [hsm, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hU u₀) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  let g : (Fin d → S) → ℝ := fun w ↦ |L (fun i ↦ (w i : H))|
  have hg_cont : Continuous g := continuous_abs.comp ((L.contDiff (n := ⊤)).continuous.comp
    (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)))
  obtain ⟨w₁, -, hw₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg_cont.continuousOn
  let K : Set (Fin d → S) := { w | ∀ w', g w' ≤ g w }
  have hK_closed : IsClosed K := by
    rw [show K = ⋂ w' : Fin d → S, { w | g w' ≤ g w } by ext w; simp [K]]
    exact isClosed_iInter fun w' ↦ isClosed_le continuous_const hg_cont
  let Φ : (Fin d → S) → ℝ := fun w ↦ ∑ i : Fin d, ∑ j : Fin d, ⟪(w i : H), (w j : H)⟫ ^ 2
  obtain ⟨wstar, hwstarK, hwstarΦ⟩ :=
    hK_closed.isCompact.exists_isMaxOn ⟨w₁, fun w' ↦ hw₁ (mem_univ w')⟩
      (by fun_prop : Continuous Φ).continuousOn
  intro w; by_cases hg0 : g wstar ≤ 0
  · exact (hwstarK w).trans (hg0.trans hB0)
  push Not at hg0
  have hcol : ∀ i j : Fin d, 1 ≤ |⟪(wstar i : H), (wstar j : H)⟫| := fun i j ↦ by
    by_contra hlt; push Not at hlt
    obtain ⟨w', hw'g, hw'Φ⟩ := banach_polarization_step L hL wstar hwstarK hg0 hlt
    exact (hwstarΦ (fun w₂ ↦ (hwstarK w₂).trans hw'g.symm.le)).not_gt hw'Φ
  let ustar : H := wstar i₀
  have hustar1 : ‖ustar‖ = 1 := mem_sphere_zero_iff_norm.mp (wstar i₀).2
  let c : Fin d → ℝ := fun i ↦ ⟪(wstar i : H), ustar⟫
  have hc_abs : ∀ i : Fin d, |c i| = 1 := fun i ↦ le_antisymm
    ((abs_real_inner_le_norm _ _).trans_eq <| by
      rw [mem_sphere_zero_iff_norm.mp (wstar i).2, hustar1, mul_one]) (hcol i i₀)
  have hwstar_eq : (fun i ↦ (wstar i : H)) = fun i ↦ c i • ustar := by
    ext i; have hcsq : c i ^ 2 = 1 := by rw [← sq_abs, hc_abs i, one_pow]
    have hdiff0 : ‖(wstar i : H) - c i • ustar‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hc_abs i, one_mul,
        mem_sphere_zero_iff_norm.mp (wstar i).2, hustar1, real_inner_smul_right]
      dsimp [c]; linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))
  refine (hwstarK w).trans ?_; dsimp [g]
  rw [show L (fun i ↦ (wstar i : H)) = (∏ i : Fin d, c i) * L (fun _ ↦ ustar) by
    rw [hwstar_eq]; exact L.toMultilinearMap.map_smul_univ c (fun _ ↦ ustar),
    abs_mul, Finset.abs_prod, Finset.prod_congr rfl fun i _ ↦ hc_abs i,
    Finset.prod_const_one, one_mul]
  exact hBsphere ustar (wstar i₀).2

/-- **Banach's Hilbert polarization inequality** `(3.20)`: for any symmetric `d`-multilinear map
`M` (`d ≥ 1`) on `PhaseSpace N s σ` with diagonal `F(z) = M(z, ..., z)`,
`‖M(v₁, ..., v_d)‖ ≤ homogPolyNorm F * ∏ i, ‖v_i‖`. -/
theorem norm_symmMultilinear_le_homogPolyNorm {N : ℕ} {s σ : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ PhaseSpace N s σ) (PhaseSpace N s σ))
    (hM : M.toMultilinearMap.IsSymmetric) (v : Fin d → PhaseSpace N s σ) :
    ‖M v‖ ≤ homogPolyNorm (fun z ↦ M (fun _ ↦ z)) * ∏ i : Fin d, ‖v i‖ := by
  let F : PhaseSpace N s σ → PhaseSpace N s σ := fun z ↦ M (fun _ ↦ z)
  by_cases hMv : M v = 0
  · rw [hMv, norm_zero]
    exact mul_nonneg (homogPolyNorm_nonneg F) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have hn : ‖M v‖ ≠ 0 := norm_ne_zero_iff.mpr hMv
  let y : PhaseSpace N s σ := ‖M v‖⁻¹ • M v
  have hy1 : ‖y‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]
  let L := (innerSL ℝ y).compContinuousMultilinearMap M
  have hLsymm : L.toMultilinearMap.IsSymmetric := by
    rw [MultilinearMap.isSymmetric_iff]; intro τ w
    change ⟪y, M (w ∘ τ)⟫ = ⟪y, M w⟫; rw [show M (w ∘ τ) = M w from hM.apply_comp τ w]
  have hLsphere : ∀ u ∈ Metric.sphere (0 : PhaseSpace N s σ) 1,
      |L (fun _ ↦ u)| ≤ homogPolyNorm F := fun u hu ↦
    ((abs_real_inner_le_norm y (F u)).trans_eq (by rw [hy1, one_mul])).trans
      (norm_le_homogPolyNorm_of_mem_sphere (contDiff_multilinear_diag M).continuous hu)
  have hLy : ‖M v‖ = L v := by
    change ‖M v‖ = ⟪‖M v‖⁻¹ • M v, M v⟫
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ hn,
      one_mul]
  exact hLy.le.trans ((le_abs_self _).trans
    (abs_symmMultilinear_le_of_sphere hd L hLsymm (homogPolyNorm_nonneg F) hLsphere v))

/-- Equality of the multilinear operator norm `‖M‖` and the diagonal sphere norm `homogPolyNorm`
for symmetric `d`-multilinear maps (`d ≥ 1`) on `PhaseSpace N s σ`. -/
theorem opNorm_symmMultilinear_eq_homogPolyNorm {N : ℕ} {s σ : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ PhaseSpace N s σ) (PhaseSpace N s σ))
    (hM : M.toMultilinearMap.IsSymmetric) :
    ‖M‖ = homogPolyNorm (fun z ↦ M (fun _ ↦ z)) :=
  le_antisymm (ContinuousMultilinearMap.opNorm_le_bound (homogPolyNorm_nonneg _)
      (norm_symmMultilinear_le_homogPolyNorm hd M hM)) <| by
    rw [homogPolyNorm_le_iff (contDiff_multilinear_diag M).continuous hd
      M.toMultilinearMap.evalDiag_smul_arg_fin]
    intro z; simpa using M.le_opNorm (fun _ : Fin d ↦ z)

/-- Commutator identity `(3.17)` for the Hamiltonian vector field of a Poisson bracket:
`X_{{f, g}}(z) = D X_f(z)(X_g(z)) - D X_g(z)(X_f(z))` for `C²` Hamiltonians `f, g`. -/
theorem hamiltonianVectorField_poissonBracket_eq {N : ℕ} {s σ : ℝ}
    {f g : PhaseSpace N s σ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField
      ((phaseSymplecticForm N s σ).poissonBracket f g) z =
      fderiv ℝ ((phaseSymplecticForm N s σ).hamiltonianVectorField f) z
        ((phaseSymplecticForm N s σ).hamiltonianVectorField g z) -
      fderiv ℝ ((phaseSymplecticForm N s σ).hamiltonianVectorField g) z
        ((phaseSymplecticForm N s σ).hamiltonianVectorField f z) := by
  let ω := phaseSymplecticForm N s σ
  have hXf := (ω.contDiff_hamiltonianVectorField (n := 1) hf).differentiable one_ne_zero z
  have hXg := (ω.contDiff_hamiltonianVectorField (n := 1) hg).differentiable one_ne_zero z
  have hd := ω.toBilinForm.toContinuousBilinearMap.hasFDerivAt_of_bilinear
    hXf.hasFDerivAt hXg.hasFDerivAt
  rw [← show ω.poissonBracket f g = fun y ↦ ω.toBilinForm.toContinuousBilinearMap
    (ω.hamiltonianVectorField f y) (ω.hamiltonianVectorField g y) from
    funext fun y ↦ ω.poissonBracket_def f g y] at hd
  symm; rw [ω.eq_hamiltonianVectorField_iff, hd.fderiv]; intro w
  have h1 := ω.apply_fderiv_hamiltonianVectorField_add (hf.contDiffAt (x := z)) w
    (ω.hamiltonianVectorField g z)
  have h2 := ω.apply_fderiv_hamiltonianVectorField_add (hg.contDiffAt (x := z))
    (ω.hamiltonianVectorField f z) w
  have ha1 := ω.neg_eq w (fderiv ℝ (ω.hamiltonianVectorField f) z (ω.hamiltonianVectorField g z))
  have ha2 := ω.neg_eq (fderiv ℝ (ω.hamiltonianVectorField f) z w) (ω.hamiltonianVectorField g z)
  have hsub : ω (fderiv ℝ (ω.hamiltonianVectorField f) z (ω.hamiltonianVectorField g z) -
      fderiv ℝ (ω.hamiltonianVectorField g) z (ω.hamiltonianVectorField f z)) w =
      ω (fderiv ℝ (ω.hamiltonianVectorField f) z (ω.hamiltonianVectorField g z)) w -
      ω (fderiv ℝ (ω.hamiltonianVectorField g) z (ω.hamiltonianVectorField f z)) w := by
    rw [← LinearMap.sub_apply, ← map_sub]
  change _ = ω (ω.hamiltonianVectorField f z) (fderiv ℝ (ω.hamiltonianVectorField g) z w) +
    ω (fderiv ℝ (ω.hamiltonianVectorField f) z w) (ω.hamiltonianVectorField g z)
  rw [hsub]; linarith

private def splitFinAddLeft {V : Type*} {a b : ℕ} (v : Fin (a + b) → V) : Fin a → V :=
  fun i ↦ v ⟨i.1, by omega⟩

private def splitFinAddRight {V : Type*} {a b : ℕ} (v : Fin (a + b) → V) : Fin b → V :=
  fun j ↦ v ⟨a + j.1, by omega⟩

/-- If `f ∈ H^r_{s,σ}` and `g ∈ H^{r₁}_{s,σ}`, then `{f, g} ∈ H^{r + r₁}_{s,σ}`. -/
theorem IsHomogHamClass.poissonBracket {N : ℕ} {s σ : ℝ} {r r₁ : ℕ}
    {f g : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ r f) (hg : IsHomogHamClass N s σ r₁ g) :
    IsHomogHamClass N s σ (r + r₁) ((phaseSymplecticForm N s σ).poissonBracket f g) := by
  obtain ⟨Mf, ⟨-, hMf⟩, -⟩ := hf.existsUnique_symmVecField
  obtain ⟨Mg, ⟨-, hMg⟩, -⟩ := hg.existsUnique_symmVecField
  let ω := phaseSymplecticForm N s σ
  have hL : ∀ [DecidableEq (Fin ((r + 1) + (r₁ + 1)))]
      (v : Fin ((r + 1) + (r₁ + 1)) → PhaseSpace N s σ) (k : Fin ((r + 1) + (r₁ + 1)))
      (hk : k.1 < r + 1) (x : PhaseSpace N s σ),
      splitFinAddLeft (Function.update v k x) = Function.update (splitFinAddLeft v) ⟨k.1, hk⟩ x ∧
      splitFinAddRight (Function.update v k x) = splitFinAddRight v := fun v k hk x ↦ by
    refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · by_cases hi : i.1 = k.1
      · rw [show i = ⟨k.1, hk⟩ by ext; exact hi]; simp [splitFinAddLeft]
      · simp [splitFinAddLeft,
          show (⟨i.1, by omega⟩ : Fin _) ≠ k from fun h ↦ hi (congrArg Fin.val h),
          show i ≠ ⟨k.1, hk⟩ from fun h ↦ hi (congrArg Fin.val h)]
    · simp [splitFinAddRight, show (⟨r + 1 + j.1, by omega⟩ : Fin _) ≠ k from
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega]
  have hR : ∀ [DecidableEq (Fin ((r + 1) + (r₁ + 1)))]
      (v : Fin ((r + 1) + (r₁ + 1)) → PhaseSpace N s σ) (k : Fin ((r + 1) + (r₁ + 1)))
      (hk : ¬ k.1 < r + 1) (x : PhaseSpace N s σ),
      splitFinAddLeft (Function.update v k x) = splitFinAddLeft v ∧
      splitFinAddRight (Function.update v k x) =
        Function.update (splitFinAddRight v) ⟨k.1 - (r + 1), by omega⟩ x := fun v k hk x ↦ by
    refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · simp [splitFinAddLeft, show (⟨i.1, by omega⟩ : Fin _) ≠ k from
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega]
    · by_cases hj : j.1 = k.1 - (r + 1)
      · rw [show j = ⟨k.1 - (r + 1), by omega⟩ by ext; exact hj]
        simp [splitFinAddRight, show (⟨r + 1 + (k.1 - (r + 1)), by omega⟩ : Fin _) = k by
          ext; dsimp; omega]
      · simp [splitFinAddRight, show (⟨r + 1 + j.1, by omega⟩ : Fin _) ≠ k from
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
          show j ≠ ⟨k.1 - (r + 1), by omega⟩ from fun h ↦ hj (congrArg Fin.val h)]
  let RawFn : (Fin ((r + 1) + (r₁ + 1)) → PhaseSpace N s σ) → ℝ :=
    fun v ↦ ω.toBilinForm (Mf (splitFinAddLeft v)) (Mg (splitFinAddRight v))
  let M_fg : MultilinearMap (RingHom.id ℝ)
      (fun _ : Fin ((r + 1) + (r₁ + 1)) ↦ PhaseSpace N s σ) ℝ :=
    { toFun := RawFn
      map_update_add' := fun v k a b ↦ by
        change RawFn _ = RawFn _ + RawFn _
        dsimp only [RawFn]
        by_cases hk : k.1 < r + 1
        · obtain ⟨h1, h2⟩ := hL v k hk (a + b)
          obtain ⟨ha1, ha2⟩ := hL v k hk a
          obtain ⟨hb1, hb2⟩ := hL v k hk b
          rw [h1, h2, ha1, ha2, hb1, hb2, Mf.map_update_add, map_add, LinearMap.add_apply]
        · obtain ⟨h1, h2⟩ := hR v k hk (a + b)
          obtain ⟨ha1, ha2⟩ := hR v k hk a
          obtain ⟨hb1, hb2⟩ := hR v k hk b
          rw [h1, h2, ha1, ha2, hb1, hb2, Mg.map_update_add, map_add]
      map_update_smul' := fun v k c a ↦ by
        change RawFn _ = c * RawFn _
        dsimp only [RawFn]
        by_cases hk : k.1 < r + 1
        · obtain ⟨h1, h2⟩ := hL v k hk (c • a)
          obtain ⟨ha1, ha2⟩ := hL v k hk a
          rw [h1, h2, ha1, ha2, Mf.map_update_smul, _root_.map_smul, LinearMap.smul_apply,
            smul_eq_mul]
        · obtain ⟨h1, h2⟩ := hR v k hk (c • a)
          obtain ⟨ha1, ha2⟩ := hR v k hk a
          rw [h1, h2, ha1, ha2, Mg.map_update_smul, _root_.map_smul, smul_eq_mul] }
  refine IsHomogHamClass.of_multilinear (M_fg.domDomCongr (finCongr (by omega))) fun z ↦ ?_
  rw [ω.poissonBracket_def, hMf z, hMg z]; rfl

/-- **Poisson bracket vector-field estimate** `(3.16)`: for `f ∈ H^r_{s,σ}` and `g ∈ H^{r₁}_{s,σ}`,
`‖X_{{f, g}}‖_{s,σ} ≤ (r + r₁ + 2) * ‖X_f‖_{s,σ} * ‖X_g‖_{s,σ}`. -/
theorem hamVecNorm_poissonBracket_le {N : ℕ} {s σ : ℝ} {r r₁ : ℕ}
    {f g : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ r f) (hg : IsHomogHamClass N s σ r₁ g) :
    hamVecNorm N s σ ((phaseSymplecticForm N s σ).poissonBracket f g) ≤
      ((r : ℝ) + (r₁ : ℝ) + 2) * hamVecNorm N s σ f * hamVecNorm N s σ g := by
  have hstep : ∀ {d₁ d₂ : ℕ} {F G : PhaseSpace N s σ → ℝ}
      (hF : IsHomogHamClass N s σ d₁ F) (hG : IsHomogHamClass N s σ d₂ G) (z : PhaseSpace N s σ),
      ‖fderiv ℝ ((phaseSymplecticForm N s σ).hamiltonianVectorField F) z
        ((phaseSymplecticForm N s σ).hamiltonianVectorField G z)‖ ≤
        ((d₁ : ℝ) + 1) * hamVecNorm N s σ F * hamVecNorm N s σ G * ‖z‖ ^ (d₁ + d₂ + 1) := by
    intro d₁ d₂ F G hF hG z
    obtain ⟨MF, ⟨hMFsymm, hMF⟩, -⟩ := hF.existsUnique_symmVecField
    have hFeq : (phaseSymplecticForm N s σ).hamiltonianVectorField F = fun y ↦ MF (fun _ ↦ y) :=
      funext hMF
    have hd := hasFDerivAt_symmMultilinear_diag MF hMFsymm z
    rw [← hFeq] at hd; rw [hd.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
      ContinuousMultilinearMap.curryLeft_apply, norm_smul, Real.norm_eq_abs]
    rw [abs_of_nonneg (Nat.cast_nonneg (d₁ + 1)), Nat.cast_add, Nat.cast_one]
    let varg : Fin (d₁ + 1) → PhaseSpace N s σ :=
      @Fin.cons d₁ (fun _ ↦ PhaseSpace N s σ)
        ((phaseSymplecticForm N s σ).hamiltonianVectorField G z) (fun _ ↦ z)
    have hpol := norm_symmMultilinear_le_homogPolyNorm (by omega) MF hMFsymm varg
    have hprod : (∏ i : Fin (d₁ + 1), ‖varg i‖) =
        ‖(phaseSymplecticForm N s σ).hamiltonianVectorField G z‖ * ‖z‖ ^ d₁ := by
      rw [Fin.prod_univ_succ]; simp [varg]
    rw [← hFeq, ← hamVecNorm_def, hprod] at hpol
    calc ((d₁ : ℝ) + 1) * ‖MF varg‖
        ≤ ((d₁ : ℝ) + 1) * (hamVecNorm N s σ F *
            (‖(phaseSymplecticForm N s σ).hamiltonianVectorField G z‖ * ‖z‖ ^ d₁)) := by gcongr
      _ ≤ ((d₁ : ℝ) + 1) * (hamVecNorm N s σ F *
            (hamVecNorm N s σ G * ‖z‖ ^ (d₂ + 1) * ‖z‖ ^ d₁)) := by
          gcongr
          · exact hamVecNorm_nonneg N s σ F
          · exact hG.norm_hamiltonianVectorField_le z
      _ = ((d₁ : ℝ) + 1) * hamVecNorm N s σ F * hamVecNorm N s σ G * ‖z‖ ^ (d₁ + d₂ + 1) := by
          rw [mul_assoc (hamVecNorm N s σ G), ← pow_add,
            show d₂ + 1 + d₁ = d₁ + d₂ + 1 by omega]; ring
  rw [(hf.poissonBracket hg).hamVecNorm_le_iff]; intro z
  have hf2 : ContDiff ℝ 2 f := hf.contDiff.of_le (by simp)
  have hg2 : ContDiff ℝ 2 g := hg.contDiff.of_le (by simp)
  rw [hamiltonianVectorField_poissonBracket_eq hf2 hg2 z]
  have h1 := hstep hf hg z; have h2 := hstep hg hf z
  rw [show r₁ + r + 1 = r + r₁ + 1 by omega] at h2
  linarith [norm_sub_le
    (fderiv ℝ ((phaseSymplecticForm N s σ).hamiltonianVectorField f) z
      ((phaseSymplecticForm N s σ).hamiltonianVectorField g z))
    (fderiv ℝ ((phaseSymplecticForm N s σ).hamiltonianVectorField g) z
      ((phaseSymplecticForm N s σ).hamiltonianVectorField f z))]

/-- Pullback of a Hamiltonian vector field by an exact linear symplectomorphism:
`X_{F ∘ Φ}(z) = Φ⁻¹(X_F(Φ(z)))`. -/
theorem hamiltonianVectorField_comp_linearSymplectomorphism {N : ℕ} {s σ : ℝ}
    {Φ : PhaseSpace N s σ ≃ₗ[ℝ] PhaseSpace N s σ}
    (hΦ : TauCeti.SymplecticForm.IsSymplectomorphism
      (phaseSymplecticForm N s σ) (phaseSymplecticForm N s σ) Φ)
    {F : PhaseSpace N s σ → ℝ} (hF : Differentiable ℝ F) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (fun y ↦ F (Φ y)) z =
      Φ.symm ((phaseSymplecticForm N s σ).hamiltonianVectorField F (Φ z)) := by
  symm; rw [(phaseSymplecticForm N s σ).eq_hamiltonianVectorField_iff]; intro v
  let ΦCLM : PhaseSpace N s σ →L[ℝ] PhaseSpace N s σ := Φ.toLinearMap.toContinuousLinearMap
  have hcomp : HasFDerivAt (fun y ↦ F (ΦCLM y)) ((fderiv ℝ F (ΦCLM z)).comp ΦCLM) z :=
    (hF (ΦCLM z)).hasFDerivAt.comp z ΦCLM.hasFDerivAt
  have hfdeq : fderiv ℝ F (Φ z) (Φ v) = fderiv ℝ (fun y ↦ F (Φ y)) z v := by
    have h := congrArg (fun L : PhaseSpace N s σ →L[ℝ] ℝ ↦ L v) hcomp.fderiv.symm
    exact h
  calc phaseSymplecticForm N s σ (Φ.symm ((phaseSymplecticForm N s σ).hamiltonianVectorField F
          (Φ z))) v
      = phaseSymplecticForm N s σ (Φ (Φ.symm ((phaseSymplecticForm N s σ).hamiltonianVectorField F
          (Φ z)))) (Φ v) := (hΦ.apply _ _).symm
    _ = fderiv ℝ F (Φ z) (Φ v) := by
        rw [Φ.apply_symm_apply, (phaseSymplecticForm N s σ).apply_hamiltonianVectorField]
    _ = fderiv ℝ (fun y ↦ F (Φ y)) z v := hfdeq

/-- Symplectic invariance of the Poisson bracket under an exact linear symplectomorphism:
`{F ∘ Φ, G ∘ Φ}(z) = {F, G}(Φ(z))`. -/
theorem poissonBracket_comp_linearSymplectomorphism {N : ℕ} {s σ : ℝ}
    {Φ : PhaseSpace N s σ ≃ₗ[ℝ] PhaseSpace N s σ}
    (hΦ : TauCeti.SymplecticForm.IsSymplectomorphism
      (phaseSymplecticForm N s σ) (phaseSymplecticForm N s σ) Φ)
    {F G : PhaseSpace N s σ → ℝ} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).poissonBracket (fun y ↦ F (Φ y)) (fun y ↦ G (Φ y)) z =
      (phaseSymplecticForm N s σ).poissonBracket F G (Φ z) := by
  rw [(phaseSymplecticForm N s σ).poissonBracket_def,
    hamiltonianVectorField_comp_linearSymplectomorphism hΦ hF z,
    hamiltonianVectorField_comp_linearSymplectomorphism hΦ hG z,
    hΦ.symm.apply, (phaseSymplecticForm N s σ).poissonBracket_def]

end BanachPolarization

/-! ### 4. Banach Space `HomogHamSpace N s σ r` -/

/-- The normed Banach space `H^r_{s,σ}` of homogeneous polynomial Hamiltonians of degree `r + 2`,
equipped with the Hamiltonian vector-field norm `‖f‖ = hamVecNorm N s σ f`. -/
structure HomogHamSpace (N : ℕ) (s σ : ℝ) (r : ℕ) where
  /-- Underlying scalar polynomial Hamiltonian. -/
  toFun : PhaseSpace N s σ → ℝ
  /-- Membership in the homogeneous class `H^r_{s,σ}`. -/
  isHomog : IsHomogHamClass N s σ r toFun

namespace HomogHamSpace
variable {N : ℕ} {s σ : ℝ} {r : ℕ}

instance : CoeFun (HomogHamSpace N s σ r) (fun _ ↦ PhaseSpace N s σ → ℝ) := ⟨HomogHamSpace.toFun⟩

@[ext] lemma ext {f g : HomogHamSpace N s σ r} (h : ∀ z, f z = g z) : f = g := by
  cases f; cases g; congr; exact funext h

/-- Unique symmetric `(r + 1)`-multilinear vector field associated to
`f ∈ HomogHamSpace N s σ r`. -/
noncomputable def symmVecField (f : HomogHamSpace N s σ r) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (r + 1) ↦ PhaseSpace N s σ) (PhaseSpace N s σ) :=
  Classical.choose f.isHomog.existsUnique_symmVecField

lemma symmVecField_spec (f : HomogHamSpace N s σ r) :
    f.symmVecField.toMultilinearMap.IsSymmetric ∧
      ∀ z, (phaseSymplecticForm N s σ).hamiltonianVectorField f z = f.symmVecField (fun _ ↦ z) :=
  (Classical.choose_spec f.isHomog.existsUnique_symmVecField).1

lemma norm_symmVecField (f : HomogHamSpace N s σ r) :
    ‖f.symmVecField‖ = hamVecNorm N s σ f := by
  rw [opNorm_symmMultilinear_eq_homogPolyNorm (by omega) _ f.symmVecField_spec.1, hamVecNorm_def]
  exact congrArg homogPolyNorm (funext fun z ↦ (f.symmVecField_spec.2 z).symm)

instance : Zero (HomogHamSpace N s σ r) := ⟨⟨0, isHomogHamClass_zero N s σ r⟩⟩
instance : Add (HomogHamSpace N s σ r) := ⟨fun f g ↦ ⟨f.toFun + g.toFun, f.isHomog.add g.isHomog⟩⟩
instance : Neg (HomogHamSpace N s σ r) := ⟨fun f ↦ ⟨-f.toFun, f.isHomog.neg⟩⟩
instance : Sub (HomogHamSpace N s σ r) := ⟨fun f g ↦ ⟨f.toFun - g.toFun, f.isHomog.sub g.isHomog⟩⟩
instance : SMul ℝ (HomogHamSpace N s σ r) := ⟨fun c f ↦ ⟨c • f.toFun, f.isHomog.smul c⟩⟩

@[simp] lemma zero_apply (z : PhaseSpace N s σ) : (0 : HomogHamSpace N s σ r) z = 0 := rfl
@[simp] lemma add_apply (f g : HomogHamSpace N s σ r) (z) : (f + g) z = f z + g z := rfl
@[simp] lemma neg_apply (f : HomogHamSpace N s σ r) (z) : (-f) z = -f z := rfl
@[simp] lemma sub_apply (f g : HomogHamSpace N s σ r) (z) : (f - g) z = f z - g z := rfl
@[simp] lemma smul_apply (c : ℝ) (f : HomogHamSpace N s σ r) (z) : (c • f) z = c * f z := rfl

instance : AddCommGroup (HomogHamSpace N s σ r) where
  add_assoc _ _ _ := by ext z; simp [add_assoc]
  zero_add _ := by ext z; simp
  add_zero _ := by ext z; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext z; simp
  add_comm _ _ := by ext z; simp [add_comm]

instance : Module ℝ (HomogHamSpace N s σ r) where
  one_smul _ := by ext z; simp
  mul_smul _ _ _ := by ext z; simp [mul_assoc]
  smul_zero _ := by ext z; simp
  smul_add _ _ _ := by ext z; simp [mul_add]
  add_smul _ _ _ := by ext z; simp [add_mul]
  zero_smul _ := by ext z; simp

lemma symmVecField_add (f g : HomogHamSpace N s σ r) :
    (f + g).symmVecField = f.symmVecField + g.symmVecField := by
  symm
  refine (Classical.choose_spec (f + g).isHomog.existsUnique_symmVecField).2
    (f.symmVecField + g.symmVecField) ?_
  refine ⟨f.symmVecField_spec.1.add g.symmVecField_spec.1, fun z ↦ ?_⟩
  have hadd := (phaseSymplecticForm N s σ).hamiltonianVectorField_const_mul_add_const_mul
    (f.isHomog.differentiable z) (g.isHomog.differentiable z) 1 1
  simp only [one_mul, one_smul] at hadd
  change (phaseSymplecticForm N s σ).hamiltonianVectorField (fun y ↦ f y + g y) z = _
  rw [hadd, f.symmVecField_spec.2 z, g.symmVecField_spec.2 z]; rfl

lemma symmVecField_smul (c : ℝ) (f : HomogHamSpace N s σ r) :
    (c • f).symmVecField = c • f.symmVecField := by
  symm
  refine (Classical.choose_spec (c • f).isHomog.existsUnique_symmVecField).2
    (c • f.symmVecField) ?_
  refine ⟨f.symmVecField_spec.1.smul c, fun z ↦ ?_⟩
  change (phaseSymplecticForm N s σ).hamiltonianVectorField (fun y ↦ c * f y) z = _
  rw [(phaseSymplecticForm N s σ).hamiltonianVectorField_const_mul, f.symmVecField_spec.2 z]; rfl

/-- Linear isometric embedding of `HomogHamSpace N s σ r` into symmetric `(r + 1)`-multilinear
vector fields. -/
noncomputable def symmVecLinear (N : ℕ) (s σ : ℝ) (r : ℕ) :
    HomogHamSpace N s σ r →ₗ[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin (r + 1) ↦ PhaseSpace N s σ) (PhaseSpace N s σ) where
  toFun := symmVecField
  map_add' := symmVecField_add
  map_smul' := symmVecField_smul

lemma symmVecLinear_injective (N : ℕ) (s σ : ℝ) (r : ℕ) :
    Function.Injective (symmVecLinear N s σ r) := fun f g h ↦ by
  have heq : f.toFun = g.toFun := f.isHomog.eq_of_hamiltonianVectorField_eq g.isHomog fun z ↦ by
    rw [f.symmVecField_spec.2 z, g.symmVecField_spec.2 z]
    exact congrArg (fun M ↦ M (fun _ ↦ z)) h
  ext z; exact congrFun heq z

noncomputable instance : NormedAddCommGroup (HomogHamSpace N s σ r) :=
  NormedAddCommGroup.induced (HomogHamSpace N s σ r) _
    (symmVecLinear N s σ r) (symmVecLinear_injective N s σ r)

noncomputable instance : NormedSpace ℝ (HomogHamSpace N s σ r) :=
  NormedSpace.induced ℝ (HomogHamSpace N s σ r) _ (symmVecLinear N s σ r)

lemma norm_eq_hamVecNorm (f : HomogHamSpace N s σ r) : ‖f‖ = hamVecNorm N s σ f := by
  change ‖symmVecLinear N s σ r f‖ = hamVecNorm N s σ f
  exact f.norm_symmVecField

private theorem finiteDimensional_multilinear :
    ∀ (m : ℕ), FiniteDimensional ℝ
      (MultilinearMap (RingHom.id ℝ) (fun _ : Fin m ↦ PhaseSpace N s σ) (PhaseSpace N s σ))
  | 0 =>
      let evalZero :
          MultilinearMap (RingHom.id ℝ) (fun _ : Fin 0 ↦ PhaseSpace N s σ) (PhaseSpace N s σ) →ₗ[ℝ]
          PhaseSpace N s σ :=
        { toFun := fun M ↦ M 0
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      FiniteDimensional.of_injective evalZero fun M₁ M₂ h ↦
        MultilinearMap.ext fun v ↦ by rw [Subsingleton.elim v 0]; exact h
  | m + 1 => by
      have := finiteDimensional_multilinear m
      exact (multilinearCurryLeftEquiv (RingHom.id ℝ) (fun _ : Fin (m + 1) ↦ PhaseSpace N s σ)
        (PhaseSpace N s σ)).symm.finiteDimensional

noncomputable instance : FiniteDimensional ℝ (HomogHamSpace N s σ r) := by
  have : FiniteDimensional ℝ
      (MultilinearMap (RingHom.id ℝ) (fun _ : Fin (r + 1) ↦ PhaseSpace N s σ) (PhaseSpace N s σ)) :=
    finiteDimensional_multilinear (r + 1)
  let L : HomogHamSpace N s σ r →ₗ[ℝ]
      MultilinearMap (RingHom.id ℝ) (fun _ : Fin (r + 1) ↦ PhaseSpace N s σ) (PhaseSpace N s σ) :=
    { toFun := fun f ↦ (symmVecLinear N s σ r f).toMultilinearMap
      map_add' := fun f g ↦ congrArg ContinuousMultilinearMap.toMultilinearMap
        (map_add (symmVecLinear N s σ r) f g)
      map_smul' := fun c f ↦ congrArg ContinuousMultilinearMap.toMultilinearMap
        (map_smul (symmVecLinear N s σ r) c f) }
  exact FiniteDimensional.of_injective L fun f g h ↦
    symmVecLinear_injective N s σ r <| ContinuousMultilinearMap.ext fun v ↦
      DFunLike.congr_fun h v

noncomputable instance : CompleteSpace (HomogHamSpace N s σ r) :=
  FiniteDimensional.completeSpace ℝ (HomogHamSpace N s σ r)

end HomogHamSpace

end Papers.arxiv_0802_2211
