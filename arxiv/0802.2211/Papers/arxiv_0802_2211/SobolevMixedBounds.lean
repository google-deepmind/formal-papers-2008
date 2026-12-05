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

public import Papers.arxiv_0802_2211.SobolevDiscreteOperators

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Mixed-Norm Symmetric Multilinear Vector-Field Bounds (`P_{s,σ} → P_{s',σ'}`)

This module formalizes the mixed-norm symmetric multilinear vector-field operator
`castSymmVecField` and its `N`-independent transfer bounds from `PhaseSpace N s σ` to
`PhaseSpace N s' σ'` (`s' ≤ s`, `σ' ≤ σ`) for `homologL0Inv1`, `normalFormProj2`, and left and
right Poisson brackets in `arXiv:0802.2211`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0802.2211».castSymmVecField`, `norm_phaseCast_hamiltonianVectorField_le`,
  `norm_castSymmVecField_le`: mixed-norm symmetric multilinear Hamiltonian vector-field map and
  baseline contraction bound.
* `Papers.«arxiv-0802.2211».norm_castSymmVecField_homologL0Inv1_le`,
  `Papers.«arxiv-0802.2211».norm_castSymmVecField_normalFormProj2_le`: harmonic-flow averaging
  bounds for `L₀⁻¹` and `Q₂`.
* `Papers.«arxiv-0802.2211».norm_castSymmVecField_poissonBracket_right`,
  `Papers.«arxiv-0802.2211».norm_castSymmVecField_poissonBracket_left`: asymmetric Poisson-bracket
  transfer estimates.

## Source correspondence

* Homological splitting and mixed-norm remainder bounds in Sections 3.2 and 3.4 of
  `arXiv:0802.2211v1`.
-/

public section

namespace Papers.arxiv_0802_2211

open Set Filter Topology

/-! ### Mixed-Norm Symmetric Multilinear Vector-Field Bounds -/

section MixedMultilinear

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
      rw [hv]; simp [M']⟩

private lemma symmVecField_eq_of_spec {N : ℕ} {s σ : ℝ} {r : ℕ} (f : HomogHamSpace N s σ r)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin (r + 1) ↦ PhaseSpace N s σ) (PhaseSpace N s σ))
    (hMsymm : M.toMultilinearMap.IsSymmetric)
    (hMdiag : ∀ z, (phaseSymplecticForm N s σ).hamiltonianVectorField f z = M (fun _ ↦ z)) :
    f.symmVecField = M :=
  f.isHomog.existsUnique_symmVecField.unique ⟨f.symmVecField_spec.1, f.symmVecField_spec.2⟩
    ⟨hMsymm, hMdiag⟩

/-- Mixed-norm symmetric multilinear Hamiltonian vector field: `f.symmVecField` post-composed
with `phaseCast : PhaseSpace N s σ →L[ℝ] PhaseSpace N s' σ'`. -/
noncomputable def castSymmVecField (N : ℕ) (s σ s' σ' : ℝ) {r : ℕ}
    (f : HomogHamSpace N s σ r) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (r + 1) ↦ PhaseSpace N s σ) (PhaseSpace N s' σ') :=
  (phaseCastCLM N s σ s' σ').compContinuousMultilinearMap f.symmVecField

@[simp]
lemma castSymmVecField_apply (N : ℕ) (s σ s' σ' : ℝ) {r : ℕ}
    (f : HomogHamSpace N s σ r) (v : Fin (r + 1) → PhaseSpace N s σ) :
    castSymmVecField N s σ s' σ' f v = phaseCast N s σ s' σ' (f.symmVecField v) := by
  simp [castSymmVecField]

lemma castSymmVecField_add (N : ℕ) (s σ s' σ' : ℝ) {r : ℕ} (f g : HomogHamSpace N s σ r) :
    castSymmVecField N s σ s' σ' (f + g) =
      castSymmVecField N s σ s' σ' f + castSymmVecField N s σ s' σ' g := by
  refine ContinuousMultilinearMap.ext fun v ↦ ?_
  simp [HomogHamSpace.symmVecField_add]

lemma castSymmVecField_neg (N : ℕ) (s σ s' σ' : ℝ) {r : ℕ} (f : HomogHamSpace N s σ r) :
    castSymmVecField N s σ s' σ' (-f) = -castSymmVecField N s σ s' σ' f := by
  have h : (-f : HomogHamSpace N s σ r) = (-1 : ℝ) • f := by ext z; simp
  refine ContinuousMultilinearMap.ext fun v ↦ ?_
  rw [h, castSymmVecField_apply, HomogHamSpace.symmVecField_smul, neg_one_smul, neg_apply,
    map_neg, neg_apply, castSymmVecField_apply]

lemma castSymmVecField_sub (N : ℕ) (s σ s' σ' : ℝ) {r : ℕ} (f g : HomogHamSpace N s σ r) :
    castSymmVecField N s σ s' σ' (f - g) =
      castSymmVecField N s σ s' σ' f - castSymmVecField N s σ s' σ' g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, castSymmVecField_add, castSymmVecField_neg]

lemma castSymmVecField_smul (N : ℕ) (s σ s' σ' : ℝ) {r : ℕ} (c : ℝ)
    (f : HomogHamSpace N s σ r) :
    castSymmVecField N s σ s' σ' (c • f) = c • castSymmVecField N s σ s' σ' f := by
  refine ContinuousMultilinearMap.ext fun v ↦ ?_
  simp [HomogHamSpace.symmVecField_smul]

/-- Pointwise mixed-norm vector-field estimate from `castSymmVecField`. -/
theorem norm_phaseCast_hamiltonianVectorField_le {N : ℕ} {s σ s' σ' : ℝ} {r : ℕ}
    (f : HomogHamSpace N s σ r) (z : PhaseSpace N s σ) :
    ‖phaseCast N s σ s' σ' ((phaseSymplecticForm N s σ).hamiltonianVectorField f z)‖ ≤
      ‖castSymmVecField N s σ s' σ' f‖ * ‖z‖ ^ (r + 1) := by
  rw [f.symmVecField_spec.2 z, ← castSymmVecField_apply N s σ s' σ' f]
  simpa using (castSymmVecField N s σ s' σ' f).le_opNorm (fun _ ↦ z)

/-- Baseline bound `‖castSymmVecField f‖ ≤ hamVecNorm N s σ f` when `s' ≤ s` and `σ' ≤ σ`. -/
theorem norm_castSymmVecField_le {N : ℕ} {s σ s' σ' : ℝ} (hs : s' ≤ s) (hσ : σ' ≤ σ)
    {r : ℕ} (f : HomogHamSpace N s σ r) :
    ‖castSymmVecField N s σ s' σ' f‖ ≤ hamVecNorm N s σ f := by
  refine ContinuousMultilinearMap.opNorm_le_bound (hamVecNorm_nonneg N s σ f) fun v ↦ ?_
  calc ‖castSymmVecField N s σ s' σ' f v‖
      = ‖phaseCast N s σ s' σ' (f.symmVecField v)‖ := by simp
    _ ≤ ‖f.symmVecField v‖ := norm_phaseCast_le hs hσ _
    _ ≤ ‖f.symmVecField‖ * ∏ i, ‖v i‖ := f.symmVecField.le_opNorm v
    _ = hamVecNorm N s σ f * ∏ i, ‖v i‖ := by rw [f.norm_symmVecField]

private lemma continuous_harmonicFlow_clm_local (N : ℕ) (s σ : ℝ) :
    Continuous (fun t : ℝ ↦ (harmonicFlow N s σ t).toContinuousLinearMap) := by
  let J : PhaseSpace N s σ →L[ℝ] PhaseSpace N s σ :=
    LinearMap.toContinuousLinearMap
      ⟨⟨fun z ↦ ⟨-z.2, z.1⟩, fun _ _ ↦ by ext k <;> simp; ring⟩, fun _ _ ↦ by ext k <;> simp⟩
  have heq : (fun t : ℝ ↦ (harmonicFlow N s σ t).toContinuousLinearMap) =
      fun t ↦ Real.cos t • ContinuousLinearMap.id ℝ _ + Real.sin t • J := by
    ext t z k <;> simp [J] <;> ring
  rw [heq]; fun_prop

private theorem hamiltonianVectorField_harmonicAvg_const {N : ℕ} {s σ : ℝ} {r : ℕ}
    (c : ℝ) (f : HomogHamSpace N s σ r) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField
      (fun y ↦ c * ∫ t in (0 : ℝ)..Real.pi, f (harmonicFlow N s σ t y)) z =
      c • ∫ t in (0 : ℝ)..Real.pi,
        harmonicFlow N s σ (-t) ((phaseSymplecticForm N s σ).hamiltonianVectorField f
          (harmonicFlow N s σ t z)) := by
  let ω := phaseSymplecticForm N s σ
  have hXint_cont : Continuous (fun t : ℝ ↦ harmonicFlow N s σ (-t)
      (ω.hamiltonianVectorField f (harmonicFlow N s σ t z))) :=
    (continuous_harmonicFlow_uncurry N s σ).comp (continuous_neg.prodMk
      (f.isHomog.contDiff_hamiltonianVectorField.continuous.comp
        ((continuous_harmonicFlow_uncurry N s σ).comp (continuous_id.prodMk continuous_const))))
  have hfd_cont : Continuous (fun p : ℝ × PhaseSpace N s σ ↦
      (fderiv ℝ f.toFun (harmonicFlow N s σ p.1 p.2)).comp
        (harmonicFlow N s σ p.1).toContinuousLinearMap) :=
    ((f.isHomog.contDiff.continuous_fderiv (by simp)).comp
      (continuous_harmonicFlow_uncurry N s σ)).clm_comp
      ((continuous_harmonicFlow_clm_local N s σ).comp continuous_fst)
  let B : ℝ := sSup ((fun p : ℝ × PhaseSpace N s σ ↦
      ‖(fderiv ℝ f.toFun (harmonicFlow N s σ p.1 p.2)).comp
        (harmonicFlow N s σ p.1).toContinuousLinearMap‖) ''
      (Icc 0 Real.pi ×ˢ Metric.closedBall z 1))
  have hK : IsCompact (Icc (0 : ℝ) Real.pi ×ˢ Metric.closedBall z 1) :=
    have : ProperSpace (PhaseSpace N s σ) := FiniteDimensional.proper ℝ _
    isCompact_Icc.prod (isCompact_closedBall z 1)
  have hFderiv : HasFDerivAt
      (fun y ↦ ∫ t in (0 : ℝ)..Real.pi, f (harmonicFlow N s σ t y))
      (∫ t in (0 : ℝ)..Real.pi, (fderiv ℝ f.toFun (harmonicFlow N s σ t z)).comp
        (harmonicFlow N s σ t).toContinuousLinearMap) z := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
      (F := fun y t ↦ f (harmonicFlow N s σ t y))
      (F' := fun y t ↦ (fderiv ℝ f.toFun (harmonicFlow N s σ t y)).comp
        (harmonicFlow N s σ t).toContinuousLinearMap)
      (bound := fun _ ↦ B) (s := Metric.closedBall z 1)
      (Metric.closedBall_mem_nhds z zero_lt_one)
      (Eventually.of_forall fun y ↦ (f.isHomog.contDiff.continuous.comp
        ((continuous_harmonicFlow_uncurry N s σ).comp
          (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
      ((f.isHomog.contDiff.continuous.comp ((continuous_harmonicFlow_uncurry N s σ).comp
        (continuous_id.prodMk continuous_const))).intervalIntegrable 0 Real.pi)
      (hfd_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun t ht y hy ↦ by
        rw [uIoc_of_le Real.pi_pos.le] at ht
        exact le_csSup (hK.image hfd_cont.norm).bddAbove ⟨(t, y), ⟨⟨ht.1.le, ht.2⟩, hy⟩, rfl⟩)
      intervalIntegrable_const
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun t _ y _ ↦
        (f.isHomog.differentiable _).hasFDerivAt.comp y
          (harmonicFlow N s σ t).toContinuousLinearMap.hasFDerivAt)
  rw [ω.hamiltonianVectorField_const_mul c _ z]
  congr 1; symm; rw [ω.eq_hamiltonianVectorField_iff, hFderiv.fderiv]; intro v
  let ωv : PhaseSpace N s σ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ⟨⟨fun u ↦ ω u v, fun u₁ u₂ ↦ by change ω.toBilinForm (u₁ + u₂) v = _; rw [map_add]; rfl⟩,
      fun c u ↦ by change ω.toBilinForm (c • u) v = _; rw [_root_.map_smul]; rfl⟩
  have hlhs := ContinuousLinearMap.intervalIntegral_comp_comm ωv
    (hXint_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi)
  have hrhs := ContinuousLinearMap.intervalIntegral_comp_comm (ContinuousLinearMap.apply ℝ ℝ v)
    ((hfd_cont.comp (continuous_id.prodMk (continuous_const (y := z)))).intervalIntegrable
      (μ := MeasureTheory.volume) 0 Real.pi)
  refine hlhs.symm.trans ((intervalIntegral.integral_congr fun t _ ↦ ?_).trans hrhs)
  change ω (harmonicFlow N s σ (-t) (ω.hamiltonianVectorField f.toFun (harmonicFlow N s σ t z)))
    v = fderiv ℝ f.toFun (harmonicFlow N s σ t z) (harmonicFlow N s σ t v)
  rw [← (isSymplectomorphism_harmonicFlow N s σ t).apply]
  change ω (harmonicFlow N s σ t (harmonicFlow N s σ (-t) _)) (harmonicFlow N s σ t v) = _
  rw [harmonicFlow_add, add_neg_cancel, harmonicFlow_zero, ω.apply_hamiltonianVectorField]

private lemma harmonicAvg_const_symmVecField {N : ℕ} {s σ : ℝ} {r : ℕ} (c : ℝ)
    (f g : HomogHamSpace N s σ r)
    (hg : ∀ z, g z = c * ∫ t in (0 : ℝ)..Real.pi, f (harmonicFlow N s σ t z))
    (v : Fin (r + 1) → PhaseSpace N s σ) :
    g.symmVecField v = c • ∫ t in (0 : ℝ)..Real.pi,
      harmonicFlow N s σ (-t) (f.symmVecField (fun i ↦ harmonicFlow N s σ t (v i))) := by
  let Mfn : (Fin (r + 1) → PhaseSpace N s σ) → PhaseSpace N s σ := fun u ↦
    c • ∫ t in (0 : ℝ)..Real.pi,
      harmonicFlow N s σ (-t) (f.symmVecField (fun i ↦ harmonicFlow N s σ t (u i)))
  have hint_u : ∀ u : Fin (r + 1) → PhaseSpace N s σ, IntervalIntegrable (fun t : ℝ ↦
      harmonicFlow N s σ (-t) (f.symmVecField (fun i ↦ harmonicFlow N s σ t (u i))))
      MeasureTheory.volume 0 Real.pi := fun u ↦
    ((continuous_harmonicFlow_uncurry N s σ).comp (continuous_neg.prodMk
      (f.symmVecField.cont.comp (continuous_pi fun i ↦
        (continuous_harmonicFlow_uncurry N s σ).comp
          (continuous_id.prodMk continuous_const))))).intervalIntegrable 0 Real.pi
  let M₀ : MultilinearMap (RingHom.id ℝ)
      (fun _ : Fin (r + 1) ↦ PhaseSpace N s σ) (PhaseSpace N s σ) :=
    { toFun := Mfn
      map_update_add' := fun u i a b ↦ by
        dsimp only [Mfn]; rw [← smul_add]; congr 1
        have hupd : ∀ w t, (fun j ↦ harmonicFlow N s σ t (Function.update u i w j)) =
            Function.update (fun j ↦ harmonicFlow N s σ t (u j)) i
              (harmonicFlow N s σ t w) := fun w t ↦ by
          funext j; by_cases hj : j = i <;> simp [hj]
        have hpt : (fun t : ℝ ↦ harmonicFlow N s σ (-t)
            (f.symmVecField (fun j ↦ harmonicFlow N s σ t (Function.update u i (a + b) j)))) =
            fun t ↦ harmonicFlow N s σ (-t)
              (f.symmVecField (fun j ↦ harmonicFlow N s σ t (Function.update u i a j))) +
              harmonicFlow N s σ (-t)
                (f.symmVecField (fun j ↦ harmonicFlow N s σ t (Function.update u i b j))) := by
          funext t; rw [hupd (a + b), hupd a, hupd b, map_add, f.symmVecField.map_update_add,
            map_add]
        rw [hpt, intervalIntegral.integral_add (hint_u _) (hint_u _)]
      map_update_smul' := fun u i d a ↦ by
        dsimp only [Mfn]
        have hupd : ∀ w t, (fun j ↦ harmonicFlow N s σ t (Function.update u i w j)) =
            Function.update (fun j ↦ harmonicFlow N s σ t (u j)) i
              (harmonicFlow N s σ t w) := fun w t ↦ by
          funext j; by_cases hj : j = i <;> simp [hj]
        have hpt : (fun t : ℝ ↦ harmonicFlow N s σ (-t)
            (f.symmVecField (fun j ↦ harmonicFlow N s σ t (Function.update u i (d • a) j)))) =
            fun t ↦ d • harmonicFlow N s σ (-t)
              (f.symmVecField (fun j ↦ harmonicFlow N s σ t (Function.update u i a j))) := by
          funext t; rw [hupd (d • a), hupd a, map_smul, f.symmVecField.map_update_smul, map_smul]
        rw [RingHom.id_apply, hpt, intervalIntegral.integral_smul, smul_comm] }
  let M := (multilinearToContinuous M₀).1
  have hM : ∀ x, M x = M₀ x := fun x ↦ DFunLike.congr_fun (multilinearToContinuous M₀).2 x
  have hMsymm : M.toMultilinearMap.IsSymmetric := by
    rw [MultilinearMap.isSymmetric_iff]; intro τ u
    change M (u ∘ τ) = M u; rw [hM, hM]
    change Mfn (u ∘ τ) = Mfn u; dsimp only [Mfn]; congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 1; exact f.symmVecField_spec.1.apply_comp τ (fun i ↦ harmonicFlow N s σ t (u i))
  have hMdiag : ∀ z : PhaseSpace N s σ,
      (phaseSymplecticForm N s σ).hamiltonianVectorField g z = M (fun _ ↦ z) := fun z ↦ by
    rw [show g.toFun = fun y ↦ c * ∫ t in (0 : ℝ)..Real.pi, f (harmonicFlow N s σ t y) from
      funext hg, hamiltonianVectorField_harmonicAvg_const c f z, hM (fun _ ↦ z)]
    change c • _ = Mfn (fun _ ↦ z); dsimp only [Mfn]; congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [f.symmVecField_spec.2]
  rw [symmVecField_eq_of_spec g M hMsymm hMdiag, hM]; rfl

private theorem norm_castSymmVecField_harmonicAvg_const_le {N : ℕ} {s σ s' σ' : ℝ} {r : ℕ}
    (c : ℝ) (f g : HomogHamSpace N s σ r)
    (hg : ∀ z, g z = c * ∫ t in (0 : ℝ)..Real.pi, f (harmonicFlow N s σ t z)) :
    ‖castSymmVecField N s σ s' σ' g‖ ≤
      (|c| * Real.pi) * ‖castSymmVecField N s σ s' σ' f‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  have hint : IntervalIntegrable (fun t : ℝ ↦
      harmonicFlow N s σ (-t) (f.symmVecField (fun i ↦ harmonicFlow N s σ t (v i))))
      MeasureTheory.volume 0 Real.pi :=
    ((continuous_harmonicFlow_uncurry N s σ).comp (continuous_neg.prodMk
      (f.symmVecField.cont.comp (continuous_pi fun i ↦
        (continuous_harmonicFlow_uncurry N s σ).comp
          (continuous_id.prodMk continuous_const))))).intervalIntegrable 0 Real.pi
  rw [castSymmVecField_apply, harmonicAvg_const_symmVecField c f g hg v, map_smul,
    ← phaseCastCLM_apply N s σ s' σ',
    ← ContinuousLinearMap.intervalIntegral_comp_comm (phaseCastCLM N s σ s' σ') hint,
    norm_smul, Real.norm_eq_abs]
  have hle : ‖∫ t in (0 : ℝ)..Real.pi, (phaseCastCLM N s σ s' σ')
      ((harmonicFlow N s σ (-t)) (f.symmVecField fun i ↦ (harmonicFlow N s σ t) (v i)))‖ ≤
      (‖castSymmVecField N s σ s' σ' f‖ * ∏ i, ‖v i‖) * |Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
      rw [phaseCastCLM_apply, phaseCast_harmonicFlow, LinearIsometryEquiv.norm_map,
        ← castSymmVecField_apply]
      calc ‖castSymmVecField N s σ s' σ' f (fun i ↦ harmonicFlow N s σ t (v i))‖
          ≤ ‖castSymmVecField N s σ s' σ' f‖ * ∏ i, ‖harmonicFlow N s σ t (v i)‖ :=
            (castSymmVecField N s σ s' σ' f).le_opNorm _
        _ = ‖castSymmVecField N s σ s' σ' f‖ * ∏ i, ‖v i‖ := by
            congr 1; exact Finset.prod_congr rfl fun i _ ↦ (harmonicFlow N s σ t).norm_map (v i)
  rw [sub_zero, abs_of_pos Real.pi_pos] at hle
  calc |c| * ‖∫ t in (0 : ℝ)..Real.pi, _‖
      ≤ |c| * ((‖castSymmVecField N s σ s' σ' f‖ * ∏ i, ‖v i‖) * Real.pi) :=
        mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ = |c| * Real.pi * ‖castSymmVecField N s σ s' σ' f‖ * ∏ i, ‖v i‖ := by ring

/-- Mixed-norm bound for `homologL0Inv1`:
`‖castSymmVecField (L₀⁻¹ f)‖ ≤ (π / 2) * ‖castSymmVecField f‖`. -/
theorem norm_castSymmVecField_homologL0Inv1_le {N : ℕ} {s σ s' σ' : ℝ}
    {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ 1 f) :
    ‖castSymmVecField N s σ s' σ' ⟨homologL0Inv1 f, isHomogHamClass_homologL0Inv1 hf⟩‖ ≤
      (Real.pi / 2) * ‖castSymmVecField N s σ s' σ' ⟨f, hf⟩‖ := by
  have h := norm_castSymmVecField_harmonicAvg_const_le (s' := s') (σ' := σ') (1 / 2 : ℝ)
    ⟨f, hf⟩ ⟨homologL0Inv1 f, isHomogHamClass_homologL0Inv1 hf⟩ (homologL0Inv1_def f)
  rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div_mul_eq_div] at h

/-- Mixed-norm contraction for `normalFormProj2`:
`‖castSymmVecField (Q₂ f)‖ ≤ ‖castSymmVecField f‖`. -/
theorem norm_castSymmVecField_normalFormProj2_le {N : ℕ} {s σ s' σ' : ℝ}
    {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ 2 f) :
    ‖castSymmVecField N s σ s' σ' ⟨normalFormProj2 f, isHomogHamClass_normalFormProj2 hf⟩‖ ≤
      ‖castSymmVecField N s σ s' σ' ⟨f, hf⟩‖ := by
  have h := norm_castSymmVecField_harmonicAvg_const_le (s' := s') (σ' := σ') (1 / Real.pi)
    ⟨f, hf⟩ ⟨normalFormProj2 f, isHomogHamClass_normalFormProj2 hf⟩ (normalFormProj2_def f)
  rwa [abs_of_pos (one_div_pos.mpr Real.pi_pos), one_div_mul_cancel Real.pi_ne_zero, one_mul] at h

private lemma sliceLeft_update_lt {E : Type*} {a b : ℕ} [DecidableEq (Fin (a + b + 1))]
    (v : Fin (a + b + 1) → E) {k : Fin (a + b + 1)} (hk : k.1 < b + 1) (w : E) :
    (fun j : Fin (b + 1) ↦ Function.update v k w ⟨j.1, by omega⟩) =
      Function.update (fun j : Fin (b + 1) ↦ v ⟨j.1, by omega⟩) ⟨k.1, hk⟩ w := by
  funext j; by_cases hj : j.1 = k.1
  · rw [show (⟨j.1, by omega⟩ : Fin (a + b + 1)) = k from Fin.ext hj,
      show j = ⟨k.1, hk⟩ from Fin.ext hj]; simp
  · rw [Function.update_of_ne (fun h ↦ hj (congrArg Fin.val h)),
      Function.update_of_ne (fun h ↦ hj (congrArg Fin.val h))]

private lemma sliceRight_update_lt {E : Type*} {a b : ℕ} [DecidableEq (Fin (a + b + 1))]
    (v : Fin (a + b + 1) → E) {k : Fin (a + b + 1)} (hk : k.1 < b + 1) (w : E) :
    (fun i : Fin a ↦ Function.update v k w ⟨(b + 1) + i.1, by omega⟩) =
      fun i : Fin a ↦ v ⟨(b + 1) + i.1, by omega⟩ := by
  funext i; rw [Function.update_of_ne]
  intro h; have := congrArg Fin.val h; dsimp at this; omega

private lemma sliceLeft_update_ge {E : Type*} {a b : ℕ} [DecidableEq (Fin (a + b + 1))]
    (v : Fin (a + b + 1) → E) {k : Fin (a + b + 1)} (hk : ¬ k.1 < b + 1) (w : E) :
    (fun j : Fin (b + 1) ↦ Function.update v k w ⟨j.1, by omega⟩) =
      fun j : Fin (b + 1) ↦ v ⟨j.1, by omega⟩ := by
  funext j; rw [Function.update_of_ne]
  intro h; have := congrArg Fin.val h; dsimp at this; omega

private lemma sliceRight_update_ge {E : Type*} {a b : ℕ} [DecidableEq (Fin (a + b + 1))]
    (v : Fin (a + b + 1) → E) {k : Fin (a + b + 1)} (hk : ¬ k.1 < b + 1) (w : E) :
    (fun i : Fin a ↦ Function.update v k w ⟨(b + 1) + i.1, by omega⟩) =
      Function.update (fun i : Fin a ↦ v ⟨(b + 1) + i.1, by omega⟩)
        ⟨k.1 - (b + 1), by omega⟩ w := by
  funext i; by_cases hi : b + 1 + i.1 = k.1
  · rw [show (⟨b + 1 + i.1, by omega⟩ : Fin (a + b + 1)) = k from Fin.ext hi,
      show i = ⟨k.1 - (b + 1), by omega⟩ from Fin.ext (by dsimp; omega)]; simp
  · rw [Function.update_of_ne (fun h ↦ hi (congrArg Fin.val h)),
      Function.update_of_ne (fun h ↦ hi (by have := congrArg Fin.val h; dsimp at this; omega))]

private lemma finCons_update_zero {E : Type*} {a : ℕ} (z₀ z : E) (u : Fin a → E) :
    Fin.cons (α := fun _ ↦ E) z u = Function.update (Fin.cons (α := fun _ ↦ E) z₀ u) 0 z := by
  funext i; cases i using Fin.cases with | zero => simp | succ m => simp

private lemma finCons_update_succ {E : Type*} {a : ℕ} (z₀ w : E) (u : Fin a → E) (i : Fin a) :
    Fin.cons (α := fun _ ↦ E) z₀ (Function.update u i w) =
      Function.update (Fin.cons (α := fun _ ↦ E) z₀ u) i.succ w := by
  funext j; cases j using Fin.cases with
  | zero => simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
  | succ m =>
      by_cases hm : m = i
      · subst hm; simp
      · have hne : m.succ ≠ i.succ := fun h ↦ hm (Fin.succ_inj.mp h)
        simp only [Fin.cons_succ, Function.update_of_ne hm, Function.update_of_ne hne]

private noncomputable def multilinearSliceComp {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b : ℕ} (A : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (a + 1) ↦ E) E)
    (B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (b + 1) ↦ E) E) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (a + b + 1) ↦ E) E where
  toFun v := A (Fin.cons (B (fun j ↦ v ⟨j.1, by omega⟩)) (fun i ↦ v ⟨(b + 1) + i.1, by omega⟩))
  map_update_add' v k x y := by
    by_cases hk : k.1 < b + 1
    · rw [sliceLeft_update_lt v hk, sliceLeft_update_lt v hk, sliceLeft_update_lt v hk,
        sliceRight_update_lt v hk, sliceRight_update_lt v hk, sliceRight_update_lt v hk,
        B.map_update_add]
      conv_lhs => rw [finCons_update_zero (B (fun j ↦ v ⟨j.1, by omega⟩))]
      rw [A.map_update_add, ← finCons_update_zero, ← finCons_update_zero]
    · rw [sliceLeft_update_ge v hk, sliceLeft_update_ge v hk, sliceLeft_update_ge v hk,
        sliceRight_update_ge v hk, sliceRight_update_ge v hk, sliceRight_update_ge v hk,
        finCons_update_succ (B (fun j ↦ v ⟨j.1, by omega⟩)),
        finCons_update_succ (B (fun j ↦ v ⟨j.1, by omega⟩)),
        finCons_update_succ (B (fun j ↦ v ⟨j.1, by omega⟩)),
        A.map_update_add]
  map_update_smul' v k c x := by
    by_cases hk : k.1 < b + 1
    · rw [sliceLeft_update_lt v hk, sliceLeft_update_lt v hk,
        sliceRight_update_lt v hk, sliceRight_update_lt v hk, B.map_update_smul, RingHom.id_apply]
      conv_lhs => rw [finCons_update_zero (B (fun j ↦ v ⟨j.1, by omega⟩))]
      rw [A.map_update_smul, RingHom.id_apply, ← finCons_update_zero]
    · rw [sliceLeft_update_ge v hk, sliceLeft_update_ge v hk,
        sliceRight_update_ge v hk, sliceRight_update_ge v hk,
        finCons_update_succ (B (fun j ↦ v ⟨j.1, by omega⟩)),
        finCons_update_succ (B (fun j ↦ v ⟨j.1, by omega⟩)),
        A.map_update_smul]

private noncomputable def poissonKernelRaw {N : ℕ} {s σ : ℝ} {r r₁ : ℕ}
    (f : HomogHamSpace N s σ r) (g : HomogHamSpace N s σ r₁) :
    MultilinearMap (RingHom.id ℝ)
      (fun _ : Fin (r + r₁ + 1) ↦ PhaseSpace N s σ) (PhaseSpace N s σ) :=
  ((r : ℝ) + 1) •
      multilinearSliceComp f.symmVecField.toMultilinearMap g.symmVecField.toMultilinearMap -
    ((r₁ : ℝ) + 1) •
      (multilinearSliceComp g.symmVecField.toMultilinearMap
        f.symmVecField.toMultilinearMap).domDomCongr (finCongr (by omega))

private lemma poissonKernelRaw_apply {N : ℕ} {s σ : ℝ} {r r₁ : ℕ}
    (f : HomogHamSpace N s σ r) (g : HomogHamSpace N s σ r₁)
    (v : Fin (r + r₁ + 1) → PhaseSpace N s σ) :
    poissonKernelRaw f g v =
      ((r : ℝ) + 1) • f.symmVecField (Fin.cons
          (g.symmVecField (fun j ↦ v ⟨j.1, by omega⟩))
          (fun i ↦ v ⟨(r₁ + 1) + i.1, by omega⟩)) -
      ((r₁ : ℝ) + 1) • g.symmVecField (Fin.cons
          (f.symmVecField (fun i ↦ v ⟨i.1, by omega⟩))
          (fun j ↦ v ⟨(r + 1) + j.1, by omega⟩)) :=
  rfl

private lemma fderiv_symmVecField_diag {N : ℕ} {s σ : ℝ} {d : ℕ}
    (h : HomogHamSpace N s σ d) (z w : PhaseSpace N s σ) :
    fderiv ℝ ((phaseSymplecticForm N s σ).hamiltonianVectorField h.toFun) z w =
      ((d : ℝ) + 1) • h.symmVecField (Fin.cons w (fun _ ↦ z)) := by
  rw [show (phaseSymplecticForm N s σ).hamiltonianVectorField h.toFun =
      fun y ↦ h.symmVecField (fun _ ↦ y) from funext h.symmVecField_spec.2,
    (hasFDerivAt_symmMultilinear_diag h.symmVecField h.symmVecField_spec.1 z).fderiv]
  simp [smul_apply, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
    ContinuousMultilinearMap.curryLeft_apply, Nat.cast_add, Nat.cast_one]

private lemma poissonBracket_symmVecField_eq_avg {N : ℕ} {s σ : ℝ} {r r₁ : ℕ}
    (f : HomogHamSpace N s σ r) (g : HomogHamSpace N s σ r₁)
    (v : Fin (r + r₁ + 1) → PhaseSpace N s σ) :
    (⟨(phaseSymplecticForm N s σ).poissonBracket f g,
      f.isHomog.poissonBracket g.isHomog⟩ : HomogHamSpace N s σ (r + r₁)).symmVecField v =
      ((Nat.factorial (r + r₁ + 1) : ℝ)⁻¹) • ∑ τ : Equiv.Perm (Fin (r + r₁ + 1)),
        poissonKernelRaw f g (v ∘ τ) := by
  let fg : HomogHamSpace N s σ (r + r₁) :=
    ⟨(phaseSymplecticForm N s σ).poissonBracket f g, f.isHomog.poissonBracket g.isHomog⟩
  let K := poissonKernelRaw f g
  let M₀ : MultilinearMap (RingHom.id ℝ)
      (fun _ : Fin (r + r₁ + 1) ↦ PhaseSpace N s σ) (PhaseSpace N s σ) :=
    ((Nat.factorial (r + r₁ + 1) : ℝ)⁻¹) • ∑ τ : Equiv.Perm (Fin (r + r₁ + 1)),
      K.domDomCongr τ
  have hM₀_apply : ∀ u, M₀ u = ((Nat.factorial (r + r₁ + 1) : ℝ)⁻¹) •
      ∑ τ : Equiv.Perm (Fin (r + r₁ + 1)), K (u ∘ τ) := fun u ↦ by
    simp only [M₀, smul_apply, sum_apply, MultilinearMap.domDomCongr_apply]; rfl
  let M := (multilinearToContinuous M₀).1
  have hM : ∀ x, M x = M₀ x := fun x ↦ DFunLike.congr_fun (multilinearToContinuous M₀).2 x
  have hMsymm : M.toMultilinearMap.IsSymmetric := by
    rw [MultilinearMap.isSymmetric_iff]; intro π u
    change M (u ∘ π) = M u; rw [hM, hM, hM₀_apply, hM₀_apply]
    congr 1; exact Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun τ ↦ by
      simp [Function.comp_assoc, Equiv.Perm.coe_mul]
  have hMdiag : ∀ z : PhaseSpace N s σ,
      (phaseSymplecticForm N s σ).hamiltonianVectorField fg z = M (fun _ ↦ z) := fun z ↦ by
    have hf2 : ContDiff ℝ 2 f.toFun := f.isHomog.contDiff.of_le (by simp)
    have hg2 : ContDiff ℝ 2 g.toFun := g.isHomog.contDiff.of_le (by simp)
    rw [hamiltonianVectorField_poissonBracket_eq hf2 hg2 z, fderiv_symmVecField_diag f z,
      fderiv_symmVecField_diag g z, hM (fun _ ↦ z)]
    have hKconst : K (fun _ ↦ z) =
        ((r : ℝ) + 1) • f.symmVecField (Fin.cons
            ((phaseSymplecticForm N s σ).hamiltonianVectorField g.toFun z) (fun _ ↦ z)) -
          ((r₁ : ℝ) + 1) • g.symmVecField (Fin.cons
            ((phaseSymplecticForm N s σ).hamiltonianVectorField f.toFun z) (fun _ ↦ z)) := by
      simp [K, poissonKernelRaw_apply, f.symmVecField_spec.2 z, g.symmVecField_spec.2 z]
    have hMconst : M₀ (fun _ ↦ z) = K (fun _ ↦ z) := by
      simp only [hM₀_apply, Function.comp_def, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos (r + r₁ + 1)).ne'), one_smul]
    rw [hMconst, hKconst]
  rw [symmVecField_eq_of_spec fg M hMsymm hMdiag, hM, hM₀_apply]

/-- Mixed-norm Poisson bracket estimate when the right factor `g` has small `castSymmVecField`:
`‖castSymmVecField {f, g}‖ ≤ ((r + 1) * hamVecNorm s' f' + (r₁ + 1) * hamVecNorm s f) * ‖X_g‖`. -/
theorem norm_castSymmVecField_poissonBracket_right {N : ℕ} {s σ s' σ' : ℝ} (hs : s' ≤ s)
    (hσ : σ' ≤ σ) {r r₁ : ℕ} (f : HomogHamSpace N s σ r) (f' : HomogHamSpace N s' σ' r)
    (hf' : ∀ z, f' (phaseCast N s σ s' σ' z) = f z) (g : HomogHamSpace N s σ r₁) :
    ‖castSymmVecField N s σ s' σ' ⟨(phaseSymplecticForm N s σ).poissonBracket f g,
        f.isHomog.poissonBracket g.isHomog⟩‖ ≤
      (((r : ℝ) + 1) * hamVecNorm N s' σ' f' + ((r₁ : ℝ) + 1) * hamVecNorm N s σ f) *
        ‖castSymmVecField N s σ s' σ' g‖ := by
  have hMf : ‖f.symmVecField‖ = hamVecNorm N s σ f := f.norm_symmVecField
  have hMf' : ‖f'.symmVecField‖ = hamVecNorm N s' σ' f' := f'.norm_symmVecField
  have hCnn : 0 ≤ ((r : ℝ) + 1) * hamVecNorm N s' σ' f' +
      ((r₁ : ℝ) + 1) * hamVecNorm N s σ f :=
    add_nonneg (mul_nonneg (by positivity) (hamVecNorm_nonneg N s' σ' f'))
      (mul_nonneg (by positivity) (hamVecNorm_nonneg N s σ f))
  refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hCnn (norm_nonneg _)) fun v ↦ ?_
  rw [castSymmVecField_apply, poissonBracket_symmVecField_eq_avg f g v, map_smul, map_sum,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))]
  have hterm : ∀ τ : Equiv.Perm (Fin (r + r₁ + 1)),
      ‖phaseCast N s σ s' σ' (poissonKernelRaw f g (v ∘ τ))‖ ≤
        (((r : ℝ) + 1) * hamVecNorm N s' σ' f' + ((r₁ : ℝ) + 1) * hamVecNorm N s σ f) *
          ‖castSymmVecField N s σ s' σ' g‖ * ∏ i, ‖v i‖ := fun τ ↦ by
    let u := v ∘ τ
    have hprod_u : (∏ i : Fin (r + r₁ + 1), ‖u i‖) = ∏ i, ‖v i‖ :=
      Fintype.prod_equiv τ _ _ fun _ ↦ rfl
    have hprod1 : (∏ j : Fin (r₁ + 1), ‖u ⟨j.1, by omega⟩‖) *
        (∏ i : Fin r, ‖u ⟨(r₁ + 1) + i.1, by omega⟩‖) = ∏ i, ‖v i‖ := by
      let e : Fin (r₁ + 1) ⊕ Fin r ≃ Fin (r + r₁ + 1) :=
        finSumFinEquiv.trans (finCongr (by omega))
      rw [← hprod_u, ← Fintype.prod_equiv e (fun x ↦ ‖u (e x)‖) _ (fun _ ↦ rfl),
        Fintype.prod_sum_type]; congr 1
    have hprod2 : (∏ i : Fin (r + 1), ‖u ⟨i.1, by omega⟩‖) *
        (∏ j : Fin r₁, ‖u ⟨(r + 1) + j.1, by omega⟩‖) = ∏ i, ‖v i‖ := by
      let e : Fin (r + 1) ⊕ Fin r₁ ≃ Fin (r + r₁ + 1) :=
        finSumFinEquiv.trans (finCongr (by omega))
      rw [← hprod_u, ← Fintype.prod_equiv e (fun x ↦ ‖u (e x)‖) _ (fun _ ↦ rfl),
        Fintype.prod_sum_type]; congr 1
    have hT1 : ‖phaseCast N s σ s' σ' (((r : ℝ) + 1) • f.symmVecField (Fin.cons
          (g.symmVecField (fun j ↦ u ⟨j.1, by omega⟩))
          (fun i ↦ u ⟨(r₁ + 1) + i.1, by omega⟩)))‖ ≤
        ((r : ℝ) + 1) * hamVecNorm N s' σ' f' * ‖castSymmVecField N s σ s' σ' g‖ *
          ∏ i, ‖v i‖ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        symmVecField_phaseCast f f' hf']
      have harg : (fun k : Fin (r + 1) ↦ phaseCast N s σ s' σ' (Fin.cons
          (α := fun _ ↦ PhaseSpace N s σ)
          (g.symmVecField (fun j ↦ u ⟨j.1, by omega⟩))
          (fun i ↦ u ⟨(r₁ + 1) + i.1, by omega⟩) k)) =
          Fin.cons (castSymmVecField N s σ s' σ' g (fun j ↦ u ⟨j.1, by omega⟩))
            (fun i ↦ phaseCast N s σ s' σ' (u ⟨(r₁ + 1) + i.1, by omega⟩)) := by
        funext k; cases k using Fin.cases with | zero => simp | succ m => simp
      rw [harg]
      have hsub1 : ‖castSymmVecField N s σ s' σ' g (fun j ↦ u ⟨j.1, by omega⟩)‖ *
          ∏ i : Fin r, ‖phaseCast N s σ s' σ' (u ⟨(r₁ + 1) + i.1, by omega⟩)‖ ≤
          (‖castSymmVecField N s σ s' σ' g‖ * ∏ j : Fin (r₁ + 1), ‖u ⟨j.1, by omega⟩‖) *
            ∏ i : Fin r, ‖u ⟨(r₁ + 1) + i.1, by omega⟩‖ :=
        mul_le_mul ((castSymmVecField N s σ s' σ' g).le_opNorm _)
          (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ norm_phaseCast_le hs hσ _)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (mul_nonneg (norm_nonneg _)
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
      calc ((r : ℝ) + 1) * ‖f'.symmVecField _‖
          ≤ ((r : ℝ) + 1) * (‖f'.symmVecField‖ *
              (‖castSymmVecField N s σ s' σ' g (fun j ↦ u ⟨j.1, by omega⟩)‖ *
                ∏ i : Fin r, ‖phaseCast N s σ s' σ' (u ⟨(r₁ + 1) + i.1, by omega⟩)‖)) := by
            gcongr
            exact (f'.symmVecField.le_opNorm _).trans_eq (by rw [Fin.prod_univ_succ]; rfl)
        _ ≤ ((r : ℝ) + 1) * (hamVecNorm N s' σ' f' *
              ((‖castSymmVecField N s σ s' σ' g‖ * ∏ j : Fin (r₁ + 1), ‖u ⟨j.1, by omega⟩‖) *
                ∏ i : Fin r, ‖u ⟨(r₁ + 1) + i.1, by omega⟩‖)) := by
            rw [hMf']
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub1
              (hamVecNorm_nonneg N s' σ' f')) (by positivity)
        _ = ((r : ℝ) + 1) * hamVecNorm N s' σ' f' * ‖castSymmVecField N s σ s' σ' g‖ *
              ∏ i, ‖v i‖ := by rw [← hprod1]; ring
    have hT2 : ‖phaseCast N s σ s' σ' (((r₁ : ℝ) + 1) • g.symmVecField (Fin.cons
          (f.symmVecField (fun i ↦ u ⟨i.1, by omega⟩))
          (fun j ↦ u ⟨(r + 1) + j.1, by omega⟩)))‖ ≤
        ((r₁ : ℝ) + 1) * hamVecNorm N s σ f * ‖castSymmVecField N s σ s' σ' g‖ *
          ∏ i, ‖v i‖ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        ← castSymmVecField_apply N s σ s' σ' g]
      have hsub2 : ‖castSymmVecField N s σ s' σ' g‖ *
            (‖f.symmVecField (fun i ↦ u ⟨i.1, by omega⟩)‖ *
              ∏ j : Fin r₁, ‖u ⟨(r + 1) + j.1, by omega⟩‖) ≤
          ‖castSymmVecField N s σ s' σ' g‖ *
            ((hamVecNorm N s σ f * ∏ i : Fin (r + 1), ‖u ⟨i.1, by omega⟩‖) *
              ∏ j : Fin r₁, ‖u ⟨(r + 1) + j.1, by omega⟩‖) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) (norm_nonneg _)
        rw [← hMf]; exact f.symmVecField.le_opNorm _
      calc ((r₁ : ℝ) + 1) * ‖castSymmVecField N s σ s' σ' g _‖
          ≤ ((r₁ : ℝ) + 1) * (‖castSymmVecField N s σ s' σ' g‖ *
              (‖f.symmVecField (fun i ↦ u ⟨i.1, by omega⟩)‖ *
                ∏ j : Fin r₁, ‖u ⟨(r + 1) + j.1, by omega⟩‖)) := by
            gcongr
            exact ((castSymmVecField N s σ s' σ' g).le_opNorm _).trans_eq
              (by rw [Fin.prod_univ_succ]; rfl)
        _ ≤ ((r₁ : ℝ) + 1) * (‖castSymmVecField N s σ s' σ' g‖ *
              ((hamVecNorm N s σ f * ∏ i : Fin (r + 1), ‖u ⟨i.1, by omega⟩‖) *
                ∏ j : Fin r₁, ‖u ⟨(r + 1) + j.1, by omega⟩‖)) :=
            mul_le_mul_of_nonneg_left hsub2 (by positivity)
        _ = ((r₁ : ℝ) + 1) * hamVecNorm N s σ f * ‖castSymmVecField N s σ s' σ' g‖ *
              ∏ i, ‖v i‖ := by rw [← hprod2]; ring
    rw [poissonKernelRaw_apply, map_sub]
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add hT1 hT2
      _ = _ := by ring
  calc ((Nat.factorial (r + r₁ + 1) : ℝ)⁻¹) *
        ‖∑ τ : Equiv.Perm (Fin (r + r₁ + 1)),
          phaseCast N s σ s' σ' (poissonKernelRaw f g (v ∘ τ))‖
      ≤ ((Nat.factorial (r + r₁ + 1) : ℝ)⁻¹) *
          ∑ τ : Equiv.Perm (Fin (r + r₁ + 1)),
            (((r : ℝ) + 1) * hamVecNorm N s' σ' f' + ((r₁ : ℝ) + 1) * hamVecNorm N s σ f) *
              ‖castSymmVecField N s σ s' σ' g‖ * ∏ i, ‖v i‖ := by
        gcongr; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ ↦ hterm τ)
    _ = (((r : ℝ) + 1) * hamVecNorm N s' σ' f' + ((r₁ : ℝ) + 1) * hamVecNorm N s σ f) *
          ‖castSymmVecField N s σ s' σ' g‖ * ∏ i, ‖v i‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'), one_mul]

/-- Mixed-norm Poisson bracket estimate when the left factor `f` has small `castSymmVecField`:
`‖castSymmVecField {f, g}‖ ≤ ((r₁ + 1) * hamVecNorm s' g' + (r + 1) * hamVecNorm s g) * ‖X_f‖`. -/
theorem norm_castSymmVecField_poissonBracket_left {N : ℕ} {s σ s' σ' : ℝ} (hs : s' ≤ s)
    (hσ : σ' ≤ σ) {r r₁ : ℕ} (f : HomogHamSpace N s σ r) (g : HomogHamSpace N s σ r₁)
    (g' : HomogHamSpace N s' σ' r₁) (hg' : ∀ z, g' (phaseCast N s σ s' σ' z) = g z) :
    ‖castSymmVecField N s σ s' σ' ⟨(phaseSymplecticForm N s σ).poissonBracket f g,
        f.isHomog.poissonBracket g.isHomog⟩‖ ≤
      (((r₁ : ℝ) + 1) * hamVecNorm N s' σ' g' + ((r : ℝ) + 1) * hamVecNorm N s σ g) *
        ‖castSymmVecField N s σ s' σ' f‖ := by
  let ab : HomogHamSpace N s σ (r + r₁) :=
    ⟨(phaseSymplecticForm N s σ).poissonBracket f g, f.isHomog.poissonBracket g.isHomog⟩
  let ba : HomogHamSpace N s σ (r₁ + r) :=
    ⟨(phaseSymplecticForm N s σ).poissonBracket g f, g.isHomog.poissonBracket f.isHomog⟩
  let e : Fin (r₁ + r + 1) ≃ Fin (r + r₁ + 1) := finCongr (by omega)
  let M : ContinuousMultilinearMap ℝ
      (fun _ : Fin (r + r₁ + 1) ↦ PhaseSpace N s σ) (PhaseSpace N s σ) :=
    -((ContinuousMultilinearMap.domDomCongrEquiv e) ba.symmVecField)
  have hM_apply : ∀ v, M v = -ba.symmVecField (v ∘ e) := fun _ ↦ rfl
  have hMsymm : M.toMultilinearMap.IsSymmetric := by
    rw [MultilinearMap.isSymmetric_iff]; intro τ v
    change M (v ∘ τ) = M v; rw [hM_apply, hM_apply]; congr 1
    let τ' : Equiv.Perm (Fin (r₁ + r + 1)) := e.trans (τ.trans e.symm)
    have hcomp : (v ∘ τ) ∘ e = (v ∘ e) ∘ τ' := funext fun i ↦ by simp [τ']
    rw [hcomp]; exact ba.symmVecField_spec.1.apply_comp τ' (v ∘ e)
  have hMdiag : ∀ z : PhaseSpace N s σ,
      (phaseSymplecticForm N s σ).hamiltonianVectorField ab z = M (fun _ ↦ z) := fun z ↦ by
    have heq_neg : ab.toFun = -ba.toFun := funext fun w ↦ by
      change (phaseSymplecticForm N s σ).poissonBracket f g w =
        -(phaseSymplecticForm N s σ).poissonBracket g f w
      rw [← (phaseSymplecticForm N s σ).neg_poissonBracket f g w]
    change (phaseSymplecticForm N s σ).hamiltonianVectorField ab.toFun z =
      -ba.symmVecField ((fun _ ↦ z) ∘ e)
    rw [heq_neg, (phaseSymplecticForm N s σ).hamiltonianVectorField_neg ba.toFun z,
      ba.symmVecField_spec.2 z]; rfl
  have hsymm_eq : ∀ v, ab.symmVecField v = -ba.symmVecField (v ∘ e) :=
    fun v ↦ DFunLike.congr_fun (symmVecField_eq_of_spec ab M hMsymm hMdiag) v
  have hba := norm_castSymmVecField_poissonBracket_right hs hσ g g' hg' f
  have hCnn : 0 ≤ ((r₁ : ℝ) + 1) * hamVecNorm N s' σ' g' +
      ((r : ℝ) + 1) * hamVecNorm N s σ g :=
    add_nonneg (mul_nonneg (by positivity) (hamVecNorm_nonneg N s' σ' g'))
      (mul_nonneg (by positivity) (hamVecNorm_nonneg N s σ g))
  refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hCnn (norm_nonneg _)) fun v ↦ ?_
  rw [castSymmVecField_apply, hsymm_eq v, map_neg, norm_neg,
    ← castSymmVecField_apply N s σ s' σ' ba]
  refine ((castSymmVecField N s σ s' σ' ba).le_opNorm (v ∘ e)).trans ?_
  have hprod : (∏ i : Fin (r₁ + r + 1), ‖(v ∘ e) i‖) = ∏ i : Fin (r + r₁ + 1), ‖v i‖ :=
    Fintype.prod_equiv e _ _ fun _ ↦ rfl
  rw [hprod]
  exact mul_le_mul_of_nonneg_right hba (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

end MixedMultilinear

end Papers.arxiv_0802_2211
