module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Berger, "Non-Standard Analysis,
   Multiplication of Schwartz Distributions and Delta-Like Solution of Hopf's Equation",
   arXiv:0809.4322, https://arxiv.org/abs/0809.4322. Original paper copyright (c) 2008 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.SmoothMap
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Papers.arxiv_0809_4322.HopfMomentExistence
public import Papers.arxiv_0809_4322.InternalSetsAndSaturation
public import Papers.arxiv_0809_4322.NonstandardNumbers
public import Papers.arxiv_0809_4322.NonstandardSmooth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Non-Standard Delta-Like Solution of Hopf's Equation

Formalization of the non-standard analysis part of Section 14 ("Generalized Delta-like Solution of
the Hopf Equation", `arXiv:0809.4322v2`) of Guy Berger's paper, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* `nonstdHopfMomentSet m`: the non-standard extension ${}^*S_m \subseteq
  {}^*\mathcal{S}(\mathbb{R})$ of the Radyna–Berger moment class, together with transfer of
  translation invariance (`nonstdTranslateSchwartz_mem_nonstdHopfMomentSet`).
* `hopfInternalMomentSet ρ m` and `exists_mem_iInter_hopfInternalMomentSet`: the decreasing chain of
  internal sets $\overline{S}_m$ and existence of $\Theta \in \bigcap_{m=0}^\infty \overline{S}_m$
  by countable saturation (`germ_countable_saturation`).
* `hopfAmplitude`, `hopfWave`, `hopfResidual`, `hopfTaylorRemainder`, `hopf_moment_vanishing`, and
  `hopf_taylor_remainder_identity`: construction of
  $u(x, t) = u_0 + \frac{A}{\rho}\Theta\bigl(\frac{x - vt}{\rho}\bigr)$ with
  $A = 2\rho(v - u_0) / \int \Theta^2$, moment vanishing, and the integration-by-parts Taylor
  remainder identity $\int [u_t + uu_x]\tau(x)\,dx = R_m(\tau)$. Remainder estimates, weak Hopf
  solutions, the integral conservation law, parameter regimes, and the Radyna perturbation
  comparison are formalized in `HopfWeakSolution.lean`, `HopfConservation.lean`, and
  `HopfRegimes.lean`.
-/

public section

namespace Papers.arxiv_0809_4322

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions SchwartzMap Topology

/-! ### 1. One-Dimensional Schwartz Bridge and ${}^*S_m$ -/

/-- Canonical continuous linear equivalence between $\mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`)
and $\mathbb{R}$. -/
noncomputable def euclidOneEquivReal : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ where
  toFun x := x 0
  invFun r := WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  left_inv x := by
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := PiLp.continuous_apply 2 _ 0
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)

theorem euclidOneEquivReal_apply (x : EuclideanSpace ℝ (Fin 1)) :
    euclidOneEquivReal x = x 0 := by
  unfold euclidOneEquivReal; rfl

@[simp]
theorem euclidOneEquivReal_symm_apply (r : ℝ) (i : Fin 1) :
    euclidOneEquivReal.symm r i = r := by
  unfold euclidOneEquivReal; rfl

@[simp]
theorem euclidOneEquivReal_symm_zero :
    euclidOneEquivReal.symm (0 : ℝ) = 0 := by
  ext i; fin_cases i; simp

@[simp]
theorem euclidOneEquivReal_symm_ofLp (x : EuclideanSpace ℝ (Fin 1)) :
    euclidOneEquivReal.symm (x.ofLp 0) = x := by
  ext i; fin_cases i; rfl

/-- Canonical embedding $\mathcal{S}(\mathbb{R}, \mathbb{R}) \toL[\mathbb{R}]
\mathcal{S}(\mathbb{R}^1, \mathbb{C})$. -/
noncomputable def schwartzRealToEuclidComplex :
    𝓢(ℝ, ℝ) →L[ℝ] 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
  (SchwartzMap.postcompCLM Complex.ofRealCLM).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ euclidOneEquivReal)

theorem schwartzRealToEuclidComplex_def :
    schwartzRealToEuclidComplex =
      (SchwartzMap.postcompCLM Complex.ofRealCLM).comp
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ euclidOneEquivReal) := by
  unfold schwartzRealToEuclidComplex; rfl

@[simp]
theorem schwartzRealToEuclidComplex_apply (f : 𝓢(ℝ, ℝ)) (x : EuclideanSpace ℝ (Fin 1)) :
    schwartzRealToEuclidComplex f x = (f (x 0) : ℂ) := by
  unfold schwartzRealToEuclidComplex; rfl

/-- Real-part projection $\mathcal{S}(\mathbb{R}^1, \mathbb{C}) \toL[\mathbb{R}]
\mathcal{S}(\mathbb{R}, \mathbb{R})$. -/
noncomputable def schwartzEuclidComplexToReal :
    𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →L[ℝ] 𝓢(ℝ, ℝ) :=
  (SchwartzMap.postcompCLM Complex.reCLM).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ euclidOneEquivReal.symm)

theorem schwartzEuclidComplexToReal_def :
    schwartzEuclidComplexToReal =
      (SchwartzMap.postcompCLM Complex.reCLM).comp
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ euclidOneEquivReal.symm) := by
  unfold schwartzEuclidComplexToReal; rfl

@[simp]
theorem schwartzEuclidComplexToReal_apply (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (r : ℝ) :
    schwartzEuclidComplexToReal g r = (g (euclidOneEquivReal.symm r)).re := by
  unfold schwartzEuclidComplexToReal; rfl

@[simp]
theorem schwartzEuclidComplexToReal_schwartzRealToEuclidComplex (f : 𝓢(ℝ, ℝ)) :
    schwartzEuclidComplexToReal (schwartzRealToEuclidComplex f) = f := by
  ext r; simp

private noncomputable def euclidOneMeasurableEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_euclidOneMeasurableEquiv :
    MeasurePreserving euclidOneMeasurableEquiv
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) (volume : Measure ℝ) :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

/-- Reindexing Bochner integrals from `EuclideanSpace ℝ (Fin 1)` to `ℝ` via coordinate `0`. -/
lemma integral_euclidOne_eq {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (h : ℝ → α) :
    (∫ x : EuclideanSpace ℝ (Fin 1), h (x 0)) = ∫ r : ℝ, h r := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ h (x 0)) =
      fun x ↦ h (euclidOneMeasurableEquiv x) := rfl
  rw [heq]
  exact measurePreserving_euclidOneMeasurableEquiv.integral_comp' h

/-- The real-valued Radyna–Berger moment class $S_m$ realized inside
$\mathcal{S}(\mathbb{R}^1, \mathbb{C})$. -/
def hopfMomentSetEuclid (m : ℕ) : Set 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
  {g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) |
    (∀ x : EuclideanSpace ℝ (Fin 1), (g x).im = 0) ∧
    schwartzEuclidComplexToReal g ∈ hopfMomentSet m}

theorem hopfMomentSetEuclid_def (m : ℕ) :
    hopfMomentSetEuclid m =
      {g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) |
        (∀ x : EuclideanSpace ℝ (Fin 1), (g x).im = 0) ∧
        schwartzEuclidComplexToReal g ∈ hopfMomentSet m} := by
  unfold hopfMomentSetEuclid; rfl

@[simp]
theorem mem_hopfMomentSetEuclid_iff {m : ℕ} {g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)} :
    g ∈ hopfMomentSetEuclid m ↔
      (∀ x : EuclideanSpace ℝ (Fin 1), (g x).im = 0) ∧
      schwartzEuclidComplexToReal g ∈ hopfMomentSet m := by
  unfold hopfMomentSetEuclid; exact Iff.rfl

theorem schwartzRealToEuclidComplex_mem_hopfMomentSetEuclid_iff {m : ℕ} {f : 𝓢(ℝ, ℝ)} :
    schwartzRealToEuclidComplex f ∈ hopfMomentSetEuclid m ↔ f ∈ hopfMomentSet m := by
  simp [mem_hopfMomentSetEuclid_iff]

/-- Canonical embedding of a standard real Schwartz function
$f \in \mathcal{S}(\mathbb{R}, \mathbb{R})$ into ${}^*\mathcal{S}(\mathbb{R})$. -/
noncomputable def ofSchwartzReal (f : 𝓢(ℝ, ℝ)) : NonstdSchwartz 1 :=
  Filter.Germ.const (schwartzRealToEuclidComplex f)

theorem ofSchwartzReal_def :
    ofSchwartzReal = fun f : 𝓢(ℝ, ℝ) ↦
      (Filter.Germ.const (schwartzRealToEuclidComplex f) : NonstdSchwartz 1) := by
  unfold ofSchwartzReal; rfl

theorem ofSchwartzReal_apply (f : 𝓢(ℝ, ℝ)) :
    ofSchwartzReal f = ((schwartzRealToEuclidComplex f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
      NonstdSchwartz 1) := by
  unfold ofSchwartzReal; rfl

/-- The non-standard extension ${}^*S_m \subseteq {}^*\mathcal{S}(\mathbb{R})$ of the
Radyna–Berger moment class (`main.tex:2155`). -/
noncomputable def nonstdHopfMomentSet (m : ℕ) : Set (NonstdSchwartz 1) :=
  nonstdExtSet (d := 1) (hopfMomentSetEuclid m)

theorem nonstdHopfMomentSet_def (m : ℕ) :
    nonstdHopfMomentSet m = nonstdExtSet (d := 1) (hopfMomentSetEuclid m) := by
  unfold nonstdHopfMomentSet; rfl

@[simp]
theorem mem_nonstdHopfMomentSet_coe {m : ℕ}
    (f_φ : TestSpace 1 → 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    (f_φ : NonstdSchwartz 1) ∈ nonstdHopfMomentSet m ↔
      ∀ᶠ φ in (basicUltrafilter 1 : Filter (TestSpace 1)),
        f_φ φ ∈ hopfMomentSetEuclid m := by
  rw [nonstdHopfMomentSet_def]
  exact mem_nonstdExtSet_coe f_φ (hopfMomentSetEuclid m)

theorem ofSchwartzReal_mem_nonstdHopfMomentSet_iff {m : ℕ} {f : 𝓢(ℝ, ℝ)} :
    ofSchwartzReal f ∈ nonstdHopfMomentSet m ↔ f ∈ hopfMomentSet m := by
  rw [ofSchwartzReal_apply]
  have hcoe : ((schwartzRealToEuclidComplex f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
      NonstdSchwartz 1) ∈ nonstdHopfMomentSet m ↔
      ∀ᶠ _ : TestSpace 1 in (basicUltrafilter 1 : Filter (TestSpace 1)),
        schwartzRealToEuclidComplex f ∈ hopfMomentSetEuclid m :=
    mem_nonstdHopfMomentSet_coe (fun _ ↦ schwartzRealToEuclidComplex f)
  rw [hcoe, Filter.eventually_const, schwartzRealToEuclidComplex_mem_hopfMomentSetEuclid_iff]

/-- Embed a non-standard real number $x \in {}^*\mathbb{R}$ as a point in ${}^*\mathbb{R}^1$. -/
noncomputable def nonstdPointOfReal (x : NonstdReal 1) : NonstdPointSpace 1 :=
  Filter.Germ.map euclidOneEquivReal.symm x

theorem nonstdPointOfReal_def :
    nonstdPointOfReal = Filter.Germ.map euclidOneEquivReal.symm := by
  unfold nonstdPointOfReal; rfl

@[simp]
theorem nonstdPointOfReal_coe (f : TestSpace 1 → ℝ) :
    nonstdPointOfReal (f : NonstdReal 1) =
      ((fun φ ↦ euclidOneEquivReal.symm (f φ) :
        TestSpace 1 → EuclideanSpace ℝ (Fin 1)) : NonstdPointSpace 1) := by
  unfold nonstdPointOfReal; rfl

@[simp]
theorem nonstdPointOfReal_zero :
    nonstdPointOfReal (0 : NonstdReal 1) = 0 :=
  Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦ euclidOneEquivReal_symm_zero

@[simp]
theorem nonstdSchwartzEval_ofSchwartzReal (f : 𝓢(ℝ, ℝ)) (x : NonstdReal 1) :
    nonstdSchwartzEval (ofSchwartzReal f) (nonstdPointOfReal x) =
      ofNonstdReal (Filter.Germ.map (fun r : ℝ ↦ f r) x) := by
  induction x using Filter.Germ.inductionOn with | h x_φ =>
  rw [ofSchwartzReal_apply, nonstdPointOfReal_coe]
  change nonstdSchwartzEval
      ((fun _ : TestSpace 1 ↦ schwartzRealToEuclidComplex f) : NonstdSchwartz 1)
      ((fun φ ↦ euclidOneEquivReal.symm (x_φ φ)) : NonstdPointSpace 1) = _
  rw [nonstdSchwartzEval_coe]; rfl

/-- Internal translation $x \mapsto f(x - k)$ on ${}^*\mathcal{S}(\mathbb{R})$ for
$k \in {}^*\mathbb{R}$ and $f \in {}^*\mathcal{S}(\mathbb{R})$. -/
noncomputable def nonstdTranslateSchwartz (k : NonstdReal 1) (f : NonstdSchwartz 1) :
    NonstdSchwartz 1 :=
  Filter.Germ.map₂
    (fun (c : ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) ↦
      SchwartzMap.compSubConstCLM ℝ (euclidOneEquivReal.symm c) g)
    k f

theorem nonstdTranslateSchwartz_def :
    nonstdTranslateSchwartz =
      Filter.Germ.map₂
        (fun (c : ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) ↦
          SchwartzMap.compSubConstCLM ℝ (euclidOneEquivReal.symm c) g) := by
  unfold nonstdTranslateSchwartz; rfl

@[simp]
theorem nonstdTranslateSchwartz_coe (k_φ : TestSpace 1 → ℝ)
    (f_φ : TestSpace 1 → 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    nonstdTranslateSchwartz (k_φ : NonstdReal 1) (f_φ : NonstdSchwartz 1) =
      ((fun φ ↦ SchwartzMap.compSubConstCLM ℝ (euclidOneEquivReal.symm (k_φ φ)) (f_φ φ) :
        TestSpace 1 → 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) : NonstdSchwartz 1) := by
  unfold nonstdTranslateSchwartz; rfl

@[simp]
theorem nonstdSchwartzEval_nonstdTranslateSchwartz (k x : NonstdReal 1) (f : NonstdSchwartz 1) :
    nonstdSchwartzEval (nonstdTranslateSchwartz k f) (nonstdPointOfReal x) =
      nonstdSchwartzEval f (nonstdPointOfReal (x - k)) := by
  induction k using Filter.Germ.inductionOn with | h k_φ =>
  induction x using Filter.Germ.inductionOn with | h x_φ =>
  induction f using Filter.Germ.inductionOn with | h f_φ =>
  rw [nonstdTranslateSchwartz_coe, nonstdPointOfReal_coe, ← Filter.Germ.coe_sub,
    nonstdPointOfReal_coe, nonstdSchwartzEval_coe, nonstdSchwartzEval_coe]
  refine Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ ?_
  change f_φ φ (euclidOneEquivReal.symm (x_φ φ) - euclidOneEquivReal.symm (k_φ φ)) =
    f_φ φ (euclidOneEquivReal.symm (x_φ φ - k_φ φ))
  rw [← map_sub]

/-- Transfer of `Lemma L: invariance under translation` (`main.tex:2168-2225`): if
$f \in {}^*S_m$ and $f(-k) = 0$ for some $k \in {}^*\mathbb{R}$, then
$g(x) = f(x - k) \in {}^*S_m$ and $g(0) = 0$. -/
theorem nonstdTranslateSchwartz_mem_nonstdHopfMomentSet {m : ℕ} {f : NonstdSchwartz 1}
    {k : NonstdReal 1} (hf : f ∈ nonstdHopfMomentSet m)
    (hk : nonstdSchwartzEval f (nonstdPointOfReal (-k)) = 0) :
    nonstdTranslateSchwartz k f ∈ nonstdHopfMomentSet m ∧
      nonstdSchwartzEval (nonstdTranslateSchwartz k f) 0 = 0 := by
  refine ⟨?_, ?_⟩
  · induction f using Filter.Germ.inductionOn with | h f_φ =>
    induction k using Filter.Germ.inductionOn with | h k_φ =>
    rw [nonstdTranslateSchwartz_coe, mem_nonstdHopfMomentSet_coe]
    rw [mem_nonstdHopfMomentSet_coe] at hf
    filter_upwards [hf] with φ ⟨him, hmom⟩
    refine ⟨fun _ ↦ him _, ?_⟩
    have htr : schwartzEuclidComplexToReal
        (SchwartzMap.compSubConstCLM ℝ (euclidOneEquivReal.symm (k_φ φ)) (f_φ φ)) =
        translateSchwartz (k_φ φ) (schwartzEuclidComplexToReal (f_φ φ)) := by
      ext r
      rw [schwartzEuclidComplexToReal_apply, SchwartzMap.compSubConstCLM_apply,
        translateSchwartz_apply, schwartzEuclidComplexToReal_apply,
        map_sub euclidOneEquivReal.symm]
    rw [htr]
    exact translateSchwartz_mem_hopfMomentSet hmom (k_φ φ)
  · rw [← nonstdPointOfReal_zero, nonstdSchwartzEval_nonstdTranslateSchwartz, zero_sub]
    exact hk

/-! ### 2. Internal Moment-Growth Sets $\overline{S}_m$ and Countable Saturation -/

/-- Lifted natural logarithm $\ln \langle x_\varphi \rangle = \langle \ln x_\varphi \rangle$ on
${}^*\mathbb{R}$. -/
noncomputable def nonstdLog (x : NonstdReal 1) : NonstdReal 1 := Filter.Germ.map Real.log x

theorem nonstdLog_def : nonstdLog = Filter.Germ.map Real.log := by unfold nonstdLog; rfl

@[simp]
theorem nonstdLog_coe (f : TestSpace 1 → ℝ) :
    nonstdLog (f : NonstdReal 1) =
      ((fun φ ↦ Real.log (f φ) : TestSpace 1 → ℝ) : NonstdReal 1) := by
  unfold nonstdLog; rfl

/-- Lifted absolute $n$-th moment $\int |f(x) x^n|\,dx \in {}^*\mathbb{R}$ for
$f \in {}^*\mathcal{S}(\mathbb{R})$. -/
noncomputable def nonstdAbsMoment (n : ℕ) (f : NonstdSchwartz 1) : NonstdReal 1 :=
  Filter.Germ.map
    (fun g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) ↦
      ∫ x : EuclideanSpace ℝ (Fin 1), ‖g x * ((x 0 : ℂ) ^ n)‖)
    f

theorem nonstdAbsMoment_def (n : ℕ) :
    nonstdAbsMoment n =
      Filter.Germ.map
        (fun g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) ↦
          ∫ x : EuclideanSpace ℝ (Fin 1), ‖g x * ((x 0 : ℂ) ^ n)‖) := by
  unfold nonstdAbsMoment; rfl

@[simp]
theorem nonstdAbsMoment_coe (n : ℕ) (f_φ : TestSpace 1 → 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    nonstdAbsMoment n (f_φ : NonstdSchwartz 1) =
      ((fun φ ↦ ∫ x : EuclideanSpace ℝ (Fin 1), ‖f_φ φ x * ((x 0 : ℂ) ^ n)‖ :
        TestSpace 1 → ℝ) : NonstdReal 1) := by
  unfold nonstdAbsMoment; rfl

/-- Lifted absolute squared $n$-th moment $\int |f^2(x) x^n|\,dx \in {}^*\mathbb{R}$ for
$f \in {}^*\mathcal{S}(\mathbb{R})$. -/
noncomputable def nonstdAbsSqMoment (n : ℕ) (f : NonstdSchwartz 1) : NonstdReal 1 :=
  Filter.Germ.map
    (fun g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) ↦
      ∫ x : EuclideanSpace ℝ (Fin 1), ‖g x ^ 2 * ((x 0 : ℂ) ^ n)‖)
    f

theorem nonstdAbsSqMoment_def (n : ℕ) :
    nonstdAbsSqMoment n =
      Filter.Germ.map
        (fun g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) ↦
          ∫ x : EuclideanSpace ℝ (Fin 1), ‖g x ^ 2 * ((x 0 : ℂ) ^ n)‖) := by
  unfold nonstdAbsSqMoment; rfl

@[simp]
theorem nonstdAbsSqMoment_coe (n : ℕ) (f_φ : TestSpace 1 → 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    nonstdAbsSqMoment n (f_φ : NonstdSchwartz 1) =
      ((fun φ ↦ ∫ x : EuclideanSpace ℝ (Fin 1), ‖f_φ φ x ^ 2 * ((x 0 : ℂ) ^ n)‖ :
        TestSpace 1 → ℝ) : NonstdReal 1) := by
  unfold nonstdAbsSqMoment; rfl

/-- The internal moment-growth set $\overline{S}_m$ (`main.tex:2154-2162`):
$$
\overline{S}_m = \left\{ f \in {}^*S_m : f(0) = 0,\
|\ln \rho|^{-1} \int |f(x) x^n|\,dx < 1,\
|\ln \rho|^{-1} \int |f^2(x) x^n|\,dx < 1,\ 0 \le n \le m \right\}.
$$
-/
noncomputable def hopfInternalMomentSet (ρ : NonstdReal 1) (m : ℕ) : Set (NonstdSchwartz 1) :=
  {f : NonstdSchwartz 1 |
    f ∈ nonstdHopfMomentSet m ∧
    nonstdSchwartzEval f 0 = 0 ∧
    ∀ n ≤ m,
      (|nonstdLog ρ|)⁻¹ * nonstdAbsMoment n f < 1 ∧
      (|nonstdLog ρ|)⁻¹ * nonstdAbsSqMoment n f < 1}

theorem hopfInternalMomentSet_def (ρ : NonstdReal 1) (m : ℕ) :
    hopfInternalMomentSet ρ m =
      {f : NonstdSchwartz 1 |
        f ∈ nonstdHopfMomentSet m ∧
        nonstdSchwartzEval f 0 = 0 ∧
        ∀ n ≤ m,
          (|nonstdLog ρ|)⁻¹ * nonstdAbsMoment n f < 1 ∧
          (|nonstdLog ρ|)⁻¹ * nonstdAbsSqMoment n f < 1} := by
  unfold hopfInternalMomentSet; rfl

@[simp]
theorem mem_hopfInternalMomentSet_iff {ρ : NonstdReal 1} {m : ℕ} {f : NonstdSchwartz 1} :
    f ∈ hopfInternalMomentSet ρ m ↔
      f ∈ nonstdHopfMomentSet m ∧
      nonstdSchwartzEval f 0 = 0 ∧
      ∀ n ≤ m,
        (|nonstdLog ρ|)⁻¹ * nonstdAbsMoment n f < 1 ∧
        (|nonstdLog ρ|)⁻¹ * nonstdAbsSqMoment n f < 1 := by
  unfold hopfInternalMomentSet; exact Iff.rfl

/-- Every $\overline{S}_m$ is an internal subset of ${}^*\mathcal{S}(\mathbb{R})$. -/
theorem isInternalSet_hopfInternalMomentSet (ρ : NonstdReal 1) (m : ℕ) :
    IsInternalSet (hopfInternalMomentSet ρ m) := by
  induction ρ using Filter.Germ.inductionOn with | h ρ_φ =>
  let A : TestSpace 1 → Set 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := fun φ ↦
    {g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) |
      g ∈ hopfMomentSetEuclid m ∧
      g 0 = 0 ∧
      ∀ n ≤ m,
        (|Real.log (ρ_φ φ)|)⁻¹ *
          (∫ x : EuclideanSpace ℝ (Fin 1), ‖g x * ((x 0 : ℂ) ^ n)‖) < 1 ∧
        (|Real.log (ρ_φ φ)|)⁻¹ *
          (∫ x : EuclideanSpace ℝ (Fin 1), ‖g x ^ 2 * ((x 0 : ℂ) ^ n)‖) < 1}
  refine isInternalSet_iff.mpr ⟨internalSetOfFamily A, ?_⟩
  ext f
  induction f using Filter.Germ.inductionOn with | h f_φ =>
  rw [mem_internalSetExt_coe, mem_hopfInternalMomentSet_iff, mem_nonstdHopfMomentSet_coe]
  have hev0 : (nonstdSchwartzEval (f_φ : NonstdSchwartz 1) 0 = 0) ↔
      ∀ᶠ φ in (basicUltrafilter 1 : Filter (TestSpace 1)), f_φ φ 0 = 0 := by
    rw [← Filter.Germ.coe_zero, nonstdSchwartzEval_coe, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
    rfl
  have hev1 : (∀ n ≤ m,
      (|nonstdLog (ρ_φ : NonstdReal 1)|)⁻¹ * nonstdAbsMoment n (f_φ : NonstdSchwartz 1) < 1 ∧
      (|nonstdLog (ρ_φ : NonstdReal 1)|)⁻¹ * nonstdAbsSqMoment n (f_φ : NonstdSchwartz 1) < 1) ↔
      ∀ᶠ φ in (basicUltrafilter 1 : Filter (TestSpace 1)),
        ∀ n ≤ m,
          (|Real.log (ρ_φ φ)|)⁻¹ *
            (∫ x : EuclideanSpace ℝ (Fin 1), ‖f_φ φ x * ((x 0 : ℂ) ^ n)‖) < 1 ∧
          (|Real.log (ρ_φ φ)|)⁻¹ *
            (∫ x : EuclideanSpace ℝ (Fin 1), ‖f_φ φ x ^ 2 * ((x 0 : ℂ) ^ n)‖) < 1 := by
    have hpt1 (n : ℕ) :
        (|nonstdLog (ρ_φ : NonstdReal 1)|)⁻¹ * nonstdAbsMoment n (f_φ : NonstdSchwartz 1) < 1 ↔
          ∀ᶠ φ in (basicUltrafilter 1 : Filter (TestSpace 1)),
            (|Real.log (ρ_φ φ)|)⁻¹ *
              (∫ x : EuclideanSpace ℝ (Fin 1), ‖f_φ φ x * ((x 0 : ℂ) ^ n)‖) < 1 := by
      rw [nonstdLog_coe, nonstdAbsMoment_coe, Filter.Germ.abs_def, Filter.Germ.map_coe]
      change ((fun φ ↦ (|Real.log (ρ_φ φ)|)⁻¹ *
          (∫ x : EuclideanSpace ℝ (Fin 1), ‖f_φ φ x * ((x 0 : ℂ) ^ n)‖) : TestSpace 1 → ℝ) :
          NonstdReal 1) < ((fun _ : TestSpace 1 ↦ (1 : ℝ)) : NonstdReal 1) ↔ _
      exact Filter.Germ.coe_lt
    have hpt2 (n : ℕ) :
        (|nonstdLog (ρ_φ : NonstdReal 1)|)⁻¹ * nonstdAbsSqMoment n (f_φ : NonstdSchwartz 1) < 1 ↔
          ∀ᶠ φ in (basicUltrafilter 1 : Filter (TestSpace 1)),
            (|Real.log (ρ_φ φ)|)⁻¹ *
              (∫ x : EuclideanSpace ℝ (Fin 1), ‖f_φ φ x ^ 2 * ((x 0 : ℂ) ^ n)‖) < 1 := by
      rw [nonstdLog_coe, nonstdAbsSqMoment_coe, Filter.Germ.abs_def, Filter.Germ.map_coe]
      change ((fun φ ↦ (|Real.log (ρ_φ φ)|)⁻¹ *
          (∫ x : EuclideanSpace ℝ (Fin 1), ‖f_φ φ x ^ 2 * ((x 0 : ℂ) ^ n)‖) : TestSpace 1 → ℝ) :
          NonstdReal 1) < ((fun _ : TestSpace 1 ↦ (1 : ℝ)) : NonstdReal 1) ↔ _
      exact Filter.Germ.coe_lt
    constructor
    · intro hall
      have hfin : ∀ᶠ φ in (basicUltrafilter 1 : Filter (TestSpace 1)),
          ∀ n ∈ Finset.range (m + 1),
            (|Real.log (ρ_φ φ)|)⁻¹ *
              (∫ x : EuclideanSpace ℝ (Fin 1), ‖f_φ φ x * ((x 0 : ℂ) ^ n)‖) < 1 ∧
            (|Real.log (ρ_φ φ)|)⁻¹ *
              (∫ x : EuclideanSpace ℝ (Fin 1), ‖f_φ φ x ^ 2 * ((x 0 : ℂ) ^ n)‖) < 1 := by
        rw [Filter.eventually_all_finset]
        intro n hn
        obtain ⟨h1, h2⟩ := hall n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
        exact ((hpt1 n).mp h1).and ((hpt2 n).mp h2)
      exact hfin.mono fun φ hφ n hn ↦ hφ n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    · intro hev n hn
      exact ⟨(hpt1 n).mpr (hev.mono fun φ hφ ↦ (hφ n hn).1),
        (hpt2 n).mpr (hev.mono fun φ hφ ↦ (hφ n hn).2)⟩
  rw [hev0, hev1]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun h ↦
    ⟨h.mono fun _ hφ ↦ hφ.1, h.mono fun _ hφ ↦ hφ.2.1, h.mono fun _ hφ ↦ hφ.2.2⟩⟩
  filter_upwards [h1, h2, h3] with φ h1φ h2φ h3φ
  exact ⟨h1φ, h2φ, h3φ⟩

/-- The internal sets $\overline{S}_m$ form a descending chain
$\overline{S}_0 \supseteq \overline{S}_1 \supseteq \cdots$. -/
theorem hopfInternalMomentSet_antitone (ρ : NonstdReal 1) :
    Antitone (hopfInternalMomentSet ρ) := by
  intro m₁ m₂ hm f hf
  rw [mem_hopfInternalMomentSet_iff] at hf ⊢
  refine ⟨?_, hf.2.1, fun n hn ↦ hf.2.2 n (hn.trans hm)⟩
  induction f using Filter.Germ.inductionOn with | h f_φ =>
  rw [mem_nonstdHopfMomentSet_coe] at hf ⊢
  exact hf.1.mono fun _ hφ ↦ ⟨hφ.1, hopfMomentSet_antitone hm hφ.2⟩

private lemma real_lt_abs_nonstdLog {ρ : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) (M : ℝ) :
    ofReal (d := 1) M < |nonstdLog ρ| := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp |M|)
  have hN_pos : 0 < N := by
    have hexp : (0 : ℝ) < Real.exp |M| := Real.exp_pos |M|
    exact_mod_cast (hexp.trans hN)
  have hρ_lt : ρ < (N : NonstdReal 1)⁻¹ := by
    simpa [abs_of_pos hρ0] using hρ N hN_pos
  induction ρ using Filter.Germ.inductionOn with | h ρ_φ =>
  rw [ofReal_apply, nonstdLog_coe, Filter.Germ.abs_def, Filter.Germ.map_coe]
  change ((fun _ : TestSpace 1 ↦ M) : NonstdReal 1) <
    ((fun φ ↦ |Real.log (ρ_φ φ)| : TestSpace 1 → ℝ) : NonstdReal 1)
  rw [Filter.Germ.coe_lt]
  rw [Filter.Germ.coe_pos] at hρ0
  have hN_coe : ((N : NonstdReal 1)⁻¹) =
      ((fun _ : TestSpace 1 ↦ (N : ℝ)⁻¹) : NonstdReal 1) := rfl
  rw [hN_coe, Filter.Germ.coe_lt] at hρ_lt
  filter_upwards [hρ0, hρ_lt] with φ h0φ hltφ
  have hlt_exp : ρ_φ φ < Real.exp (-|M|) := by
    rw [Real.exp_neg]
    exact hltφ.trans (inv_strictAnti₀ (Real.exp_pos |M|) hN)
  have hlog_lt : Real.log (ρ_φ φ) < -|M| := by
    have := Real.log_lt_log h0φ hlt_exp
    rwa [Real.log_exp] at this
  exact (le_abs_self M).trans_lt ((by linarith : |M| < -Real.log (ρ_φ φ)).trans_le (neg_le_abs _))

private lemma inv_abs_nonstdLog_pos {ρ : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) :
    0 < (|nonstdLog ρ|)⁻¹ :=
  inv_pos.mpr (zero_lt_one.trans (real_lt_abs_nonstdLog hρ0 hρ 1))

private lemma inv_abs_nonstdLog_mul_ofReal_lt_one {ρ : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) (C : ℝ) :
    (|nonstdLog ρ|)⁻¹ * ofReal (d := 1) C < 1 := by
  calc
    (|nonstdLog ρ|)⁻¹ * ofReal (d := 1) C
      < (|nonstdLog ρ|)⁻¹ * |nonstdLog ρ| :=
        mul_lt_mul_of_pos_left (real_lt_abs_nonstdLog hρ0 hρ C) (inv_abs_nonstdLog_pos hρ0 hρ)
    _ = 1 := inv_mul_cancel₀ (zero_lt_one.trans (real_lt_abs_nonstdLog hρ0 hρ 1)).ne'

/-- For every positive infinitesimal $\rho$ and every $m \in \mathbb{N}$, $\overline{S}_m$ is
non-empty (`main.tex:2164-2227`): the standard Schwartz function $f_0 \in S_m$ with $f_0(0) = 0$
from `exists_mem_hopfMomentSet_zero_at_origin m` has standard finite moment integrals while
$|\ln \rho|^{-1}$ is infinitesimal. -/
theorem hopfInternalMomentSet_nonempty {ρ : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) (m : ℕ) :
    (hopfInternalMomentSet ρ m).Nonempty := by
  obtain ⟨f₀, hfm, hf0, _, _, _⟩ := exists_mem_hopfMomentSet_zero_at_origin m
  refine ⟨ofSchwartzReal f₀, ofSchwartzReal_mem_nonstdHopfMomentSet_iff.mpr hfm, ?_,
    fun n _ ↦ ⟨?_, ?_⟩⟩
  · rw [← nonstdPointOfReal_zero, nonstdSchwartzEval_ofSchwartzReal]
    exact Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦ by simp [hf0]
  · change (|nonstdLog ρ|)⁻¹ * ofReal (d := 1) _ < 1
    exact inv_abs_nonstdLog_mul_ofReal_lt_one hρ0 hρ _
  · change (|nonstdLog ρ|)⁻¹ * ofReal (d := 1) _ < 1
    exact inv_abs_nonstdLog_mul_ofReal_lt_one hρ0 hρ _

/-- **Existence of $\Theta \in \bigcap_{m=0}^\infty \overline{S}_m$ by Countable Saturation**
(`main.tex:2227-2231`): for any positive infinitesimal $\rho > 0$, there exists
$\Theta \in {}^*\mathcal{S}(\mathbb{R})$ lying in $\overline{S}_m$ for every $m \in \mathbb{N}$. -/
theorem exists_mem_iInter_hopfInternalMomentSet {ρ : NonstdReal 1} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal 1) :
    ∃ Θ : NonstdSchwartz 1, Θ ∈ ⋂ m : ℕ, hopfInternalMomentSet ρ m := by
  refine germ_countable_saturation (hopfInternalMomentSet ρ)
    (isInternalSet_hopfInternalMomentSet ρ) fun m ↦ ?_
  obtain ⟨Θₘ, hΘₘ⟩ := hopfInternalMomentSet_nonempty hρ0 hρ m
  exact ⟨Θₘ, Set.mem_iInter.mpr fun _ ↦
    Set.mem_iInter.mpr fun hnm ↦ hopfInternalMomentSet_antitone ρ hnm hΘₘ⟩

/-! ### 3. Delta-Like Wave, Moment Vanishing, and Weak Hopf Equation -/

/-- Lifted $L^2$-energy $\int \Theta(y)^2\,dy \in {}^*\mathbb{R}$ of a non-standard Schwartz
function $\Theta \in {}^*\mathcal{S}(\mathbb{R})$. -/
noncomputable def nonstdSchwartzSqIntegral (Θ : NonstdSchwartz 1) : NonstdReal 1 :=
  Filter.Germ.map
    (fun g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) ↦ ∫ x : EuclideanSpace ℝ (Fin 1), (g x).re ^ 2) Θ

theorem nonstdSchwartzSqIntegral_def :
    nonstdSchwartzSqIntegral =
      Filter.Germ.map
        (fun g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) ↦
          ∫ x : EuclideanSpace ℝ (Fin 1), (g x).re ^ 2) := by
  unfold nonstdSchwartzSqIntegral; rfl

@[simp]
theorem nonstdSchwartzSqIntegral_coe (Θ_φ : TestSpace 1 → 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    nonstdSchwartzSqIntegral (Θ_φ : NonstdSchwartz 1) =
      ((fun φ ↦ ∫ x : EuclideanSpace ℝ (Fin 1), (Θ_φ φ x).re ^ 2 :
        TestSpace 1 → ℝ) : NonstdReal 1) := by
  unfold nonstdSchwartzSqIntegral; rfl

private lemma integral_euclid_re_sq_eq (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    (∫ x : EuclideanSpace ℝ (Fin 1), (g x).re ^ 2) =
      ∫ r : ℝ, (schwartzEuclidComplexToReal g r) ^ 2 := by
  simpa [schwartzEuclidComplexToReal_apply] using
    integral_euclidOne_eq (fun r : ℝ ↦ (g (euclidOneEquivReal.symm r)).re ^ 2)

theorem nonstdSchwartzSqIntegral_pos_of_mem_nonstdHopfMomentSet {m : ℕ}
    {Θ : NonstdSchwartz 1} (hΘ : Θ ∈ nonstdHopfMomentSet m) :
    0 < nonstdSchwartzSqIntegral Θ := by
  induction Θ using Filter.Germ.inductionOn with | h Θ_φ =>
  rw [mem_nonstdHopfMomentSet_coe] at hΘ
  rw [nonstdSchwartzSqIntegral_coe, Filter.Germ.coe_pos]
  filter_upwards [hΘ] with φ ⟨_, hmom⟩
  rw [integral_euclid_re_sq_eq]
  exact hopfMomentSet_integral_sq_pos hmom

/-- Soliton amplitude $A = \frac{2\rho(v - u_0)}{\int \Theta(y)^2\,dy} \in {}^*\mathbb{R}$
(`main.tex:2135`). -/
noncomputable def hopfAmplitude (ρ u₀ v : NonstdReal 1) (Θ : NonstdSchwartz 1) :
    NonstdReal 1 :=
  2 * ρ * (v - u₀) / nonstdSchwartzSqIntegral Θ

theorem hopfAmplitude_def (ρ u₀ v : NonstdReal 1) (Θ : NonstdSchwartz 1) :
    hopfAmplitude ρ u₀ v Θ = 2 * ρ * (v - u₀) / nonstdSchwartzSqIntegral Θ := by
  unfold hopfAmplitude; rfl

/-- Classical spatial wave profile $u_0 + (a/r)\theta((x - vt)/r)$ on $\mathbb{R}$. -/
noncomputable def realWaveProfile (r u₀ v t a : ℝ) (θ : 𝓢(ℝ, ℝ)) (x : ℝ) : ℝ :=
  u₀ + (a / r) * θ ((x - v * t) / r)

theorem realWaveProfile_def (r u₀ v t a : ℝ) (θ : 𝓢(ℝ, ℝ)) (x : ℝ) :
    realWaveProfile r u₀ v t a θ x = u₀ + (a / r) * θ ((x - v * t) / r) := by
  unfold realWaveProfile; rfl

@[simp]
theorem realWaveProfile_apply (r u₀ v t a : ℝ) (θ : 𝓢(ℝ, ℝ)) (x : ℝ) :
    realWaveProfile r u₀ v t a θ x = u₀ + (a / r) * θ ((x - v * t) / r) := by
  unfold realWaveProfile; rfl

private lemma realWaveProfile_contDiff (r u₀ v t a : ℝ) (θ : 𝓢(ℝ, ℝ)) :
    ContDiff ℝ ∞ (realWaveProfile r u₀ v t a θ) :=
  contDiff_const.add (contDiff_const.mul ((θ.smooth (⊤ : ℕ∞)).of_le (by decide) |>.comp
    ((contDiff_id.sub contDiff_const).div_const r)))

private lemma realWaveProfile_hasDerivAt_x (r u₀ v t a : ℝ) (θ : 𝓢(ℝ, ℝ)) (x : ℝ) :
    HasDerivAt (realWaveProfile r u₀ v t a θ)
      ((a / r) * (deriv θ ((x - v * t) / r) * r⁻¹)) x := by
  have haff : HasDerivAt (fun z : ℝ ↦ (z - v * t) / r) r⁻¹ x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const (v * t)).mul_const r⁻¹
  have hθ : HasDerivAt θ (deriv θ ((x - v * t) / r)) ((x - v * t) / r) :=
    ((θ.smooth (⊤ : ℕ∞)).differentiable (by decide)).differentiableAt.hasDerivAt
  exact ((hasDerivAt_const x u₀).add ((hθ.comp x haff).const_mul (a / r))).congr_deriv (by ring)

private lemma realWaveProfile_hasDerivAt_t (r u₀ v x a : ℝ) (θ : 𝓢(ℝ, ℝ)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ realWaveProfile r u₀ v s a θ x)
      ((a / r) * (deriv θ ((x - v * t) / r) * (-v / r))) t := by
  have haff : HasDerivAt (fun s : ℝ ↦ (x - v * s) / r) (-v / r) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ x - v * s) (-v) t :=
      ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul v)).congr_deriv (by ring)
    simpa [div_eq_mul_inv] using h1.mul_const r⁻¹
  have hθ : HasDerivAt θ (deriv θ ((x - v * t) / r)) ((x - v * t) / r) :=
    ((θ.smooth (⊤ : ℕ∞)).differentiable (by decide)).differentiableAt.hasDerivAt
  exact ((hasDerivAt_const t u₀).add ((hθ.comp t haff).const_mul (a / r))).congr_deriv (by ring)

/-- Smooth map representative on $\mathbb{R}^1$ for the delta-like wave profile. -/
noncomputable def realWaveSmoothMap (r u₀ v t : ℝ)
    (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) ℂ :=
  let θ := schwartzEuclidComplexToReal g
  let a := 2 * r * (v - u₀) / ∫ y : ℝ, θ y ^ 2
  SmoothMap.ofContDiff
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ (realWaveProfile r u₀ v t a θ (x 0) : ℂ))
    (Complex.ofRealCLM.contDiff.comp
      ((realWaveProfile_contDiff r u₀ v t a θ).comp euclidOneEquivReal.contDiff))

/-- Smooth map representative on $\mathbb{R}^1$ for the time derivative $u_t(\cdot, t)$. -/
noncomputable def realWaveTimeDerivSmoothMap (r u₀ v t : ℝ)
    (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) ℂ :=
  let θ := schwartzEuclidComplexToReal g
  let a := 2 * r * (v - u₀) / ∫ y : ℝ, θ y ^ 2
  SmoothMap.ofContDiff
    (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (((a / r) * (deriv θ ((x 0 - v * t) / r) * (-v / r)) : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul
        (((contDiff_infty_iff_fderiv.mp ((θ.smooth (⊤ : ℕ∞)).of_le (by decide))).2.clm_apply
            contDiff_const |>.comp
          ((euclidOneEquivReal.contDiff.sub contDiff_const).div_const r)).mul contDiff_const)))

/-- Four-argument germ lifting along the ultrafilter `basicUltrafilter 1`. -/
noncomputable def germMap4 {α β γ δ ε : Type*}
    (F : α → β → γ → δ → ε)
    (a : Filter.Germ (basicUltrafilter 1 : Filter (TestSpace 1)) α)
    (b : Filter.Germ (basicUltrafilter 1 : Filter (TestSpace 1)) β)
    (c : Filter.Germ (basicUltrafilter 1 : Filter (TestSpace 1)) γ)
    (d : Filter.Germ (basicUltrafilter 1 : Filter (TestSpace 1)) δ) :
    Filter.Germ (basicUltrafilter 1 : Filter (TestSpace 1)) ε :=
  Filter.Germ.map₂ (fun (p : α × β) (q : γ × δ) ↦ F p.1 p.2 q.1 q.2)
    (Filter.Germ.map₂ Prod.mk a b) (Filter.Germ.map₂ Prod.mk c d)

theorem germMap4_def {α β γ δ ε : Type*} (F : α → β → γ → δ → ε)
    (a : Filter.Germ (basicUltrafilter 1 : Filter (TestSpace 1)) α)
    (b : Filter.Germ (basicUltrafilter 1 : Filter (TestSpace 1)) β)
    (c : Filter.Germ (basicUltrafilter 1 : Filter (TestSpace 1)) γ)
    (d : Filter.Germ (basicUltrafilter 1 : Filter (TestSpace 1)) δ) :
    germMap4 F a b c d =
      Filter.Germ.map₂ (fun (p : α × β) (q : γ × δ) ↦ F p.1 p.2 q.1 q.2)
        (Filter.Germ.map₂ Prod.mk a b) (Filter.Germ.map₂ Prod.mk c d) := by
  unfold germMap4; rfl

@[simp]
theorem germMap4_coe {α β γ δ ε : Type*} (F : α → β → γ → δ → ε)
    (a : TestSpace 1 → α) (b : TestSpace 1 → β)
    (c : TestSpace 1 → γ) (d : TestSpace 1 → δ) :
    germMap4 F (a : Filter.Germ (basicUltrafilter 1 : Filter (TestSpace 1)) α)
      (b : Filter.Germ (basicUltrafilter 1 : Filter (TestSpace 1)) β)
      (c : Filter.Germ (basicUltrafilter 1 : Filter (TestSpace 1)) γ)
      (d : Filter.Germ (basicUltrafilter 1 : Filter (TestSpace 1)) δ) =
      ((fun φ ↦ F (a φ) (b φ) (c φ) (d φ) : TestSpace 1 → ε) :
        Filter.Germ (basicUltrafilter 1 : Filter (TestSpace 1)) ε) := by
  unfold germMap4; rfl

/-- The delta-like wave $u(x, t) = u_0 + \frac{A}{\rho}\Theta\bigl(\frac{x - vt}{\rho}\bigr) \in
{}^*\mathcal{E}(\mathbb{R})$ (`main.tex:2053`). -/
noncomputable def hopfWave (ρ u₀ v t : NonstdReal 1) (Θ : NonstdSchwartz 1) :
    NonstdSmooth 1 (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) :=
  Filter.Germ.map₂
    (fun (p : ℝ × ℝ × ℝ × ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) ↦
      realWaveSmoothMap p.1 p.2.1 p.2.2.1 p.2.2.2 g)
    (germMap4 (fun r a b c ↦ (r, a, b, c)) ρ u₀ v t) Θ

theorem hopfWave_def (ρ u₀ v t : NonstdReal 1) (Θ : NonstdSchwartz 1) :
    hopfWave ρ u₀ v t Θ =
      Filter.Germ.map₂
        (fun (p : ℝ × ℝ × ℝ × ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) ↦
          realWaveSmoothMap p.1 p.2.1 p.2.2.1 p.2.2.2 g)
        (germMap4 (fun r a b c ↦ (r, a, b, c)) ρ u₀ v t) Θ := by
  unfold hopfWave; rfl

@[simp]
theorem hopfWave_coe (ρ_φ u₀_φ v_φ t_φ : TestSpace 1 → ℝ)
    (Θ_φ : TestSpace 1 → 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    hopfWave (ρ_φ : NonstdReal 1) (u₀_φ : NonstdReal 1) (v_φ : NonstdReal 1)
      (t_φ : NonstdReal 1) (Θ_φ : NonstdSchwartz 1) =
      ((fun φ ↦ realWaveSmoothMap (ρ_φ φ) (u₀_φ φ) (v_φ φ) (t_φ φ) (Θ_φ φ) :
        TestSpace 1 → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) ℂ) :
        NonstdSmooth 1 ⊤) := by
  unfold hopfWave; rfl

/-- Pointwise evaluation of `hopfWave` at a non-standard point $x \in {}^*\mathbb{R}$:
$u(x, t) = u_0 + \frac{A}{\rho}\Theta\bigl(\frac{x - vt}{\rho}\bigr)$
when $\Theta$ is real-valued. -/
theorem nonstdSmoothEval_hopfWave {m : ℕ} (ρ u₀ v t x : NonstdReal 1) {Θ : NonstdSchwartz 1}
    (hΘ : Θ ∈ nonstdHopfMomentSet m) :
    nonstdSmoothEval (hopfWave ρ u₀ v t Θ) (nonstdPointTopEquiv.symm (nonstdPointOfReal x)) =
      ofNonstdReal u₀ +
      ofNonstdReal (hopfAmplitude ρ u₀ v Θ / ρ) *
        nonstdSchwartzEval Θ (nonstdPointOfReal ((x - v * t) / ρ)) := by
  induction ρ using Filter.Germ.inductionOn with | h ρ_φ =>
  induction u₀ using Filter.Germ.inductionOn with | h u₀_φ =>
  induction v using Filter.Germ.inductionOn with | h v_φ =>
  induction t using Filter.Germ.inductionOn with | h t_φ =>
  induction x using Filter.Germ.inductionOn with | h x_φ =>
  induction Θ using Filter.Germ.inductionOn with | h Θ_φ =>
  rw [mem_nonstdHopfMomentSet_coe] at hΘ
  rw [hopfWave_coe, nonstdPointOfReal_coe, nonstdPointTopEquiv_symm_coe, nonstdSmoothEval_coe,
    hopfAmplitude_def, nonstdSchwartzSqIntegral_coe, ← Filter.Germ.coe_sub, ← Filter.Germ.coe_mul,
    ← Filter.Germ.coe_sub (f := x_φ), ← Filter.Germ.coe_div (g := ρ_φ),
    nonstdPointOfReal_coe, nonstdSchwartzEval_coe]
  change ((fun φ ↦ (realWaveSmoothMap (ρ_φ φ) (u₀_φ φ) (v_φ φ) (t_φ φ) (Θ_φ φ))
      ⟨euclidOneEquivReal.symm (x_φ φ), trivial⟩ : TestSpace 1 → ℂ) : NonstdComplex 1) =
    ((fun φ ↦ (u₀_φ φ : ℂ) +
      (((2 * ρ_φ φ * (v_φ φ - u₀_φ φ) /
          ∫ x : EuclideanSpace ℝ (Fin 1), (Θ_φ φ x).re ^ 2) / ρ_φ φ : ℝ) : ℂ) *
        Θ_φ φ (euclidOneEquivReal.symm ((x_φ φ - v_φ φ * t_φ φ) / ρ_φ φ)) :
      TestSpace 1 → ℂ) : NonstdComplex 1)
  refine Filter.Germ.coe_eq.mpr ?_
  filter_upwards [hΘ] with φ ⟨him, _⟩
  have hval : ((schwartzEuclidComplexToReal (Θ_φ φ) ((x_φ φ - v_φ φ * t_φ φ) / ρ_φ φ) : ℝ) : ℂ) =
      Θ_φ φ (euclidOneEquivReal.symm ((x_φ φ - v_φ φ * t_φ φ) / ρ_φ φ)) :=
    Complex.ext rfl (by simp [him _])
  change (realWaveProfile (ρ_φ φ) (u₀_φ φ) (v_φ φ) (t_φ φ)
      (2 * ρ_φ φ * (v_φ φ - u₀_φ φ) / ∫ y : ℝ, (schwartzEuclidComplexToReal (Θ_φ φ) y) ^ 2)
      (schwartzEuclidComplexToReal (Θ_φ φ)) (x_φ φ) : ℂ) = _
  unfold realWaveProfile
  rw [(integral_euclid_re_sq_eq (Θ_φ φ)).symm]
  push_cast; rw [hval]

/-- Time derivative $u_t(\cdot, t) \in {}^*\mathcal{E}(\mathbb{R})$ of the delta-like wave
$u(x, t) = u_0 + \frac{A}{\rho}\Theta\bigl(\frac{x - vt}{\rho}\bigr)$. -/
noncomputable def nonstdHopfTimeDeriv (ρ u₀ v t : NonstdReal 1) (Θ : NonstdSchwartz 1) :
    NonstdSmooth 1 (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) :=
  Filter.Germ.map₂
    (fun (p : ℝ × ℝ × ℝ × ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) ↦
      realWaveTimeDerivSmoothMap p.1 p.2.1 p.2.2.1 p.2.2.2 g)
    (germMap4 (fun r a b c ↦ (r, a, b, c)) ρ u₀ v t) Θ

theorem nonstdHopfTimeDeriv_def (ρ u₀ v t : NonstdReal 1) (Θ : NonstdSchwartz 1) :
    nonstdHopfTimeDeriv ρ u₀ v t Θ =
      Filter.Germ.map₂
        (fun (p : ℝ × ℝ × ℝ × ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) ↦
          realWaveTimeDerivSmoothMap p.1 p.2.1 p.2.2.1 p.2.2.2 g)
        (germMap4 (fun r a b c ↦ (r, a, b, c)) ρ u₀ v t) Θ := by
  unfold nonstdHopfTimeDeriv; rfl

@[simp]
theorem nonstdHopfTimeDeriv_coe (ρ_φ u₀_φ v_φ t_φ : TestSpace 1 → ℝ)
    (Θ_φ : TestSpace 1 → 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    nonstdHopfTimeDeriv (ρ_φ : NonstdReal 1) (u₀_φ : NonstdReal 1) (v_φ : NonstdReal 1)
      (t_φ : NonstdReal 1) (Θ_φ : NonstdSchwartz 1) =
      ((fun φ ↦ realWaveTimeDerivSmoothMap (ρ_φ φ) (u₀_φ φ) (v_φ φ) (t_φ φ) (Θ_φ φ) :
        TestSpace 1 → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) ℂ) :
        NonstdSmooth 1 ⊤) := by
  unfold nonstdHopfTimeDeriv; rfl

private lemma partialDerivCLM_realWaveSmoothMap (r u₀ v t : ℝ)
    (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ))
    (x : (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))) :
    SmoothMap.partialDerivCLM ℂ 0 (realWaveSmoothMap r u₀ v t g) x =
      let θ := schwartzEuclidComplexToReal g
      let a := 2 * r * (v - u₀) / ∫ y : ℝ, θ y ^ 2
      (((a / r) * (deriv θ ((x.1 0 - v * t) / r) * r⁻¹) : ℝ) : ℂ) := by
  rw [SmoothMap.partialDerivCLM_apply]
  dsimp only
  set θ := schwartzEuclidComplexToReal g
  set a := 2 * r * (v - u₀) / ∫ y : ℝ, θ y ^ 2
  have heq : fderivWithin ℝ (realWaveSmoothMap r u₀ v t g).extend
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1))) x.1 =
      fderiv ℝ ((fun z : ℝ ↦ (realWaveProfile r u₀ v t a θ z : ℂ)) ∘ ⇑euclidOneEquivReal)
        x.1 := by
    rw [SmoothMap.fderivWithin_extend_eq_of_eqOn (realWaveSmoothMap r u₀ v t g)
      (g := (fun z : ℝ ↦ (realWaveProfile r u₀ v t a θ z : ℂ)) ∘ ⇑euclidOneEquivReal)
      (fun _ ↦ rfl) x.2, TopologicalSpace.Opens.coe_top, fderivWithin_univ]
  rw [heq, ((realWaveProfile_hasDerivAt_x r u₀ v t a θ (x.1 0)).ofReal_comp.hasFDerivAt.comp
    x.1 euclidOneEquivReal.hasFDerivAt).fderiv]
  simp [ContinuousLinearMap.comp_apply, euclidOneEquivReal_apply]

/-- Transport identity $u_t = -v \, u_x$ (`main.tex:2084`). -/
theorem nonstdHopfTimeDeriv_eq (ρ u₀ v t : NonstdReal 1) (Θ : NonstdSchwartz 1) :
    nonstdHopfTimeDeriv ρ u₀ v t Θ =
      Filter.Germ.map₂
        (fun (c : ℝ) (g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) ℂ) ↦
          (-c : ℂ) • g)
        v (nonstdPartialDeriv 0 (hopfWave ρ u₀ v t Θ)) := by
  induction ρ using Filter.Germ.inductionOn with | h ρ_φ =>
  induction u₀ using Filter.Germ.inductionOn with | h u₀_φ =>
  induction v using Filter.Germ.inductionOn with | h v_φ =>
  induction t using Filter.Germ.inductionOn with | h t_φ =>
  induction Θ using Filter.Germ.inductionOn with | h Θ_φ =>
  rw [nonstdHopfTimeDeriv_coe, hopfWave_coe, nonstdPartialDeriv_coe]
  refine Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ ?_
  ext x
  change (realWaveTimeDerivSmoothMap (ρ_φ φ) (u₀_φ φ) (v_φ φ) (t_φ φ) (Θ_φ φ)) x =
    (-v_φ φ : ℂ) • SmoothMap.partialDerivCLM ℂ 0
      (realWaveSmoothMap (ρ_φ φ) (u₀_φ φ) (v_φ φ) (t_φ φ) (Θ_φ φ)) x
  rw [partialDerivCLM_realWaveSmoothMap]
  change (((_ / ρ_φ φ) * (deriv (schwartzEuclidComplexToReal (Θ_φ φ))
      ((x.1 0 - v_φ φ * t_φ φ) / ρ_φ φ) * (-v_φ φ / ρ_φ φ)) : ℝ) : ℂ) =
    (-v_φ φ : ℂ) • (((_ / ρ_φ φ) * (deriv (schwartzEuclidComplexToReal (Θ_φ φ))
      ((x.1 0 - v_φ φ * t_φ φ) / ρ_φ φ) * (ρ_φ φ)⁻¹) : ℝ) : ℂ)
  rw [smul_eq_mul]; push_cast; ring

/-- The Hopf PDE residual $u_t(\cdot, t) + u(\cdot, t) u_x(\cdot, t) \in
{}^*\mathcal{E}(\mathbb{R})$ (`main.tex:2084`). -/
noncomputable def hopfResidual (ρ u₀ v t : NonstdReal 1) (Θ : NonstdSchwartz 1) :
    NonstdSmooth 1 (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) :=
  nonstdHopfTimeDeriv ρ u₀ v t Θ +
    hopfWave ρ u₀ v t Θ * nonstdPartialDeriv 0 (hopfWave ρ u₀ v t Θ)

theorem hopfResidual_def (ρ u₀ v t : NonstdReal 1) (Θ : NonstdSchwartz 1) :
    hopfResidual ρ u₀ v t Θ =
      nonstdHopfTimeDeriv ρ u₀ v t Θ +
        hopfWave ρ u₀ v t Θ * nonstdPartialDeriv 0 (hopfWave ρ u₀ v t Θ) := by
  unfold hopfResidual; rfl

private lemma integrable_schwartz_mul_pow (θ : 𝓢(ℝ, ℝ)) (n : ℕ) :
    Integrable (fun y : ℝ ↦ θ y * y ^ n) := by
  refine ((θ.integrable_pow_mul_norm_iteratedFDeriv (μ := volume) n 0).mono'
    (θ.continuous.mul (continuous_pow n)).aestronglyMeasurable (.of_forall fun y ↦ ?_))
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, norm_iteratedFDeriv_zero, mul_comm, le_rfl]

private lemma integrable_schwartz_sq_mul_pow (θ : 𝓢(ℝ, ℝ)) (n : ℕ) :
    Integrable (fun y : ℝ ↦ θ y ^ 2 * y ^ n) := by
  refine ((θ.integrable_norm_pow_mul_norm_sq (μ := volume) n).mono'
    ((θ.continuous.pow 2).mul (continuous_pow n)).aestronglyMeasurable (.of_forall fun y ↦ ?_))
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm, le_rfl]

/-- Moment vanishing identity (`main.tex:2127-2143`): for $\Theta \in {}^*S_m$, $0 < \rho$, and
$A = \frac{2\rho(v - u_0)}{\int \Theta^2}$,
$$
\int_{\mathbb{R}} \left[(v - u_0) A \Theta(y) - \frac{A^2}{2\rho}\Theta^2(y)\right] y^n\,dy = 0
\quad (0 \le n \le m).
$$
-/
theorem hopf_moment_vanishing {m : ℕ} {ρ u₀ v : NonstdReal 1} (hρ0 : 0 < ρ)
    {Θ : NonstdSchwartz 1} (hΘ : Θ ∈ nonstdHopfMomentSet m) {n : ℕ} (hn : n ≤ m) :
    let A := hopfAmplitude ρ u₀ v Θ
    Filter.Germ.map₂
      (fun (p : ℝ × ℝ × ℝ × ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) ↦
        let θ := schwartzEuclidComplexToReal g
        ∫ y : ℝ, ((p.2.2.1 - p.2.1) * p.2.2.2 * θ y -
          p.2.2.2 ^ 2 / (2 * p.1) * θ y ^ 2) * y ^ n)
      (germMap4 (fun r u w a ↦ (r, u, w, a)) ρ u₀ v A) Θ = 0 := by
  intro A
  induction ρ using Filter.Germ.inductionOn with | h ρ_φ =>
  induction u₀ using Filter.Germ.inductionOn with | h u₀_φ =>
  induction v using Filter.Germ.inductionOn with | h v_φ =>
  induction Θ using Filter.Germ.inductionOn with | h Θ_φ =>
  rw [mem_nonstdHopfMomentSet_coe] at hΘ
  rw [Filter.Germ.coe_pos] at hρ0
  have hA : A = ((fun φ ↦ 2 * ρ_φ φ * (v_φ φ - u₀_φ φ) /
      ∫ y : ℝ, (schwartzEuclidComplexToReal (Θ_φ φ) y) ^ 2 : TestSpace 1 → ℝ) : NonstdReal 1) := by
    dsimp [A]; rw [hopfAmplitude_def, nonstdSchwartzSqIntegral_coe]
    refine Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ ?_
    change 2 * ρ_φ φ * (v_φ φ - u₀_φ φ) /
        ∫ x : EuclideanSpace ℝ (Fin 1), (Θ_φ φ x).re ^ 2 = _
    rw [integral_euclid_re_sq_eq]
  rw [hA]
  change ((fun φ ↦
      let θ := schwartzEuclidComplexToReal (Θ_φ φ)
      let a := 2 * ρ_φ φ * (v_φ φ - u₀_φ φ) / ∫ y : ℝ, θ y ^ 2
      ∫ y : ℝ, ((v_φ φ - u₀_φ φ) * a * θ y -
        a ^ 2 / (2 * ρ_φ φ) * θ y ^ 2) * y ^ n : TestSpace 1 → ℝ) : NonstdReal 1) = 0
  rw [← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
  filter_upwards [hρ0, hΘ] with φ hr0 ⟨_, hmom⟩
  dsimp only
  set θ := schwartzEuclidComplexToReal (Θ_φ φ)
  set a := 2 * ρ_φ φ * (v_φ φ - u₀_φ φ) / ∫ y : ℝ, θ y ^ 2
  have hsq_pos : 0 < ∫ y : ℝ, θ y ^ 2 := hopfMomentSet_integral_sq_pos hmom
  have hrew : (fun y : ℝ ↦ ((v_φ φ - u₀_φ φ) * a * θ y -
      a ^ 2 / (2 * ρ_φ φ) * θ y ^ 2) * y ^ n) =
      fun y : ℝ ↦ ((v_φ φ - u₀_φ φ) * a) * (θ y * y ^ n) -
        (a ^ 2 / (2 * ρ_φ φ)) * (θ y ^ 2 * y ^ n) := by ext y; ring
  rw [hrew, integral_sub ((integrable_schwartz_mul_pow θ n).const_mul _)
    ((integrable_schwartz_sq_mul_pow θ n).const_mul _), integral_const_mul, integral_const_mul,
    hmom.2 n hn]
  have hcoeff : a ^ 2 / (2 * ρ_φ φ) = (v_φ φ - u₀_φ φ) * a / ∫ y : ℝ, θ y ^ 2 := by
    dsimp [a]; field_simp [hr0.ne', hsq_pos.ne']
  rw [hcoeff, Pi.zero_apply]; ring

/-- The integrand kernel $(v - u_0) a \theta(y) - \frac{a^2}{2r}\theta(y)^2$ in the Taylor
expansion of the Hopf PDE residual. -/
noncomputable def hopfKernel (r u₀ v a : ℝ) (θ : 𝓢(ℝ, ℝ)) (y : ℝ) : ℝ :=
  (v - u₀) * a * θ y - a ^ 2 / (2 * r) * θ y ^ 2

theorem hopfKernel_def (r u₀ v a : ℝ) (θ : 𝓢(ℝ, ℝ)) (y : ℝ) :
    hopfKernel r u₀ v a θ y = (v - u₀) * a * θ y - a ^ 2 / (2 * r) * θ y ^ 2 := by
  unfold hopfKernel; rfl

@[simp]
theorem hopfKernel_apply (r u₀ v a : ℝ) (θ : 𝓢(ℝ, ℝ)) (y : ℝ) :
    hopfKernel r u₀ v a θ y = (v - u₀) * a * θ y - a ^ 2 / (2 * r) * θ y ^ 2 := by
  unfold hopfKernel; rfl

private lemma integrable_hopfKernel_mul_pow (r u₀ v a : ℝ) (θ : 𝓢(ℝ, ℝ)) (n : ℕ) :
    Integrable (fun y : ℝ ↦ hopfKernel r u₀ v a θ y * y ^ n) := by
  have heq : (fun y : ℝ ↦ hopfKernel r u₀ v a θ y * y ^ n) =
      fun y : ℝ ↦ ((v - u₀) * a) * (θ y * y ^ n) - (a ^ 2 / (2 * r)) * (θ y ^ 2 * y ^ n) := by
    ext y; unfold hopfKernel; ring
  rw [heq]
  exact ((integrable_schwartz_mul_pow θ n).const_mul _).sub
    ((integrable_schwartz_sq_mul_pow θ n).const_mul _)

private lemma hopf_ibp_and_subst {r u₀ v t a : ℝ} (hr : 0 < r) (θ : 𝓢(ℝ, ℝ))
    {ψ : ℝ → ℂ} (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ) :
    (∫ x : ℝ, ((((a / r) * (deriv θ ((x - v * t) / r) * (-v / r)) +
        realWaveProfile r u₀ v t a θ x *
          ((a / r) * (deriv θ ((x - v * t) / r) * r⁻¹)) : ℝ) : ℂ) * ψ x)) =
      ∫ y : ℝ, (hopfKernel r u₀ v a θ y : ℂ) * deriv ψ (v * t + r * y) := by
  let U : ℝ → ℂ := fun x ↦
    (((v - u₀) * (a / r) * θ ((x - v * t) / r) -
      (a ^ 2 / (2 * r ^ 2)) * θ ((x - v * t) / r) ^ 2 : ℝ) : ℂ)
  let U' : ℝ → ℂ := fun x ↦
    (((v - u₀) * (a / r) * (deriv θ ((x - v * t) / r) * r⁻¹) -
      (a ^ 2 / (2 * r ^ 2)) * (2 * θ ((x - v * t) / r) *
        (deriv θ ((x - v * t) / r) * r⁻¹)) : ℝ) : ℂ)
  have haff_cont : Continuous (fun x : ℝ ↦ (x - v * t) / r) :=
    (continuous_id.sub continuous_const).div_const r
  have hdθ : Continuous (deriv θ) :=
    ((contDiff_infty_iff_fderiv.mp ((θ.smooth (⊤ : ℕ∞)).of_le (by decide))).2.clm_apply
      contDiff_const).continuous
  have hU_cont : Continuous U := Complex.continuous_ofReal.comp
    ((continuous_const.mul (θ.continuous.comp haff_cont)).sub
      (continuous_const.mul ((θ.continuous.comp haff_cont).pow 2)))
  have hU'_cont : Continuous U' := Complex.continuous_ofReal.comp
    ((continuous_const.mul ((hdθ.comp haff_cont).mul continuous_const)).sub
      (continuous_const.mul ((continuous_const.mul (θ.continuous.comp haff_cont)).mul
        ((hdθ.comp haff_cont).mul continuous_const))))
  have hU_deriv : ∀ x : ℝ, HasDerivAt U (U' x) x := fun x ↦ by
    have haff : HasDerivAt (fun z : ℝ ↦ (z - v * t) / r) r⁻¹ x := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const (v * t)).mul_const r⁻¹
    have hθ : HasDerivAt θ (deriv θ ((x - v * t) / r)) ((x - v * t) / r) :=
      ((θ.smooth (⊤ : ℕ∞)).differentiable (by decide)).differentiableAt.hasDerivAt
    have hcomp := hθ.comp x haff
    exact (((hcomp.const_mul ((v - u₀) * (a / r))).sub
      ((hcomp.pow 2).const_mul (a ^ 2 / (2 * r ^ 2)))).ofReal_comp).congr_deriv (by
      dsimp [U']; push_cast; ring)
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (deriv ψ x) x := fun x ↦
    ((hψ_smooth.differentiable (by decide)).differentiableAt).hasDerivAt
  have hψ'_cont : Continuous (deriv ψ) :=
    ((contDiff_infty_iff_fderiv.mp hψ_smooth).2.clm_apply contDiff_const).continuous
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := U) (u' := U') (v := ψ) (v' := deriv ψ)
    (fun x _ ↦ hU_deriv x) (fun x _ ↦ hψ_deriv x)
    ((hU_cont.mul hψ'_cont).integrable_of_hasCompactSupport hψ_supp.deriv.mul_left)
    ((hU'_cont.mul hψ_smooth.continuous).integrable_of_hasCompactSupport hψ_supp.mul_left)
    ((hU_cont.mul hψ_smooth.continuous).integrable_of_hasCompactSupport hψ_supp.mul_left)
  have hlhs_eq : (∫ x : ℝ, ((((a / r) * (deriv θ ((x - v * t) / r) * (-v / r)) +
      realWaveProfile r u₀ v t a θ x *
        ((a / r) * (deriv θ ((x - v * t) / r) * r⁻¹)) : ℝ) : ℂ) * ψ x)) =
      -∫ x : ℝ, U' x * ψ x := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp [U', realWaveProfile]; push_cast; field_simp [hr.ne']; ring
  rw [hlhs_eq, ← hibp]
  have hshift := integral_add_right_eq_self (μ := volume) (fun x : ℝ ↦ U x * deriv ψ x) (v * t)
  have hscale := MeasureTheory.Measure.integral_comp_mul_left
    (fun z : ℝ ↦ U (v * t + z) * deriv ψ (v * t + z)) r
  have hcomb : (∫ x : ℝ, U x * deriv ψ x) =
      r • ∫ y : ℝ, U (v * t + r * y) * deriv ψ (v * t + r * y) := by
    rw [← hshift, show (∫ x : ℝ, U (x + v * t) * deriv ψ (x + v * t)) =
        ∫ z : ℝ, U (v * t + z) * deriv ψ (v * t + z) by congr 1; ext z; rw [add_comm],
      hscale, abs_of_pos (inv_pos.mpr hr), smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [hcomb, Complex.real_smul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp [U, hopfKernel]
  rw [show (v * t + r * y - v * t) / r = y by field_simp [hr.ne']; ring]
  push_cast; field_simp [hr.ne']

/-- The $m$-th Taylor remainder $R_m(\tau)$ in the distributional pairing of `hopfResidual`
against a test function $\tau \in \mathcal{D}(\mathbb{R})$ (`main.tex:2120-2124`). -/
noncomputable def hopfTaylorRemainder (ρ u₀ v t : NonstdReal 1) (Θ : NonstdSchwartz 1)
    (τ : TestSpace 1) (m : ℕ) : NonstdComplex 1 :=
  let ψ : ℝ → ℂ := fun x ↦ τ (euclidOneEquivReal.symm x)
  Filter.Germ.map₂
    (fun (p : ℝ × ℝ × ℝ × ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) ↦
      let θ := schwartzEuclidComplexToReal g
      let a := 2 * p.1 * (p.2.2.1 - p.2.1) / ∫ y : ℝ, θ y ^ 2
      ∫ y : ℝ, (hopfKernel p.1 p.2.1 p.2.2.1 a θ y : ℂ) *
        (deriv ψ (p.2.2.1 * p.2.2.2 + p.1 * y) -
          taylorWithinEval (deriv ψ) m Set.univ (p.2.2.1 * p.2.2.2)
            (p.2.2.1 * p.2.2.2 + p.1 * y)))
    (germMap4 (fun r u w s ↦ (r, u, w, s)) ρ u₀ v t) Θ

theorem hopfTaylorRemainder_def (ρ u₀ v t : NonstdReal 1) (Θ : NonstdSchwartz 1)
    (τ : TestSpace 1) (m : ℕ) :
    hopfTaylorRemainder ρ u₀ v t Θ τ m =
      let ψ : ℝ → ℂ := fun x ↦ τ (euclidOneEquivReal.symm x)
      Filter.Germ.map₂
        (fun (p : ℝ × ℝ × ℝ × ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) ↦
          let θ := schwartzEuclidComplexToReal g
          let a := 2 * p.1 * (p.2.2.1 - p.2.1) / ∫ y : ℝ, θ y ^ 2
          ∫ y : ℝ, (hopfKernel p.1 p.2.1 p.2.2.1 a θ y : ℂ) *
            (deriv ψ (p.2.2.1 * p.2.2.2 + p.1 * y) -
              taylorWithinEval (deriv ψ) m Set.univ (p.2.2.1 * p.2.2.2)
                (p.2.2.1 * p.2.2.2 + p.1 * y)))
        (germMap4 (fun r u w s ↦ (r, u, w, s)) ρ u₀ v t) Θ := by
  unfold hopfTaylorRemainder; rfl

private lemma taylorWithinEval_univ_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E) (m : ℕ) (z₀ z : ℝ) :
    taylorWithinEval h m Set.univ z₀ z =
      ∑ n ∈ Finset.range (m + 1),
        (((Nat.factorial n : ℝ))⁻¹ * (z - z₀) ^ n) • iteratedDeriv n h z₀ := by
  induction m with
  | zero => simp [taylor_within_zero_eval]
  | succ m ih =>
    rw [taylorWithinEval_succ, Finset.sum_range_succ, ih, iteratedDerivWithin_univ]
    congr 1; rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((m + 1 : ℕ) : ℝ), mul_inv]
    congr 1; rw [Nat.cast_add, Nat.cast_one, mul_inv, mul_comm ((m.factorial : ℝ))⁻¹]

private lemma hopfKernel_mul_taylor_expand (r u₀ v a : ℝ) (θ : 𝓢(ℝ, ℝ)) (ψ : ℝ → ℂ)
    (m : ℕ) (z₀ : ℝ) :
    (fun y : ℝ ↦ (hopfKernel r u₀ v a θ y : ℂ) *
        taylorWithinEval (deriv ψ) m Set.univ z₀ (z₀ + r * y)) =
      fun y : ℝ ↦ ∑ n ∈ Finset.range (m + 1),
        ((((Nat.factorial n : ℝ))⁻¹ * r ^ n : ℝ) • iteratedDeriv n (deriv ψ) z₀) *
          ((hopfKernel r u₀ v a θ y * y ^ n : ℝ) : ℂ) := by
  ext y
  rw [taylorWithinEval_univ_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show z₀ + r * y - z₀ = r * y by ring, mul_pow, Complex.real_smul, Complex.real_smul]
  push_cast; ring

/-- **Integration-by-Parts and Taylor Remainder Identity** (`main.tex:2096-2124`):
for every $\tau \in \mathcal{D}(\mathbb{R})$, $u_0, v \in {}^*\mathbb{R}$, $t \in \mathbb{R}$, and
every $m \in \mathbb{N}$ with $\Theta \in \overline{S}_m$ (and $\rho > 0$),
$$
\int_{\mathbb{R}} \left[u_t(x, t) + u(x, t) u_x(x, t)\right] \tau(x)\,dx = R_m(\tau).
$$
-/
theorem hopf_taylor_remainder_identity {m : ℕ} {ρ u₀ v : NonstdReal 1} (hρ0 : 0 < ρ)
    {Θ : NonstdSchwartz 1} (hΘ : Θ ∈ hopfInternalMomentSet ρ m)
    (t : ℝ) (τ : TestSpace 1) :
    nonstdIntegralTop
        (hopfResidual ρ u₀ v (ofReal (d := 1) t) Θ * ofSmoothMap (TestSpace.toSmoothMap τ)) =
      hopfTaylorRemainder ρ u₀ v (ofReal (d := 1) t) Θ τ m := by
  have hmomΘ : Θ ∈ nonstdHopfMomentSet m := (mem_hopfInternalMomentSet_iff.mp hΘ).1
  have hvan : ∀ n ≤ m,
      Filter.Germ.map₂
        (fun (p : ℝ × ℝ × ℝ × ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) ↦
          let θ := schwartzEuclidComplexToReal g
          ∫ y : ℝ, ((p.2.2.1 - p.2.1) * p.2.2.2 * θ y -
            p.2.2.2 ^ 2 / (2 * p.1) * θ y ^ 2) * y ^ n)
        (germMap4 (fun r u w a ↦ (r, u, w, a)) ρ u₀ v (hopfAmplitude ρ u₀ v Θ)) Θ = 0 :=
    fun n hn ↦ hopf_moment_vanishing hρ0 hmomΘ hn
  rw [hopfResidual_def, nonstdHopfTimeDeriv_eq, hopfTaylorRemainder_def]
  induction ρ using Filter.Germ.inductionOn with | h ρ_φ =>
  induction u₀ using Filter.Germ.inductionOn with | h u₀_φ =>
  induction v using Filter.Germ.inductionOn with | h v_φ =>
  induction Θ using Filter.Germ.inductionOn with | h Θ_φ =>
  rw [Filter.Germ.coe_pos] at hρ0
  rw [mem_nonstdHopfMomentSet_coe] at hmomΘ
  let ψ : ℝ → ℂ := fun x ↦ τ (euclidOneEquivReal.symm x)
  have hψ_smooth : ContDiff ℝ ∞ ψ := τ.contDiff.comp euclidOneEquivReal.symm.contDiff
  have hψ_supp : HasCompactSupport ψ :=
    τ.hasCompactSupport.comp_homeomorph euclidOneEquivReal.symm.toHomeomorph
  have hvan_ev : ∀ᶠ φ in (basicUltrafilter 1 : Filter (TestSpace 1)),
      ∀ n ≤ m,
        let θ := schwartzEuclidComplexToReal (Θ_φ φ)
        let a := 2 * ρ_φ φ * (v_φ φ - u₀_φ φ) / ∫ y : ℝ, θ y ^ 2
        (∫ y : ℝ, hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y * y ^ n) = 0 := by
    have hfin : ∀ᶠ φ in (basicUltrafilter 1 : Filter (TestSpace 1)),
        ∀ n ∈ Finset.range (m + 1),
          let θ := schwartzEuclidComplexToReal (Θ_φ φ)
          let a := 2 * ρ_φ φ * (v_φ φ - u₀_φ φ) / ∫ y : ℝ, θ y ^ 2
          (∫ y : ℝ, hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y * y ^ n) = 0 := by
      rw [Filter.eventually_all_finset]
      intro n hn
      have hvn := hvan n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      rw [hopfAmplitude_def, nonstdSchwartzSqIntegral_coe] at hvn
      have hvn_eq := Filter.Germ.coe_eq.mp (hvn.trans (Filter.Germ.coe_zero).symm)
      filter_upwards [hvn_eq] with φ hφ
      dsimp only [hopfKernel] at hφ ⊢
      rwa [integral_euclid_re_sq_eq] at hφ
    exact hfin.mono fun φ hφ n hn ↦ hφ n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have ht_coe : ofReal (d := 1) t = ((fun _ : TestSpace 1 ↦ t) : NonstdReal 1) := rfl
  rw [ht_coe, hopfWave_coe, nonstdPartialDeriv_coe, ofSmoothMap_apply]
  change nonstdIntegralTop
      ((fun φ ↦ ((-v_φ φ : ℂ) • SmoothMap.partialDerivCLM ℂ 0
          (realWaveSmoothMap (ρ_φ φ) (u₀_φ φ) (v_φ φ) t (Θ_φ φ)) +
        realWaveSmoothMap (ρ_φ φ) (u₀_φ φ) (v_φ φ) t (Θ_φ φ) *
          SmoothMap.partialDerivCLM ℂ 0
            (realWaveSmoothMap (ρ_φ φ) (u₀_φ φ) (v_φ φ) t (Θ_φ φ))) *
        TestSpace.toSmoothMap τ :
        TestSpace 1 → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) ℂ) :
        NonstdSmooth 1 ⊤) = _
  rw [nonstdIntegralTop_coe]
  refine Filter.Germ.coe_eq.mpr ?_
  filter_upwards [hρ0, hmomΘ, hvan_ev] with φ hr0 ⟨_, _⟩ hvanφ
  set θ := schwartzEuclidComplexToReal (Θ_φ φ)
  set a := 2 * ρ_φ φ * (v_φ φ - u₀_φ φ) / ∫ y : ℝ, θ y ^ 2
  have hint_top : (∫ x : EuclideanSpace ℝ (Fin 1),
      (((-v_φ φ : ℂ) • SmoothMap.partialDerivCLM ℂ 0
          (realWaveSmoothMap (ρ_φ φ) (u₀_φ φ) (v_φ φ) t (Θ_φ φ)) +
        realWaveSmoothMap (ρ_φ φ) (u₀_φ φ) (v_φ φ) t (Θ_φ φ) *
          SmoothMap.partialDerivCLM ℂ 0
            (realWaveSmoothMap (ρ_φ φ) (u₀_φ φ) (v_φ φ) t (Θ_φ φ))) *
        TestSpace.toSmoothMap τ).extend x) =
      ∫ x : ℝ, ((((a / ρ_φ φ) * (deriv θ ((x - v_φ φ * t) / ρ_φ φ) * (-v_φ φ / ρ_φ φ)) +
        realWaveProfile (ρ_φ φ) (u₀_φ φ) (v_φ φ) t a θ x *
          ((a / ρ_φ φ) * (deriv θ ((x - v_φ φ * t) / ρ_φ φ) * (ρ_φ φ)⁻¹)) : ℝ) : ℂ) *
        ψ x) := by
    rw [← integral_euclidOne_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [SmoothMap.extend_apply_of_mem _ (Set.mem_univ x)]
    change (((-v_φ φ : ℂ) • SmoothMap.partialDerivCLM ℂ 0
          (realWaveSmoothMap (ρ_φ φ) (u₀_φ φ) (v_φ φ) t (Θ_φ φ)) ⟨x, Set.mem_univ x⟩ +
        realWaveSmoothMap (ρ_φ φ) (u₀_φ φ) (v_φ φ) t (Θ_φ φ) ⟨x, Set.mem_univ x⟩ *
          SmoothMap.partialDerivCLM ℂ 0
            (realWaveSmoothMap (ρ_φ φ) (u₀_φ φ) (v_φ φ) t (Θ_φ φ)) ⟨x, Set.mem_univ x⟩) *
        TestSpace.toSmoothMap τ ⟨x, Set.mem_univ x⟩) = _
    rw [partialDerivCLM_realWaveSmoothMap, TestSpace.toSmoothMap_apply]
    have hx_symm : euclidOneEquivReal.symm (x.ofLp 0) = x :=
      euclidOneEquivReal.symm_apply_apply x
    dsimp [ψ]
    rw [hx_symm]
    change (((-v_φ φ : ℂ) * (((a / ρ_φ φ) *
        (deriv θ ((x 0 - v_φ φ * t) / ρ_φ φ) * (ρ_φ φ)⁻¹) : ℝ) : ℂ) +
      (realWaveProfile (ρ_φ φ) (u₀_φ φ) (v_φ φ) t a θ (x 0) : ℂ) *
        (((a / ρ_φ φ) * (deriv θ ((x 0 - v_φ φ * t) / ρ_φ φ) * (ρ_φ φ)⁻¹) : ℝ) : ℂ)) *
        τ x) = _
    push_cast; ring
  rw [hint_top, hopf_ibp_and_subst hr0 θ hψ_smooth hψ_supp]
  have hpoly_int : Integrable (fun y : ℝ ↦ (hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y : ℂ) *
      taylorWithinEval (deriv ψ) m Set.univ (v_φ φ * t) (v_φ φ * t + ρ_φ φ * y)) := by
    rw [hopfKernel_mul_taylor_expand]
    exact MeasureTheory.integrable_finsetSum _ fun n _ ↦
      ((integrable_hopfKernel_mul_pow (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ n).ofReal).const_mul _
  have hpoly_zero : (∫ y : ℝ, (hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y : ℂ) *
      taylorWithinEval (deriv ψ) m Set.univ (v_φ φ * t) (v_φ φ * t + ρ_φ φ * y)) = 0 := by
    rw [hopfKernel_mul_taylor_expand, MeasureTheory.integral_finsetSum _ fun n _ ↦
      ((integrable_hopfKernel_mul_pow (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ n).ofReal).const_mul _]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [integral_const_mul, integral_complex_ofReal,
      hvanφ n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), Complex.ofReal_zero, mul_zero]
  have h1 : Integrable (fun y : ℝ ↦ (hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y : ℂ) *
      deriv ψ (v_φ φ * t + ρ_φ φ * y)) := by
    have hψ'_cont : Continuous (deriv ψ) :=
      ((contDiff_infty_iff_fderiv.mp hψ_smooth).2.clm_apply contDiff_const).continuous
    obtain ⟨C, hC⟩ := hψ_supp.deriv.isCompact.exists_bound_of_continuousOn hψ'_cont.continuousOn
    have hC_all : ∀ x : ℝ, ‖deriv ψ x‖ ≤ max C 0 := fun x ↦ by
      by_cases hx : x ∈ tsupport (deriv ψ)
      · exact (hC x hx).trans (le_max_left _ _)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    refine ((integrable_hopfKernel_mul_pow (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ 0).norm.mul_const
      (max C 0)).mono' ?_ (.of_forall fun y ↦ ?_)
    · exact ((Complex.continuous_ofReal.comp ((continuous_const.mul θ.continuous).sub
        (continuous_const.mul (θ.continuous.pow 2)))).mul (hψ'_cont.comp
          (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, pow_zero, mul_one]
      exact mul_le_mul_of_nonneg_left (hC_all _) (abs_nonneg _)
  have hrew_sub : (fun y : ℝ ↦ (hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y : ℂ) *
      (deriv ψ (v_φ φ * t + ρ_φ φ * y) -
        taylorWithinEval (deriv ψ) m Set.univ (v_φ φ * t) (v_φ φ * t + ρ_φ φ * y))) =
      fun y : ℝ ↦ (hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y : ℂ) *
        deriv ψ (v_φ φ * t + ρ_φ φ * y) -
        (hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y : ℂ) *
          taylorWithinEval (deriv ψ) m Set.univ (v_φ φ * t) (v_φ φ * t + ρ_φ φ * y) := by
    ext y; ring
  change (∫ y : ℝ, (hopfKernel (ρ_φ φ) (u₀_φ φ) (v_φ φ) a θ y : ℂ) *
      deriv ψ (v_φ φ * t + ρ_φ φ * y)) = _
  dsimp only [ψ]
  rw [hrew_sub, integral_sub h1 hpoly_int, hpoly_zero, sub_zero]

end Papers.arxiv_0809_4322
