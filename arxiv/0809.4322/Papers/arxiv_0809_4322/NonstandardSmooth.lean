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
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Papers.arxiv_0809_4322.InternalSetsAndSaturation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Non-Standard Smooth Functions and Weak Equalities

Formalization of Sections 8 ("Non-Standard Smooth Functions"), 9 ("Internal Sets and Saturation
Principle in ${}^*\mathcal{E}(\mathbb{R}^d)$"), and 10 ("Weak Equality") of Guy Berger,
"Non-Standard Analysis, Multiplication of Schwartz Distributions and Delta-Like Solution of Hopf's
Equation" (`arXiv:0809.4322v2`). We define the internal smooth function space
${}^*\mathcal{E}(\Omega)$, internal point evaluation and its equivalence-class characterization,
standard embeddings of $\mathcal{E}(\Omega)$, $\mathcal{D}(\mathbb{R}^d)$, and
${}^*\mathcal{S}(\mathbb{R}^d)$, lifted partial and multi-index differentiation,
$*$-integrability and non-standard integration, countable saturation in
${}^*\mathcal{E}(\Omega)$, the external classes of finite, infinitesimal, $\rho$-moderate,
$\rho$-null, $\rho$-finite, $\rho$-infinitesimal, and $\rho$-constant smooth functions, and the
seven weak equality relations together with proofs that each forms an equivalence relation.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_0809_4322

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions SchwartzMap Topology

/-! ## 1. Non-Standard Points and Non-Standard Smooth Functions -/

/-- The non-standard extension ${}^*\Omega = \Omega^{\mathcal{D}(\mathbb{R}^d)} /
{\sim_{\mathcal{U}}}$ of an open subset $\Omega \subseteq \mathbb{R}^d$. -/
abbrev NonstdPoint (d : ℕ) [NeZero d] (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  Filter.Germ (basicUltrafilter d : Filter (TestSpace d)) Ω

/-- The non-standard Euclidean space ${}^*\mathbb{R}^d = (\mathbb{R}^d)^{\mathcal{D}(\mathbb{R}^d)}
/ {\sim_{\mathcal{U}}}$. -/
abbrev NonstdPointSpace (d : ℕ) [NeZero d] : Type :=
  Filter.Germ (basicUltrafilter d : Filter (TestSpace d)) (EuclideanSpace ℝ (Fin d))

/-- The space ${}^*\mathcal{E}(\Omega) = \mathcal{E}(\Omega)^{\mathcal{D}(\mathbb{R}^d)} /
{\sim_{\mathcal{U}}}$ of non-standard (internal) smooth functions on $\Omega$
(`Definition D: non-standard smooth functions` and `Remark R: equivalent def of *E`). -/
abbrev NonstdSmooth (d : ℕ) [NeZero d] (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  Filter.Germ (basicUltrafilter d : Filter (TestSpace d)) (SmoothMap Ω ℂ)

/-- The space ${}^*\mathcal{S}(\mathbb{R}^d) = \mathcal{S}(\mathbb{R}^d)^{\mathcal{D}(\mathbb{R}^d)}
/ {\sim_{\mathcal{U}}}$ of non-standard Schwartz functions on $\mathbb{R}^d$. -/
abbrev NonstdSchwartz (d : ℕ) [NeZero d] : Type :=
  Filter.Germ (basicUltrafilter d : Filter (TestSpace d)) 𝓢(EuclideanSpace ℝ (Fin d), ℂ)

section PointsAndFunctions

variable {d : ℕ} [NeZero d]

/-- Canonical equivalence between ${}^*\top$ and ${}^*\mathbb{R}^d$. -/
noncomputable def nonstdPointTopEquiv :
    NonstdPoint d (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ≃ NonstdPointSpace d where
  toFun := Filter.Germ.map fun x : (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↦ x.1
  invFun := Filter.Germ.map fun x : EuclideanSpace ℝ (Fin d) ↦
    (⟨x, Set.mem_univ x⟩ : (⊤ : Opens (EuclideanSpace ℝ (Fin d))))
  left_inv x := Filter.Germ.inductionOn x fun _ ↦ rfl
  right_inv x := Filter.Germ.inductionOn x fun _ ↦ rfl

@[simp]
theorem nonstdPointTopEquiv_coe (X : TestSpace d → (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :
    nonstdPointTopEquiv (X : NonstdPoint d ⊤) =
      ((fun φ ↦ (X φ).1 : TestSpace d → EuclideanSpace ℝ (Fin d)) : NonstdPointSpace d) := by
  unfold nonstdPointTopEquiv; rfl

@[simp]
theorem nonstdPointTopEquiv_symm_coe (X : TestSpace d → EuclideanSpace ℝ (Fin d)) :
    nonstdPointTopEquiv.symm (X : NonstdPointSpace d) =
      ((fun φ ↦ (⟨X φ, Set.mem_univ (X φ)⟩ : (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :
        TestSpace d → (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) : NonstdPoint d ⊤) := by
  unfold nonstdPointTopEquiv; rfl

/-- Lifted $i$-th coordinate projection ${}^*\mathbb{R}^d \to {}^*\mathbb{R}$. -/
noncomputable def nonstdCoord (i : Fin d) (x : NonstdPointSpace d) : NonstdReal d :=
  Filter.Germ.map (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) x

theorem nonstdCoord_def (i : Fin d) :
    nonstdCoord (d := d) i = Filter.Germ.map (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) := by
  unfold nonstdCoord; rfl

@[simp]
theorem nonstdCoord_coe (i : Fin d) (X : TestSpace d → EuclideanSpace ℝ (Fin d)) :
    nonstdCoord i (X : NonstdPointSpace d) =
      ((fun φ ↦ X φ i : TestSpace d → ℝ) : NonstdReal d) := by
  unfold nonstdCoord; rfl

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Canonical embedding $\mathcal{E}(\Omega) \hookrightarrow {}^*\mathcal{E}(\Omega)$ mapping
$f \mapsto {}^*f = \langle f \rangle$ (`main.tex:1283-1286`). -/
noncomputable def ofSmoothMap : SmoothMap Ω ℂ →+* NonstdSmooth d Ω :=
  Filter.Germ.constRingHom

theorem ofSmoothMap_def :
    (ofSmoothMap (d := d) (Ω := Ω) : SmoothMap Ω ℂ → NonstdSmooth d Ω) =
      Filter.Germ.const := by
  unfold ofSmoothMap; rfl

@[simp]
theorem ofSmoothMap_apply (f : SmoothMap Ω ℂ) :
    ofSmoothMap (d := d) f = (f : NonstdSmooth d Ω) := by
  unfold ofSmoothMap; rfl

theorem ofSmoothMap_injective : Function.Injective (ofSmoothMap (d := d) (Ω := Ω)) :=
  fun _ _ h ↦ Filter.Germ.const_inj.mp h

theorem ofSmoothMap_inj {f g : SmoothMap Ω ℂ} :
    ofSmoothMap (d := d) f = ofSmoothMap (d := d) g ↔ f = g :=
  ofSmoothMap_injective.eq_iff

theorem ofSmoothMap_smul (c : ℂ) (f : SmoothMap Ω ℂ) :
    ofSmoothMap (d := d) (c • f) = c • ofSmoothMap (d := d) f := by
  unfold ofSmoothMap; rfl

/-- Internal evaluation $\langle f_\varphi \rangle(\langle X_\varphi \rangle) =
\langle f_\varphi(X_\varphi) \rangle \in {}^*\mathbb{C}$ of a non-standard smooth function at a
non-standard point (`Definition D: non-standard smooth functions`). -/
noncomputable def nonstdSmoothEval (f : NonstdSmooth d Ω) (x : NonstdPoint d Ω) :
    NonstdComplex d :=
  Filter.Germ.map₂ (fun g p ↦ g p) f x

theorem nonstdSmoothEval_def :
    (nonstdSmoothEval (d := d) (Ω := Ω)) = Filter.Germ.map₂ (fun g p ↦ g p) := by
  unfold nonstdSmoothEval; rfl

@[simp]
theorem nonstdSmoothEval_coe (f_φ : TestSpace d → SmoothMap Ω ℂ) (X_φ : TestSpace d → Ω) :
    nonstdSmoothEval (f_φ : NonstdSmooth d Ω) (X_φ : NonstdPoint d Ω) =
      ((fun φ ↦ f_φ φ (X_φ φ) : TestSpace d → ℂ) : NonstdComplex d) := by
  unfold nonstdSmoothEval; rfl

/-- Explicit representative invariance of internal evaluation (`Remark R: equivalent def of *E`,
`main.tex:1259-1279`). -/
theorem nonstdSmoothEval_congr {f_φ g_φ : TestSpace d → SmoothMap Ω ℂ} {X_φ Y_φ : TestSpace d → Ω}
    (hf : ∀ᶠ φ in (basicUltrafilter d : Filter (TestSpace d)), f_φ φ = g_φ φ)
    (hX : ∀ᶠ φ in (basicUltrafilter d : Filter (TestSpace d)), X_φ φ = Y_φ φ) :
    ((fun φ ↦ f_φ φ (X_φ φ) : TestSpace d → ℂ) : NonstdComplex d) =
      ((fun φ ↦ g_φ φ (Y_φ φ) : TestSpace d → ℂ) : NonstdComplex d) := by
  refine Filter.Germ.coe_eq.mpr ?_
  filter_upwards [hf, hX] with φ hfφ hXφ
  rw [hfφ, hXφ]

@[simp]
theorem nonstdSmoothEval_zero (x : NonstdPoint d Ω) :
    nonstdSmoothEval (0 : NonstdSmooth d Ω) x = 0 :=
  Filter.Germ.inductionOn x fun _ ↦ rfl

@[simp]
theorem nonstdSmoothEval_one (x : NonstdPoint d Ω) :
    nonstdSmoothEval (1 : NonstdSmooth d Ω) x = 1 :=
  Filter.Germ.inductionOn x fun _ ↦ rfl

@[simp]
theorem nonstdSmoothEval_add (f g : NonstdSmooth d Ω) (x : NonstdPoint d Ω) :
    nonstdSmoothEval (f + g) x = nonstdSmoothEval f x + nonstdSmoothEval g x :=
  Filter.Germ.inductionOn₂ f g fun _ _ ↦ Filter.Germ.inductionOn x fun _ ↦ rfl

@[simp]
theorem nonstdSmoothEval_neg (f : NonstdSmooth d Ω) (x : NonstdPoint d Ω) :
    nonstdSmoothEval (-f) x = -nonstdSmoothEval f x :=
  Filter.Germ.inductionOn f fun _ ↦ Filter.Germ.inductionOn x fun _ ↦ rfl

@[simp]
theorem nonstdSmoothEval_sub (f g : NonstdSmooth d Ω) (x : NonstdPoint d Ω) :
    nonstdSmoothEval (f - g) x = nonstdSmoothEval f x - nonstdSmoothEval g x :=
  Filter.Germ.inductionOn₂ f g fun _ _ ↦ Filter.Germ.inductionOn x fun _ ↦ rfl

@[simp]
theorem nonstdSmoothEval_mul (f g : NonstdSmooth d Ω) (x : NonstdPoint d Ω) :
    nonstdSmoothEval (f * g) x = nonstdSmoothEval f x * nonstdSmoothEval g x :=
  Filter.Germ.inductionOn₂ f g fun _ _ ↦ Filter.Germ.inductionOn x fun _ ↦ rfl

@[simp]
theorem nonstdSmoothEval_smul (c : ℂ) (f : NonstdSmooth d Ω) (x : NonstdPoint d Ω) :
    nonstdSmoothEval (c • f) x = c • nonstdSmoothEval f x :=
  Filter.Germ.inductionOn f fun _ ↦ Filter.Germ.inductionOn x fun _ ↦ rfl

theorem nonstdSmoothEval_ofSmoothMap (f : SmoothMap Ω ℂ) (p : Ω) :
    nonstdSmoothEval (ofSmoothMap (d := d) f) (p : NonstdPoint d Ω) = ofComplex (f p) := by
  unfold nonstdSmoothEval ofSmoothMap; rfl

/-- A function $F : {}^*\Omega \to {}^*\mathbb{C}$ is *internal smooth* (`Definition D:
non-standard smooth functions`, `main.tex:1234-1245`) if there exists a family
$(f_\varphi) \in \mathcal{E}(\Omega)^{\mathcal{D}(\mathbb{R}^d)}$ such that
$F(\langle X_\varphi \rangle) = \langle f_\varphi(X_\varphi) \rangle$ for every
$\langle X_\varphi \rangle \in {}^*\Omega$. -/
def IsInternalSmoothPointFun (F : NonstdPoint d Ω → NonstdComplex d) : Prop :=
  ∃ f_φ : TestSpace d → SmoothMap Ω ℂ,
    ∀ X_φ : TestSpace d → Ω,
      F (X_φ : NonstdPoint d Ω) =
        ((fun φ ↦ f_φ φ (X_φ φ) : TestSpace d → ℂ) : NonstdComplex d)

theorem isInternalSmoothPointFun_def (F : NonstdPoint d Ω → NonstdComplex d) :
    IsInternalSmoothPointFun F =
      ∃ f_φ : TestSpace d → SmoothMap Ω ℂ,
        ∀ X_φ : TestSpace d → Ω,
          F (X_φ : NonstdPoint d Ω) =
            ((fun φ ↦ f_φ φ (X_φ φ) : TestSpace d → ℂ) : NonstdComplex d) := by
  unfold IsInternalSmoothPointFun; rfl

theorem isInternalSmoothPointFun_iff {F : NonstdPoint d Ω → NonstdComplex d} :
    IsInternalSmoothPointFun F ↔
      ∃ f_φ : TestSpace d → SmoothMap Ω ℂ,
        ∀ X_φ : TestSpace d → Ω,
          F (X_φ : NonstdPoint d Ω) =
            ((fun φ ↦ f_φ φ (X_φ φ) : TestSpace d → ℂ) : NonstdComplex d) :=
  Iff.rfl

/-- Equivalence between `Definition D: non-standard smooth functions` and the equivalence-class
construction in `Remark R: equivalent def of *E` (`main.tex:1234-1279`). -/
theorem isInternalSmoothPointFun_iff_exists_nonstdSmooth
    (F : NonstdPoint d Ω → NonstdComplex d) :
    IsInternalSmoothPointFun F ↔
      ∃ f : NonstdSmooth d Ω, ∀ x : NonstdPoint d Ω, F x = nonstdSmoothEval f x := by
  refine ⟨fun ⟨f_φ, hf⟩ ↦ ⟨(f_φ : NonstdSmooth d Ω), fun x ↦ ?_⟩, fun ⟨f, hf⟩ ↦ ?_⟩
  · induction x using Filter.Germ.inductionOn with | h X_φ => exact hf X_φ
  · induction f using Filter.Germ.inductionOn with | h f_φ =>
    exact ⟨f_φ, fun X_φ ↦ hf (X_φ : NonstdPoint d Ω)⟩

/-- Two elements of ${}^*\mathcal{E}(\Omega)$ with identical evaluations at every non-standard
point $x \in {}^*\Omega$ are equal (`Remark R: equivalent def of *E`). -/
theorem nonstdSmoothEval_inj {f g : NonstdSmooth d Ω} :
    (∀ x : NonstdPoint d Ω, nonstdSmoothEval f x = nonstdSmoothEval g x) ↔ f = g := by
  refine ⟨fun h ↦ ?_, fun h _ ↦ by rw [h]⟩
  induction f using Filter.Germ.inductionOn with | h f_φ =>
  induction g using Filter.Germ.inductionOn with | h g_φ =>
  rw [Filter.Germ.coe_eq, Filter.EventuallyEq]
  by_contra hnot
  have hne : ∀ᶠ φ in (basicUltrafilter d : Filter (TestSpace d)), f_φ φ ≠ g_φ φ :=
    (basicUltrafilter d).eventually_not.mpr hnot
  have hex_diff : ∀ φ : TestSpace d, f_φ φ ≠ g_φ φ → ∃ p : Ω, f_φ φ p ≠ g_φ φ p := by
    intro φ hφ
    by_contra hpt
    push Not at hpt
    exact hφ (SmoothMap.ext hpt)
  obtain ⟨φ₀, hφ₀⟩ := hne.exists
  obtain ⟨p₀, _⟩ := hex_diff φ₀ hφ₀
  classical
  let X_φ : TestSpace d → Ω := fun φ ↦
    if hφ : f_φ φ ≠ g_φ φ then Classical.choose (hex_diff φ hφ) else p₀
  have hev_val : ∀ᶠ φ in (basicUltrafilter d : Filter (TestSpace d)),
      f_φ φ (X_φ φ) ≠ g_φ φ (X_φ φ) := by
    filter_upwards [hne] with φ hφ
    have hX : X_φ φ = Classical.choose (hex_diff φ hφ) := by simp [X_φ, hφ]
    rw [hX]
    exact Classical.choose_spec (hex_diff φ hφ)
  have heq_val := Filter.Germ.coe_eq.mp (h (X_φ : NonstdPoint d Ω))
  have hemp : ∀ᶠ _ : TestSpace d in (basicUltrafilter d : Filter (TestSpace d)), False := by
    filter_upwards [hev_val, heq_val] with φ h1 h2
    exact h1 h2
  obtain ⟨_, hfalse⟩ := hemp.exists
  exact hfalse

/-- Lifted $j$-th coordinate partial derivative $\partial_{x_j}$ on ${}^*\mathcal{E}(\Omega)$
(`main.tex:1280-1283`). -/
noncomputable def nonstdPartialDeriv (j : Fin d) : NonstdSmooth d Ω → NonstdSmooth d Ω :=
  Filter.Germ.map (SmoothMap.partialDerivCLM ℂ j)

theorem nonstdPartialDeriv_def (j : Fin d) :
    nonstdPartialDeriv (d := d) (Ω := Ω) j =
      Filter.Germ.map (SmoothMap.partialDerivCLM ℂ j) := by
  unfold nonstdPartialDeriv; rfl

@[simp]
theorem nonstdPartialDeriv_coe (j : Fin d) (f_φ : TestSpace d → SmoothMap Ω ℂ) :
    nonstdPartialDeriv j (f_φ : NonstdSmooth d Ω) =
      ((fun φ ↦ SmoothMap.partialDerivCLM ℂ j (f_φ φ) : TestSpace d → SmoothMap Ω ℂ) :
        NonstdSmooth d Ω) := by
  unfold nonstdPartialDeriv; rfl

@[simp]
theorem nonstdPartialDeriv_zero (j : Fin d) :
    nonstdPartialDeriv j (0 : NonstdSmooth d Ω) = 0 :=
  Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦ map_zero _

@[simp]
theorem nonstdPartialDeriv_add (j : Fin d) (f g : NonstdSmooth d Ω) :
    nonstdPartialDeriv j (f + g) = nonstdPartialDeriv j f + nonstdPartialDeriv j g :=
  Filter.Germ.inductionOn₂ f g fun _ _ ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦ map_add _ _ _

@[simp]
theorem nonstdPartialDeriv_neg (j : Fin d) (f : NonstdSmooth d Ω) :
    nonstdPartialDeriv j (-f) = -nonstdPartialDeriv j f :=
  Filter.Germ.inductionOn f fun _ ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦ map_neg _ _

@[simp]
theorem nonstdPartialDeriv_sub (j : Fin d) (f g : NonstdSmooth d Ω) :
    nonstdPartialDeriv j (f - g) = nonstdPartialDeriv j f - nonstdPartialDeriv j g :=
  Filter.Germ.inductionOn₂ f g fun _ _ ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦ map_sub _ _ _

@[simp]
theorem nonstdPartialDeriv_smul (j : Fin d) (c : ℂ) (f : NonstdSmooth d Ω) :
    nonstdPartialDeriv j (c • f) = c • nonstdPartialDeriv j f :=
  Filter.Germ.inductionOn f fun _ ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦ map_smul _ _ _

/-- Schwarz symmetry of mixed coordinate partial derivatives on ${}^*\mathcal{E}(\Omega)$. -/
theorem nonstdPartialDeriv_comm (i j : Fin d) (f : NonstdSmooth d Ω) :
    nonstdPartialDeriv i (nonstdPartialDeriv j f) =
      nonstdPartialDeriv j (nonstdPartialDeriv i f) :=
  Filter.Germ.inductionOn f fun _ ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦
      SmoothMap.partialDerivCLM_comm ℂ i j _

omit [NeZero d] in
private lemma smoothMap_partialDeriv_mul (j : Fin d) (f g : SmoothMap Ω ℂ) :
    SmoothMap.partialDerivCLM ℂ j (f * g) =
      SmoothMap.partialDerivCLM ℂ j f * g + f * SmoothMap.partialDerivCLM ℂ j g := by
  have hmul : ∀ u v : SmoothMap Ω ℂ, SmoothMap.mulLeftCLM u v = u * v := fun u v ↦
    SmoothMap.ext fun x ↦ by simp [SmoothMap.mulLeftCLM_apply]
  rw [← hmul f g, SmoothMap.partialDerivCLM_def, SmoothMap.lineDerivCLM_mulLeftCLM,
    ← SmoothMap.partialDerivCLM_def, hmul, hmul]

/-- Leibniz product rule for coordinate partial derivatives on ${}^*\mathcal{E}(\Omega)$. -/
theorem nonstdPartialDeriv_mul (j : Fin d) (f g : NonstdSmooth d Ω) :
    nonstdPartialDeriv j (f * g) =
      nonstdPartialDeriv j f * g + f * nonstdPartialDeriv j g :=
  Filter.Germ.inductionOn₂ f g fun _ _ ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦
      smoothMap_partialDeriv_mul j _ _

/-- Coordinate partial derivatives commute with the standard embedding
${}^* : \mathcal{E}(\Omega) \hookrightarrow {}^*\mathcal{E}(\Omega)$. -/
theorem nonstdPartialDeriv_ofSmoothMap (j : Fin d) (f : SmoothMap Ω ℂ) :
    nonstdPartialDeriv (d := d) j (ofSmoothMap (d := d) f) =
      ofSmoothMap (d := d) (SmoothMap.partialDerivCLM ℂ j f) := by
  unfold nonstdPartialDeriv ofSmoothMap; rfl

/-- Multi-index partial derivative $\partial^\alpha$ on ${}^*\mathcal{E}(\Omega)$, iterating
coordinate partial derivatives $\partial_{x_i}^{\alpha_i}$. -/
noncomputable def nonstdIteratedPartialDeriv (α : Fin d → ℕ) (f : NonstdSmooth d Ω) :
    NonstdSmooth d Ω :=
  Fin.foldl d (fun g i ↦ (nonstdPartialDeriv i)^[α i] g) f

theorem nonstdIteratedPartialDeriv_def (α : Fin d → ℕ) :
    nonstdIteratedPartialDeriv (d := d) (Ω := Ω) α =
      fun f ↦ Fin.foldl d (fun g i ↦ (nonstdPartialDeriv i)^[α i] g) f := by
  unfold nonstdIteratedPartialDeriv; rfl

private lemma iterate_nonstdPartialDeriv_zero (j : Fin d) (k : ℕ) :
    (nonstdPartialDeriv j)^[k] (0 : NonstdSmooth d Ω) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, nonstdPartialDeriv_zero]

private lemma iterate_nonstdPartialDeriv_add (j : Fin d) (k : ℕ) (f g : NonstdSmooth d Ω) :
    (nonstdPartialDeriv j)^[k] (f + g) =
      (nonstdPartialDeriv j)^[k] f + (nonstdPartialDeriv j)^[k] g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, nonstdPartialDeriv_add]

private lemma iterate_nonstdPartialDeriv_smul (j : Fin d) (k : ℕ) (c : ℂ)
    (f : NonstdSmooth d Ω) :
    (nonstdPartialDeriv j)^[k] (c • f) = c • (nonstdPartialDeriv j)^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, nonstdPartialDeriv_smul]

private lemma iterate_nonstdPartialDeriv_comm (i j : Fin d) (k : ℕ) (f : NonstdSmooth d Ω) :
    nonstdPartialDeriv i ((nonstdPartialDeriv j)^[k] f) =
      (nonstdPartialDeriv j)^[k] (nonstdPartialDeriv i f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', nonstdPartialDeriv_comm, ih]

private lemma foldl_nonstdPartialDeriv_comm (j : Fin d) :
    ∀ (m : ℕ) (a : Fin m → ℕ) (idx : Fin m → Fin d) (f : NonstdSmooth d Ω),
      nonstdPartialDeriv j (Fin.foldl m (fun g i ↦ (nonstdPartialDeriv (idx i))^[a i] g) f) =
        Fin.foldl m (fun g i ↦ (nonstdPartialDeriv (idx i))^[a i] g) (nonstdPartialDeriv j f)
  | 0, _, _, _ => rfl
  | m + 1, a, idx, f => by
    rw [Fin.foldl_succ, Fin.foldl_succ,
      foldl_nonstdPartialDeriv_comm j m (fun i ↦ a i.succ) (fun i ↦ idx i.succ),
      iterate_nonstdPartialDeriv_comm]

private lemma foldl_iterate_nonstdPartialDeriv_comm (j : Fin d) (k : ℕ) (m : ℕ)
    (a : Fin m → ℕ) (idx : Fin m → Fin d) (f : NonstdSmooth d Ω) :
    (nonstdPartialDeriv j)^[k]
        (Fin.foldl m (fun g i ↦ (nonstdPartialDeriv (idx i))^[a i] g) f) =
      Fin.foldl m (fun g i ↦ (nonstdPartialDeriv (idx i))^[a i] g)
        ((nonstdPartialDeriv j)^[k] f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      foldl_nonstdPartialDeriv_comm]

@[simp]
theorem nonstdIteratedPartialDeriv_zero (f : NonstdSmooth d Ω) :
    nonstdIteratedPartialDeriv (fun _ : Fin d ↦ 0) f = f := by
  unfold nonstdIteratedPartialDeriv
  have hfold : ∀ (m : ℕ) (a : Fin m → ℕ) (idx : Fin m → Fin d) (g : NonstdSmooth d Ω),
      (∀ i, a i = 0) →
      Fin.foldl m (fun h i ↦ (nonstdPartialDeriv (idx i))^[a i] h) g = g := by
    intro m; induction m with
    | zero => intro _ _ g _; rfl
    | succ m ih =>
      intro a idx g ha
      rw [Fin.foldl_succ, ha 0, Function.iterate_zero_apply]
      exact ih (fun i ↦ a i.succ) (fun i ↦ idx i.succ) g fun i ↦ ha i.succ
  exact hfold d _ _ f fun _ ↦ rfl

theorem nonstdIteratedPartialDeriv_add (α β : Fin d → ℕ) (f : NonstdSmooth d Ω) :
    nonstdIteratedPartialDeriv (α + β) f =
      nonstdIteratedPartialDeriv α (nonstdIteratedPartialDeriv β f) := by
  unfold nonstdIteratedPartialDeriv
  have hfold : ∀ (m : ℕ) (a b : Fin m → ℕ) (idx : Fin m → Fin d) (g : NonstdSmooth d Ω),
      Fin.foldl m (fun h i ↦ (nonstdPartialDeriv (idx i))^[a i + b i] h) g =
        Fin.foldl m (fun h i ↦ (nonstdPartialDeriv (idx i))^[a i] h)
          (Fin.foldl m (fun h i ↦ (nonstdPartialDeriv (idx i))^[b i] h) g) := by
    intro m; induction m with
    | zero => intro _ _ _ _; rfl
    | succ m ih =>
      intro a b idx g
      rw [Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_succ, Function.iterate_add_apply,
        foldl_iterate_nonstdPartialDeriv_comm, ih]
  exact hfold d α β (fun i ↦ i) f

@[simp]
theorem nonstdIteratedPartialDeriv_map_zero (α : Fin d → ℕ) :
    nonstdIteratedPartialDeriv α (0 : NonstdSmooth d Ω) = 0 := by
  unfold nonstdIteratedPartialDeriv
  have hfold : ∀ (m : ℕ) (a : Fin m → ℕ) (idx : Fin m → Fin d),
      Fin.foldl m (fun h i ↦ (nonstdPartialDeriv (idx i))^[a i] h) (0 : NonstdSmooth d Ω) = 0 := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro a idx; rw [Fin.foldl_succ, iterate_nonstdPartialDeriv_zero, ih]
  exact hfold d α (fun i ↦ i)

@[simp]
theorem nonstdIteratedPartialDeriv_add_fun (α : Fin d → ℕ) (f g : NonstdSmooth d Ω) :
    nonstdIteratedPartialDeriv α (f + g) =
      nonstdIteratedPartialDeriv α f + nonstdIteratedPartialDeriv α g := by
  unfold nonstdIteratedPartialDeriv
  have hfold : ∀ (m : ℕ) (a : Fin m → ℕ) (idx : Fin m → Fin d) (u v : NonstdSmooth d Ω),
      Fin.foldl m (fun h i ↦ (nonstdPartialDeriv (idx i))^[a i] h) (u + v) =
        Fin.foldl m (fun h i ↦ (nonstdPartialDeriv (idx i))^[a i] h) u +
          Fin.foldl m (fun h i ↦ (nonstdPartialDeriv (idx i))^[a i] h) v := by
    intro m; induction m with
    | zero => intro _ _ _ _; rfl
    | succ m ih =>
      intro a idx u v; rw [Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_succ,
        iterate_nonstdPartialDeriv_add, ih]
  exact hfold d α (fun i ↦ i) f g

@[simp]
theorem nonstdIteratedPartialDeriv_smul_fun (α : Fin d → ℕ) (c : ℂ) (f : NonstdSmooth d Ω) :
    nonstdIteratedPartialDeriv α (c • f) = c • nonstdIteratedPartialDeriv α f := by
  unfold nonstdIteratedPartialDeriv
  have hfold : ∀ (m : ℕ) (a : Fin m → ℕ) (idx : Fin m → Fin d) (u : NonstdSmooth d Ω),
      Fin.foldl m (fun h i ↦ (nonstdPartialDeriv (idx i))^[a i] h) (c • u) =
        c • Fin.foldl m (fun h i ↦ (nonstdPartialDeriv (idx i))^[a i] h) u := by
    intro m; induction m with
    | zero => intro _ _ _; rfl
    | succ m ih =>
      intro a idx u; rw [Fin.foldl_succ, Fin.foldl_succ, iterate_nonstdPartialDeriv_smul, ih]
  exact hfold d α (fun i ↦ i) f

/-- Canonical linear embedding ${}^*\mathcal{S}(\mathbb{R}^d) \hookrightarrow
{}^*\mathcal{E}(\mathbb{R}^d)$ forgetting rapid decay. -/
noncomputable def nonstdSchwartzToSmooth :
    NonstdSchwartz d → NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
  Filter.Germ.map (SchwartzMap.toSmoothMapTopCLM ℂ)

theorem nonstdSchwartzToSmooth_def :
    nonstdSchwartzToSmooth (d := d) = Filter.Germ.map (SchwartzMap.toSmoothMapTopCLM ℂ) := by
  unfold nonstdSchwartzToSmooth; rfl

@[simp]
theorem nonstdSchwartzToSmooth_coe (f_φ : TestSpace d → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    nonstdSchwartzToSmooth (f_φ : NonstdSchwartz d) =
      ((fun φ ↦ SchwartzMap.toSmoothMapTopCLM ℂ (f_φ φ) :
        TestSpace d → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) :
        NonstdSmooth d ⊤) := by
  unfold nonstdSchwartzToSmooth; rfl

theorem nonstdSchwartzToSmooth_injective :
    Function.Injective (nonstdSchwartzToSmooth (d := d)) := by
  intro f g hfg
  induction f using Filter.Germ.inductionOn with | h f_φ =>
  induction g using Filter.Germ.inductionOn with | h g_φ =>
  exact Filter.Germ.coe_eq.mpr ((Filter.Germ.coe_eq.mp hfg).mono fun _ hφ ↦
    SchwartzMap.toSmoothMapTopCLM_injective ℂ hφ)

/-- Internal evaluation of a non-standard Schwartz function at a point in ${}^*\mathbb{R}^d$. -/
noncomputable def nonstdSchwartzEval (f : NonstdSchwartz d) (x : NonstdPointSpace d) :
    NonstdComplex d :=
  Filter.Germ.map₂ (fun g p ↦ g p) f x

theorem nonstdSchwartzEval_def :
    nonstdSchwartzEval (d := d) = Filter.Germ.map₂ (fun g p ↦ g p) := by
  unfold nonstdSchwartzEval; rfl

@[simp]
theorem nonstdSchwartzEval_coe (f_φ : TestSpace d → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (X_φ : TestSpace d → EuclideanSpace ℝ (Fin d)) :
    nonstdSchwartzEval (f_φ : NonstdSchwartz d) (X_φ : NonstdPointSpace d) =
      ((fun φ ↦ f_φ φ (X_φ φ) : TestSpace d → ℂ) : NonstdComplex d) := by
  unfold nonstdSchwartzEval; rfl

theorem nonstdSmoothEval_nonstdSchwartzToSmooth (f : NonstdSchwartz d)
    (x : NonstdPoint d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :
    nonstdSmoothEval (nonstdSchwartzToSmooth f) x =
      nonstdSchwartzEval f (nonstdPointTopEquiv x) :=
  Filter.Germ.inductionOn f fun _ ↦ Filter.Germ.inductionOn x fun _ ↦ rfl

end PointsAndFunctions

/-- Canonical embedding of a test function $\tau \in \mathcal{D}(\mathbb{R}^d)$ into
$\mathcal{E}(\mathbb{R}^d)$ (`SmoothMap ⊤ ℂ`). -/
noncomputable def TestSpace.toSmoothMap {d : ℕ} (τ : TestSpace d) :
    SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ :=
  SmoothMap.ofContDiff (τ : EuclideanSpace ℝ (Fin d) → ℂ) τ.contDiff

theorem TestSpace.toSmoothMap_def {d : ℕ} (τ : TestSpace d) :
    TestSpace.toSmoothMap τ =
      SmoothMap.ofContDiff (τ : EuclideanSpace ℝ (Fin d) → ℂ) τ.contDiff := by
  unfold TestSpace.toSmoothMap; rfl

@[simp]
theorem TestSpace.toSmoothMap_apply {d : ℕ} (τ : TestSpace d)
    (x : (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :
    TestSpace.toSmoothMap τ x = τ x.1 := by
  unfold TestSpace.toSmoothMap; rfl

theorem TestSpace.toSmoothMap_injective (d : ℕ) :
    Function.Injective (TestSpace.toSmoothMap (d := d)) := by
  intro τ₁ τ₂ h
  ext x
  exact congrArg (fun g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ ↦
    g ⟨x, Set.mem_univ x⟩) h

/-! ## 2. Integration in ${}^*\mathcal{E}(\mathbb{R}^d)$ -/

section Integration

variable {d : ℕ} [NeZero d]

/-- An internal smooth function $f = \langle f_\varphi \rangle \in {}^*\mathcal{E}(\Omega)$ is
*$*$-integrable* over an internal set $X = \langle \mathbb{X}_\varphi \rangle \subseteq
{}^*\mathbb{R}^d$ (`Definition D: Integration in *E`, `main.tex:1289-1298`) if $f_\varphi$ is
Lebesgue integrable over $\mathbb{X}_\varphi$ for $\mathcal{U}$-a.e. $\varphi$. -/
def IsStarIntegrableOn {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (f : NonstdSmooth d Ω)
    (X : Ultrafilter.InternalSet (basicUltrafilter d) (EuclideanSpace ℝ (Fin d))) : Prop :=
  Filter.Germ.LiftRel
    (fun (g : SmoothMap Ω ℂ) (S : Set (EuclideanSpace ℝ (Fin d))) ↦
      IntegrableOn g.extend S volume)
    f X

theorem isStarIntegrableOn_def {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (f : NonstdSmooth d Ω)
    (X : Ultrafilter.InternalSet (basicUltrafilter d) (EuclideanSpace ℝ (Fin d))) :
    IsStarIntegrableOn f X =
      Filter.Germ.LiftRel
        (fun (g : SmoothMap Ω ℂ) (S : Set (EuclideanSpace ℝ (Fin d))) ↦
          IntegrableOn g.extend S volume)
        f X := by
  unfold IsStarIntegrableOn; rfl

@[simp]
theorem isStarIntegrableOn_coe_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (f_φ : TestSpace d → SmoothMap Ω ℂ)
    (X_φ : TestSpace d → Set (EuclideanSpace ℝ (Fin d))) :
    IsStarIntegrableOn (f_φ : NonstdSmooth d Ω) (internalSetOfFamily X_φ) ↔
      ∀ᶠ φ in (basicUltrafilter d : Filter (TestSpace d)),
        IntegrableOn (f_φ φ).extend (X_φ φ) volume := by
  rw [isStarIntegrableOn_def, internalSetOfFamily_def]; rfl

theorem isStarIntegrableOn_zero {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (X : Ultrafilter.InternalSet (basicUltrafilter d) (EuclideanSpace ℝ (Fin d))) :
    IsStarIntegrableOn (0 : NonstdSmooth d Ω) X :=
  Filter.Germ.inductionOn X fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by
    rw [SmoothMap.extend_zero]; exact integrableOn_zero

theorem IsStarIntegrableOn.add {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f g : NonstdSmooth d Ω}
    {X : Ultrafilter.InternalSet (basicUltrafilter d) (EuclideanSpace ℝ (Fin d))}
    (hf : IsStarIntegrableOn f X) (hg : IsStarIntegrableOn g X) :
    IsStarIntegrableOn (f + g) X := by
  induction f using Filter.Germ.inductionOn with | h f_φ =>
  induction g using Filter.Germ.inductionOn with | h g_φ =>
  induction X using Filter.Germ.inductionOn with | h X_φ =>
  rw [← internalSetOfFamily_def] at hf hg ⊢
  rw [isStarIntegrableOn_coe_iff] at hf hg
  rw [← Filter.Germ.coe_add, isStarIntegrableOn_coe_iff]
  filter_upwards [hf, hg] with φ hfφ hgφ
  rw [Pi.add_apply, SmoothMap.extend_add]; exact hfφ.add hgφ

theorem IsStarIntegrableOn.neg {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f : NonstdSmooth d Ω}
    {X : Ultrafilter.InternalSet (basicUltrafilter d) (EuclideanSpace ℝ (Fin d))}
    (hf : IsStarIntegrableOn f X) :
    IsStarIntegrableOn (-f) X := by
  induction f using Filter.Germ.inductionOn with | h f_φ =>
  induction X using Filter.Germ.inductionOn with | h X_φ =>
  rw [← internalSetOfFamily_def] at hf ⊢
  rw [isStarIntegrableOn_coe_iff] at hf
  rw [← Filter.Germ.coe_neg, isStarIntegrableOn_coe_iff]
  filter_upwards [hf] with φ hfφ
  rw [Pi.neg_apply, SmoothMap.extend_neg]; exact hfφ.neg

/-- The non-standard integral $\int_{\langle \mathbb{X}_\varphi \rangle} \langle f_\varphi
\rangle(x)\, dx = \left\langle \int_{\mathbb{X}_\varphi} f_\varphi(x)\, dx \right\rangle \in
{}^*\mathbb{C}$ (`Definition D: Integration in *E`, equation `(E: Integral)`). -/
noncomputable def nonstdIntegralOn {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (f : NonstdSmooth d Ω)
    (X : Ultrafilter.InternalSet (basicUltrafilter d) (EuclideanSpace ℝ (Fin d))) :
    NonstdComplex d :=
  Filter.Germ.map₂
    (fun (g : SmoothMap Ω ℂ) (S : Set (EuclideanSpace ℝ (Fin d))) ↦ ∫ x in S, g.extend x)
    f X

theorem nonstdIntegralOn_def {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    (nonstdIntegralOn (d := d) (Ω := Ω)) =
      Filter.Germ.map₂
        (fun (g : SmoothMap Ω ℂ) (S : Set (EuclideanSpace ℝ (Fin d))) ↦
          ∫ x in S, g.extend x) := by
  unfold nonstdIntegralOn; rfl

@[simp]
theorem nonstdIntegralOn_coe {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (f_φ : TestSpace d → SmoothMap Ω ℂ)
    (X_φ : TestSpace d → Set (EuclideanSpace ℝ (Fin d))) :
    nonstdIntegralOn (f_φ : NonstdSmooth d Ω) (internalSetOfFamily X_φ) =
      ((fun φ ↦ ∫ x in X_φ φ, (f_φ φ).extend x : TestSpace d → ℂ) : NonstdComplex d) := by
  rw [nonstdIntegralOn_def, internalSetOfFamily_def]; rfl

@[simp]
theorem nonstdIntegralOn_zero {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (X : Ultrafilter.InternalSet (basicUltrafilter d) (EuclideanSpace ℝ (Fin d))) :
    nonstdIntegralOn (0 : NonstdSmooth d Ω) X = 0 :=
  Filter.Germ.inductionOn X fun _ ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦ by
      simp [SmoothMap.extend_zero]

theorem nonstdIntegralOn_add {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f g : NonstdSmooth d Ω}
    {X : Ultrafilter.InternalSet (basicUltrafilter d) (EuclideanSpace ℝ (Fin d))}
    (hf : IsStarIntegrableOn f X) (hg : IsStarIntegrableOn g X) :
    nonstdIntegralOn (f + g) X = nonstdIntegralOn f X + nonstdIntegralOn g X := by
  induction f using Filter.Germ.inductionOn with | h f_φ =>
  induction g using Filter.Germ.inductionOn with | h g_φ =>
  induction X using Filter.Germ.inductionOn with | h X_φ =>
  rw [← internalSetOfFamily_def, isStarIntegrableOn_coe_iff] at hf hg
  refine Filter.Germ.coe_eq.mpr ?_
  filter_upwards [hf, hg] with φ hfφ hgφ
  simp only [Pi.add_apply, SmoothMap.extend_add]
  exact integral_add hfφ hgφ

theorem nonstdIntegralOn_neg {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (f : NonstdSmooth d Ω)
    (X : Ultrafilter.InternalSet (basicUltrafilter d) (EuclideanSpace ℝ (Fin d))) :
    nonstdIntegralOn (-f) X = -nonstdIntegralOn f X :=
  Filter.Germ.inductionOn f fun _ ↦ Filter.Germ.inductionOn X fun _ ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦ by
      simp only [Function.comp_apply, SmoothMap.extend_neg]
      exact integral_neg _

theorem nonstdIntegralOn_sub {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f g : NonstdSmooth d Ω}
    {X : Ultrafilter.InternalSet (basicUltrafilter d) (EuclideanSpace ℝ (Fin d))}
    (hf : IsStarIntegrableOn f X) (hg : IsStarIntegrableOn g X) :
    nonstdIntegralOn (f - g) X = nonstdIntegralOn f X - nonstdIntegralOn g X := by
  rw [sub_eq_add_neg, nonstdIntegralOn_add hf hg.neg, nonstdIntegralOn_neg, ← sub_eq_add_neg]

theorem nonstdIntegralOn_smul {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (c : ℂ) (f : NonstdSmooth d Ω)
    (X : Ultrafilter.InternalSet (basicUltrafilter d) (EuclideanSpace ℝ (Fin d))) :
    nonstdIntegralOn (c • f) X = c • nonstdIntegralOn f X :=
  Filter.Germ.inductionOn f fun _ ↦ Filter.Germ.inductionOn X fun _ ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦ by
      simp only [Function.comp_apply, SmoothMap.extend_smul]
      exact integral_smul c _

/-- Global $*$-integrability on ${}^*\mathbb{R}^d$ for $f \in {}^*\mathcal{E}(\mathbb{R}^d)$. -/
def IsStarIntegrableTop (f : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) : Prop :=
  Filter.Germ.LiftPred
    (fun g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ ↦ Integrable g.extend volume) f

theorem isStarIntegrableTop_def
    (f : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :
    IsStarIntegrableTop f =
      Filter.Germ.LiftPred
        (fun g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ ↦ Integrable g.extend volume)
        f := by
  unfold IsStarIntegrableTop; rfl

@[simp]
theorem isStarIntegrableTop_coe_iff
    (f_φ : TestSpace d → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) :
    IsStarIntegrableTop (f_φ : NonstdSmooth d ⊤) ↔
      ∀ᶠ φ in (basicUltrafilter d : Filter (TestSpace d)), Integrable (f_φ φ).extend volume := by
  rw [isStarIntegrableTop_def]; rfl

theorem isStarIntegrableTop_iff_isStarIntegrableOn_univ
    (f : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :
    IsStarIntegrableTop f ↔
      IsStarIntegrableOn f
        ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) :
          Ultrafilter.InternalSet (basicUltrafilter d) (EuclideanSpace ℝ (Fin d))) := by
  induction f using Filter.Germ.inductionOn with | h _ =>
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ integrableOn_univ.symm)

/-- Global non-standard integral $\int f(x)\,dx = \left\langle \int_{\mathbb{R}^d}
f_\varphi(x)\,dx \right\rangle \in {}^*\mathbb{C}$ on ${}^*\mathcal{E}(\mathbb{R}^d)$. -/
noncomputable def nonstdIntegralTop
    (f : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) : NonstdComplex d :=
  Filter.Germ.map
    (fun g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ ↦ ∫ x, g.extend x) f

theorem nonstdIntegralTop_def :
    nonstdIntegralTop (d := d) =
      Filter.Germ.map
        (fun g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ ↦ ∫ x, g.extend x) := by
  unfold nonstdIntegralTop; rfl

@[simp]
theorem nonstdIntegralTop_coe
    (f_φ : TestSpace d → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) :
    nonstdIntegralTop (f_φ : NonstdSmooth d ⊤) =
      ((fun φ ↦ ∫ x, (f_φ φ).extend x : TestSpace d → ℂ) : NonstdComplex d) := by
  rw [nonstdIntegralTop_def]; rfl

theorem nonstdIntegralTop_eq_nonstdIntegralOn_univ
    (f : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :
    nonstdIntegralTop f =
      nonstdIntegralOn f
        ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) :
          Ultrafilter.InternalSet (basicUltrafilter d) (EuclideanSpace ℝ (Fin d))) :=
  Filter.Germ.inductionOn f fun _ ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦ by
      simp [MeasureTheory.Measure.restrict_univ]

@[simp]
theorem nonstdIntegralTop_zero : nonstdIntegralTop (0 : NonstdSmooth d ⊤) = 0 :=
  Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦ by simp

theorem nonstdIntegralTop_add {f g : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))}
    (hf : IsStarIntegrableTop f) (hg : IsStarIntegrableTop g) :
    nonstdIntegralTop (f + g) = nonstdIntegralTop f + nonstdIntegralTop g := by
  rw [nonstdIntegralTop_eq_nonstdIntegralOn_univ, nonstdIntegralTop_eq_nonstdIntegralOn_univ,
    nonstdIntegralTop_eq_nonstdIntegralOn_univ]
  exact nonstdIntegralOn_add ((isStarIntegrableTop_iff_isStarIntegrableOn_univ f).mp hf)
    ((isStarIntegrableTop_iff_isStarIntegrableOn_univ g).mp hg)

theorem nonstdIntegralTop_neg (f : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :
    nonstdIntegralTop (-f) = -nonstdIntegralTop f := by
  rw [nonstdIntegralTop_eq_nonstdIntegralOn_univ, nonstdIntegralTop_eq_nonstdIntegralOn_univ]
  exact nonstdIntegralOn_neg f _

theorem nonstdIntegralTop_sub {f g : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))}
    (hf : IsStarIntegrableTop f) (hg : IsStarIntegrableTop g) :
    nonstdIntegralTop (f - g) = nonstdIntegralTop f - nonstdIntegralTop g := by
  rw [sub_eq_add_neg, nonstdIntegralTop_add hf, nonstdIntegralTop_neg, ← sub_eq_add_neg]
  induction g using Filter.Germ.inductionOn with | h g_φ =>
  rw [isStarIntegrableTop_coe_iff] at hg
  rw [← Filter.Germ.coe_neg, isStarIntegrableTop_coe_iff]
  filter_upwards [hg] with φ hgφ
  rw [Pi.neg_apply, SmoothMap.extend_neg]; exact hgφ.neg

theorem nonstdIntegralTop_smul (c : ℂ)
    (f : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :
    nonstdIntegralTop (c • f) = c • nonstdIntegralTop f := by
  rw [nonstdIntegralTop_eq_nonstdIntegralOn_univ, nonstdIntegralTop_eq_nonstdIntegralOn_univ]
  exact nonstdIntegralOn_smul c f _

omit [NeZero d] in
private lemma integrable_extend_mul_toSmoothMap
    (g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) (τ : TestSpace d) :
    Integrable (g * TestSpace.toSmoothMap τ).extend volume := by
  have hcont : Continuous (g * TestSpace.toSmoothMap τ).extend :=
    continuousOn_univ.mp (g * TestSpace.toSmoothMap τ).contDiffOn_extend.continuousOn
  have hsupp : HasCompactSupport (g * TestSpace.toSmoothMap τ).extend := by
    refine HasCompactSupport.of_support_subset_isCompact τ.hasCompactSupport.isCompact fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    by_contra hnot
    apply hx
    rw [(g * TestSpace.toSmoothMap τ).extend_apply_of_mem (Set.mem_univ x)]
    change g ⟨x, Set.mem_univ x⟩ * TestSpace.toSmoothMap τ ⟨x, Set.mem_univ x⟩ = 0
    rw [TestSpace.toSmoothMap_apply, image_eq_zero_of_notMem_tsupport hnot, mul_zero]
  exact hcont.integrable_of_hasCompactSupport hsupp

/-- Multiplying any $f \in {}^*\mathcal{E}(\mathbb{R}^d)$ by a standard test function
$\tau \in \mathcal{D}(\mathbb{R}^d)$ yields a globally $*$-integrable function on
${}^*\mathbb{R}^d$. -/
theorem isStarIntegrableTop_mul_ofSmoothMap_testSpace
    (f : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) (τ : TestSpace d) :
    IsStarIntegrableTop (f * ofSmoothMap (TestSpace.toSmoothMap τ)) := by
  induction f using Filter.Germ.inductionOn with | h f_φ =>
  exact Filter.Eventually.of_forall fun φ ↦ integrable_extend_mul_toSmoothMap (f_φ φ) τ

/-- Full-space non-standard integral on ${}^*\mathcal{S}(\mathbb{R}^d)$. -/
noncomputable def nonstdSchwartzIntegral (f : NonstdSchwartz d) : NonstdComplex d :=
  Filter.Germ.map (fun g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ↦ ∫ x, g x) f

theorem nonstdSchwartzIntegral_def :
    nonstdSchwartzIntegral (d := d) =
      Filter.Germ.map (fun g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ↦ ∫ x, g x) := by
  unfold nonstdSchwartzIntegral; rfl

@[simp]
theorem nonstdSchwartzIntegral_coe (f_φ : TestSpace d → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    nonstdSchwartzIntegral (f_φ : NonstdSchwartz d) =
      ((fun φ ↦ ∫ x, f_φ φ x : TestSpace d → ℂ) : NonstdComplex d) := by
  rw [nonstdSchwartzIntegral_def]; rfl

@[simp]
theorem nonstdSchwartzIntegral_zero : nonstdSchwartzIntegral (0 : NonstdSchwartz d) = 0 :=
  Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦ by simp

theorem nonstdSchwartzIntegral_add (f g : NonstdSchwartz d) :
    nonstdSchwartzIntegral (f + g) = nonstdSchwartzIntegral f + nonstdSchwartzIntegral g :=
  Filter.Germ.inductionOn₂ f g fun _ _ ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦
      integral_add (SchwartzMap.integrable _) (SchwartzMap.integrable _)

theorem nonstdSchwartzIntegral_smul (c : ℂ) (f : NonstdSchwartz d) :
    nonstdSchwartzIntegral (c • f) = c • nonstdSchwartzIntegral f :=
  Filter.Germ.inductionOn f fun _ ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦ by
      simp only [Function.comp_apply, smul_apply, integral_smul]

theorem nonstdIntegralTop_nonstdSchwartzToSmooth (f : NonstdSchwartz d) :
    nonstdIntegralTop (nonstdSchwartzToSmooth f) = nonstdSchwartzIntegral f :=
  Filter.Germ.inductionOn f fun f_φ ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      change (SchwartzMap.toSmoothMapTopCLM ℂ (f_φ φ)).extend x = (f_φ φ) x
      rw [(SchwartzMap.toSmoothMapTopCLM ℂ (f_φ φ)).extend_apply_of_mem (Set.mem_univ x),
        SchwartzMap.toSmoothMapTopCLM_apply]

end Integration

/-! ## 3. Internal Sets and Countable Saturation in ${}^*\mathcal{E}(\Omega)$ -/

/-- **Countable Saturation Principle in ${}^*\mathcal{E}(\Omega)$**
(`Theorem T: saturation principle in *E`, `main.tex:1349-1363`): if $\{\mathcal{F}_n\}_{n \in
\mathbb{N}}$ is a sequence of internal subsets of ${}^*\mathcal{E}(\Omega)$ satisfying the
finite intersection property $\bigcap_{n=0}^m \mathcal{F}_n \ne \varnothing$ for all
$m \in \mathbb{N}$, then $\bigcap_{n=0}^\infty \mathcal{F}_n \ne \varnothing$. -/
theorem nonstdSmooth_countable_saturation {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ℱ : ℕ → Set (NonstdSmooth d Ω))
    (hint : ∀ n : ℕ, IsInternalSet (ℱ n))
    (hfip : ∀ m : ℕ, (⋂ n ≤ m, ℱ n).Nonempty) :
    (⋂ n : ℕ, ℱ n).Nonempty :=
  germ_countable_saturation ℱ hint hfip

/-! ## 4. Finite, Infinitesimal, $\rho$-Moderate, and $\rho$-Finite Smooth Functions -/

section GrowthClasses

variable (d : ℕ) [NeZero d]

/-- The set $\mathcal{F}({}^*\mathbb{R}^d)$ of finite non-standard points in ${}^*\mathbb{R}^d$,
consisting of points whose coordinates all lie in $\mathcal{F}({}^*\mathbb{R})$
(`Definition D: rho-Moderate and rho-Finite Functions`, `main.tex:1369-1371`). -/
def nonstdFinitePoint : Set (NonstdPointSpace d) :=
  {x | ∀ i : Fin d,
    Filter.Germ.map (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) x ∈ nonstdRealFinite d}

theorem nonstdFinitePoint_def :
    nonstdFinitePoint d =
      {x | ∀ i : Fin d,
        Filter.Germ.map (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) x ∈ nonstdRealFinite d} := by
  unfold nonstdFinitePoint; rfl

@[simp]
theorem mem_nonstdFinitePoint_iff {x : NonstdPointSpace d} :
    x ∈ nonstdFinitePoint d ↔
      ∀ i : Fin d,
        Filter.Germ.map (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) x ∈ nonstdRealFinite d := by
  unfold nonstdFinitePoint; exact Iff.rfl

theorem const_mem_nonstdFinitePoint (v : EuclideanSpace ℝ (Fin d)) :
    (v : NonstdPointSpace d) ∈ nonstdFinitePoint d :=
  fun i ↦ ofReal_mem_nonstdRealFinite (v i)

/-- The external set $\mathcal{F}({}^*\mathcal{E}(\mathbb{R}^d))$ of finite non-standard smooth
functions (`Definition D: rho-Moderate and rho-Finite Functions`). -/
def nonstdFiniteSmooth : Set (NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :=
  {f | ∀ (α : Fin d → ℕ) (x : NonstdPointSpace d), x ∈ nonstdFinitePoint d →
    nonstdSmoothEval (nonstdIteratedPartialDeriv α f) (nonstdPointTopEquiv.symm x) ∈
      nonstdFinite d}

theorem nonstdFiniteSmooth_def :
    nonstdFiniteSmooth d =
      {f | ∀ (α : Fin d → ℕ) (x : NonstdPointSpace d), x ∈ nonstdFinitePoint d →
        nonstdSmoothEval (nonstdIteratedPartialDeriv α f) (nonstdPointTopEquiv.symm x) ∈
          nonstdFinite d} := by
  unfold nonstdFiniteSmooth; rfl

@[simp]
theorem mem_nonstdFiniteSmooth_iff
    {f : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))} :
    f ∈ nonstdFiniteSmooth d ↔
      ∀ (α : Fin d → ℕ) (x : NonstdPointSpace d), x ∈ nonstdFinitePoint d →
        nonstdSmoothEval (nonstdIteratedPartialDeriv α f) (nonstdPointTopEquiv.symm x) ∈
          nonstdFinite d := by
  unfold nonstdFiniteSmooth; exact Iff.rfl

/-- The external set $\mathcal{I}({}^*\mathcal{E}(\mathbb{R}^d))$ of infinitesimal non-standard
smooth functions (`Definition D: rho-Moderate and rho-Finite Functions`). -/
def nonstdInfinitesimalSmooth : Set (NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :=
  {f | ∀ (α : Fin d → ℕ) (x : NonstdPointSpace d), x ∈ nonstdFinitePoint d →
    nonstdSmoothEval (nonstdIteratedPartialDeriv α f) (nonstdPointTopEquiv.symm x) ∈
      nonstdInfinitesimal d}

theorem nonstdInfinitesimalSmooth_def :
    nonstdInfinitesimalSmooth d =
      {f | ∀ (α : Fin d → ℕ) (x : NonstdPointSpace d), x ∈ nonstdFinitePoint d →
        nonstdSmoothEval (nonstdIteratedPartialDeriv α f) (nonstdPointTopEquiv.symm x) ∈
          nonstdInfinitesimal d} := by
  unfold nonstdInfinitesimalSmooth; rfl

@[simp]
theorem mem_nonstdInfinitesimalSmooth_iff
    {f : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))} :
    f ∈ nonstdInfinitesimalSmooth d ↔
      ∀ (α : Fin d → ℕ) (x : NonstdPointSpace d), x ∈ nonstdFinitePoint d →
        nonstdSmoothEval (nonstdIteratedPartialDeriv α f) (nonstdPointTopEquiv.symm x) ∈
          nonstdInfinitesimal d := by
  unfold nonstdInfinitesimalSmooth; exact Iff.rfl

/-- The external set $\mathcal{M}_\rho({}^*\mathcal{E}(\mathbb{R}^d))$ of $\rho$-moderate
non-standard smooth functions (`Definition D: rho-Moderate and rho-Finite Functions`). -/
def rhoModerateSmooth (ρ : NonstdReal d) :
    Set (NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :=
  {f | ∀ (α : Fin d → ℕ) (x : NonstdPointSpace d), x ∈ nonstdFinitePoint d →
    nonstdSmoothEval (nonstdIteratedPartialDeriv α f) (nonstdPointTopEquiv.symm x) ∈
      rhoModerateComplex ρ}

theorem rhoModerateSmooth_def (ρ : NonstdReal d) :
    rhoModerateSmooth d ρ =
      {f | ∀ (α : Fin d → ℕ) (x : NonstdPointSpace d), x ∈ nonstdFinitePoint d →
        nonstdSmoothEval (nonstdIteratedPartialDeriv α f) (nonstdPointTopEquiv.symm x) ∈
          rhoModerateComplex ρ} := by
  unfold rhoModerateSmooth; rfl

@[simp]
theorem mem_rhoModerateSmooth_iff {ρ : NonstdReal d}
    {f : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))} :
    f ∈ rhoModerateSmooth d ρ ↔
      ∀ (α : Fin d → ℕ) (x : NonstdPointSpace d), x ∈ nonstdFinitePoint d →
        nonstdSmoothEval (nonstdIteratedPartialDeriv α f) (nonstdPointTopEquiv.symm x) ∈
          rhoModerateComplex ρ := by
  unfold rhoModerateSmooth; exact Iff.rfl

/-- The external set $\mathcal{N}_\rho({}^*\mathcal{E}(\mathbb{R}^d))$ of $\rho$-null
non-standard smooth functions (`Definition D: rho-Moderate and rho-Finite Functions`). -/
def rhoNullSmooth (ρ : NonstdReal d) :
    Set (NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :=
  {f | ∀ (α : Fin d → ℕ) (x : NonstdPointSpace d), x ∈ nonstdFinitePoint d →
    nonstdSmoothEval (nonstdIteratedPartialDeriv α f) (nonstdPointTopEquiv.symm x) ∈
      rhoNullComplex ρ}

theorem rhoNullSmooth_def (ρ : NonstdReal d) :
    rhoNullSmooth d ρ =
      {f | ∀ (α : Fin d → ℕ) (x : NonstdPointSpace d), x ∈ nonstdFinitePoint d →
        nonstdSmoothEval (nonstdIteratedPartialDeriv α f) (nonstdPointTopEquiv.symm x) ∈
          rhoNullComplex ρ} := by
  unfold rhoNullSmooth; rfl

@[simp]
theorem mem_rhoNullSmooth_iff {ρ : NonstdReal d}
    {f : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))} :
    f ∈ rhoNullSmooth d ρ ↔
      ∀ (α : Fin d → ℕ) (x : NonstdPointSpace d), x ∈ nonstdFinitePoint d →
        nonstdSmoothEval (nonstdIteratedPartialDeriv α f) (nonstdPointTopEquiv.symm x) ∈
          rhoNullComplex ρ := by
  unfold rhoNullSmooth; exact Iff.rfl

/-- The external set $\mathcal{F}_\rho({}^*\mathcal{E}(\mathbb{R}^d))$ of $\rho$-finite
non-standard smooth functions (`Definition D: rho-Moderate and rho-Finite Functions`). -/
def rhoFiniteSmooth (ρ : NonstdReal d) :
    Set (NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :=
  {f | ∀ (α : Fin d → ℕ) (x : NonstdPointSpace d), x ∈ nonstdFinitePoint d →
    nonstdSmoothEval (nonstdIteratedPartialDeriv α f) (nonstdPointTopEquiv.symm x) ∈
      rhoFiniteComplex ρ}

theorem rhoFiniteSmooth_def (ρ : NonstdReal d) :
    rhoFiniteSmooth d ρ =
      {f | ∀ (α : Fin d → ℕ) (x : NonstdPointSpace d), x ∈ nonstdFinitePoint d →
        nonstdSmoothEval (nonstdIteratedPartialDeriv α f) (nonstdPointTopEquiv.symm x) ∈
          rhoFiniteComplex ρ} := by
  unfold rhoFiniteSmooth; rfl

@[simp]
theorem mem_rhoFiniteSmooth_iff {ρ : NonstdReal d}
    {f : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))} :
    f ∈ rhoFiniteSmooth d ρ ↔
      ∀ (α : Fin d → ℕ) (x : NonstdPointSpace d), x ∈ nonstdFinitePoint d →
        nonstdSmoothEval (nonstdIteratedPartialDeriv α f) (nonstdPointTopEquiv.symm x) ∈
          rhoFiniteComplex ρ := by
  unfold rhoFiniteSmooth; exact Iff.rfl

/-- The external set $\mathcal{I}_\rho({}^*\mathcal{E}(\mathbb{R}^d))$ of $\rho$-infinitesimal
non-standard smooth functions (`Definition D: rho-Moderate and rho-Finite Functions`). -/
def rhoInfinitesimalSmooth (ρ : NonstdReal d) :
    Set (NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :=
  {f | ∀ (α : Fin d → ℕ) (x : NonstdPointSpace d), x ∈ nonstdFinitePoint d →
    nonstdSmoothEval (nonstdIteratedPartialDeriv α f) (nonstdPointTopEquiv.symm x) ∈
      rhoInfinitesimalComplex ρ}

theorem rhoInfinitesimalSmooth_def (ρ : NonstdReal d) :
    rhoInfinitesimalSmooth d ρ =
      {f | ∀ (α : Fin d → ℕ) (x : NonstdPointSpace d), x ∈ nonstdFinitePoint d →
        nonstdSmoothEval (nonstdIteratedPartialDeriv α f) (nonstdPointTopEquiv.symm x) ∈
          rhoInfinitesimalComplex ρ} := by
  unfold rhoInfinitesimalSmooth; rfl

@[simp]
theorem mem_rhoInfinitesimalSmooth_iff {ρ : NonstdReal d}
    {f : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))} :
    f ∈ rhoInfinitesimalSmooth d ρ ↔
      ∀ (α : Fin d → ℕ) (x : NonstdPointSpace d), x ∈ nonstdFinitePoint d →
        nonstdSmoothEval (nonstdIteratedPartialDeriv α f) (nonstdPointTopEquiv.symm x) ∈
          rhoInfinitesimalComplex ρ := by
  unfold rhoInfinitesimalSmooth; exact Iff.rfl

/-- The external set $\mathcal{C}_\rho({}^*\mathcal{E}(\mathbb{R}^d))$ of $\rho$-constant
non-standard smooth functions (`Definition D: rho-Moderate and rho-Finite Functions`). -/
def rhoConstantSmooth (ρ : NonstdReal d) :
    Set (NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :=
  {f | ∀ (α : Fin d → ℕ) (x : NonstdPointSpace d), x ∈ nonstdFinitePoint d →
    nonstdSmoothEval (nonstdIteratedPartialDeriv α f) (nonstdPointTopEquiv.symm x) ∈
      rhoConstantComplex ρ}

theorem rhoConstantSmooth_def (ρ : NonstdReal d) :
    rhoConstantSmooth d ρ =
      {f | ∀ (α : Fin d → ℕ) (x : NonstdPointSpace d), x ∈ nonstdFinitePoint d →
        nonstdSmoothEval (nonstdIteratedPartialDeriv α f) (nonstdPointTopEquiv.symm x) ∈
          rhoConstantComplex ρ} := by
  unfold rhoConstantSmooth; rfl

@[simp]
theorem mem_rhoConstantSmooth_iff {ρ : NonstdReal d}
    {f : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))} :
    f ∈ rhoConstantSmooth d ρ ↔
      ∀ (α : Fin d → ℕ) (x : NonstdPointSpace d), x ∈ nonstdFinitePoint d →
        nonstdSmoothEval (nonstdIteratedPartialDeriv α f) (nonstdPointTopEquiv.symm x) ∈
          rhoConstantComplex ρ := by
  unfold rhoConstantSmooth; exact Iff.rfl

end GrowthClasses

section GrowthClosure

variable {d : ℕ} [NeZero d]

private lemma zero_mem_nonstdInfinitesimal : (0 : NonstdComplex d) ∈ nonstdInfinitesimal d :=
  (mem_nonstdInfinitesimalIdeal_iff).mp (nonstdInfinitesimalIdeal d).zero_mem

private lemma neg_mem_nonstdInfinitesimal {x : NonstdComplex d}
    (hx : x ∈ nonstdInfinitesimal d) : -x ∈ nonstdInfinitesimal d := by
  let u : nonstdFiniteSubring d := ⟨x, nonstdInfinitesimal_subset_nonstdFinite d hx⟩
  exact (mem_nonstdInfinitesimalIdeal_iff).mp
    ((nonstdInfinitesimalIdeal d).neg_mem ((mem_nonstdInfinitesimalIdeal_iff (x := u)).mpr hx))

private lemma add_mem_nonstdInfinitesimal {x y : NonstdComplex d}
    (hx : x ∈ nonstdInfinitesimal d) (hy : y ∈ nonstdInfinitesimal d) :
    x + y ∈ nonstdInfinitesimal d := by
  let u : nonstdFiniteSubring d := ⟨x, nonstdInfinitesimal_subset_nonstdFinite d hx⟩
  let v : nonstdFiniteSubring d := ⟨y, nonstdInfinitesimal_subset_nonstdFinite d hy⟩
  exact (mem_nonstdInfinitesimalIdeal_iff).mp
    ((nonstdInfinitesimalIdeal d).add_mem
      ((mem_nonstdInfinitesimalIdeal_iff (x := u)).mpr hx)
      ((mem_nonstdInfinitesimalIdeal_iff (x := v)).mpr hy))

private lemma zero_mem_rhoNullComplex {ρ : NonstdReal d} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal d) : (0 : NonstdComplex d) ∈ rhoNullComplex ρ :=
  (mem_rhoNullIdeal_iff hρ0 hρ).mp (rhoNullIdeal hρ0 hρ).zero_mem

private lemma neg_mem_rhoNullComplex {ρ : NonstdReal d} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal d) {x : NonstdComplex d}
    (hx : x ∈ rhoNullComplex ρ) : -x ∈ rhoNullComplex ρ := by
  have hρ1 : ρ ≤ 1 := by simpa [abs_of_pos hρ0] using (hρ 1 zero_lt_one).le
  have hx_mod : x ∈ rhoModerateSubring hρ0 hρ :=
    (mem_rhoModerateSubring_iff hρ0 hρ).mpr
      (rhoInfinitesimalComplex_subset_rhoModerateComplex hρ0 hρ1
        (rhoNullComplex_subset_rhoInfinitesimalComplex hρ0 hx))
  let u : rhoModerateSubring hρ0 hρ := ⟨x, hx_mod⟩
  exact (mem_rhoNullIdeal_iff hρ0 hρ).mp
    ((rhoNullIdeal hρ0 hρ).neg_mem ((mem_rhoNullIdeal_iff hρ0 hρ (x := u)).mpr hx))

private lemma add_mem_rhoNullComplex {ρ : NonstdReal d} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal d) {x y : NonstdComplex d}
    (hx : x ∈ rhoNullComplex ρ) (hy : y ∈ rhoNullComplex ρ) :
    x + y ∈ rhoNullComplex ρ := by
  have hρ1 : ρ ≤ 1 := by simpa [abs_of_pos hρ0] using (hρ 1 zero_lt_one).le
  have hx_mod : x ∈ rhoModerateSubring hρ0 hρ :=
    (mem_rhoModerateSubring_iff hρ0 hρ).mpr
      (rhoInfinitesimalComplex_subset_rhoModerateComplex hρ0 hρ1
        (rhoNullComplex_subset_rhoInfinitesimalComplex hρ0 hx))
  have hy_mod : y ∈ rhoModerateSubring hρ0 hρ :=
    (mem_rhoModerateSubring_iff hρ0 hρ).mpr
      (rhoInfinitesimalComplex_subset_rhoModerateComplex hρ0 hρ1
        (rhoNullComplex_subset_rhoInfinitesimalComplex hρ0 hy))
  let u : rhoModerateSubring hρ0 hρ := ⟨x, hx_mod⟩
  let v : rhoModerateSubring hρ0 hρ := ⟨y, hy_mod⟩
  exact (mem_rhoNullIdeal_iff hρ0 hρ).mp
    ((rhoNullIdeal hρ0 hρ).add_mem
      ((mem_rhoNullIdeal_iff hρ0 hρ (x := u)).mpr hx)
      ((mem_rhoNullIdeal_iff hρ0 hρ (x := v)).mpr hy))

theorem zero_mem_nonstdInfinitesimalSmooth :
    (0 : NonstdSmooth d ⊤) ∈ nonstdInfinitesimalSmooth d := by
  rw [mem_nonstdInfinitesimalSmooth_iff]
  intro α x _
  rw [nonstdIteratedPartialDeriv_map_zero, nonstdSmoothEval_zero]
  exact zero_mem_nonstdInfinitesimal

theorem neg_mem_nonstdInfinitesimalSmooth
    {f : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))}
    (hf : f ∈ nonstdInfinitesimalSmooth d) :
    -f ∈ nonstdInfinitesimalSmooth d := by
  rw [mem_nonstdInfinitesimalSmooth_iff] at hf ⊢
  intro α x hx
  rw [← neg_one_smul ℂ f, nonstdIteratedPartialDeriv_smul_fun, nonstdSmoothEval_smul, neg_one_smul]
  exact neg_mem_nonstdInfinitesimal (hf α x hx)

theorem add_mem_nonstdInfinitesimalSmooth
    {f g : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))}
    (hf : f ∈ nonstdInfinitesimalSmooth d) (hg : g ∈ nonstdInfinitesimalSmooth d) :
    f + g ∈ nonstdInfinitesimalSmooth d := by
  rw [mem_nonstdInfinitesimalSmooth_iff] at hf hg ⊢
  intro α x hx
  rw [nonstdIteratedPartialDeriv_add_fun, nonstdSmoothEval_add]
  exact add_mem_nonstdInfinitesimal (hf α x hx) (hg α x hx)

theorem zero_mem_rhoNullSmooth {ρ : NonstdReal d} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal d) :
    (0 : NonstdSmooth d ⊤) ∈ rhoNullSmooth d ρ := by
  rw [mem_rhoNullSmooth_iff]
  intro α x _
  rw [nonstdIteratedPartialDeriv_map_zero, nonstdSmoothEval_zero]
  exact zero_mem_rhoNullComplex hρ0 hρ

theorem neg_mem_rhoNullSmooth {ρ : NonstdReal d} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal d)
    {f : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))}
    (hf : f ∈ rhoNullSmooth d ρ) :
    -f ∈ rhoNullSmooth d ρ := by
  rw [mem_rhoNullSmooth_iff] at hf ⊢
  intro α x hx
  rw [← neg_one_smul ℂ f, nonstdIteratedPartialDeriv_smul_fun, nonstdSmoothEval_smul, neg_one_smul]
  exact neg_mem_rhoNullComplex hρ0 hρ (hf α x hx)

theorem add_mem_rhoNullSmooth {ρ : NonstdReal d} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal d)
    {f g : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))}
    (hf : f ∈ rhoNullSmooth d ρ) (hg : g ∈ rhoNullSmooth d ρ) :
    f + g ∈ rhoNullSmooth d ρ := by
  rw [mem_rhoNullSmooth_iff] at hf hg ⊢
  intro α x hx
  rw [nonstdIteratedPartialDeriv_add_fun, nonstdSmoothEval_add]
  exact add_mem_rhoNullComplex hρ0 hρ (hf α x hx) (hg α x hx)

end GrowthClosure

/-! ## 5. Weak Equalities (`Definition D: weak equalities`) -/

section WeakEqualities

variable {d : ℕ} [NeZero d]

/-- **(i)** Weak equality $x \approx y$ on ${}^*\mathbb{C}$: $x - y \in \mathcal{I}({}^*\mathbb{C})$
(`Definition D: weak equalities`, item `(i)`). -/
def nonstdWeakEqComplex (x y : NonstdComplex d) : Prop :=
  x - y ∈ nonstdInfinitesimal d

theorem nonstdWeakEqComplex_def (x y : NonstdComplex d) :
    nonstdWeakEqComplex x y = (x - y ∈ nonstdInfinitesimal d) := by
  unfold nonstdWeakEqComplex; rfl

@[simp]
theorem nonstdWeakEqComplex_iff {x y : NonstdComplex d} :
    nonstdWeakEqComplex x y ↔ x - y ∈ nonstdInfinitesimal d := by
  unfold nonstdWeakEqComplex; exact Iff.rfl

/-- Weak equality $\approx$ is an equivalence relation on ${}^*\mathbb{C}$. -/
theorem equivalence_nonstdWeakEqComplex : Equivalence (nonstdWeakEqComplex (d := d)) where
  refl x := by
    rw [nonstdWeakEqComplex_iff, sub_self]; exact zero_mem_nonstdInfinitesimal
  symm {x y} hxy := by
    rw [nonstdWeakEqComplex_iff] at hxy ⊢
    rw [← neg_sub]
    exact neg_mem_nonstdInfinitesimal hxy
  trans {x y z} hxy hyz := by
    rw [nonstdWeakEqComplex_iff] at hxy hyz ⊢
    rw [show x - z = (x - y) + (y - z) by abel]
    exact add_mem_nonstdInfinitesimal hxy hyz

/-- **(ii)** $\rho$-equality $x \overset{\rho}{=} y$ on ${}^*\mathbb{C}$:
$x - y \in \mathcal{N}_\rho({}^*\mathbb{C})$ (`Definition D: weak equalities`, item `(ii)`). -/
def nonstdRhoEqComplex (ρ : NonstdReal d) (x y : NonstdComplex d) : Prop :=
  x - y ∈ rhoNullComplex ρ

theorem nonstdRhoEqComplex_def (ρ : NonstdReal d) (x y : NonstdComplex d) :
    nonstdRhoEqComplex ρ x y = (x - y ∈ rhoNullComplex ρ) := by
  unfold nonstdRhoEqComplex; rfl

@[simp]
theorem nonstdRhoEqComplex_iff {ρ : NonstdReal d} {x y : NonstdComplex d} :
    nonstdRhoEqComplex ρ x y ↔ x - y ∈ rhoNullComplex ρ := by
  unfold nonstdRhoEqComplex; exact Iff.rfl

/-- $\rho$-equality $\overset{\rho}{=}$ is an equivalence relation on ${}^*\mathbb{C}$ whenever
$\rho > 0$ is infinitesimal. -/
theorem equivalence_nonstdRhoEqComplex {ρ : NonstdReal d} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal d) : Equivalence (nonstdRhoEqComplex (d := d) ρ) where
  refl x := by
    rw [nonstdRhoEqComplex_iff, sub_self]; exact zero_mem_rhoNullComplex hρ0 hρ
  symm {x y} hxy := by
    rw [nonstdRhoEqComplex_iff] at hxy ⊢
    rw [← neg_sub]
    exact neg_mem_rhoNullComplex hρ0 hρ hxy
  trans {x y z} hxy hyz := by
    rw [nonstdRhoEqComplex_iff] at hxy hyz ⊢
    rw [show x - z = (x - y) + (y - z) by abel]
    exact add_mem_rhoNullComplex hρ0 hρ hxy hyz

/-- **(iii)** Weak equality $f \approx g$ on ${}^*\mathcal{E}(\mathbb{R}^d)$:
$f - g \in \mathcal{I}({}^*\mathcal{E}(\mathbb{R}^d))$
(`Definition D: weak equalities`, item `(iii)`). -/
def nonstdWeakEqSmooth (f g : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) : Prop :=
  f - g ∈ nonstdInfinitesimalSmooth d

theorem nonstdWeakEqSmooth_def (f g : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :
    nonstdWeakEqSmooth f g = (f - g ∈ nonstdInfinitesimalSmooth d) := by
  unfold nonstdWeakEqSmooth; rfl

@[simp]
theorem nonstdWeakEqSmooth_iff {f g : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))} :
    nonstdWeakEqSmooth f g ↔ f - g ∈ nonstdInfinitesimalSmooth d := by
  unfold nonstdWeakEqSmooth; exact Iff.rfl

/-- Weak equality $\approx$ is an equivalence relation on ${}^*\mathcal{E}(\mathbb{R}^d)$. -/
theorem equivalence_nonstdWeakEqSmooth : Equivalence (nonstdWeakEqSmooth (d := d)) where
  refl f := by rw [nonstdWeakEqSmooth_iff, sub_self]; exact zero_mem_nonstdInfinitesimalSmooth
  symm {f g} hfg := by
    rw [nonstdWeakEqSmooth_iff] at hfg ⊢
    rw [← neg_sub]
    exact neg_mem_nonstdInfinitesimalSmooth hfg
  trans {f g h} hfg hgh := by
    rw [nonstdWeakEqSmooth_iff] at hfg hgh ⊢
    rw [show f - h = (f - g) + (g - h) by abel]
    exact add_mem_nonstdInfinitesimalSmooth hfg hgh

/-- **(iv)** $\rho$-equality $f \overset{\rho}{=} g$ on ${}^*\mathcal{E}(\mathbb{R}^d)$:
$f - g \in \mathcal{N}_\rho({}^*\mathcal{E}(\mathbb{R}^d))$
(`Definition D: weak equalities`, item `(iv)`). -/
def nonstdRhoEqSmooth (ρ : NonstdReal d)
    (f g : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) : Prop :=
  f - g ∈ rhoNullSmooth d ρ

theorem nonstdRhoEqSmooth_def (ρ : NonstdReal d)
    (f g : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :
    nonstdRhoEqSmooth ρ f g = (f - g ∈ rhoNullSmooth d ρ) := by
  unfold nonstdRhoEqSmooth; rfl

@[simp]
theorem nonstdRhoEqSmooth_iff {ρ : NonstdReal d}
    {f g : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))} :
    nonstdRhoEqSmooth ρ f g ↔ f - g ∈ rhoNullSmooth d ρ := by
  unfold nonstdRhoEqSmooth; exact Iff.rfl

/-- $\rho$-equality $\overset{\rho}{=}$ is an equivalence relation on
${}^*\mathcal{E}(\mathbb{R}^d)$ whenever $\rho > 0$ is infinitesimal. -/
theorem equivalence_nonstdRhoEqSmooth {ρ : NonstdReal d} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal d) : Equivalence (nonstdRhoEqSmooth (d := d) ρ) where
  refl f := by rw [nonstdRhoEqSmooth_iff, sub_self]; exact zero_mem_rhoNullSmooth hρ0 hρ
  symm {f g} hfg := by
    rw [nonstdRhoEqSmooth_iff] at hfg ⊢
    rw [← neg_sub]
    exact neg_mem_rhoNullSmooth hρ0 hρ hfg
  trans {f g h} hfg hgh := by
    rw [nonstdRhoEqSmooth_iff] at hfg hgh ⊢
    rw [show f - h = (f - g) + (g - h) by abel]
    exact add_mem_rhoNullSmooth hρ0 hρ hfg hgh

/-- **(v)** Distributional equality $f \cong g$ on ${}^*\mathcal{E}(\mathbb{R}^d)$:
$\int f(x)\tau(x)\,dx = \int g(x)\tau(x)\,dx$ for every $\tau \in \mathcal{D}(\mathbb{R}^d)$
(`Definition D: weak equalities`, item `(v)`). -/
def nonstdDistEqSmooth (f g : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∀ τ : TestSpace d,
    nonstdIntegralTop (f * ofSmoothMap (TestSpace.toSmoothMap τ)) =
      nonstdIntegralTop (g * ofSmoothMap (TestSpace.toSmoothMap τ))

theorem nonstdDistEqSmooth_def (f g : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :
    nonstdDistEqSmooth f g =
      (∀ τ : TestSpace d,
        nonstdIntegralTop (f * ofSmoothMap (TestSpace.toSmoothMap τ)) =
          nonstdIntegralTop (g * ofSmoothMap (TestSpace.toSmoothMap τ))) := by
  unfold nonstdDistEqSmooth; rfl

@[simp]
theorem nonstdDistEqSmooth_iff {f g : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))} :
    nonstdDistEqSmooth f g ↔
      ∀ τ : TestSpace d,
        nonstdIntegralTop (f * ofSmoothMap (TestSpace.toSmoothMap τ)) =
          nonstdIntegralTop (g * ofSmoothMap (TestSpace.toSmoothMap τ)) := by
  unfold nonstdDistEqSmooth; exact Iff.rfl

/-- Distributional equality $\cong$ is an equivalence relation on
${}^*\mathcal{E}(\mathbb{R}^d)$. -/
theorem equivalence_nonstdDistEqSmooth : Equivalence (nonstdDistEqSmooth (d := d)) where
  refl _ _ := rfl
  symm hfg τ := (hfg τ).symm
  trans hfg hgh τ := (hfg τ).trans (hgh τ)

/-- **(vi)** Distributional $\rho$-equality $f \overset{\rho}{\simeq} g$ on
${}^*\mathcal{E}(\mathbb{R}^d)$: $\int f(x)\tau(x)\,dx \overset{\rho}{=} \int g(x)\tau(x)\,dx$
for every $\tau \in \mathcal{D}(\mathbb{R}^d)$ (`Definition D: weak equalities`, item `(vi)`). -/
def nonstdDistRhoEqSmooth (ρ : NonstdReal d)
    (f g : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∀ τ : TestSpace d,
    nonstdRhoEqComplex ρ
      (nonstdIntegralTop (f * ofSmoothMap (TestSpace.toSmoothMap τ)))
      (nonstdIntegralTop (g * ofSmoothMap (TestSpace.toSmoothMap τ)))

theorem nonstdDistRhoEqSmooth_def (ρ : NonstdReal d)
    (f g : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :
    nonstdDistRhoEqSmooth ρ f g =
      (∀ τ : TestSpace d,
        nonstdRhoEqComplex ρ
          (nonstdIntegralTop (f * ofSmoothMap (TestSpace.toSmoothMap τ)))
          (nonstdIntegralTop (g * ofSmoothMap (TestSpace.toSmoothMap τ)))) := by
  unfold nonstdDistRhoEqSmooth; rfl

@[simp]
theorem nonstdDistRhoEqSmooth_iff {ρ : NonstdReal d}
    {f g : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))} :
    nonstdDistRhoEqSmooth ρ f g ↔
      ∀ τ : TestSpace d,
        nonstdRhoEqComplex ρ
          (nonstdIntegralTop (f * ofSmoothMap (TestSpace.toSmoothMap τ)))
          (nonstdIntegralTop (g * ofSmoothMap (TestSpace.toSmoothMap τ))) := by
  unfold nonstdDistRhoEqSmooth; exact Iff.rfl

/-- Distributional $\rho$-equality $\overset{\rho}{\simeq}$ is an equivalence relation on
${}^*\mathcal{E}(\mathbb{R}^d)$ whenever $\rho > 0$ is infinitesimal. -/
theorem equivalence_nonstdDistRhoEqSmooth {ρ : NonstdReal d} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal d) : Equivalence (nonstdDistRhoEqSmooth (d := d) ρ) where
  refl _ _ := (equivalence_nonstdRhoEqComplex hρ0 hρ).refl _
  symm hfg τ := (equivalence_nonstdRhoEqComplex hρ0 hρ).symm (hfg τ)
  trans hfg hgh τ := (equivalence_nonstdRhoEqComplex hρ0 hρ).trans (hfg τ) (hgh τ)

/-- **(vii)** Distributional weak equality $f \approxeq g$ on ${}^*\mathcal{E}(\mathbb{R}^d)$:
$\int f(x)\tau(x)\,dx \approx \int g(x)\tau(x)\,dx$ for every $\tau \in \mathcal{D}(\mathbb{R}^d)$
(`Definition D: weak equalities`, item `(vii)`). -/
def nonstdDistWeakEqSmooth (f g : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∀ τ : TestSpace d,
    nonstdWeakEqComplex
      (nonstdIntegralTop (f * ofSmoothMap (TestSpace.toSmoothMap τ)))
      (nonstdIntegralTop (g * ofSmoothMap (TestSpace.toSmoothMap τ)))

theorem nonstdDistWeakEqSmooth_def (f g : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :
    nonstdDistWeakEqSmooth f g =
      (∀ τ : TestSpace d,
        nonstdWeakEqComplex
          (nonstdIntegralTop (f * ofSmoothMap (TestSpace.toSmoothMap τ)))
          (nonstdIntegralTop (g * ofSmoothMap (TestSpace.toSmoothMap τ)))) := by
  unfold nonstdDistWeakEqSmooth; rfl

@[simp]
theorem nonstdDistWeakEqSmooth_iff {f g : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))} :
    nonstdDistWeakEqSmooth f g ↔
      ∀ τ : TestSpace d,
        nonstdWeakEqComplex
          (nonstdIntegralTop (f * ofSmoothMap (TestSpace.toSmoothMap τ)))
          (nonstdIntegralTop (g * ofSmoothMap (TestSpace.toSmoothMap τ))) := by
  unfold nonstdDistWeakEqSmooth; exact Iff.rfl

/-- Distributional weak equality $\approxeq$ is an equivalence relation on
${}^*\mathcal{E}(\mathbb{R}^d)$. -/
theorem equivalence_nonstdDistWeakEqSmooth : Equivalence (nonstdDistWeakEqSmooth (d := d)) where
  refl _ _ := (equivalence_nonstdWeakEqComplex).refl _
  symm hfg τ := (equivalence_nonstdWeakEqComplex).symm (hfg τ)
  trans hfg hgh τ := (equivalence_nonstdWeakEqComplex).trans (hfg τ) (hgh τ)

/-! ### Hierarchy of Weak Equalities -/

theorem nonstdRhoEqComplex_imp_nonstdWeakEqComplex {ρ : NonstdReal d} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal d) {x y : NonstdComplex d}
    (hxy : nonstdRhoEqComplex ρ x y) :
    nonstdWeakEqComplex x y :=
  rhoInfinitesimalComplex_subset_nonstdInfinitesimal hρ0 hρ
    (rhoNullComplex_subset_rhoInfinitesimalComplex hρ0 hxy)

theorem nonstdRhoEqSmooth_imp_nonstdWeakEqSmooth {ρ : NonstdReal d} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal d)
    {f g : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))}
    (hfg : nonstdRhoEqSmooth ρ f g) :
    nonstdWeakEqSmooth f g := by
  rw [nonstdRhoEqSmooth_iff] at hfg
  rw [nonstdWeakEqSmooth_iff]
  intro α x hx
  exact rhoInfinitesimalComplex_subset_nonstdInfinitesimal hρ0 hρ
    (rhoNullComplex_subset_rhoInfinitesimalComplex hρ0 (hfg α x hx))

theorem nonstdDistEqSmooth_imp_nonstdDistRhoEqSmooth {ρ : NonstdReal d} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal d)
    {f g : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))}
    (hfg : nonstdDistEqSmooth f g) :
    nonstdDistRhoEqSmooth ρ f g := fun τ ↦ by
  rw [hfg τ]
  exact (equivalence_nonstdRhoEqComplex hρ0 hρ).refl _

theorem nonstdDistRhoEqSmooth_imp_nonstdDistWeakEqSmooth {ρ : NonstdReal d} (hρ0 : 0 < ρ)
    (hρ : ρ ∈ nonstdRealInfinitesimal d)
    {f g : NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))}
    (hfg : nonstdDistRhoEqSmooth ρ f g) :
    nonstdDistWeakEqSmooth f g := fun τ ↦
  nonstdRhoEqComplex_imp_nonstdWeakEqComplex hρ0 hρ (hfg τ)

end WeakEqualities

end Papers.arxiv_0809_4322
