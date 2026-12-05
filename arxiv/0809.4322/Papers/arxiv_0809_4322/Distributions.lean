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
public import Mathlib.Analysis.Distribution.Distribution
public import Papers.arxiv_0809_4322.BasicSets
public import TauCeti.Analysis.Distribution.ComplexPairing
public import TauCeti.Analysis.Distribution.LineDeriv
public import TauCeti.Analysis.Distribution.TestFunction.Convergence
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.Analysis.Distribution.TestFunction.Translation
import Mathlib.Analysis.Convolution
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Distribution.SmulLeft

/-!
# Schwartz Distributions, Operations, and Convolution Continuity

Formalization of the foundational distribution definitions and operations in Section 11
("Schwartz Distributions") of Guy Berger, "Non-Standard Analysis, Multiplication of Schwartz
Distributions and Delta-Like Solution of Hopf's Equation" (`arXiv:0809.4322v1`). We relate
Mathlib's LF-topological distributions $\mathcal{D}'(\mathbb{R}^d)$ and
`Distribution.complexPairing` to sequential distributions (`Definition D: distribution`), define
multi-index differentiation, smooth multiplication, local-integrable embedding, reflection,
test-function convolution $\varphi \ast \psi$, and distribution-test convolution $F \ast \tau$,
prove Rudin's uniform-convergence criterion (`Lemma L: uniform convergence`), and establish
continuity of $x \mapsto (F \ast \tau)(x)$.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_0809_4322

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Convolution Distributions Topology

/-! ## Distribution Carrier and Operations (`Definition D: distribution`) -/

/-- The space $\mathcal{D}'(\mathbb{R}^d)$ of complex-valued Schwartz distributions on
$\mathbb{R}^d$. -/
abbrev DistSpace (d : ℕ) : Type :=
  𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)

/-- Evaluation $F[\tau]$ of a distribution $F \in \mathcal{D}'(\mathbb{R}^d)$ on a complex-valued
test function $\tau \in \mathcal{D}(\mathbb{R}^d)$. -/
@[expose] def distPairing {d : ℕ} (F : DistSpace d) (τ : TestSpace d) : ℂ :=
  F.complexPairing τ

theorem distPairing_def {d : ℕ} (F : DistSpace d) :
    distPairing F = fun τ ↦ F.complexPairing τ :=
  rfl

@[simp]
theorem distPairing_apply {d : ℕ} (F : DistSpace d) (τ : TestSpace d) :
    distPairing F τ = F.complexPairing τ :=
  rfl

theorem distPairing_add {d : ℕ} (F : DistSpace d) (τ₁ τ₂ : TestSpace d) :
    distPairing F (τ₁ + τ₂) = distPairing F τ₁ + distPairing F τ₂ :=
  map_add F.complexPairing τ₁ τ₂

theorem distPairing_smul {d : ℕ} (F : DistSpace d) (c : ℂ) (τ : TestSpace d) :
    distPairing F (c • τ) = c * distPairing F τ :=
  map_smul F.complexPairing c τ

theorem distPairing_linear {d : ℕ} (F : DistSpace d) (c₁ c₂ : ℂ) (τ₁ τ₂ : TestSpace d) :
    distPairing F (c₁ • τ₁ + c₂ • τ₂) = c₁ * distPairing F τ₁ + c₂ * distPairing F τ₂ := by
  rw [distPairing_add, distPairing_smul, distPairing_smul]

/-- Sequential characterization of a Schwartz distribution $F : \mathcal{D}(\mathbb{R}^d) \to
\mathbb{C}$ (`Definition D: distribution`): complex-linear and sequentially continuous on
sequences $(\tau_k)$ supported in a common open ball $\{x : \|x\| < R\}$ whose iterated
derivatives converge uniformly. -/
@[expose] def IsSequentialDist {d : ℕ} (F : TestSpace d → ℂ) : Prop :=
  (∀ (c₁ c₂ : ℂ) (τ₁ τ₂ : TestSpace d),
    F (c₁ • τ₁ + c₂ • τ₂) = c₁ * F τ₁ + c₂ * F τ₂) ∧
  (∀ (τSeq : ℕ → TestSpace d) (τ : TestSpace d),
    (∃ R : ℝ, (∀ k : ℕ, tsupport (τSeq k) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) ∧
      (∀ m : ℕ, TendstoUniformly
        (fun k ↦ iteratedFDeriv ℝ m (τSeq k - τ : EuclideanSpace ℝ (Fin d) → ℂ)) 0 atTop)) →
    Tendsto (fun k ↦ F (τSeq k)) atTop (𝓝 (F τ)))

theorem isSequentialDist_iff {d : ℕ} (F : TestSpace d → ℂ) :
    IsSequentialDist F ↔
      (∀ (c₁ c₂ : ℂ) (τ₁ τ₂ : TestSpace d),
        F (c₁ • τ₁ + c₂ • τ₂) = c₁ * F τ₁ + c₂ * F τ₂) ∧
      (∀ (τSeq : ℕ → TestSpace d) (τ : TestSpace d),
        (∃ R : ℝ, (∀ k : ℕ, tsupport (τSeq k) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) ∧
          (∀ m : ℕ, TendstoUniformly
            (fun k ↦ iteratedFDeriv ℝ m (τSeq k - τ : EuclideanSpace ℝ (Fin d) → ℂ)) 0 atTop)) →
        Tendsto (fun k ↦ F (τSeq k)) atTop (𝓝 (F τ))) :=
  Iff.rfl

/-- Every LF-topological distribution $T \in \mathcal{D}'(\mathbb{R}^d)$ satisfies the sequential
distribution axioms of `Definition D: distribution`. -/
theorem isSequentialDist_distPairing {d : ℕ} (T : DistSpace d) :
    IsSequentialDist (distPairing T) := by
  refine ⟨distPairing_linear T, ?_⟩
  rintro τSeq τ ⟨R, hsupp, hunif⟩
  have hunif' : ∀ m : ℕ, (m : ℕ∞) ≤ ⊤ →
      TendstoUniformly (fun k ↦ iteratedFDeriv ℝ m (τSeq k : EuclideanSpace ℝ (Fin d) → ℂ))
        (iteratedFDeriv ℝ m (τ : EuclideanSpace ℝ (Fin d) → ℂ)) atTop := by
    intro m _
    have hm := hunif m
    rw [Metric.tendstoUniformly_iff] at hm ⊢
    intro ε hε
    filter_upwards [hm ε hε] with k hk x
    have hsub : iteratedFDeriv ℝ m (τSeq k - τ : EuclideanSpace ℝ (Fin d) → ℂ) x =
        iteratedFDeriv ℝ m (τSeq k : EuclideanSpace ℝ (Fin d) → ℂ) x -
          iteratedFDeriv ℝ m (τ : EuclideanSpace ℝ (Fin d) → ℂ) x :=
      congrFun (iteratedFDeriv_sub ((τSeq k).contDiff.of_le (mod_cast le_top))
        (τ.contDiff.of_le (mod_cast le_top))) x
    have hdist := hk x
    rw [Pi.zero_apply, dist_zero_left, hsub, ← dist_eq_norm'] at hdist
    exact hdist
  exact (T.complexPairing.continuous.tendsto τ).comp
    (TestFunction.tendsto_of_tendstoUniformly_iteratedFDeriv
      (isCompact_closedBall 0 R) (Set.subset_univ _)
      (fun k ↦ (hsupp k).trans Metric.ball_subset_closedBall) hunif')

/-- Multi-index partial derivative $\partial^\alpha \tau$ on $\mathcal{D}(\mathbb{R}^d)$, iterating
coordinate directional derivatives $\partial_{e_i}^{\alpha_i}$. -/
@[expose] def partialDerivTest {d : ℕ} (α : Fin d → ℕ) (τ : TestSpace d) : TestSpace d :=
  Fin.foldl d
    (fun φ i ↦ (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)))^[α i] φ) τ

theorem partialDerivTest_def {d : ℕ} (α : Fin d → ℕ) (τ : TestSpace d) :
    partialDerivTest α τ =
      Fin.foldl d
        (fun φ i ↦ (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)))^[α i] φ) τ := rfl

/-- Multi-index partial derivative $\partial^\alpha F$ on $\mathcal{D}'(\mathbb{R}^d)$. -/
@[expose] def partialDerivDist {d : ℕ} (α : Fin d → ℕ) (F : DistSpace d) : DistSpace d :=
  Fin.foldl d
    (fun G i ↦ (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)))^[α i] G) F

private lemma iterate_comm_of_comm {α β : Type*} (f : α → β) (T : α → α) (S : β → β)
    (hTS : ∀ x, f (T x) = S (f x)) (k : ℕ) (x : α) :
    f (T^[k] x) = S^[k] (f x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hTS, ih]

/-- Commutation of a map `f` with a `Fin.foldl` composition of iterated endomorphisms. -/
theorem foldl_iterate_comm {α β ι : Type*} (f : α → β) (T : ι → α → α) (S : ι → β → β)
    (hTS : ∀ i x, f (T i x) = S i (f x)) :
    ∀ (m : ℕ) (a : Fin m → ℕ) (idx : Fin m → ι) (x : α),
      f (Fin.foldl m (fun y i ↦ (T (idx i))^[a i] y) x) =
        Fin.foldl m (fun y i ↦ (S (idx i))^[a i] y) (f x)
  | 0, _, _, _ => rfl
  | m + 1, a, idx, x => by
    rw [Fin.foldl_succ, Fin.foldl_succ,
      foldl_iterate_comm f T S hTS m (fun i ↦ a i.succ) (fun i ↦ idx i.succ),
      iterate_comm_of_comm f _ _ (hTS (idx 0))]

@[simp]
theorem partialDerivTest_zero {d : ℕ} (τ : TestSpace d) :
    partialDerivTest (fun _ : Fin d ↦ 0) τ = τ := by
  have hfold : ∀ (m : ℕ) (f : Fin m → ℕ) (φ : TestSpace d)
      (g : Fin m → EuclideanSpace ℝ (Fin d)),
      (∀ i, f i = 0) → Fin.foldl m (fun ψ i ↦ (LineDeriv.lineDerivOp (g i))^[f i] ψ) φ = φ := by
    intro m
    induction m with
    | zero => intro _ φ _ _; rfl
    | succ m ih =>
      intro f φ g hf
      rw [Fin.foldl_succ, hf 0, Function.iterate_zero_apply]
      exact ih (fun i ↦ f i.succ) φ (fun i ↦ g i.succ) fun i ↦ hf i.succ
  exact hfold d _ τ _ fun _ ↦ rfl

theorem partialDerivTest_lineDerivOp_comm {d : ℕ} (α : Fin d → ℕ)
    (v : EuclideanSpace ℝ (Fin d)) (τ : TestSpace d) :
    partialDerivTest α (LineDeriv.lineDerivOp v τ) =
      LineDeriv.lineDerivOp v (partialDerivTest α τ) :=
  (foldl_iterate_comm (LineDeriv.lineDerivOp v)
    (fun w : EuclideanSpace ℝ (Fin d) ↦ LineDeriv.lineDerivOp w)
    (fun w : EuclideanSpace ℝ (Fin d) ↦ LineDeriv.lineDerivOp w)
    (fun w η ↦ TestFunction.lineDerivOp_comm η v w) d α
    (fun i ↦ EuclideanSpace.single i (1 : ℝ)) τ).symm

theorem partialDerivTest_add {d : ℕ} (α β : Fin d → ℕ) (τ : TestSpace d) :
    partialDerivTest (α + β) τ = partialDerivTest α (partialDerivTest β τ) := by
  have hfold : ∀ (m : ℕ) (a b : Fin m → ℕ) (g : Fin m → EuclideanSpace ℝ (Fin d))
      (φ : TestSpace d),
      Fin.foldl m (fun ψ i ↦ (LineDeriv.lineDerivOp (g i))^[a i + b i] ψ) φ =
        Fin.foldl m (fun ψ i ↦ (LineDeriv.lineDerivOp (g i))^[a i] ψ)
          (Fin.foldl m (fun ψ i ↦ (LineDeriv.lineDerivOp (g i))^[b i] ψ) φ) := by
    intro m
    induction m with
    | zero => intro _ _ _ _; rfl
    | succ m ih =>
      intro a b g φ
      have hcomm := foldl_iterate_comm ((LineDeriv.lineDerivOp (g 0))^[a 0])
        (fun w : EuclideanSpace ℝ (Fin d) ↦ LineDeriv.lineDerivOp w)
        (fun w : EuclideanSpace ℝ (Fin d) ↦ LineDeriv.lineDerivOp w)
        (fun w ψ ↦ (iterate_comm_of_comm (LineDeriv.lineDerivOp w) _ _
          (fun η ↦ (TestFunction.lineDerivOp_comm η (g 0) w).symm) (a 0) ψ).symm)
        m (fun i ↦ b i.succ) (fun i ↦ g i.succ) ((LineDeriv.lineDerivOp (g 0))^[b 0] φ)
      rw [Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_succ, Function.iterate_add_apply,
        ih (fun i ↦ a i.succ) (fun i ↦ b i.succ) (fun i ↦ g i.succ), hcomm]
  exact hfold d α β (fun i ↦ EuclideanSpace.single i (1 : ℝ)) τ

private lemma iterate_lineDerivOp_complexPairing {d : ℕ} (F : DistSpace d)
    (v : EuclideanSpace ℝ (Fin d)) (k : ℕ) (τ : TestSpace d) :
    ((LineDeriv.lineDerivOp v)^[k] F).complexPairing τ =
      (-1 : ℂ) ^ k * F.complexPairing ((LineDeriv.lineDerivOp v)^[k] τ) := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', ih,
      Distribution.complexPairing_lineDerivOp, pow_succ']
    ring

/-- Transposition formula $(\partial^\alpha F)[\tau] = (-1)^{|\alpha|} F[\partial^\alpha \tau]$. -/
theorem partialDerivDist_complexPairing {d : ℕ} (α : Fin d → ℕ) (F : DistSpace d)
    (τ : TestSpace d) :
    (partialDerivDist α F).complexPairing τ =
      (-1 : ℂ) ^ multiIndexNorm α * F.complexPairing (partialDerivTest α τ) := by
  rw [multiIndexNorm_apply]
  have hfold : ∀ (m : ℕ) (a : Fin m → ℕ) (g : Fin m → EuclideanSpace ℝ (Fin d))
      (G : DistSpace d) (φ : TestSpace d),
      (Fin.foldl m (fun H i ↦ (LineDeriv.lineDerivOp (g i))^[a i] H) G).complexPairing φ =
        (-1 : ℂ) ^ (∑ i : Fin m, a i) *
          G.complexPairing (Fin.foldl m (fun ψ i ↦ (LineDeriv.lineDerivOp (g i))^[a i] ψ) φ) := by
    intro m
    induction m with
    | zero => intro _ _ _ _; simp
    | succ m ih =>
      intro a g G φ
      have hcomm := foldl_iterate_comm ((LineDeriv.lineDerivOp (g 0))^[a 0])
        (fun w : EuclideanSpace ℝ (Fin d) ↦ LineDeriv.lineDerivOp w)
        (fun w : EuclideanSpace ℝ (Fin d) ↦ LineDeriv.lineDerivOp w)
        (fun w ψ ↦ (iterate_comm_of_comm (LineDeriv.lineDerivOp w) _ _
          (fun η ↦ (TestFunction.lineDerivOp_comm η (g 0) w).symm) (a 0) ψ).symm)
        m (fun i ↦ a i.succ) (fun i ↦ g i.succ) φ
      rw [Fin.foldl_succ, Fin.foldl_succ, Fin.sum_univ_succ,
        ih (fun i ↦ a i.succ) (fun i ↦ g i.succ), iterate_lineDerivOp_complexPairing, pow_add,
        hcomm]
      ring
  exact hfold d α (fun i ↦ EuclideanSpace.single i (1 : ℝ)) F τ

private lemma smoothMap_top_re_contDiff {d : ℕ}
    (g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ (g ⟨x, Set.mem_univ x⟩).re) := by
  have hg : ContDiff ℝ ∞ g.extend := contDiffOn_univ.mp g.contDiffOn_extend
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (g ⟨x, Set.mem_univ x⟩).re) =
      Complex.reCLM ∘ g.extend := by
    ext x
    simp
  rw [heq]
  exact Complex.reCLM.contDiff.comp hg

private lemma smoothMap_top_im_contDiff {d : ℕ}
    (g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ (g ⟨x, Set.mem_univ x⟩).im) := by
  have hg : ContDiff ℝ ∞ g.extend := contDiffOn_univ.mp g.contDiffOn_extend
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (g ⟨x, Set.mem_univ x⟩).im) =
      Complex.imCLM ∘ g.extend := by
    ext x
    simp
  rw [heq]
  exact Complex.imCLM.contDiff.comp hg

/-- Pointwise product $g \tau \in \mathcal{D}(\mathbb{R}^d)$ of a smooth function
$g \in \mathcal{E}(\mathbb{R}^d)$ and a test function $\tau \in \mathcal{D}(\mathbb{R}^d)$. -/
def smulSmoothTest {d : ℕ}
    (g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) (τ : TestSpace d) : TestSpace d :=
  TestFunction.smulLeftCLM (smoothMap_top_re_contDiff g) τ +
    Complex.I • TestFunction.smulLeftCLM (smoothMap_top_im_contDiff g) τ

@[simp]
theorem smulSmoothTest_apply {d : ℕ}
    (g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) (τ : TestSpace d)
    (x : EuclideanSpace ℝ (Fin d)) :
    smulSmoothTest g τ x = g ⟨x, Set.mem_univ x⟩ * τ x := by
  change (TestFunction.smulLeftCLM (smoothMap_top_re_contDiff g) τ) x +
      Complex.I * (TestFunction.smulLeftCLM (smoothMap_top_im_contDiff g) τ) x = _
  rw [TestFunction.smulLeftCLM_apply, TestFunction.smulLeftCLM_apply, Complex.real_smul,
    Complex.real_smul]
  calc
    ((g ⟨x, Set.mem_univ x⟩).re : ℂ) * τ x +
        Complex.I * (((g ⟨x, Set.mem_univ x⟩).im : ℂ) * τ x)
      = ((g ⟨x, Set.mem_univ x⟩).re + (g ⟨x, Set.mem_univ x⟩).im * Complex.I) * τ x := by ring
    _ = g ⟨x, Set.mem_univ x⟩ * τ x := by rw [Complex.re_add_im]

/-- Multiplication $g F$ of a distribution $F \in \mathcal{D}'(\mathbb{R}^d)$ by a smooth function
$g \in \mathcal{E}(\mathbb{R}^d)$, defined by $(g F)[\tau] = F[g \tau]$. -/
def smulSmoothDist {d : ℕ}
    (g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) (F : DistSpace d) : DistSpace d :=
  Distribution.smulLeftCLM (smoothMap_top_re_contDiff g) F +
    Complex.I • Distribution.smulLeftCLM (smoothMap_top_im_contDiff g) F

@[simp]
theorem smulSmoothDist_complexPairing {d : ℕ}
    (g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) (F : DistSpace d) (τ : TestSpace d) :
    (smulSmoothDist g F).complexPairing τ = F.complexPairing (smulSmoothTest g τ) := by
  simp only [smulSmoothDist, smulSmoothTest, Distribution.complexPairing_add,
    Distribution.complexPairing_smul, Distribution.complexPairing_smulLeftCLM,
    map_add, map_smul, smul_eq_mul]

/-- Canonical embedding of a locally integrable function
$f \in \mathcal{L}_{\mathrm{loc}}(\mathbb{R}^d)$ into $\mathcal{D}'(\mathbb{R}^d)$. -/
@[expose] def locallyIntegrableToDist {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) : DistSpace d :=
  Distribution.ofFun ⊤ f volume (⊤ : ℕ∞)

theorem locallyIntegrableToDist_apply {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : LocallyIntegrable f volume) (τ : TestSpace d) :
    (locallyIntegrableToDist f).complexPairing τ = ∫ x, τ x * f x :=
  Distribution.complexPairing_ofFun (hf.locallyIntegrableOn _) τ

/-- The embedding of $\mathcal{L}_{\mathrm{loc}}(\mathbb{R}^d)$ into $\mathcal{D}'(\mathbb{R}^d)$
commutes with multiplication by smooth functions $g \in \mathcal{E}(\mathbb{R}^d)$. -/
theorem locallyIntegrableToDist_smulSmooth {d : ℕ}
    (g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : LocallyIntegrable f volume) :
    smulSmoothDist g (locallyIntegrableToDist f) =
      locallyIntegrableToDist (fun x ↦ g ⟨x, Set.mem_univ x⟩ * f x) := by
  have hgf : LocallyIntegrable (fun x ↦ g ⟨x, Set.mem_univ x⟩ * f x) volume :=
    hf.continuous_mul (g.continuous.comp (continuous_id.subtype_mk _))
  ext φ
  have hφ : (smulSmoothDist g (locallyIntegrableToDist f)).complexPairing
      (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) =
      (locallyIntegrableToDist (fun x ↦ g ⟨x, Set.mem_univ x⟩ * f x)).complexPairing
      (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) := by
    rw [smulSmoothDist_complexPairing, locallyIntegrableToDist_apply hf,
      locallyIntegrableToDist_apply hgf]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [smulSmoothTest_apply, TestFunction.postcompCLM_apply, Function.comp_apply,
      Complex.ofRealCLM_apply]
    ring
  simpa only [Distribution.complexPairing_postcompCLM_ofRealCLM] using hφ

/-- Reflection $\tilde{\tau}(x) = \tau(-x)$ of a test function
$\tau \in \mathcal{D}(\mathbb{R}^d)$. -/
@[expose] def reflectTest {d : ℕ} (τ : TestSpace d) : TestSpace d where
  toFun x := τ (-x)
  contDiff' := τ.contDiff.comp contDiff_neg
  hasCompactSupport' := τ.hasCompactSupport.comp_homeomorph (Homeomorph.neg _)
  tsupport_subset' := Set.subset_univ _

@[simp]
theorem reflectTest_apply {d : ℕ} (τ : TestSpace d) (x : EuclideanSpace ℝ (Fin d)) :
    reflectTest τ x = τ (-x) :=
  rfl

@[simp]
theorem reflectTest_reflectTest {d : ℕ} (τ : TestSpace d) :
    reflectTest (reflectTest τ) = τ := by
  ext x; simp

/-- Shifted reflection $t \mapsto \tau(x - t)$ of $\tau \in \mathcal{D}(\mathbb{R}^d)$ at
$x \in \mathbb{R}^d$. -/
@[expose] def shiftReflectTest {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (τ : TestSpace d) :
    TestSpace d :=
  TauCeti.translateTestFunction (h := x) (Set.mapsTo_univ _ _) (reflectTest τ)

@[simp]
theorem shiftReflectTest_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (τ : TestSpace d)
    (t : EuclideanSpace ℝ (Fin d)) :
    shiftReflectTest x τ t = τ (x - t) := by
  simp [shiftReflectTest]

/-- Convolution $(F \ast \tau)(x) = F_t[\tau(x - t)]$ of a distribution
$F \in \mathcal{D}'(\mathbb{R}^d)$ with a test function $\tau \in \mathcal{D}(\mathbb{R}^d)$. -/
@[expose] def distConvTest {d : ℕ} (F : DistSpace d) (τ : TestSpace d)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  F.complexPairing (shiftReflectTest x τ)

theorem distConvTest_def {d : ℕ} (F : DistSpace d) (τ : TestSpace d) :
    distConvTest F τ = fun x ↦ F.complexPairing (shiftReflectTest x τ) :=
  rfl

@[simp]
theorem distConvTest_apply {d : ℕ} (F : DistSpace d) (τ : TestSpace d)
    (x : EuclideanSpace ℝ (Fin d)) :
    distConvTest F τ x = F.complexPairing (shiftReflectTest x τ) :=
  rfl

/-- Convolution $(\varphi \ast \psi)(x) = \int \varphi(t)\psi(x - t)\,dt$ of two test functions
$\varphi, \psi \in \mathcal{D}(\mathbb{R}^d)$. -/
@[expose] def testConv {d : ℕ} (φ ψ : TestSpace d) : TestSpace d where
  toFun := (φ : EuclideanSpace ℝ (Fin d) → ℂ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
  contDiff' := ψ.hasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    φ.continuous.locallyIntegrable ψ.contDiff
  hasCompactSupport' := φ.hasCompactSupport.convolution (ContinuousLinearMap.mul ℝ ℂ)
    ψ.hasCompactSupport
  tsupport_subset' := Set.subset_univ _

@[simp]
theorem testConv_apply {d : ℕ} (φ ψ : TestSpace d) (x : EuclideanSpace ℝ (Fin d)) :
    testConv φ ψ x = ∫ t, φ t * ψ (x - t) :=
  rfl

theorem testConv_eq_distConvTest {d : ℕ} (φ ψ : TestSpace d) (x : EuclideanSpace ℝ (Fin d)) :
    testConv φ ψ x = distConvTest (locallyIntegrableToDist φ) ψ x := by
  rw [testConv_apply, distConvTest_apply,
    locallyIntegrableToDist_apply φ.continuous.locallyIntegrable]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [mul_comm]

/-! ## Uniform Convergence Criterion (`Lemma L: uniform convergence`) -/

/-- `Lemma L: uniform convergence` (Rudin, p. 148): a sequence of functions $(f_n)$ converges
uniformly to $g$ on $E$ if and only if $(f_n - g)|_E$ is eventually bounded and
$M_n = \sup_{x \in E} \|f_n(x) - g(x)\| \to 0$. -/
theorem tendstoUniformlyOn_iff_eventually_bddAbove_and_sSup_tendsto_zero
    {α β : Type*} [SeminormedAddCommGroup β] {f : ℕ → α → β} {g : α → β} {E : Set α} :
    TendstoUniformlyOn f g atTop E ↔
      (∀ᶠ n in atTop, BddAbove ((fun x ↦ ‖f n x - g x‖) '' E)) ∧
      Tendsto (fun n ↦ sSup ((fun x ↦ ‖f n x - g x‖) '' E)) atTop (𝓝 0) := by
  rw [Metric.tendstoUniformlyOn_iff]
  constructor
  · intro hunif
    refine ⟨?_, ?_⟩
    · filter_upwards [hunif 1 zero_lt_one] with n hn
      refine ⟨1, ?_⟩
      rintro _ ⟨x, hx, h⟩; subst h
      have hd := hn x hx; rw [dist_comm, dist_eq_norm] at hd; exact hd.le
    · rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hunif (ε / 2) (half_pos hε)] with n hn
      have hnonneg : 0 ≤ sSup ((fun x ↦ ‖f n x - g x‖) '' E) :=
        Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
      have hle : sSup ((fun x ↦ ‖f n x - g x‖) '' E) ≤ ε / 2 := by
        refine Real.sSup_le (fun _ ⟨x, hx, h⟩ ↦ ?_) (half_pos hε).le
        subst h
        have hd := hn x hx; rw [dist_comm, dist_eq_norm] at hd; exact hd.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]; linarith
  · rintro ⟨hbdd, hlim⟩ ε hε
    rw [Metric.tendsto_nhds] at hlim
    filter_upwards [hbdd, hlim ε hε] with n hbn hln x hx
    have hnonneg : 0 ≤ sSup ((fun y ↦ ‖f n y - g y‖) '' E) :=
      Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hln
    rw [dist_comm, dist_eq_norm]
    exact (le_csSup hbn ⟨x, hx, rfl⟩).trans_lt hln

/-- Bounded-difference form of `Lemma L: uniform convergence`: when $f_n - g$ is bounded on $E$
for each $n$, $f_n \to g$ uniformly on $E$ if and only if
$\sup_{x \in E} \|f_n(x) - g(x)\| \to 0$. -/
theorem tendstoUniformlyOn_iff_iSup_norm_sub_tendsto_zero
    {α β : Type*} [SeminormedAddCommGroup β] {f : ℕ → α → β} {g : α → β} {E : Set α}
    (hbdd : ∀ n : ℕ, BddAbove ((fun x ↦ ‖f n x - g x‖) '' E)) :
    TendstoUniformlyOn f g atTop E ↔
      Tendsto (fun n ↦ sSup ((fun x ↦ ‖f n x - g x‖) '' E)) atTop (𝓝 0) := by
  rw [tendstoUniformlyOn_iff_eventually_bddAbove_and_sSup_tendsto_zero]
  exact and_iff_right (Filter.Eventually.of_forall hbdd)

/-! ## Continuity of $F \ast \tau$ -/

/-- Existence of a positive radius enclosing the topological support of a test function. -/
theorem exists_radius_tsupport_subset_closedBall {d : ℕ} (τ : TestSpace d) :
    ∃ R : ℝ, 0 < R ∧ tsupport (τ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ Metric.closedBall 0 R := by
  obtain ⟨r, hr⟩ := τ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  exact ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right r 1),
    hr.trans (Metric.closedBall_subset_closedBall (le_max_left r 1))⟩

/-- Support bound for the shifted reflection $t \mapsto \tau(x - t)$. -/
theorem tsupport_shiftReflectTest_subset_closedBall {d : ℕ} (τ : TestSpace d) {R r : ℝ}
    (hR : tsupport (τ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ Metric.closedBall 0 R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ r) :
    tsupport (shiftReflectTest x τ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
      Metric.closedBall 0 (r + R) := by
  refine closure_minimal (fun t ht ↦ ?_) Metric.isClosed_closedBall
  rw [Function.mem_support, shiftReflectTest_apply] at ht
  have hxt : ‖x - t‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hR (subset_tsupport _ (Function.mem_support.mpr ht))
  rw [Metric.mem_closedBall, dist_zero_right]
  calc
    ‖t‖ = ‖x - (x - t)‖ := by abel_nf
    _ ≤ ‖x‖ + ‖x - t‖ := norm_sub_le x (x - t)
    _ ≤ r + R := add_le_add hx hxt

/-- Continuous multilinear map pulling back $m$-linear maps along negation in each argument. -/
@[expose] def reflectMultilinearMap (d m : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) ℂ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) ℂ :=
  ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin m ↦ -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))

/-- Iterated Fréchet derivative of $t \mapsto \tau(x - t)$. -/
theorem iteratedFDeriv_shiftReflectTest {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (τ : TestSpace d) (m : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ m (shiftReflectTest x τ : EuclideanSpace ℝ (Fin d) → ℂ) t =
      reflectMultilinearMap d m
        (iteratedFDeriv ℝ m (τ : EuclideanSpace ℝ (Fin d) → ℂ) (x - t)) := by
  have heq : (shiftReflectTest x τ : EuclideanSpace ℝ (Fin d) → ℂ) =
      (fun u : EuclideanSpace ℝ (Fin d) ↦ (τ : EuclideanSpace ℝ (Fin d) → ℂ) (x + u)) ∘
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := by
    ext u; simp [sub_eq_add_neg]
  have h1 : ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin d) ↦
      (τ : EuclideanSpace ℝ (Fin d) → ℂ) (x + u)) :=
    τ.contDiff.comp (contDiff_const.add contDiff_id)
  have hadd : ∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin d)),
      iteratedFDeriv ℝ k (fun u ↦ (τ : EuclideanSpace ℝ (Fin d) → ℂ) (x + u)) y =
        iteratedFDeriv ℝ k (τ : EuclideanSpace ℝ (Fin d) → ℂ) (x + y) := by
    intro k; induction k with
    | zero => intro y; ext w; simp [iteratedFDeriv_zero_apply]
    | succ k ih =>
      intro y
      have hΦ : ContDiff ℝ ∞ (iteratedFDeriv ℝ k (τ : EuclideanSpace ℝ (Fin d) → ℂ)) :=
        τ.contDiff.iteratedFDeriv_right (by simp)
      have hfderiv_comp :
          fderiv ℝ (fun u : EuclideanSpace ℝ (Fin d) ↦
            iteratedFDeriv ℝ k (τ : EuclideanSpace ℝ (Fin d) → ℂ) (x + u)) y =
          (fderiv ℝ (iteratedFDeriv ℝ k (τ : EuclideanSpace ℝ (Fin d) → ℂ)) (x + y)).comp
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) :=
        ((hΦ.differentiable (by simp) (x + y)).hasFDerivAt.comp y
          ((hasFDerivAt_id y).const_add x)).fderiv
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, funext ih, hfderiv_comp,
        ContinuousLinearMap.comp_id]
      rfl
  rw [heq, ContinuousLinearMap.iteratedFDeriv_comp_right
    (f := fun u : EuclideanSpace ℝ (Fin d) ↦ (τ : EuclideanSpace ℝ (Fin d) → ℂ) (x + u))
    (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) h1 t (mod_cast le_top), hadd]
  simp [reflectMultilinearMap, sub_eq_add_neg]

private lemma tendsto_shiftReflectTest {d : ℕ} (τ : TestSpace d)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun x ↦ shiftReflectTest x τ) (𝓝 x₀) (𝓝 (shiftReflectTest x₀ τ)) := by
  obtain ⟨R, _, hR⟩ := exists_radius_tsupport_subset_closedBall τ
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (‖x₀‖ + 1 + R)
  have hK : IsCompact K := isCompact_closedBall 0 (‖x₀‖ + 1 + R)
  let ι := {x : EuclideanSpace ℝ (Fin d) // ‖x - x₀‖ ≤ 1}
  let φ : ι → TestSpace d := fun i ↦ shiftReflectTest i.1 τ
  have hφK : ∀ i : ι, tsupport (φ i) ⊆ K := by
    intro i
    have hi : ‖i.1‖ ≤ ‖x₀‖ + 1 := by
      have htri : ‖i.1‖ ≤ ‖x₀‖ + ‖i.1 - x₀‖ := by
        calc
          ‖i.1‖ = ‖x₀ + (i.1 - x₀)‖ := by abel_nf
          _ ≤ ‖x₀‖ + ‖i.1 - x₀‖ := norm_add_le _ _
      linarith [i.2]
    exact tsupport_shiftReflectTest_subset_closedBall τ hR hi
  have hunif : ∀ m : ℕ, (m : ℕ∞) ≤ ⊤ →
      TendstoUniformly (fun i : ι ↦ iteratedFDeriv ℝ m (φ i))
        (iteratedFDeriv ℝ m (shiftReflectTest x₀ τ)) (comap Subtype.val (𝓝 x₀)) := by
    intro m _
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    let D := iteratedFDeriv ℝ m (τ : EuclideanSpace ℝ (Fin d) → ℂ)
    have hD_unif : UniformContinuous D :=
      (τ.hasCompactSupport.iteratedFDeriv m).uniformContinuous_of_continuous
        (τ.contDiff.continuous_iteratedFDeriv (mod_cast le_top))
    let C : ℝ := ‖reflectMultilinearMap d m‖ + 1
    have hC_pos : 0 < C := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hD_unif
      ((ε / 2) / C) (div_pos (half_pos hε) hC_pos)
    rw [Filter.eventually_comap, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun x hx i hi t ↦ ?_⟩
    subst hi
    simp only [φ, iteratedFDeriv_shiftReflectTest]
    rw [dist_eq_norm, ← map_sub]
    calc
      ‖reflectMultilinearMap d m (D (x₀ - t) - D (i.1 - t))‖
        ≤ ‖reflectMultilinearMap d m‖ * ‖D (x₀ - t) - D (i.1 - t)‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ((ε / 2) / C) := by
            have hxt : dist (x₀ - t) (i.1 - t) < δ := by rw [dist_sub_right, dist_comm]; exact hx
            have hd := hδ hxt; rw [dist_eq_norm] at hd
            exact mul_le_mul (by linarith) hd.le (norm_nonneg _) hC_pos.le
      _ = ε / 2 := mul_div_cancel₀ (ε / 2) hC_pos.ne'
      _ < ε := half_lt_self hε
  have hlim_sub := TestFunction.tendsto_of_tendstoUniformly_iteratedFDeriv hK (Set.subset_univ _)
    hφK hunif
  rw [Filter.tendsto_iff_forall_eventually_mem]
  intro U hU
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (Filter.eventually_comap.mp (hlim_sub hU))
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun x hx ↦ ?_⟩
  have hx1 : ‖x - x₀‖ ≤ 1 := by
    rw [dist_eq_norm] at hx; exact (lt_of_lt_of_le hx (min_le_right _ _)).le
  exact hball (lt_of_lt_of_le hx (min_le_left _ _)) ⟨x, hx1⟩ rfl

/-- Continuity of $x \mapsto (F \ast \tau)(x)$ for $F \in \mathcal{D}'(\mathbb{R}^d)$ and
$\tau \in \mathcal{D}(\mathbb{R}^d)$. -/
theorem distConvTest_continuous {d : ℕ} (F : DistSpace d) (τ : TestSpace d) :
    Continuous (distConvTest F τ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  exact (F.complexPairing.continuous.tendsto (shiftReflectTest x₀ τ)).comp
    (tendsto_shiftReflectTest τ x₀)

end Papers.arxiv_0809_4322
