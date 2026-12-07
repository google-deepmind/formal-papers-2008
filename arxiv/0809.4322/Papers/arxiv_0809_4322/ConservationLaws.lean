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
public import Papers.arxiv_0809_4322.NonstandardSmooth
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conservation Laws in ${}^*\mathcal{E}(\Omega)$

Formalization of the first half of Section 13 ("Conservation Laws in ${}^*\mathcal{E}(\Omega)$
and the Hopf Equation") of Guy Berger, "Non-Standard Analysis, Multiplication of Schwartz
Distributions and Delta-Like Solution of Hopf's Equation" (`arXiv:0809.4322v2`). We establish the
equivalence of the conservative PDE form, the quasilinear chain-rule form, and the integral
conservation law on a non-standard strip $\Omega = (0, L) \times (0, \infty)$ for both holomorphic
and real-valued smooth fluxes, together with formal counterexamples documenting the holomorphy
hypothesis.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_0809_4322

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology

/-! ## 1. Ambient Space and Non-Standard Strip Domain -/

/-- Two-dimensional space-time ambient space $\mathbb{R}^2$ with spatial coordinate $x = p_0$ and
time coordinate $t = p_1$. -/
abbrev E2 : Type :=
  EuclideanSpace ℝ (Fin 2)

/-- Standard coordinate constructor $(x, t) \mapsto x e_0 + t e_1 \in \mathbb{R}^2$. -/
noncomputable def mkE2 (x t : ℝ) : E2 :=
  EuclideanSpace.single 0 x + EuclideanSpace.single 1 t

theorem mkE2_def (x t : ℝ) :
    mkE2 x t = EuclideanSpace.single 0 x + EuclideanSpace.single 1 t := by
  unfold mkE2; rfl

@[simp]
theorem mkE2_apply_zero (x t : ℝ) : mkE2 x t 0 = x := by
  unfold mkE2; simp

@[simp]
theorem mkE2_apply_one (x t : ℝ) : mkE2 x t 1 = t := by
  unfold mkE2; simp

@[simp]
theorem mkE2_coord (p : E2) : mkE2 (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> simp

private lemma isOpen_stripDomain (L : EReal) :
    IsOpen {p : E2 | 0 < p 0 ∧ (p 0 : EReal) < L ∧ 0 < p 1} := by
  have h0 : IsOpen {p : E2 | 0 < p 0} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
  have h1 : IsOpen {p : E2 | 0 < p 1} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)
  have hL : IsOpen {p : E2 | (p 0 : EReal) < L} := by
    induction L using EReal.rec with
    | bot =>
      have hemp : {p : E2 | (p 0 : EReal) < ⊥} = ∅ := by ext p; simp
      rw [hemp]; exact isOpen_empty
    | coe r =>
      have heq : {p : E2 | (p 0 : EReal) < (r : EReal)} = {p : E2 | p 0 < r} := by
        ext p; simp [EReal.coe_lt_coe_iff]
      rw [heq]; exact isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const
    | top =>
      have huniv : {p : E2 | (p 0 : EReal) < ⊤} = Set.univ := by ext p; simp [EReal.coe_lt_top]
      rw [huniv]; exact isOpen_univ
  have heq : {p : E2 | 0 < p 0 ∧ (p 0 : EReal) < L ∧ 0 < p 1} =
      {p : E2 | 0 < p 0} ∩ ({p : E2 | (p 0 : EReal) < L} ∩ {p : E2 | 0 < p 1}) := by
    ext p; simp
  rw [heq]
  exact h0.inter (hL.inter h1)

/-- The open space-time strip $\Omega = (0, L) \times (0, \infty) \subseteq \mathbb{R}^2$ for
$L \in \mathbb{R}_+ \cup \{\infty\}$ (`Theorem 13.1`). -/
def stripDomain (L : EReal) : Opens E2 where
  carrier := {p : E2 | 0 < p 0 ∧ (p 0 : EReal) < L ∧ 0 < p 1}
  is_open' := isOpen_stripDomain L

theorem stripDomain_def (L : EReal) :
    (stripDomain L : Set E2) = {p : E2 | 0 < p 0 ∧ (p 0 : EReal) < L ∧ 0 < p 1} := by
  unfold stripDomain; rfl

@[simp]
theorem mem_stripDomain_iff {L : EReal} {p : E2} :
    p ∈ stripDomain L ↔ 0 < p 0 ∧ (p 0 : EReal) < L ∧ 0 < p 1 := by
  unfold stripDomain; exact Iff.rfl

theorem nonempty_stripDomain {L : EReal} (hL : 0 < L) : (stripDomain L : Set E2).Nonempty := by
  induction L using EReal.rec with
  | bot => exact False.elim (not_lt_bot hL)
  | coe r =>
    have hr : 0 < r := EReal.coe_pos.mp hL
    refine ⟨mkE2 (r / 2) 1, ?_⟩
    simp only [SetLike.mem_coe, mem_stripDomain_iff, mkE2_apply_zero, mkE2_apply_one,
      EReal.coe_lt_coe_iff]
    exact ⟨by linarith, by linarith, zero_lt_one⟩
  | top =>
    refine ⟨mkE2 1 1, ?_⟩
    simp only [SetLike.mem_coe, mem_stripDomain_iff, mkE2_apply_zero, mkE2_apply_one,
      zero_lt_one, true_and]
    exact ⟨EReal.coe_lt_top 1, trivial⟩

/-- Strict inequality $x < L$ in ${}^*\mathbb{R}$ for $L \in \mathbb{R} \cup \{\pm\infty\}$. -/
def nonstdLtEReal {d : ℕ} [NeZero d] (x : NonstdReal d) (L : EReal) : Prop :=
  match L with
  | ⊥ => False
  | (r : ℝ) => x < ofReal r
  | ⊤ => True

theorem nonstdLtEReal_def {d : ℕ} [NeZero d] (x : NonstdReal d) (L : EReal) :
    nonstdLtEReal x L =
      match L with
      | ⊥ => False
      | (r : ℝ) => x < ofReal r
      | ⊤ => True := by
  unfold nonstdLtEReal; rfl

@[simp]
theorem nonstdLtEReal_bot {d : ℕ} [NeZero d] (x : NonstdReal d) :
    nonstdLtEReal x ⊥ ↔ False := by
  unfold nonstdLtEReal; exact Iff.rfl

@[simp]
theorem nonstdLtEReal_coe_real {d : ℕ} [NeZero d] (x : NonstdReal d) (r : ℝ) :
    nonstdLtEReal x (r : EReal) ↔ x < ofReal r := by
  unfold nonstdLtEReal; exact Iff.rfl

@[simp]
theorem nonstdLtEReal_top {d : ℕ} [NeZero d] (x : NonstdReal d) :
    nonstdLtEReal x ⊤ ↔ True := by
  unfold nonstdLtEReal; exact Iff.rfl

@[simp]
theorem nonstdLtEReal_coe_iff {d : ℕ} [NeZero d] (x_φ : TestSpace d → ℝ) (L : EReal) :
    nonstdLtEReal (x_φ : NonstdReal d) L ↔
      ∀ᶠ φ in (basicUltrafilter d : Filter (TestSpace d)), (x_φ φ : EReal) < L := by
  induction L using EReal.rec with
  | bot =>
    simp only [nonstdLtEReal_bot, not_lt_bot, Filter.eventually_false_iff_eq_bot]
    exact ⟨False.elim, fun h ↦ Filter.NeBot.ne inferInstance h⟩
  | coe r =>
    simp only [nonstdLtEReal_coe_real, EReal.coe_lt_coe_iff]
    exact Filter.Germ.coe_lt
  | top =>
    simp only [nonstdLtEReal_top, EReal.coe_lt_top, Filter.eventually_true]

/-- Membership $(x, t) \in {}^*\Omega$ in the non-standard strip $0 < x < L$ and $t > 0$. -/
def IsInNonstdStrip (L : EReal) (x t : NonstdReal 2) : Prop :=
  0 < x ∧ nonstdLtEReal x L ∧ 0 < t

theorem isInNonstdStrip_def (L : EReal) (x t : NonstdReal 2) :
    IsInNonstdStrip L x t = (0 < x ∧ nonstdLtEReal x L ∧ 0 < t) := by
  unfold IsInNonstdStrip; rfl

@[simp]
theorem isInNonstdStrip_iff {L : EReal} {x t : NonstdReal 2} :
    IsInNonstdStrip L x t ↔ 0 < x ∧ nonstdLtEReal x L ∧ 0 < t := by
  unfold IsInNonstdStrip; exact Iff.rfl

theorem isInNonstdStrip_coe_iff (L : EReal) (x_φ t_φ : TestSpace 2 → ℝ) :
    IsInNonstdStrip L (x_φ : NonstdReal 2) (t_φ : NonstdReal 2) ↔
      ∀ᶠ φ in (basicUltrafilter 2 : Filter (TestSpace 2)),
        mkE2 (x_φ φ) (t_φ φ) ∈ stripDomain L := by
  rw [isInNonstdStrip_iff, nonstdLtEReal_coe_iff,
    show (0 : NonstdReal 2) = ((fun _ : TestSpace 2 ↦ (0 : ℝ)) : NonstdReal 2) from rfl,
    Filter.Germ.coe_lt, Filter.Germ.coe_lt]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · filter_upwards [h1, h2, h3] with φ h1φ h2φ h3φ
    simp [mem_stripDomain_iff, h1φ, h2φ, h3φ]
  · filter_upwards [h] with φ hφ
    simpa [mem_stripDomain_iff] using hφ.1
  · filter_upwards [h] with φ hφ
    simpa [mem_stripDomain_iff] using hφ.2.1
  · filter_upwards [h] with φ hφ
    simpa [mem_stripDomain_iff] using hφ.2.2

/-- Construct the non-standard point $(x, t) \in {}^*\Omega$ from coordinates
$x, t \in {}^*\mathbb{R}$ satisfying $0 < x < L$ and $t > 0$. -/
noncomputable def mkNonstdPoint2 {L : EReal} (hL : 0 < L) (x t : NonstdReal 2)
    (_h : IsInNonstdStrip L x t) : NonstdPoint 2 (stripDomain L) := by
  classical
  let p₀ : stripDomain L :=
    ⟨(nonempty_stripDomain hL).choose, (nonempty_stripDomain hL).choose_spec⟩
  exact Filter.Germ.map₂
    (fun a b : ℝ ↦
      if hp : mkE2 a b ∈ stripDomain L then (⟨mkE2 a b, hp⟩ : stripDomain L) else p₀)
    x t

@[simp]
theorem nonstdSmoothEval_mkNonstdPoint2_coe {L : EReal} (hL : 0 < L)
    (u_φ : TestSpace 2 → SmoothMap (stripDomain L) ℂ) (x_φ t_φ : TestSpace 2 → ℝ)
    (h : IsInNonstdStrip L (x_φ : NonstdReal 2) (t_φ : NonstdReal 2)) :
    nonstdSmoothEval (u_φ : NonstdSmooth 2 (stripDomain L))
        (mkNonstdPoint2 hL (x_φ : NonstdReal 2) (t_φ : NonstdReal 2) h) =
      ((fun φ ↦ (u_φ φ).extend (mkE2 (x_φ φ) (t_φ φ)) : TestSpace 2 → ℂ) :
        NonstdComplex 2) := by
  unfold mkNonstdPoint2
  classical
  rw [Filter.Germ.map₂_coe, nonstdSmoothEval_coe]
  refine Filter.Germ.coe_eq.mpr ?_
  filter_upwards [(isInNonstdStrip_coe_iff L x_φ t_φ).mp h] with φ hp
  simp [hp, SmoothMap.extend_apply_of_mem]

/-! ## 2. Non-Standard Flux Composition and Spatial Interval Integration -/

/-- Non-standard extension ${}^*F : {}^*\mathbb{C} \to {}^*\mathbb{C}$ of a complex function
$F : \mathbb{C} \to \mathbb{C}$. -/
noncomputable def nonstdEvalHolomorphic (F : ℂ → ℂ) : NonstdComplex 2 → NonstdComplex 2 :=
  Filter.Germ.map F

theorem nonstdEvalHolomorphic_def (F : ℂ → ℂ) :
    nonstdEvalHolomorphic F = Filter.Germ.map F := by
  unfold nonstdEvalHolomorphic; rfl

@[simp]
theorem nonstdEvalHolomorphic_coe (F : ℂ → ℂ) (z_φ : TestSpace 2 → ℂ) :
    nonstdEvalHolomorphic F (z_φ : NonstdComplex 2) =
      ((fun φ ↦ F (z_φ φ) : TestSpace 2 → ℂ) : NonstdComplex 2) := by
  unfold nonstdEvalHolomorphic; rfl

/-- Postcomposition of a smooth map $g \in \mathcal{E}(\Omega)$ with an entire holomorphic flux
$F : \mathbb{C} \to \mathbb{C}$. -/
noncomputable def smoothMapCompHolomorphic {Ω : Opens E2} (F : ℂ → ℂ)
    (hF : Differentiable ℂ F) (g : SmoothMap Ω ℂ) : SmoothMap Ω ℂ :=
  SmoothMap.ofContDiffOn (F ∘ g.extend)
    ((ContDiff.restrict_scalars ℝ (hF.contDiff (n := ∞))).comp_contDiffOn g.contDiffOn_extend)

theorem smoothMapCompHolomorphic_def {Ω : Opens E2} (F : ℂ → ℂ)
    (hF : Differentiable ℂ F) (g : SmoothMap Ω ℂ) :
    smoothMapCompHolomorphic F hF g =
      SmoothMap.ofContDiffOn (F ∘ g.extend)
        ((ContDiff.restrict_scalars ℝ (hF.contDiff (n := ∞))).comp_contDiffOn
          g.contDiffOn_extend) := by
  unfold smoothMapCompHolomorphic; rfl

@[simp]
theorem smoothMapCompHolomorphic_apply {Ω : Opens E2} (F : ℂ → ℂ)
    (hF : Differentiable ℂ F) (g : SmoothMap Ω ℂ) (p : Ω) :
    smoothMapCompHolomorphic F hF g p = F (g p) := by
  unfold smoothMapCompHolomorphic
  rw [SmoothMap.ofContDiffOn_apply, Function.comp_apply, g.extend_coe]

private lemma smoothMap_partialDeriv_compHolomorphic {Ω : Opens E2} (F : ℂ → ℂ)
    (hF : Differentiable ℂ F) (j : Fin 2) (g : SmoothMap Ω ℂ) :
    SmoothMap.partialDerivCLM ℂ j (smoothMapCompHolomorphic F hF g) =
      smoothMapCompHolomorphic (deriv F) hF.deriv g * SmoothMap.partialDerivCLM ℂ j g := by
  ext p
  change SmoothMap.partialDerivCLM ℂ j (smoothMapCompHolomorphic F hF g) p =
    smoothMapCompHolomorphic (deriv F) hF.deriv g p * SmoothMap.partialDerivCLM ℂ j g p
  unfold smoothMapCompHolomorphic
  rw [SmoothMap.partialDerivCLM_def, SmoothMap.lineDerivCLM_ofContDiffOn_eq_fderiv,
    SmoothMap.ofContDiffOn_apply, Function.comp_apply, g.extend_coe,
    SmoothMap.lineDerivCLM_apply_eq_fderiv]
  have hg : HasFDerivAt g.extend (fderiv ℝ g.extend p.1) p.1 :=
    ((g.contDiffAt_extend p.2).differentiableAt (by simp)).hasFDerivAt
  have hf : HasFDerivAt F ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (deriv F (g.extend p.1))).restrictScalars ℝ) (g.extend p.1) :=
    (hF (g.extend p.1)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [(hf.comp p.1 hg).fderiv, g.extend_coe]
  simp [mul_comm]

/-- Postcomposition ${}^*F(u) \in {}^*\mathcal{E}(\Omega)$ of $u \in {}^*\mathcal{E}(\Omega)$ with
an entire holomorphic flux $F : \mathbb{C} \to \mathbb{C}$. -/
noncomputable def nonstdCompHolomorphic {Ω : Opens E2} (F : ℂ → ℂ) (hF : Differentiable ℂ F) :
    NonstdSmooth 2 Ω → NonstdSmooth 2 Ω :=
  Filter.Germ.map (smoothMapCompHolomorphic F hF)

theorem nonstdCompHolomorphic_def {Ω : Opens E2} (F : ℂ → ℂ) (hF : Differentiable ℂ F) :
    (nonstdCompHolomorphic F hF : NonstdSmooth 2 Ω → NonstdSmooth 2 Ω) =
      Filter.Germ.map (smoothMapCompHolomorphic F hF) := by
  unfold nonstdCompHolomorphic; rfl

@[simp]
theorem nonstdCompHolomorphic_coe {Ω : Opens E2} (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (u_φ : TestSpace 2 → SmoothMap Ω ℂ) :
    nonstdCompHolomorphic F hF (u_φ : NonstdSmooth 2 Ω) =
      ((fun φ ↦ smoothMapCompHolomorphic F hF (u_φ φ) : TestSpace 2 → SmoothMap Ω ℂ) :
        NonstdSmooth 2 Ω) := by
  unfold nonstdCompHolomorphic; rfl

@[simp]
theorem nonstdSmoothEval_nonstdCompHolomorphic {Ω : Opens E2} (F : ℂ → ℂ)
    (hF : Differentiable ℂ F) (u : NonstdSmooth 2 Ω) (x : NonstdPoint 2 Ω) :
    nonstdSmoothEval (nonstdCompHolomorphic F hF u) x =
      nonstdEvalHolomorphic F (nonstdSmoothEval u x) := by
  induction u using Filter.Germ.inductionOn with | h u_φ =>
  induction x using Filter.Germ.inductionOn with | h X_φ =>
  rw [nonstdCompHolomorphic_coe, nonstdSmoothEval_coe, nonstdSmoothEval_coe,
    nonstdEvalHolomorphic_coe]
  exact Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦
    smoothMapCompHolomorphic_apply F hF (u_φ φ) (X_φ φ)

/-- Chain rule $\partial_{x_j}[{}^*F(u)] = {}^*F'(u)\,\partial_{x_j} u$ in
${}^*\mathcal{E}(\Omega)$ (`main.tex:1885-1886`). -/
theorem nonstdPartialDeriv_nonstdCompHolomorphic {Ω : Opens E2} (F : ℂ → ℂ)
    (hF : Differentiable ℂ F) (j : Fin 2) (u : NonstdSmooth 2 Ω) :
    nonstdPartialDeriv j (nonstdCompHolomorphic F hF u) =
      nonstdCompHolomorphic (deriv F) hF.deriv u * nonstdPartialDeriv j u := by
  induction u using Filter.Germ.inductionOn with | h u_φ =>
  rw [nonstdCompHolomorphic_coe, nonstdPartialDeriv_coe, nonstdCompHolomorphic_coe,
    nonstdPartialDeriv_coe, ← Filter.Germ.coe_mul]
  refine Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ ?_
  exact smoothMap_partialDeriv_compHolomorphic F hF j (u_φ φ)

/-- Non-standard spatial interval integral $\int_a^b u(x, t)\, dx \in {}^*\mathbb{C}$ for
$u \in {}^*\mathcal{E}(\Omega)$ and $a, b, t \in {}^*\mathbb{R}$. -/
noncomputable def nonstdStripSpaceIntegral {L : EReal}
    (u : NonstdSmooth 2 (stripDomain L)) (a b t : NonstdReal 2) : NonstdComplex 2 :=
  Filter.Germ.map₂
    (fun (g : SmoothMap (stripDomain L) ℂ) (p : ℝ × ℝ × ℝ) ↦
      ∫ x in p.1..p.2.1, g.extend (mkE2 x p.2.2))
    u (Filter.Germ.map₂ (fun x yz ↦ (x, yz)) a (Filter.Germ.map₂ Prod.mk b t))

theorem nonstdStripSpaceIntegral_def {L : EReal} :
    (nonstdStripSpaceIntegral (L := L)) =
      fun u a b t ↦ Filter.Germ.map₂
        (fun (g : SmoothMap (stripDomain L) ℂ) (p : ℝ × ℝ × ℝ) ↦
          ∫ x in p.1..p.2.1, g.extend (mkE2 x p.2.2))
        u (Filter.Germ.map₂ (fun x yz ↦ (x, yz)) a (Filter.Germ.map₂ Prod.mk b t)) := by
  unfold nonstdStripSpaceIntegral; rfl

@[simp]
theorem nonstdStripSpaceIntegral_coe {L : EReal}
    (u_φ : TestSpace 2 → SmoothMap (stripDomain L) ℂ) (a_φ b_φ t_φ : TestSpace 2 → ℝ) :
    nonstdStripSpaceIntegral (u_φ : NonstdSmooth 2 (stripDomain L))
        (a_φ : NonstdReal 2) (b_φ : NonstdReal 2) (t_φ : NonstdReal 2) =
      ((fun φ ↦ ∫ x in a_φ φ..b_φ φ, (u_φ φ).extend (mkE2 x (t_φ φ)) : TestSpace 2 → ℂ) :
        NonstdComplex 2) := by
  unfold nonstdStripSpaceIntegral; rfl

/-- Non-standard time derivative $\frac{d}{dt}\int_a^b u(x, t)\, dx \in {}^*\mathbb{C}$ defined
via the classical $t$-derivative of $s \mapsto \int_{a_\varphi}^{b_\varphi} u_\varphi(x, s)\, dx$
at $t_\varphi$. -/
noncomputable def nonstdStripSpaceIntegralDerivT {L : EReal}
    (u : NonstdSmooth 2 (stripDomain L)) (a b t : NonstdReal 2) : NonstdComplex 2 :=
  Filter.Germ.map₂
    (fun (g : SmoothMap (stripDomain L) ℂ) (p : ℝ × ℝ × ℝ) ↦
      deriv (fun s : ℝ ↦ ∫ x in p.1..p.2.1, g.extend (mkE2 x s)) p.2.2)
    u (Filter.Germ.map₂ (fun x yz ↦ (x, yz)) a (Filter.Germ.map₂ Prod.mk b t))

theorem nonstdStripSpaceIntegralDerivT_def {L : EReal} :
    (nonstdStripSpaceIntegralDerivT (L := L)) =
      fun u a b t ↦ Filter.Germ.map₂
        (fun (g : SmoothMap (stripDomain L) ℂ) (p : ℝ × ℝ × ℝ) ↦
          deriv (fun s : ℝ ↦ ∫ x in p.1..p.2.1, g.extend (mkE2 x s)) p.2.2)
        u (Filter.Germ.map₂ (fun x yz ↦ (x, yz)) a (Filter.Germ.map₂ Prod.mk b t)) := by
  unfold nonstdStripSpaceIntegralDerivT; rfl

@[simp]
theorem nonstdStripSpaceIntegralDerivT_coe {L : EReal}
    (u_φ : TestSpace 2 → SmoothMap (stripDomain L) ℂ) (a_φ b_φ t_φ : TestSpace 2 → ℝ) :
    nonstdStripSpaceIntegralDerivT (u_φ : NonstdSmooth 2 (stripDomain L))
        (a_φ : NonstdReal 2) (b_φ : NonstdReal 2) (t_φ : NonstdReal 2) =
      ((fun φ ↦ deriv (fun s : ℝ ↦ ∫ x in a_φ φ..b_φ φ, (u_φ φ).extend (mkE2 x s)) (t_φ φ) :
        TestSpace 2 → ℂ) : NonstdComplex 2) := by
  unfold nonstdStripSpaceIntegralDerivT; rfl

/-! ## 3. Classical Strip Calculus & Theorem `T: Conservation Laws` -/

theorem hasDerivAt_mkE2_zero (x t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ mkE2 r t) (EuclideanSpace.single 0 1) x := by
  have hfun : (fun r : ℝ ↦ mkE2 r t) =
      fun r : ℝ ↦ r • EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single 1 t := by
    ext r i
    fin_cases i <;> simp [mkE2]
  rw [hfun]
  simpa using ((hasDerivAt_id x).smul_const (EuclideanSpace.single (0 : Fin 2) 1)).add_const
    (EuclideanSpace.single (1 : Fin 2) t)

private lemma hasDerivAt_mkE2_one (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ mkE2 x s) (EuclideanSpace.single 1 1) t := by
  have hfun : (fun s : ℝ ↦ mkE2 x s) =
      fun s : ℝ ↦ EuclideanSpace.single 0 x + s • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext s i
    fin_cases i <;> simp [mkE2]
  rw [hfun]
  simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single (1 : Fin 2) 1)).const_add
    (EuclideanSpace.single (0 : Fin 2) x)

theorem continuous_mkE2_pair : Continuous (fun p : ℝ × ℝ ↦ mkE2 p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ mkE2 p.1 p.2) =
      fun p : ℝ × ℝ ↦ p.1 • EuclideanSpace.single (0 : Fin 2) 1 +
        p.2 • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext p i
    fin_cases i <;> simp [mkE2]
  rw [hfun]
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

private lemma intervalIntegrable_partialDeriv_mkE2 {L : EReal}
    (g : SmoothMap (stripDomain L) ℂ) (j : Fin 2) {a b t : ℝ} (hab : a ≤ b)
    (hmem : ∀ x ∈ Set.Icc a b, mkE2 x t ∈ stripDomain L) :
    IntervalIntegrable (fun x ↦ (SmoothMap.partialDerivCLM ℂ j g).extend (mkE2 x t))
      volume a b := by
  refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
  rw [Set.uIcc_of_le hab] at hx
  have hxm := hmem x hx
  have hfd : ContinuousWithinAt (fderiv ℝ g.extend) (stripDomain L) (mkE2 x t) :=
    ((g.contDiffOn_extend.continuousOn_fderivWithin
      (stripDomain L).isOpen.uniqueDiffOn (by simp)) (mkE2 x t) hxm).congr
      (fun y hy ↦ (fderivWithin_of_isOpen (stripDomain L).isOpen hy).symm)
      (fderivWithin_of_isOpen (stripDomain L).isOpen hxm).symm
  have hmk_cont : ContinuousAt (fun r ↦ mkE2 r t) x := (hasDerivAt_mkE2_zero x t).continuousAt
  have hfd_at : ContinuousAt (fderiv ℝ g.extend) (mkE2 x t) :=
    hfd.continuousAt ((stripDomain L).isOpen.mem_nhds hxm)
  have hfd_comp : ContinuousAt (fun r ↦ fderiv ℝ g.extend (mkE2 r t)) x :=
    ContinuousAt.comp (g := fderiv ℝ g.extend) (f := fun r ↦ mkE2 r t) hfd_at hmk_cont
  have hcont : ContinuousAt
      (fun r ↦ fderiv ℝ g.extend (mkE2 r t) (EuclideanSpace.single j 1)) x :=
    (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)).continuous.continuousAt.comp
      hfd_comp
  refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · have hev : ∀ᶠ r in 𝓝 x, mkE2 r t ∈ stripDomain L :=
      Filter.eventually_iff.mpr (hmk_cont.preimage_mem_nhds ((stripDomain L).isOpen.mem_nhds hxm))
    filter_upwards [nhdsWithin_le_nhds hev] with r hr
    rw [(SmoothMap.partialDerivCLM ℂ j g).extend_apply_of_mem hr,
      SmoothMap.partialDerivCLM_def, SmoothMap.lineDerivCLM_apply_eq_fderiv]
  · rw [(SmoothMap.partialDerivCLM ℂ j g).extend_apply_of_mem hxm,
      SmoothMap.partialDerivCLM_def, SmoothMap.lineDerivCLM_apply_eq_fderiv]

private lemma classical_hasDerivAt_stripIntegral {L : EReal}
    (g : SmoothMap (stripDomain L) ℂ) {a b t : ℝ}
    (ha : 0 < a) (hab : a < b) (hbL : (b : EReal) < L) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ ∫ x in a..b, g.extend (mkE2 x s))
      (∫ x in a..b, (SmoothMap.partialDerivCLM ℂ 1 g).extend (mkE2 x t)) t := by
  let ε : ℝ := t / 2
  have hε : 0 < ε := half_pos ht
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hrect : ∀ x ∈ Set.Icc a b, ∀ s ∈ Metric.closedBall t ε,
      mkE2 x s ∈ stripDomain L := by
    intro x hx s hs
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hs
    dsimp only [ε] at hs
    simp only [mem_stripDomain_iff, mkE2_apply_zero, mkE2_apply_one]
    refine ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hx.2) hbL, ?_⟩
    linarith
  have hcont_deriv : ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ g.extend (mkE2 p.1 p.2) (EuclideanSpace.single 1 1))
      (Set.Icc a b ×ˢ Metric.closedBall t ε) := by
    have hfd_cont : ContinuousOn (fderiv ℝ g.extend) (stripDomain L) :=
      (g.contDiffOn_extend.continuousOn_fderivWithin
        (stripDomain L).isOpen.uniqueDiffOn (by simp)).congr fun y hy ↦
        (fderivWithin_of_isOpen (stripDomain L).isOpen hy).symm
    exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single 1 1)).continuous.comp_continuousOn
      (hfd_cont.comp continuous_mkE2_pair.continuousOn fun p hp ↦ hrect p.1 hp.1 p.2 hp.2)
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc.prod (isCompact_closedBall t ε)).exists_bound_of_continuousOn
    hcont_deriv
  let C : ℝ := max C₀ 0
  have hint_s : ∀ s ∈ Metric.ball t ε, Integrable (fun x ↦ g.extend (mkE2 x s)) μ := by
    intro s hs
    have hmk_s : Continuous (fun x ↦ mkE2 x s) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_mkE2_zero x s).continuousAt
    have hcont_x : ContinuousOn (fun x ↦ g.extend (mkE2 x s)) (Set.Icc a b) :=
      g.contDiffOn_extend.continuousOn.comp hmk_s.continuousOn
        fun x hx ↦ hrect x hx s (Metric.ball_subset_closedBall hs)
    exact (hcont_x.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hdom : HasDerivAt (fun s : ℝ ↦ ∫ x, g.extend (mkE2 x s) ∂μ)
      (∫ x, fderiv ℝ g.extend (mkE2 x t) (EuclideanSpace.single 1 1) ∂μ) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (bound := fun _ ↦ C)
      (F := fun s x ↦ g.extend (mkE2 x s))
      (F' := fun s x ↦ fderiv ℝ g.extend (mkE2 x s) (EuclideanSpace.single 1 1))
      (Metric.ball_mem_nhds t hε) ?_ (hint_s t (Metric.mem_ball_self hε)) ?_ ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_).2
    · filter_upwards [Metric.ball_mem_nhds t hε] with s hs
      exact (hint_s s hs).aestronglyMeasurable
    · have hcont_t : ContinuousOn
          (fun x ↦ fderiv ℝ g.extend (mkE2 x t) (EuclideanSpace.single 1 1)) (Set.Icc a b) :=
        hcont_deriv.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x hx ↦ ⟨hx, Metric.mem_closedBall_self hε.le⟩
      exact (hcont_t.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self |>.aestronglyMeasurable
    · refine ae_restrict_mem measurableSet_Ioc |>.mono fun x hx s hs ↦ ?_
      exact (hC₀ (x, s) ⟨Set.Ioc_subset_Icc_self hx, Metric.ball_subset_closedBall hs⟩).trans
        (le_max_left C₀ 0)
    · refine ae_restrict_mem measurableSet_Ioc |>.mono fun x hx s hs ↦ ?_
      have hmem := hrect x (Set.Ioc_subset_Icc_self hx) s (Metric.ball_subset_closedBall hs)
      have hg : HasFDerivAt g.extend (fderiv ℝ g.extend (mkE2 x s)) (mkE2 x s) :=
        ((g.contDiffAt_extend hmem).differentiableAt (by simp)).hasFDerivAt
      exact hg.comp_hasDerivAt s (hasDerivAt_mkE2_one x s)
  have heq_fn : (fun s : ℝ ↦ ∫ x in a..b, g.extend (mkE2 x s)) =
      (fun s : ℝ ↦ ∫ x, g.extend (mkE2 x s) ∂μ) := by
    ext s; exact intervalIntegral.integral_of_le hab.le
  rw [heq_fn, intervalIntegral.integral_of_le hab.le]
  refine hdom.congr_deriv ?_
  refine integral_congr_ae (ae_restrict_mem measurableSet_Ioc |>.mono fun x hx ↦ ?_)
  have hmem := hrect x (Set.Ioc_subset_Icc_self hx) t (Metric.mem_closedBall_self hε.le)
  dsimp only
  rw [(SmoothMap.partialDerivCLM ℂ 1 g).extend_apply_of_mem hmem,
    SmoothMap.partialDerivCLM_def, SmoothMap.lineDerivCLM_apply_eq_fderiv]

private lemma classical_stripIntegral_flux_eq {L : EReal}
    (g : SmoothMap (stripDomain L) ℂ) (flux : SmoothMap (stripDomain L) ℂ)
    {a b t : ℝ} (ha : 0 < a) (hab : a < b) (hbL : (b : EReal) < L) (ht : 0 < t) :
    deriv (fun s : ℝ ↦ ∫ x in a..b, g.extend (mkE2 x s)) t -
        (flux ⟨mkE2 a t, by simp [mem_stripDomain_iff, ha,
            lt_trans (EReal.coe_lt_coe_iff.mpr hab) hbL, ht]⟩ -
         flux ⟨mkE2 b t, by simp [mem_stripDomain_iff, lt_trans ha hab, hbL, ht]⟩) =
      ∫ x in a..b, (SmoothMap.partialDerivCLM ℂ 1 g + SmoothMap.partialDerivCLM ℂ 0 flux).extend
        (mkE2 x t) := by
  have ha_mem : mkE2 a t ∈ stripDomain L := by
    simp [mem_stripDomain_iff, ha, lt_trans (EReal.coe_lt_coe_iff.mpr hab) hbL, ht]
  have hb_mem : mkE2 b t ∈ stripDomain L := by
    simp [mem_stripDomain_iff, lt_trans ha hab, hbL, ht]
  have hmem_Icc : ∀ x ∈ Set.Icc a b, mkE2 x t ∈ stripDomain L := by
    intro x hx
    simp only [mem_stripDomain_iff, mkE2_apply_zero, mkE2_apply_one]
    exact ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hx.2) hbL, ht⟩
  have hftc : ∫ x in a..b, (SmoothMap.partialDerivCLM ℂ 0 flux).extend (mkE2 x t) =
      flux ⟨mkE2 b t, hb_mem⟩ - flux ⟨mkE2 a t, ha_mem⟩ := by
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun r : ℝ ↦ flux.extend (mkE2 r t))
          ((SmoothMap.partialDerivCLM ℂ 0 flux).extend (mkE2 x t)) x := by
      intro x hx
      rw [Set.uIcc_of_le hab.le] at hx
      have hxm := hmem_Icc x hx
      have hf : HasFDerivAt flux.extend (fderiv ℝ flux.extend (mkE2 x t)) (mkE2 x t) :=
        ((flux.contDiffAt_extend hxm).differentiableAt (by simp)).hasFDerivAt
      rw [(SmoothMap.partialDerivCLM ℂ 0 flux).extend_apply_of_mem hxm,
        SmoothMap.partialDerivCLM_def, SmoothMap.lineDerivCLM_apply_eq_fderiv]
      exact hf.comp_hasDerivAt x (hasDerivAt_mkE2_zero x t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (intervalIntegrable_partialDeriv_mkE2 flux 0 hab.le hmem_Icc),
      flux.extend_apply_of_mem hb_mem, flux.extend_apply_of_mem ha_mem]
  rw [(classical_hasDerivAt_stripIntegral g ha hab hbL ht).deriv]
  have hsum : ∫ x in a..b,
      (SmoothMap.partialDerivCLM ℂ 1 g + SmoothMap.partialDerivCLM ℂ 0 flux).extend
        (mkE2 x t) =
      (∫ x in a..b, (SmoothMap.partialDerivCLM ℂ 1 g).extend (mkE2 x t)) +
      (∫ x in a..b, (SmoothMap.partialDerivCLM ℂ 0 flux).extend (mkE2 x t)) := by
    simp only [SmoothMap.extend_add, Pi.add_apply]
    exact intervalIntegral.integral_add
      (intervalIntegrable_partialDeriv_mkE2 g 1 hab.le hmem_Icc)
      (intervalIntegrable_partialDeriv_mkE2 flux 0 hab.le hmem_Icc)
  rw [hsum, hftc]
  ring

private lemma exists_interval_integral_ne_zero_of_ne_zero {L : EReal}
    (h : SmoothMap (stripDomain L) ℂ) {x₀ t₀ : ℝ}
    (hx₀ : 0 < x₀) (hx₀L : (x₀ : EReal) < L) (ht₀ : 0 < t₀)
    (hne : h ⟨mkE2 x₀ t₀, by simp [mem_stripDomain_iff, hx₀, hx₀L, ht₀]⟩ ≠ 0) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ (b : EReal) < L ∧
      ∫ x in a..b, h.extend (mkE2 x t₀) ≠ 0 := by
  let c : ℂ := star (h ⟨mkE2 x₀ t₀, by simp [mem_stripDomain_iff, hx₀, hx₀L, ht₀]⟩)
  let φ : ℝ → ℝ := fun x ↦ (c * h.extend (mkE2 x t₀)).re
  have hmem0 : mkE2 x₀ t₀ ∈ stripDomain L := by simp [mem_stripDomain_iff, hx₀, hx₀L, ht₀]
  have hmk_cont : ContinuousAt (fun x ↦ mkE2 x t₀) x₀ := (hasDerivAt_mkE2_zero x₀ t₀).continuousAt
  have hφ_pos : 0 < φ x₀ := by
    dsimp only [φ, c]
    rw [h.extend_apply_of_mem hmem0, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hne
  have h_comp0 : ContinuousAt (fun x ↦ h.extend (mkE2 x t₀)) x₀ :=
    ContinuousAt.comp (g := h.extend) (f := fun x ↦ mkE2 x t₀)
      (h.contDiffAt_extend hmem0).continuousAt hmk_cont
  have hφ_cont : ContinuousAt φ x₀ :=
    Complex.continuous_re.continuousAt.comp (ContinuousAt.mul continuousAt_const h_comp0)
  have hev_pos : ∀ᶠ x in 𝓝 x₀, 0 < φ x := hφ_cont.eventually (lt_mem_nhds hφ_pos)
  have hev_strip : ∀ᶠ x : ℝ in 𝓝 x₀, 0 < x ∧ (x : EReal) < L := by
    have hev : ∀ᶠ x in 𝓝 x₀, mkE2 x t₀ ∈ stripDomain L :=
      Filter.eventually_iff.mpr
        (hmk_cont.preimage_mem_nhds ((stripDomain L).isOpen.mem_nhds hmem0))
    filter_upwards [hev] with x hx
    have hx' := mem_stripDomain_iff.mp hx
    simp only [mkE2_apply_zero] at hx'
    exact ⟨hx'.1, hx'.2.1⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hev_pos.and hev_strip)
  let a : ℝ := x₀ - δ / 2
  let b : ℝ := x₀ + δ / 2
  have hab : a < b := by dsimp [a, b]; linarith
  have hsub : ∀ x ∈ Set.Icc a b, dist x x₀ < δ := fun x hx ↦ by
    rw [Real.dist_eq, abs_lt]
    dsimp [a, b] at hx
    constructor <;> linarith [hx.1, hx.2]
  have ha_pos : 0 < a := (hδ (hsub a (Set.left_mem_Icc.mpr hab.le))).2.1
  have hbL : (b : EReal) < L := (hδ (hsub b (Set.right_mem_Icc.mpr hab.le))).2.2
  refine ⟨a, b, ha_pos, hab, hbL, fun hint ↦ ?_⟩
  have hre_int : ∫ x in a..b, φ x = 0 := by
    have hcomm : ∫ x in a..b, (c * h.extend (mkE2 x t₀)).re =
        (c * ∫ x in a..b, h.extend (mkE2 x t₀)).re := by
      rw [← intervalIntegral.integral_const_mul]
      exact Complex.reCLM.intervalIntegral_comp_comm
        (ContinuousOn.intervalIntegrable fun x hx ↦ by
          rw [Set.uIcc_of_le hab.le] at hx
          have hxm : mkE2 x t₀ ∈ stripDomain L := by
            simp [mem_stripDomain_iff, (hδ (hsub x hx)).2.1, (hδ (hsub x hx)).2.2, ht₀]
          have h_comp : ContinuousAt (fun r ↦ h.extend (mkE2 r t₀)) x :=
            ContinuousAt.comp (g := h.extend) (f := fun r ↦ mkE2 r t₀)
              (h.contDiffAt_extend hxm).continuousAt (hasDerivAt_mkE2_zero x t₀).continuousAt
          exact (ContinuousAt.mul continuousAt_const h_comp).continuousWithinAt)
    rw [show φ = fun x ↦ (c * h.extend (mkE2 x t₀)).re from rfl, hcomm, hint, mul_zero,
      Complex.zero_re]
  have hcont_φ : ContinuousOn φ (Set.Icc a b) := fun x hx ↦ by
    have hxm : mkE2 x t₀ ∈ stripDomain L := by
      simp [mem_stripDomain_iff, (hδ (hsub x hx)).2.1, (hδ (hsub x hx)).2.2, ht₀]
    have h_comp : ContinuousAt (fun r ↦ h.extend (mkE2 r t₀)) x :=
      ContinuousAt.comp (g := h.extend) (f := fun r ↦ mkE2 r t₀)
        (h.contDiffAt_extend hxm).continuousAt (hasDerivAt_mkE2_zero x t₀).continuousAt
    exact (Complex.continuous_re.continuousAt.comp
      (ContinuousAt.mul continuousAt_const h_comp)).continuousWithinAt
  have hpos_int : 0 < ∫ x in a..b, φ x :=
    intervalIntegral.integral_pos hab hcont_φ
      (fun x hx ↦ le_of_lt (hδ (hsub x (Set.Ioc_subset_Icc_self hx))).1)
      ⟨x₀, ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩, hφ_pos⟩
  linarith

private lemma nonstdSmooth_eq_zero_on_strip_iff {L : EReal} (hL : 0 < L)
    (w : NonstdSmooth 2 (stripDomain L)) :
    (∀ x t : NonstdReal 2, (h : IsInNonstdStrip L x t) →
      nonstdSmoothEval w (mkNonstdPoint2 hL x t h) = 0) ↔
    w = 0 := by
  refine ⟨fun h ↦ ?_, fun hw x t hxt ↦ by rw [hw, nonstdSmoothEval_zero]⟩
  induction w using Filter.Germ.inductionOn with | h w_φ =>
  refine Filter.Germ.coe_eq.mpr ?_
  by_contra hnot
  have hne : ∀ᶠ φ in (basicUltrafilter 2 : Filter (TestSpace 2)), w_φ φ ≠ 0 :=
    (basicUltrafilter 2).eventually_not.mpr hnot
  have hex : ∀ φ, w_φ φ ≠ 0 → ∃ p : stripDomain L, w_φ φ p ≠ 0 := by
    intro φ hφ
    by_contra hp
    push Not at hp
    exact hφ (SmoothMap.ext hp)
  classical
  let p₀ : stripDomain L :=
    ⟨(nonempty_stripDomain hL).choose, (nonempty_stripDomain hL).choose_spec⟩
  let P : TestSpace 2 → stripDomain L := fun φ ↦
    if hφ : w_φ φ ≠ 0 then Classical.choose (hex φ hφ) else p₀
  let x_φ : TestSpace 2 → ℝ := fun φ ↦ (P φ).1 0
  let t_φ : TestSpace 2 → ℝ := fun φ ↦ (P φ).1 1
  have hxt : IsInNonstdStrip L (x_φ : NonstdReal 2) (t_φ : NonstdReal 2) := by
    rw [isInNonstdStrip_coe_iff]
    refine Filter.Eventually.of_forall fun φ ↦ ?_
    simp [x_φ, t_φ, mkE2_coord]
  have hev_nz : ∀ᶠ φ in (basicUltrafilter 2 : Filter (TestSpace 2)),
      (w_φ φ).extend (mkE2 (x_φ φ) (t_φ φ)) ≠ 0 := by
    filter_upwards [hne] with φ hφ
    have hP : P φ = Classical.choose (hex φ hφ) := by simp [P, hφ]
    have hmem : mkE2 (x_φ φ) (t_φ φ) ∈ stripDomain L := by
      simp [x_φ, t_φ, mkE2_coord]
    rw [(w_φ φ).extend_apply_of_mem hmem]
    have hpt : (⟨mkE2 (x_φ φ) (t_φ φ), hmem⟩ : stripDomain L) = P φ := by
      ext i; simp [x_φ, t_φ]
    rw [hpt, hP]
    exact Classical.choose_spec (hex φ hφ)
  have hev_z := h (x_φ : NonstdReal 2) (t_φ : NonstdReal 2) hxt
  rw [nonstdSmoothEval_mkNonstdPoint2_coe] at hev_z
  have hev_z' := Filter.Germ.coe_eq.mp hev_z
  have hemp : ∀ᶠ _ : TestSpace 2 in (basicUltrafilter 2 : Filter (TestSpace 2)), False := by
    filter_upwards [hev_nz, hev_z'] with φ h1 h2
    exact h1 h2
  obtain ⟨_, hf⟩ := hemp.exists
  exact hf

/-- If $0 < a < b$ and $(b, t) \in {}^*\Omega$, then $(a, t) \in {}^*\Omega$. -/
theorem isInNonstdStrip_of_lt {L : EReal} (hL : 0 < L) {a b t : NonstdReal 2}
    (ha : 0 < a) (hab : a < b) (hbt : IsInNonstdStrip L b t) :
    IsInNonstdStrip L a t := by
  rw [isInNonstdStrip_iff] at hbt ⊢
  refine ⟨ha, ?_, hbt.2.2⟩
  induction L using EReal.rec with
  | bot => exact False.elim (not_lt_bot hL)
  | coe r => exact lt_trans hab hbt.2.1
  | top => exact trivial

/-- **Theorem `T: Conservation Laws` (`main.tex:1842-1955`)**: for
$L \in \mathbb{R}_+ \cup \{\infty\}$, an entire holomorphic flux $F : \mathbb{C} \to \mathbb{C}$,
and $u \in {}^*\mathcal{E}(\Omega)$ on $\Omega = (0, L) \times (0, \infty)$, the conservative PDE
form, the quasilinear form, and the integral conservation law on all non-standard subintervals
$(a, b) \subset (0, L)$ are equivalent. -/
theorem conservation_laws_tfae_holomorphic {L : EReal} (hL : 0 < L)
    (F : ℂ → ℂ) (hF : Differentiable ℂ F) (u : NonstdSmooth 2 (stripDomain L)) :
    List.TFAE
      [ ∀ x t : NonstdReal 2, (h : IsInNonstdStrip L x t) →
          nonstdSmoothEval
            (nonstdPartialDeriv 1 u + nonstdPartialDeriv 0 (nonstdCompHolomorphic F hF u))
            (mkNonstdPoint2 hL x t h) = 0,
        ∀ x t : NonstdReal 2, (h : IsInNonstdStrip L x t) →
          nonstdSmoothEval (nonstdPartialDeriv 1 u) (mkNonstdPoint2 hL x t h) +
            nonstdEvalHolomorphic (deriv F)
                (nonstdSmoothEval u (mkNonstdPoint2 hL x t h)) *
              nonstdSmoothEval (nonstdPartialDeriv 0 u) (mkNonstdPoint2 hL x t h) = 0,
        ∀ (a b t : NonstdReal 2) (ha : 0 < a) (hab : a < b) (hbt : IsInNonstdStrip L b t),
          nonstdStripSpaceIntegralDerivT u a b t =
            nonstdEvalHolomorphic F
                (nonstdSmoothEval u
                  (mkNonstdPoint2 hL a t (isInNonstdStrip_of_lt hL ha hab hbt))) -
              nonstdEvalHolomorphic F
                (nonstdSmoothEval u (mkNonstdPoint2 hL b t hbt)) ] := by
  tfae_have 1 ↔ 2 := by
    refine forall₃_congr fun x t h ↦ ?_
    rw [nonstdSmoothEval_add, nonstdPartialDeriv_nonstdCompHolomorphic, nonstdSmoothEval_mul,
      nonstdSmoothEval_nonstdCompHolomorphic]
  tfae_have 1 → 3 := by
    intro h1 a b t ha hab hbt
    have hw : nonstdPartialDeriv 1 u + nonstdPartialDeriv 0 (nonstdCompHolomorphic F hF u) = 0 :=
      (nonstdSmooth_eq_zero_on_strip_iff hL _).mp h1
    have hat := isInNonstdStrip_of_lt hL ha hab hbt
    induction u using Filter.Germ.inductionOn with | h u_φ =>
    induction a using Filter.Germ.inductionOn with | h a_φ =>
    induction b using Filter.Germ.inductionOn with | h b_φ =>
    induction t using Filter.Germ.inductionOn with | h t_φ =>
    rw [nonstdCompHolomorphic_coe, nonstdPartialDeriv_coe, nonstdPartialDeriv_coe,
      ← Filter.Germ.coe_add] at hw
    have hw_ev : ∀ᶠ φ in (basicUltrafilter 2 : Filter (TestSpace 2)),
        SmoothMap.partialDerivCLM ℂ 1 (u_φ φ) +
          SmoothMap.partialDerivCLM ℂ 0 (smoothMapCompHolomorphic F hF (u_φ φ)) = 0 :=
      Filter.Germ.coe_eq.mp hw
    have ha_ev : ∀ᶠ φ in (basicUltrafilter 2 : Filter (TestSpace 2)), 0 < a_φ φ :=
      Filter.Germ.coe_lt.mp ha
    have hab_ev : ∀ᶠ φ in (basicUltrafilter 2 : Filter (TestSpace 2)), a_φ φ < b_φ φ :=
      Filter.Germ.coe_lt.mp hab
    have hbt_ev := (isInNonstdStrip_coe_iff L b_φ t_φ).mp hbt
    have hat_ev := (isInNonstdStrip_coe_iff L a_φ t_φ).mp hat
    rw [nonstdStripSpaceIntegralDerivT_coe, nonstdSmoothEval_mkNonstdPoint2_coe,
      nonstdSmoothEval_mkNonstdPoint2_coe, nonstdEvalHolomorphic_coe, nonstdEvalHolomorphic_coe]
    refine Filter.Germ.coe_eq.mpr ?_
    filter_upwards [hw_ev, ha_ev, hab_ev, hbt_ev, hat_ev] with φ hwφ haφ habφ hbtφ hatφ
    have hb_mem := mem_stripDomain_iff.mp hbtφ
    simp only [mkE2_apply_zero, mkE2_apply_one] at hb_mem
    have hdiff := classical_stripIntegral_flux_eq (u_φ φ)
      (smoothMapCompHolomorphic F hF (u_φ φ)) haφ habφ hb_mem.2.1 hb_mem.2.2
    rw [hwφ, SmoothMap.extend_zero] at hdiff
    simp only [Pi.zero_apply, intervalIntegral.integral_zero,
      smoothMapCompHolomorphic_apply] at hdiff
    rw [(u_φ φ).extend_apply_of_mem hatφ, (u_φ φ).extend_apply_of_mem hbtφ]
    exact sub_eq_zero.mp hdiff
  tfae_have 3 → 1 := by
    intro h3
    by_contra hnot
    push Not at hnot
    obtain ⟨ξ, τ, hξτ, hne⟩ := hnot
    induction u using Filter.Germ.inductionOn with | h u_φ =>
    induction ξ using Filter.Germ.inductionOn with | h ξ_φ =>
    induction τ using Filter.Germ.inductionOn with | h τ_φ =>
    have hξτ_ev := (isInNonstdStrip_coe_iff L ξ_φ τ_φ).mp hξτ
    have hne' := hne
    rw [nonstdCompHolomorphic_coe, nonstdPartialDeriv_coe, nonstdPartialDeriv_coe,
      ← Filter.Germ.coe_add, nonstdSmoothEval_mkNonstdPoint2_coe] at hne'
    have hne_ev : ∀ᶠ φ in (basicUltrafilter 2 : Filter (TestSpace 2)),
        (SmoothMap.partialDerivCLM ℂ 1 (u_φ φ) +
          SmoothMap.partialDerivCLM ℂ 0 (smoothMapCompHolomorphic F hF (u_φ φ))).extend
            (mkE2 (ξ_φ φ) (τ_φ φ)) ≠ 0 :=
      (basicUltrafilter 2).eventually_not.mpr fun heq ↦ hne' (Filter.Germ.coe_eq.mpr heq)
    have hΦ : ∀ᶠ φ in (basicUltrafilter 2 : Filter (TestSpace 2)),
        ∃ a b γ : ℝ, 0 < a ∧ a < b ∧ (b : EReal) < L ∧ 0 < γ ∧
          deriv (fun s : ℝ ↦ ∫ x in a..b, (u_φ φ).extend (mkE2 x s)) γ ≠
            F ((u_φ φ).extend (mkE2 a γ)) - F ((u_φ φ).extend (mkE2 b γ)) := by
      filter_upwards [hξτ_ev, hne_ev] with φ hmem hneφ
      have hmem' := mem_stripDomain_iff.mp hmem
      simp only [mkE2_apply_zero, mkE2_apply_one] at hmem'
      rw [SmoothMap.extend_apply_of_mem _ hmem] at hneφ
      obtain ⟨a, b, ha, hab, hbL, hint_ne⟩ :=
        exists_interval_integral_ne_zero_of_ne_zero _ hmem'.1 hmem'.2.1 hmem'.2.2 hneφ
      refine ⟨a, b, τ_φ φ, ha, hab, hbL, hmem'.2.2, fun heq ↦ hint_ne ?_⟩
      have hdiff := classical_stripIntegral_flux_eq (u_φ φ)
        (smoothMapCompHolomorphic F hF (u_φ φ)) ha hab hbL hmem'.2.2
      have ha_mem : mkE2 a (τ_φ φ) ∈ stripDomain L := by
        simp [mem_stripDomain_iff, ha, lt_trans (EReal.coe_lt_coe_iff.mpr hab) hbL, hmem'.2.2]
      have hb_mem : mkE2 b (τ_φ φ) ∈ stripDomain L := by
        simp [mem_stripDomain_iff, lt_trans ha hab, hbL, hmem'.2.2]
      rw [smoothMapCompHolomorphic_apply, smoothMapCompHolomorphic_apply,
        ← (u_φ φ).extend_apply_of_mem ha_mem, ← (u_φ φ).extend_apply_of_mem hb_mem] at hdiff
      rw [← hdiff, heq, sub_self]
    classical
    let P : TestSpace 2 → Prop := fun φ ↦
      ∃ a b γ : ℝ, 0 < a ∧ a < b ∧ (b : EReal) < L ∧ 0 < γ ∧
        deriv (fun s : ℝ ↦ ∫ x in a..b, (u_φ φ).extend (mkE2 x s)) γ ≠
          F ((u_φ φ).extend (mkE2 a γ)) - F ((u_φ φ).extend (mkE2 b γ))
    let a_φ : TestSpace 2 → ℝ := fun φ ↦ if hp : P φ then (Classical.choose hp) else 1
    let b_φ : TestSpace 2 → ℝ := fun φ ↦ if hp : P φ then (Classical.choose_spec hp).choose else 2
    let γ_φ : TestSpace 2 → ℝ := fun φ ↦
      if hp : P φ then (Classical.choose_spec hp).choose_spec.choose else 1
    have hspec : ∀ᶠ φ in (basicUltrafilter 2 : Filter (TestSpace 2)),
        0 < a_φ φ ∧ a_φ φ < b_φ φ ∧ (b_φ φ : EReal) < L ∧ 0 < γ_φ φ ∧
          deriv (fun s : ℝ ↦ ∫ x in a_φ φ..b_φ φ, (u_φ φ).extend (mkE2 x s)) (γ_φ φ) ≠
            F ((u_φ φ).extend (mkE2 (a_φ φ) (γ_φ φ))) -
              F ((u_φ φ).extend (mkE2 (b_φ φ) (γ_φ φ))) := by
      filter_upwards [hΦ] with φ hp
      dsimp only [a_φ, b_φ, γ_φ, P]
      simp only [hp, ↓reduceDIte]
      exact (Classical.choose_spec hp).choose_spec.choose_spec
    have ha : (0 : NonstdReal 2) < (a_φ : NonstdReal 2) :=
      Filter.Germ.coe_lt.mpr (hspec.mono fun _ hφ ↦ hφ.1)
    have hab : (a_φ : NonstdReal 2) < (b_φ : NonstdReal 2) :=
      Filter.Germ.coe_lt.mpr (hspec.mono fun _ hφ ↦ hφ.2.1)
    have hbt : IsInNonstdStrip L (b_φ : NonstdReal 2) (γ_φ : NonstdReal 2) := by
      rw [isInNonstdStrip_coe_iff]
      filter_upwards [hspec] with φ hφ
      simp [mem_stripDomain_iff, lt_trans hφ.1 hφ.2.1, hφ.2.2.1, hφ.2.2.2.1]
    have hcontra := h3 (a_φ : NonstdReal 2) (b_φ : NonstdReal 2) (γ_φ : NonstdReal 2) ha hab hbt
    rw [nonstdStripSpaceIntegralDerivT_coe, nonstdSmoothEval_mkNonstdPoint2_coe,
      nonstdSmoothEval_mkNonstdPoint2_coe, nonstdEvalHolomorphic_coe,
      nonstdEvalHolomorphic_coe] at hcontra
    have hcontra_ev := Filter.Germ.coe_eq.mp hcontra
    have hemp : ∀ᶠ _ : TestSpace 2 in (basicUltrafilter 2 : Filter (TestSpace 2)), False := by
      filter_upwards [hspec, hcontra_ev] with φ h1 h2
      exact h1.2.2.2.2 h2
    obtain ⟨_, hf⟩ := hemp.exists
    exact hf
  tfae_finish

/-- Predicate that a non-standard smooth function $u \in {}^*\mathcal{E}(\Omega)$ is real-valued
at every non-standard point $x \in {}^*\Omega$. -/
def IsRealValuedNonstdSmooth {Ω : Opens E2} (u : NonstdSmooth 2 Ω) : Prop :=
  ∀ x : NonstdPoint 2 Ω, nonstdIm (nonstdSmoothEval u x) = 0

theorem isRealValuedNonstdSmooth_def {Ω : Opens E2} (u : NonstdSmooth 2 Ω) :
    IsRealValuedNonstdSmooth u = ∀ x : NonstdPoint 2 Ω, nonstdIm (nonstdSmoothEval u x) = 0 := by
  unfold IsRealValuedNonstdSmooth; rfl

theorem isRealValuedNonstdSmooth_iff {Ω : Opens E2} {u : NonstdSmooth 2 Ω} :
    IsRealValuedNonstdSmooth u ↔ ∀ x : NonstdPoint 2 Ω, nonstdIm (nonstdSmoothEval u x) = 0 := by
  unfold IsRealValuedNonstdSmooth; exact Iff.rfl

theorem isRealValuedNonstdSmooth_coe_iff {Ω : Opens E2} (u_φ : TestSpace 2 → SmoothMap Ω ℂ) :
    IsRealValuedNonstdSmooth (u_φ : NonstdSmooth 2 Ω) ↔
      ∀ᶠ φ in (basicUltrafilter 2 : Filter (TestSpace 2)), ∀ p : Ω, (u_φ φ p).im = 0 := by
  refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · by_cases hΩ : (Ω : Set E2).Nonempty
    · by_contra hnot
      have hne : ∀ᶠ φ in (basicUltrafilter 2 : Filter (TestSpace 2)),
          ∃ p : Ω, (u_φ φ p).im ≠ 0 := by
        filter_upwards [(basicUltrafilter 2).eventually_not.mpr hnot] with φ hφ
        push Not at hφ; exact hφ
      classical
      let p₀ : Ω := ⟨hΩ.choose, hΩ.choose_spec⟩
      let X_φ : TestSpace 2 → Ω := fun φ ↦
        if hp : ∃ p : Ω, (u_φ φ p).im ≠ 0 then Classical.choose hp else p₀
      have him := h (X_φ : NonstdPoint 2 Ω)
      rw [nonstdSmoothEval_coe, nonstdIm_coe] at him
      have him_ev := Filter.Germ.coe_eq.mp him
      have hemp : ∀ᶠ _ : TestSpace 2 in (basicUltrafilter 2 : Filter (TestSpace 2)), False := by
        filter_upwards [hne, him_ev] with φ h1 h2
        have hX : X_φ φ = Classical.choose h1 := by
          dsimp only [X_φ]
          exact dite_eq_left_of_eq_true (eq_true h1)
        exact Classical.choose_spec h1 (hX ▸ h2)
      obtain ⟨_, hf⟩ := hemp.exists; exact hf
    · refine Filter.Eventually.of_forall fun φ p ↦ False.elim (hΩ ⟨p.1, p.2⟩)
  · induction x using Filter.Germ.inductionOn with | h X_φ =>
    rw [nonstdSmoothEval_coe, nonstdIm_coe]
    refine Filter.Germ.coe_eq.mpr ?_
    filter_upwards [h] with φ hφ
    exact hφ (X_φ φ)

/-- Non-standard extension of a real flux $F : \mathbb{R} \to \mathbb{R}$ acting via
$z \mapsto F(\Re z)$ on ${}^*\mathbb{C}$. -/
noncomputable def nonstdEvalRealFlux (F : ℝ → ℝ) : NonstdComplex 2 → NonstdComplex 2 :=
  Filter.Germ.map fun z : ℂ ↦ (F z.re : ℂ)

theorem nonstdEvalRealFlux_def (F : ℝ → ℝ) :
    nonstdEvalRealFlux F = Filter.Germ.map fun z : ℂ ↦ (F z.re : ℂ) := by
  unfold nonstdEvalRealFlux; rfl

@[simp]
theorem nonstdEvalRealFlux_coe (F : ℝ → ℝ) (z_φ : TestSpace 2 → ℂ) :
    nonstdEvalRealFlux F (z_φ : NonstdComplex 2) =
      ((fun φ ↦ (F (z_φ φ).re : ℂ) : TestSpace 2 → ℂ) : NonstdComplex 2) := by
  unfold nonstdEvalRealFlux; rfl

/-- Postcomposition of a smooth map $g \in \mathcal{E}(\Omega)$ with a smooth real flux
$F \in \mathcal{C}^\infty(\mathbb{R})$ acting via $z \mapsto F(\Re z)$. -/
noncomputable def smoothMapCompRealFlux {Ω : Opens E2} (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (g : SmoothMap Ω ℂ) : SmoothMap Ω ℂ :=
  SmoothMap.ofContDiffOn ((Complex.ofRealCLM ∘ F ∘ Complex.reCLM) ∘ g.extend)
    ((Complex.ofRealCLM.contDiff.comp (hF.comp Complex.reCLM.contDiff)).comp_contDiffOn
      g.contDiffOn_extend)

theorem smoothMapCompRealFlux_def {Ω : Opens E2} (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (g : SmoothMap Ω ℂ) :
    smoothMapCompRealFlux F hF g =
      SmoothMap.ofContDiffOn ((Complex.ofRealCLM ∘ F ∘ Complex.reCLM) ∘ g.extend)
        ((Complex.ofRealCLM.contDiff.comp (hF.comp Complex.reCLM.contDiff)).comp_contDiffOn
          g.contDiffOn_extend) := by
  unfold smoothMapCompRealFlux; rfl

@[simp]
theorem smoothMapCompRealFlux_apply {Ω : Opens E2} (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (g : SmoothMap Ω ℂ) (p : Ω) :
    smoothMapCompRealFlux F hF g p = (F (g p).re : ℂ) := by
  unfold smoothMapCompRealFlux
  rw [SmoothMap.ofContDiffOn_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply,
    g.extend_coe]
  rfl

/-- If $F : \mathbb{R} \to \mathbb{R}$ is $\mathcal{C}^\infty$, then its derivative $F'$ is
$\mathcal{C}^\infty$. -/
theorem contDiff_deriv_real {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (deriv F) :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (ContDiff.fderiv_right hF (by simp))

private lemma smoothMap_partialDeriv_compRealFlux {Ω : Opens E2} (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (j : Fin 2) {g : SmoothMap Ω ℂ}
    (hg_real : ∀ p : Ω, (g p).im = 0) :
    SmoothMap.partialDerivCLM ℂ j (smoothMapCompRealFlux F hF g) =
      smoothMapCompRealFlux (deriv F) (contDiff_deriv_real hF) g *
        SmoothMap.partialDerivCLM ℂ j g := by
  ext p
  change SmoothMap.partialDerivCLM ℂ j (smoothMapCompRealFlux F hF g) p =
    smoothMapCompRealFlux (deriv F) (contDiff_deriv_real hF) g p *
      SmoothMap.partialDerivCLM ℂ j g p
  unfold smoothMapCompRealFlux
  rw [SmoothMap.partialDerivCLM_def, SmoothMap.lineDerivCLM_ofContDiffOn_eq_fderiv,
    SmoothMap.ofContDiffOn_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply,
    g.extend_coe, SmoothMap.lineDerivCLM_apply_eq_fderiv]
  have hg : HasFDerivAt g.extend (fderiv ℝ g.extend p.1) p.1 :=
    ((g.contDiffAt_extend p.2).differentiableAt (by simp)).hasFDerivAt
  have hre : HasFDerivAt (fun y : E2 ↦ (g.extend y).re)
      (Complex.reCLM.comp (fderiv ℝ g.extend p.1)) p.1 :=
    Complex.reCLM.hasFDerivAt.comp p.1 hg
  have hF_deriv : HasDerivAt F (deriv F (g.extend p.1).re) (g.extend p.1).re :=
    ((ContDiff.differentiable hF (by simp)) _).hasDerivAt
  have hF_comp := hF_deriv.hasFDerivAt.comp p.1 hre
  have hcomp := Complex.ofRealCLM.hasFDerivAt.comp p.1 hF_comp
  have hcomp_eq : fderiv ℝ ((Complex.ofRealCLM ∘ F ∘ Complex.reCLM) ∘ g.extend) p.1 =
      Complex.ofRealCLM.comp
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv F (g.extend p.1).re)).comp
          (Complex.reCLM.comp (fderiv ℝ g.extend p.1))) :=
    hcomp.fderiv
  rw [hcomp_eq, g.extend_coe]
  have hfd_im : (fderiv ℝ g.extend p.1 (EuclideanSpace.single j 1)).im = 0 := by
    have hcongr : (fun y : E2 ↦ (g.extend y).im) =ᶠ[𝓝 p.1] 0 := by
      filter_upwards [Ω.isOpen.mem_nhds p.2] with y hy
      rw [g.extend_apply_of_mem hy]
      exact hg_real ⟨y, hy⟩
    have him_deriv : HasFDerivAt (fun y : E2 ↦ (g.extend y).im)
        (Complex.imCLM.comp (fderiv ℝ g.extend p.1)) p.1 :=
      Complex.imCLM.hasFDerivAt.comp p.1 hg
    have him0 : HasFDerivAt (fun y : E2 ↦ (g.extend y).im) 0 p.1 :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p.1).congr_of_eventuallyEq hcongr
    have h0 := him_deriv.unique him0
    exact DFunLike.congr_fun h0 (EuclideanSpace.single j 1)
  have hval : fderiv ℝ g.extend p.1 (EuclideanSpace.single j 1) =
      ((fderiv ℝ g.extend p.1 (EuclideanSpace.single j 1)).re : ℂ) :=
    Complex.ext rfl hfd_im
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Complex.reCLM_apply, smul_eq_mul]
  conv_rhs => rw [hval]
  push_cast
  ring

/-- Postcomposition ${}^*F(u) \in {}^*\mathcal{E}(\Omega)$ of a real-valued non-standard smooth
function $u \in {}^*\mathcal{E}(\Omega)$ with a smooth real flux
$F \in \mathcal{C}^\infty(\mathbb{R})$. -/
noncomputable def nonstdCompRealFlux {Ω : Opens E2} (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    NonstdSmooth 2 Ω → NonstdSmooth 2 Ω :=
  Filter.Germ.map (smoothMapCompRealFlux F hF)

theorem nonstdCompRealFlux_def {Ω : Opens E2} (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    (nonstdCompRealFlux F hF : NonstdSmooth 2 Ω → NonstdSmooth 2 Ω) =
      Filter.Germ.map (smoothMapCompRealFlux F hF) := by
  unfold nonstdCompRealFlux; rfl

@[simp]
theorem nonstdCompRealFlux_coe {Ω : Opens E2} (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (u_φ : TestSpace 2 → SmoothMap Ω ℂ) :
    nonstdCompRealFlux F hF (u_φ : NonstdSmooth 2 Ω) =
      ((fun φ ↦ smoothMapCompRealFlux F hF (u_φ φ) : TestSpace 2 → SmoothMap Ω ℂ) :
        NonstdSmooth 2 Ω) := by
  unfold nonstdCompRealFlux; rfl

@[simp]
theorem nonstdSmoothEval_nonstdCompRealFlux {Ω : Opens E2} (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (u : NonstdSmooth 2 Ω) (x : NonstdPoint 2 Ω) :
    nonstdSmoothEval (nonstdCompRealFlux F hF u) x =
      nonstdEvalRealFlux F (nonstdSmoothEval u x) := by
  induction u using Filter.Germ.inductionOn with | h u_φ =>
  induction x using Filter.Germ.inductionOn with | h X_φ =>
  rw [nonstdCompRealFlux_coe, nonstdSmoothEval_coe, nonstdSmoothEval_coe, nonstdEvalRealFlux_coe]
  exact Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦
    smoothMapCompRealFlux_apply F hF (u_φ φ) (X_φ φ)

/-- Chain rule $\partial_{x_j}[{}^*F(u)] = {}^*F'(u)\,\partial_{x_j} u$ for real-valued
$u \in {}^*\mathcal{E}(\Omega)$ and $F \in \mathcal{C}^\infty(\mathbb{R})$. -/
theorem nonstdPartialDeriv_nonstdCompRealFlux {Ω : Opens E2} (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (j : Fin 2) {u : NonstdSmooth 2 Ω}
    (hu : IsRealValuedNonstdSmooth u) :
    nonstdPartialDeriv j (nonstdCompRealFlux F hF u) =
      nonstdCompRealFlux (deriv F) (contDiff_deriv_real hF) u *
        nonstdPartialDeriv j u := by
  induction u using Filter.Germ.inductionOn with | h u_φ =>
  rw [nonstdCompRealFlux_coe, nonstdPartialDeriv_coe, nonstdCompRealFlux_coe,
    nonstdPartialDeriv_coe, ← Filter.Germ.coe_mul]
  refine Filter.Germ.coe_eq.mpr ?_
  filter_upwards [(isRealValuedNonstdSmooth_coe_iff u_φ).mp hu] with φ hφ
  exact smoothMap_partialDeriv_compRealFlux F hF j hφ

/-- **Theorem `T: Conservation Laws` (Real-Valued Smooth Flux Case)**: for
$L \in \mathbb{R}_+ \cup \{\infty\}$, $F \in \mathcal{C}^\infty(\mathbb{R})$, and a real-valued
$u \in {}^*\mathcal{E}(\Omega)$ on $\Omega = (0, L) \times (0, \infty)$, the conservative PDE,
quasilinear PDE, and integral conservation law are equivalent. -/
theorem conservation_laws_tfae_real {L : EReal} (hL : 0 < L)
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) {u : NonstdSmooth 2 (stripDomain L)}
    (hu : IsRealValuedNonstdSmooth u) :
    List.TFAE
      [ ∀ x t : NonstdReal 2, (h : IsInNonstdStrip L x t) →
          nonstdSmoothEval
            (nonstdPartialDeriv 1 u + nonstdPartialDeriv 0 (nonstdCompRealFlux F hF u))
            (mkNonstdPoint2 hL x t h) = 0,
        ∀ x t : NonstdReal 2, (h : IsInNonstdStrip L x t) →
          nonstdSmoothEval (nonstdPartialDeriv 1 u) (mkNonstdPoint2 hL x t h) +
            nonstdEvalRealFlux (deriv F)
                (nonstdSmoothEval u (mkNonstdPoint2 hL x t h)) *
              nonstdSmoothEval (nonstdPartialDeriv 0 u) (mkNonstdPoint2 hL x t h) = 0,
        ∀ (a b t : NonstdReal 2) (ha : 0 < a) (hab : a < b) (hbt : IsInNonstdStrip L b t),
          nonstdStripSpaceIntegralDerivT u a b t =
            nonstdEvalRealFlux F
                (nonstdSmoothEval u
                  (mkNonstdPoint2 hL a t (isInNonstdStrip_of_lt hL ha hab hbt))) -
              nonstdEvalRealFlux F
                (nonstdSmoothEval u (mkNonstdPoint2 hL b t hbt)) ] := by
  tfae_have 1 ↔ 2 := by
    refine forall₃_congr fun x t h ↦ ?_
    rw [nonstdSmoothEval_add, nonstdPartialDeriv_nonstdCompRealFlux F hF 0 hu,
      nonstdSmoothEval_mul, nonstdSmoothEval_nonstdCompRealFlux]
  tfae_have 1 → 3 := by
    intro h1 a b t ha hab hbt
    have hw : nonstdPartialDeriv 1 u + nonstdPartialDeriv 0 (nonstdCompRealFlux F hF u) = 0 :=
      (nonstdSmooth_eq_zero_on_strip_iff hL _).mp h1
    have hat := isInNonstdStrip_of_lt hL ha hab hbt
    induction u using Filter.Germ.inductionOn with | h u_φ =>
    induction a using Filter.Germ.inductionOn with | h a_φ =>
    induction b using Filter.Germ.inductionOn with | h b_φ =>
    induction t using Filter.Germ.inductionOn with | h t_φ =>
    rw [nonstdCompRealFlux_coe, nonstdPartialDeriv_coe, nonstdPartialDeriv_coe,
      ← Filter.Germ.coe_add] at hw
    have hw_ev : ∀ᶠ φ in (basicUltrafilter 2 : Filter (TestSpace 2)),
        SmoothMap.partialDerivCLM ℂ 1 (u_φ φ) +
          SmoothMap.partialDerivCLM ℂ 0 (smoothMapCompRealFlux F hF (u_φ φ)) = 0 :=
      Filter.Germ.coe_eq.mp hw
    have ha_ev : ∀ᶠ φ in (basicUltrafilter 2 : Filter (TestSpace 2)), 0 < a_φ φ :=
      Filter.Germ.coe_lt.mp ha
    have hab_ev : ∀ᶠ φ in (basicUltrafilter 2 : Filter (TestSpace 2)), a_φ φ < b_φ φ :=
      Filter.Germ.coe_lt.mp hab
    have hbt_ev := (isInNonstdStrip_coe_iff L b_φ t_φ).mp hbt
    have hat_ev := (isInNonstdStrip_coe_iff L a_φ t_φ).mp hat
    rw [nonstdStripSpaceIntegralDerivT_coe, nonstdSmoothEval_mkNonstdPoint2_coe,
      nonstdSmoothEval_mkNonstdPoint2_coe, nonstdEvalRealFlux_coe, nonstdEvalRealFlux_coe]
    refine Filter.Germ.coe_eq.mpr ?_
    filter_upwards [hw_ev, ha_ev, hab_ev, hbt_ev, hat_ev] with φ hwφ haφ habφ hbtφ hatφ
    have hb_mem := mem_stripDomain_iff.mp hbtφ
    simp only [mkE2_apply_zero, mkE2_apply_one] at hb_mem
    have hdiff := classical_stripIntegral_flux_eq (u_φ φ)
      (smoothMapCompRealFlux F hF (u_φ φ)) haφ habφ hb_mem.2.1 hb_mem.2.2
    rw [hwφ, SmoothMap.extend_zero] at hdiff
    simp only [Pi.zero_apply, intervalIntegral.integral_zero,
      smoothMapCompRealFlux_apply] at hdiff
    rw [(u_φ φ).extend_apply_of_mem hatφ, (u_φ φ).extend_apply_of_mem hbtφ]
    exact sub_eq_zero.mp hdiff
  tfae_have 3 → 1 := by
    intro h3
    by_contra hnot
    push Not at hnot
    obtain ⟨ξ, τ, hξτ, hne⟩ := hnot
    induction u using Filter.Germ.inductionOn with | h u_φ =>
    induction ξ using Filter.Germ.inductionOn with | h ξ_φ =>
    induction τ using Filter.Germ.inductionOn with | h τ_φ =>
    have hξτ_ev := (isInNonstdStrip_coe_iff L ξ_φ τ_φ).mp hξτ
    have hne' := hne
    rw [nonstdCompRealFlux_coe, nonstdPartialDeriv_coe, nonstdPartialDeriv_coe,
      ← Filter.Germ.coe_add, nonstdSmoothEval_mkNonstdPoint2_coe] at hne'
    have hne_ev : ∀ᶠ φ in (basicUltrafilter 2 : Filter (TestSpace 2)),
        (SmoothMap.partialDerivCLM ℂ 1 (u_φ φ) +
          SmoothMap.partialDerivCLM ℂ 0 (smoothMapCompRealFlux F hF (u_φ φ))).extend
            (mkE2 (ξ_φ φ) (τ_φ φ)) ≠ 0 :=
      (basicUltrafilter 2).eventually_not.mpr fun heq ↦ hne' (Filter.Germ.coe_eq.mpr heq)
    have hΦ : ∀ᶠ φ in (basicUltrafilter 2 : Filter (TestSpace 2)),
        ∃ a b γ : ℝ, 0 < a ∧ a < b ∧ (b : EReal) < L ∧ 0 < γ ∧
          deriv (fun s : ℝ ↦ ∫ x in a..b, (u_φ φ).extend (mkE2 x s)) γ ≠
            (F ((u_φ φ).extend (mkE2 a γ)).re : ℂ) -
              (F ((u_φ φ).extend (mkE2 b γ)).re : ℂ) := by
      filter_upwards [hξτ_ev, hne_ev] with φ hmem hneφ
      have hmem' := mem_stripDomain_iff.mp hmem
      simp only [mkE2_apply_zero, mkE2_apply_one] at hmem'
      rw [SmoothMap.extend_apply_of_mem _ hmem] at hneφ
      obtain ⟨a, b, ha, hab, hbL, hint_ne⟩ :=
        exists_interval_integral_ne_zero_of_ne_zero _ hmem'.1 hmem'.2.1 hmem'.2.2 hneφ
      refine ⟨a, b, τ_φ φ, ha, hab, hbL, hmem'.2.2, fun heq ↦ hint_ne ?_⟩
      have hdiff := classical_stripIntegral_flux_eq (u_φ φ)
        (smoothMapCompRealFlux F hF (u_φ φ)) ha hab hbL hmem'.2.2
      have ha_mem : mkE2 a (τ_φ φ) ∈ stripDomain L := by
        simp [mem_stripDomain_iff, ha, lt_trans (EReal.coe_lt_coe_iff.mpr hab) hbL, hmem'.2.2]
      have hb_mem : mkE2 b (τ_φ φ) ∈ stripDomain L := by
        simp [mem_stripDomain_iff, lt_trans ha hab, hbL, hmem'.2.2]
      rw [smoothMapCompRealFlux_apply, smoothMapCompRealFlux_apply,
        ← (u_φ φ).extend_apply_of_mem ha_mem, ← (u_φ φ).extend_apply_of_mem hb_mem] at hdiff
      rw [← hdiff, heq, sub_self]
    classical
    let P : TestSpace 2 → Prop := fun φ ↦
      ∃ a b γ : ℝ, 0 < a ∧ a < b ∧ (b : EReal) < L ∧ 0 < γ ∧
        deriv (fun s : ℝ ↦ ∫ x in a..b, (u_φ φ).extend (mkE2 x s)) γ ≠
          (F ((u_φ φ).extend (mkE2 a γ)).re : ℂ) -
            (F ((u_φ φ).extend (mkE2 b γ)).re : ℂ)
    let a_φ : TestSpace 2 → ℝ := fun φ ↦ if hp : P φ then (Classical.choose hp) else 1
    let b_φ : TestSpace 2 → ℝ := fun φ ↦ if hp : P φ then (Classical.choose_spec hp).choose else 2
    let γ_φ : TestSpace 2 → ℝ := fun φ ↦
      if hp : P φ then (Classical.choose_spec hp).choose_spec.choose else 1
    have hspec : ∀ᶠ φ in (basicUltrafilter 2 : Filter (TestSpace 2)),
        0 < a_φ φ ∧ a_φ φ < b_φ φ ∧ (b_φ φ : EReal) < L ∧ 0 < γ_φ φ ∧
          deriv (fun s : ℝ ↦ ∫ x in a_φ φ..b_φ φ, (u_φ φ).extend (mkE2 x s)) (γ_φ φ) ≠
            (F ((u_φ φ).extend (mkE2 (a_φ φ) (γ_φ φ))).re : ℂ) -
              (F ((u_φ φ).extend (mkE2 (b_φ φ) (γ_φ φ))).re : ℂ) := by
      filter_upwards [hΦ] with φ hp
      dsimp only [a_φ, b_φ, γ_φ, P]
      simp only [hp, ↓reduceDIte]
      exact (Classical.choose_spec hp).choose_spec.choose_spec
    have ha : (0 : NonstdReal 2) < (a_φ : NonstdReal 2) :=
      Filter.Germ.coe_lt.mpr (hspec.mono fun _ hφ ↦ hφ.1)
    have hab : (a_φ : NonstdReal 2) < (b_φ : NonstdReal 2) :=
      Filter.Germ.coe_lt.mpr (hspec.mono fun _ hφ ↦ hφ.2.1)
    have hbt : IsInNonstdStrip L (b_φ : NonstdReal 2) (γ_φ : NonstdReal 2) := by
      rw [isInNonstdStrip_coe_iff]
      filter_upwards [hspec] with φ hφ
      simp [mem_stripDomain_iff, lt_trans hφ.1 hφ.2.1, hφ.2.2.1, hφ.2.2.2.1]
    have hcontra := h3 (a_φ : NonstdReal 2) (b_φ : NonstdReal 2) (γ_φ : NonstdReal 2) ha hab hbt
    rw [nonstdStripSpaceIntegralDerivT_coe, nonstdSmoothEval_mkNonstdPoint2_coe,
      nonstdSmoothEval_mkNonstdPoint2_coe, nonstdEvalRealFlux_coe,
      nonstdEvalRealFlux_coe] at hcontra
    have hcontra_ev := Filter.Germ.coe_eq.mp hcontra
    have hemp : ∀ᶠ _ : TestSpace 2 in (basicUltrafilter 2 : Filter (TestSpace 2)), False := by
      filter_upwards [hspec, hcontra_ev] with φ h1 h2
      exact h1.2.2.2.2 h2
    obtain ⟨_, hf⟩ := hemp.exists
    exact hf
  tfae_finish

/-- **Source Erratum Counterexample (Holomorphy vs. $\mathbb{R}$-Smoothness of $F$,
`main.tex:1845`)**: the real-part flux $F(z) = \Re z$ is $\mathcal{C}^\infty$ over $\mathbb{R}$
(`ContDiff ℝ ∞`), yet fails to be complex-differentiable anywhere on $\mathbb{C}$ (so the complex
derivative ${}^*F'(u)$ in `(ii)` does not exist). -/
theorem erratum_conservation_laws_nonholomorphic_re :
    ContDiff ℝ ∞ (fun z : ℂ ↦ (z.re : ℂ)) ∧
      ∀ z : ℂ, ¬ DifferentiableAt ℂ (fun w : ℂ ↦ (w.re : ℂ)) z := by
  refine ⟨Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff, fun z hdiff ↦ ?_⟩
  have h1 : HasDerivAt (fun w : ℂ ↦ (w.re : ℂ)) (deriv (fun w : ℂ ↦ (w.re : ℂ)) z) z :=
    hdiff.hasDerivAt
  have hreal : HasDerivAt (fun t : ℝ ↦ ((z + (t : ℂ)).re : ℂ))
      (deriv (fun w : ℂ ↦ (w.re : ℂ)) z * 1) 0 := by
    have h1' : HasDerivAt (fun w : ℂ ↦ (w.re : ℂ))
        (deriv (fun w : ℂ ↦ (w.re : ℂ)) z) (z + (0 : ℂ)) := by
      simpa using h1
    have hadd : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ)) 1 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
    convert h1'.scomp (0 : ℝ) hadd using 1
    · ext t; simp
    · simp [smul_eq_mul]
  have himag : HasDerivAt (fun t : ℝ ↦ ((z + (t : ℂ) * Complex.I).re : ℂ))
      (deriv (fun w : ℂ ↦ (w.re : ℂ)) z * Complex.I) 0 := by
    have h1'' : HasDerivAt (fun w : ℂ ↦ (w.re : ℂ))
        (deriv (fun w : ℂ ↦ (w.re : ℂ)) z) (z + (0 : ℂ) * Complex.I) := by
      simpa using h1
    have hadd : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ) * Complex.I) Complex.I 0 := by
      have hm := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
      simpa using hm.const_add z
    convert h1''.scomp (0 : ℝ) hadd using 1
    · ext t; simp
    · simp [smul_eq_mul, mul_comm]
  have hreal_eq : (fun t : ℝ ↦ ((z + (t : ℂ)).re : ℂ)) = fun t : ℝ ↦ (z.re : ℂ) + (t : ℂ) := by
    ext t; simp
  have himag_eq : (fun t : ℝ ↦ ((z + (t : ℂ) * Complex.I).re : ℂ)) = fun _ : ℝ ↦ (z.re : ℂ) := by
    ext t; simp
  rw [hreal_eq] at hreal
  rw [himag_eq] at himag
  have hd1 : deriv (fun w : ℂ ↦ (w.re : ℂ)) z * 1 = 1 :=
    hreal.unique
      (by simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (z.re : ℂ))
  have hd2 : deriv (fun w : ℂ ↦ (w.re : ℂ)) z * Complex.I = 0 :=
    himag.unique (hasDerivAt_const (0 : ℝ) (z.re : ℂ))
  rw [mul_one] at hd1
  rw [hd1, one_mul] at hd2
  exact Complex.I_ne_zero hd2

/-- **Source Erratum Counterexample (Complex Conjugation Flux, `main.tex:1845`)**: complex
conjugation $F(z) = \overline{z}$ is $\mathcal{C}^\infty$ over $\mathbb{R}$, yet nowhere
$\mathbb{C}$-differentiable. -/
theorem erratum_conservation_laws_nonholomorphic_conj :
    ContDiff ℝ ∞ (star : ℂ → ℂ) ∧ ∀ z : ℂ, ¬ DifferentiableAt ℂ (star : ℂ → ℂ) z := by
  refine ⟨Complex.conjCLE.contDiff, fun z hdiff ↦ ?_⟩
  have h1 : HasDerivAt (star : ℂ → ℂ) (deriv (star : ℂ → ℂ) z) z := hdiff.hasDerivAt
  have hreal : HasDerivAt (fun t : ℝ ↦ star (z + (t : ℂ)))
      (deriv (star : ℂ → ℂ) z * 1) 0 := by
    have h1' : HasDerivAt (star : ℂ → ℂ) (deriv (star : ℂ → ℂ) z) (z + (0 : ℂ)) := by
      simpa using h1
    have hadd : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ)) 1 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
    convert h1'.scomp (0 : ℝ) hadd using 1
    · ext t; simp
    · simp [smul_eq_mul]
  have himag : HasDerivAt (fun t : ℝ ↦ star (z + (t : ℂ) * Complex.I))
      (deriv (star : ℂ → ℂ) z * Complex.I) 0 := by
    have h1'' : HasDerivAt (star : ℂ → ℂ)
        (deriv (star : ℂ → ℂ) z) (z + (0 : ℂ) * Complex.I) := by
      simpa using h1
    have hadd : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ) * Complex.I) Complex.I 0 := by
      have hm := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
      simpa using hm.const_add z
    convert h1''.scomp (0 : ℝ) hadd using 1
    · ext t; simp
    · simp [smul_eq_mul, mul_comm]
  have hreal_eq : (fun t : ℝ ↦ star (z + (t : ℂ))) = fun t : ℝ ↦ star z + (t : ℂ) := by
    ext t; simp [Complex.conj_ofReal]
  have himag_eq : (fun t : ℝ ↦ star (z + (t : ℂ) * Complex.I)) =
      fun t : ℝ ↦ star z + (t : ℂ) * (-Complex.I) := by
    ext t; simp [Complex.conj_ofReal]
  rw [hreal_eq] at hreal
  rw [himag_eq] at himag
  have hd1 : deriv (star : ℂ → ℂ) z * 1 = 1 :=
    hreal.unique
      (by simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (star z))
  have hd2 : deriv (star : ℂ → ℂ) z * Complex.I = -Complex.I :=
    himag.unique (by
      simpa using
        ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (-Complex.I)).const_add (star z))
  rw [mul_one] at hd1
  rw [hd1, one_mul] at hd2
  have hI : Complex.I = 0 := by
    have := congrArg (fun w : ℂ ↦ w + Complex.I) hd2
    simp at this
  exact Complex.I_ne_zero hI

end Papers.arxiv_0809_4322
