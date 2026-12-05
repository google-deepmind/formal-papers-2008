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

public import PaperLib.FieldTheory.IsAlgClosed.Ultraproduct.Basic
public import PaperLib.FieldTheory.IsRealClosed.Ultraproduct
public import Mathlib.Algebra.Order.Ring.StandardPart
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.FilterProduct
public import Papers.arxiv_0809_4322.BasicSets
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Non-Standard Numbers

Formalization of Section 5 ("Non-Standard Numbers") of Guy Berger, "Non-Standard Analysis,
Multiplication of Schwartz Distributions and Delta-Like Solution of Hopf's Equation"
(`arXiv:0809.4322v1`), defining ${}^*\mathbb{C}$ (`NonstdComplex d`) and ${}^*\mathbb{R}$
(`NonstdReal d`), lifted complex operations, field and order properties, infinitesimal/finite/large
sets, the finite subring and maximal ideal of infinitesimals, the canonical infinitesimal
$\rho = \langle R_\varphi \rangle$, the standard part mapping, and unique asymptotic expansion.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_0809_4322

open ArchimedeanClass Filter MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate Topology

/-! ## 1. Non-Standard Complex and Real Numbers -/

/-- The field ${}^*\mathbb{C} = \mathbb{C}^{\mathcal{D}(\mathbb{R}^d)} / {\sim_{\mathcal{U}}}$ of
complex non-standard numbers modulo $\mathcal{U}$. -/
abbrev NonstdComplex (d : ℕ) [NeZero d] : Type :=
  Filter.Germ (basicUltrafilter d : Filter (TestSpace d)) ℂ

/-- The ordered field ${}^*\mathbb{R} = \mathbb{R}^{\mathcal{D}(\mathbb{R}^d)} /
{\sim_{\mathcal{U}}}$ of real non-standard numbers modulo $\mathcal{U}$. -/
abbrev NonstdReal (d : ℕ) [NeZero d] : Type :=
  Filter.Germ (basicUltrafilter d : Filter (TestSpace d)) ℝ

/-- Lifted modulus $|\langle A_\varphi \rangle| = \langle |A_\varphi| \rangle$. -/
@[expose] noncomputable def nonstdAbs {d : ℕ} [NeZero d] : NonstdComplex d → NonstdReal d :=
  Filter.Germ.map fun z : ℂ ↦ ‖z‖

theorem nonstdAbs_def {d : ℕ} [NeZero d] : (nonstdAbs (d := d)) = Filter.Germ.map norm := rfl
@[simp] theorem nonstdAbs_coe {d : ℕ} [NeZero d] (A : TestSpace d → ℂ) :
    nonstdAbs (A : NonstdComplex d) = ((fun φ ↦ ‖A φ‖ : TestSpace d → ℝ) : NonstdReal d) := rfl

/-- Lifted real part $\Re\langle A_\varphi \rangle = \langle \Re A_\varphi \rangle$. -/
@[expose] noncomputable def nonstdRe {d : ℕ} [NeZero d] : NonstdComplex d → NonstdReal d :=
  Filter.Germ.map Complex.re

theorem nonstdRe_def {d : ℕ} [NeZero d] : (nonstdRe (d := d)) = Filter.Germ.map Complex.re := rfl
@[simp] theorem nonstdRe_coe {d : ℕ} [NeZero d] (A : TestSpace d → ℂ) :
    nonstdRe (A : NonstdComplex d) = ((fun φ ↦ (A φ).re : TestSpace d → ℝ) : NonstdReal d) := rfl

/-- Lifted imaginary part $\Im\langle A_\varphi \rangle = \langle \Im A_\varphi \rangle$. -/
@[expose] noncomputable def nonstdIm {d : ℕ} [NeZero d] : NonstdComplex d → NonstdReal d :=
  Filter.Germ.map Complex.im

theorem nonstdIm_def {d : ℕ} [NeZero d] : (nonstdIm (d := d)) = Filter.Germ.map Complex.im := rfl
@[simp] theorem nonstdIm_coe {d : ℕ} [NeZero d] (A : TestSpace d → ℂ) :
    nonstdIm (A : NonstdComplex d) = ((fun φ ↦ (A φ).im : TestSpace d → ℝ) : NonstdReal d) := rfl

/-- Lifted complex conjugation $\overline{\langle A_\varphi \rangle} =
\langle \overline{A_\varphi} \rangle$ on ${}^*\mathbb{C}$. -/
@[expose] noncomputable def nonstdConj {d : ℕ} [NeZero d] : NonstdComplex d → NonstdComplex d :=
  Filter.Germ.map star

theorem nonstdConj_def {d : ℕ} [NeZero d] : (nonstdConj (d := d)) = Filter.Germ.map star := rfl
@[simp] theorem nonstdConj_coe {d : ℕ} [NeZero d] (A : TestSpace d → ℂ) :
    nonstdConj (A : NonstdComplex d) =
      ((fun φ ↦ star (A φ) : TestSpace d → ℂ) : NonstdComplex d) := rfl

/-- Canonical constant field embedding $\mathbb{C} \hookrightarrow {}^*\mathbb{C}$. -/
@[expose] noncomputable def ofComplex {d : ℕ} [NeZero d] : ℂ →+* NonstdComplex d :=
  Filter.Germ.constRingHom

theorem ofComplex_def {d : ℕ} [NeZero d] : (ofComplex (d := d)) = Filter.Germ.constRingHom := rfl
@[simp] theorem ofComplex_apply {d : ℕ} [NeZero d] (c : ℂ) :
    ofComplex (d := d) c = (↑c : NonstdComplex d) := rfl

/-- Canonical ordered ring embedding $\mathbb{R} \hookrightarrow {}^*\mathbb{R}$. -/
@[expose] noncomputable def ofReal {d : ℕ} [NeZero d] : ℝ →+*o NonstdReal d where
  toRingHom := Filter.Germ.constRingHom
  monotone' _ _ h := Filter.Germ.const_le h

theorem ofReal_def {d : ℕ} [NeZero d] : (ofReal (d := d) : ℝ → NonstdReal d) = Filter.Germ.const :=
  rfl
@[simp] theorem ofReal_apply {d : ℕ} [NeZero d] (r : ℝ) :
    ofReal (d := d) r = (↑r : NonstdReal d) := rfl

/-- Canonical ring embedding ${}^*\mathbb{R} \hookrightarrow {}^*\mathbb{C}$. -/
@[expose] noncomputable def ofNonstdReal {d : ℕ} [NeZero d] : NonstdReal d →+* NonstdComplex d where
  toFun := Filter.Germ.map Complex.ofReal
  map_one' := Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦ Complex.ofReal_one
  map_mul' x y := Filter.Germ.inductionOn₂ x y fun f g ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ Complex.ofReal_mul (f φ) (g φ)
  map_zero' := Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦ Complex.ofReal_zero
  map_add' x y := Filter.Germ.inductionOn₂ x y fun f g ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ Complex.ofReal_add (f φ) (g φ)

theorem ofNonstdReal_def {d : ℕ} [NeZero d] :
    (ofNonstdReal (d := d) : NonstdReal d → NonstdComplex d) = Filter.Germ.map Complex.ofReal :=
  rfl
@[simp] theorem ofNonstdReal_coe {d : ℕ} [NeZero d] (f : TestSpace d → ℝ) :
    ofNonstdReal ((f : NonstdReal d)) =
      ((fun φ ↦ (f φ : ℂ) : TestSpace d → ℂ) : NonstdComplex d) := rfl
@[simp] theorem ofNonstdReal_ofReal {d : ℕ} [NeZero d] (r : ℝ) :
    ofNonstdReal (↑r : NonstdReal d) = ofComplex (d := d) (r : ℂ) := rfl
theorem ofNonstdReal_natCast {d : ℕ} [NeZero d] (n : ℕ) :
    ofNonstdReal (n : NonstdReal d) = (n : NonstdComplex d) := map_natCast (ofNonstdReal (d := d)) n

theorem ofNonstdReal_injective {d : ℕ} [NeZero d] : Function.Injective (ofNonstdReal (d := d)) := by
  intro x y hxy
  induction x using Filter.Germ.inductionOn with | h f =>
  induction y using Filter.Germ.inductionOn with | h g =>
  exact Filter.Germ.coe_eq.mpr ((Filter.Germ.coe_eq.mp hxy).mono fun _ hφ ↦
    Complex.ofReal_injective hφ)

@[simp] theorem ofNonstdReal_inj {d : ℕ} [NeZero d] {α β : NonstdReal d} :
    ofNonstdReal α = ofNonstdReal β ↔ α = β := ofNonstdReal_injective.eq_iff

@[simp] theorem nonstdRe_ofComplex {d : ℕ} [NeZero d] (c : ℂ) :
    nonstdRe (↑c : NonstdComplex d) = ofReal (d := d) c.re := rfl
@[simp] theorem nonstdIm_ofComplex {d : ℕ} [NeZero d] (c : ℂ) :
    nonstdIm (↑c : NonstdComplex d) = ofReal (d := d) c.im := rfl
@[simp] theorem nonstdAbs_ofComplex {d : ℕ} [NeZero d] (c : ℂ) :
    nonstdAbs (↑c : NonstdComplex d) = ofReal (d := d) ‖c‖ := rfl
@[simp] theorem nonstdConj_ofComplex {d : ℕ} [NeZero d] (c : ℂ) :
    nonstdConj (↑c : NonstdComplex d) = ofComplex (d := d) (star c) := rfl

@[simp] theorem nonstdRe_ofNonstdReal {d : ℕ} [NeZero d] (α : NonstdReal d) :
    nonstdRe (ofNonstdReal α) = α :=
  Filter.Germ.inductionOn α fun f ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ Complex.ofReal_re (f φ)

@[simp] theorem nonstdIm_ofNonstdReal {d : ℕ} [NeZero d] (α : NonstdReal d) :
    nonstdIm (ofNonstdReal α) = 0 :=
  Filter.Germ.inductionOn α fun f ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ Complex.ofReal_im (f φ)

@[simp] theorem nonstdAbs_ofNonstdReal {d : ℕ} [NeZero d] (α : NonstdReal d) :
    nonstdAbs (ofNonstdReal α) = |α| :=
  Filter.Germ.inductionOn α fun f ↦ by
    rw [Filter.Germ.abs_def, ofNonstdReal_coe, nonstdAbs_coe, Filter.Germ.map_coe]
    exact Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ Complex.norm_real (f φ)

@[simp] theorem nonstdConj_ofNonstdReal {d : ℕ} [NeZero d] (α : NonstdReal d) :
    nonstdConj (ofNonstdReal α) = ofNonstdReal α :=
  Filter.Germ.inductionOn α fun f ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ Complex.conj_ofReal (f φ)

@[simp] theorem nonstdRe_zero {d : ℕ} [NeZero d] : nonstdRe (0 : NonstdComplex d) = 0 := rfl
@[simp] theorem nonstdIm_zero {d : ℕ} [NeZero d] : nonstdIm (0 : NonstdComplex d) = 0 := rfl
@[simp] theorem nonstdRe_one {d : ℕ} [NeZero d] : nonstdRe (1 : NonstdComplex d) = 1 :=
  Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦ Complex.one_re
@[simp] theorem nonstdIm_one {d : ℕ} [NeZero d] : nonstdIm (1 : NonstdComplex d) = 0 :=
  Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦ Complex.one_im

@[simp] theorem nonstdRe_add {d : ℕ} [NeZero d] (x y : NonstdComplex d) :
    nonstdRe (x + y) = nonstdRe x + nonstdRe y :=
  Filter.Germ.inductionOn₂ x y fun f g ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ Complex.add_re (f φ) (g φ)
@[simp] theorem nonstdIm_add {d : ℕ} [NeZero d] (x y : NonstdComplex d) :
    nonstdIm (x + y) = nonstdIm x + nonstdIm y :=
  Filter.Germ.inductionOn₂ x y fun f g ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ Complex.add_im (f φ) (g φ)
@[simp] theorem nonstdRe_neg {d : ℕ} [NeZero d] (x : NonstdComplex d) :
    nonstdRe (-x) = -nonstdRe x :=
  Filter.Germ.inductionOn x fun f ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ Complex.neg_re (f φ)
@[simp] theorem nonstdIm_neg {d : ℕ} [NeZero d] (x : NonstdComplex d) :
    nonstdIm (-x) = -nonstdIm x :=
  Filter.Germ.inductionOn x fun f ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ Complex.neg_im (f φ)
@[simp] theorem nonstdRe_sub {d : ℕ} [NeZero d] (x y : NonstdComplex d) :
    nonstdRe (x - y) = nonstdRe x - nonstdRe y :=
  Filter.Germ.inductionOn₂ x y fun f g ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ Complex.sub_re (f φ) (g φ)
@[simp] theorem nonstdIm_sub {d : ℕ} [NeZero d] (x y : NonstdComplex d) :
    nonstdIm (x - y) = nonstdIm x - nonstdIm y :=
  Filter.Germ.inductionOn₂ x y fun f g ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ Complex.sub_im (f φ) (g φ)

@[simp] theorem nonstdAbs_zero {d : ℕ} [NeZero d] : nonstdAbs (0 : NonstdComplex d) = 0 :=
  Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦ norm_zero
@[simp] theorem nonstdAbs_one {d : ℕ} [NeZero d] : nonstdAbs (1 : NonstdComplex d) = 1 :=
  Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun _ ↦ norm_one
@[simp] theorem nonstdAbs_neg {d : ℕ} [NeZero d] (x : NonstdComplex d) :
    nonstdAbs (-x) = nonstdAbs x :=
  Filter.Germ.inductionOn x fun f ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ norm_neg (f φ)
@[simp] theorem nonstdAbs_mul {d : ℕ} [NeZero d] (x y : NonstdComplex d) :
    nonstdAbs (x * y) = nonstdAbs x * nonstdAbs y :=
  Filter.Germ.inductionOn₂ x y fun f g ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ norm_mul (f φ) (g φ)
@[simp] theorem nonstdAbs_inv {d : ℕ} [NeZero d] (x : NonstdComplex d) :
    nonstdAbs x⁻¹ = (nonstdAbs x)⁻¹ :=
  Filter.Germ.inductionOn x fun f ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ norm_inv (f φ)

theorem nonstdAbs_nonneg {d : ℕ} [NeZero d] (x : NonstdComplex d) : 0 ≤ nonstdAbs x :=
  Filter.Germ.inductionOn x fun f ↦
    Filter.Germ.coe_nonneg.mpr <| Filter.Eventually.of_forall fun φ ↦ norm_nonneg (f φ)

@[simp] theorem nonstdAbs_eq_zero {d : ℕ} [NeZero d] {x : NonstdComplex d} :
    nonstdAbs x = 0 ↔ x = 0 :=
  Filter.Germ.inductionOn x fun f ↦ by
    rw [nonstdAbs_coe, ← Filter.Germ.coe_zero, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq,
      Filter.Germ.coe_eq]
    exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ norm_eq_zero)

theorem nonstdAbs_pos {d : ℕ} [NeZero d] {x : NonstdComplex d} : 0 < nonstdAbs x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (nonstdAbs_nonneg x), ne_comm, ne_eq, nonstdAbs_eq_zero]

theorem nonstdAbs_add_le {d : ℕ} [NeZero d] (x y : NonstdComplex d) :
    nonstdAbs (x + y) ≤ nonstdAbs x + nonstdAbs y :=
  Filter.Germ.inductionOn₂ x y fun f g ↦
    Filter.Germ.coe_le.mpr <| Filter.Eventually.of_forall fun φ ↦ norm_add_le (f φ) (g φ)

theorem abs_nonstdRe_le_nonstdAbs {d : ℕ} [NeZero d] (x : NonstdComplex d) :
    |nonstdRe x| ≤ nonstdAbs x :=
  Filter.Germ.inductionOn x fun f ↦ by
    rw [nonstdRe_coe, Filter.Germ.abs_def, Filter.Germ.map_coe, nonstdAbs_coe]
    exact Filter.Germ.coe_le.mpr <| Filter.Eventually.of_forall fun φ ↦ Complex.abs_re_le_norm (f φ)

theorem abs_nonstdIm_le_nonstdAbs {d : ℕ} [NeZero d] (x : NonstdComplex d) :
    |nonstdIm x| ≤ nonstdAbs x :=
  Filter.Germ.inductionOn x fun f ↦ by
    rw [nonstdIm_coe, Filter.Germ.abs_def, Filter.Germ.map_coe, nonstdAbs_coe]
    exact Filter.Germ.coe_le.mpr <| Filter.Eventually.of_forall fun φ ↦ Complex.abs_im_le_norm (f φ)

@[simp] theorem nonstdConj_conj {d : ℕ} [NeZero d] (x : NonstdComplex d) :
    nonstdConj (nonstdConj x) = x :=
  Filter.Germ.inductionOn x fun f ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ star_star (f φ)
@[simp] theorem nonstdConj_add {d : ℕ} [NeZero d] (x y : NonstdComplex d) :
    nonstdConj (x + y) = nonstdConj x + nonstdConj y :=
  Filter.Germ.inductionOn₂ x y fun f g ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ star_add (f φ) (g φ)
@[simp] theorem nonstdConj_mul {d : ℕ} [NeZero d] (x y : NonstdComplex d) :
    nonstdConj (x * y) = nonstdConj x * nonstdConj y :=
  Filter.Germ.inductionOn₂ x y fun f g ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ star_mul' (f φ) (g φ)
@[simp] theorem nonstdAbs_conj {d : ℕ} [NeZero d] (x : NonstdComplex d) :
    nonstdAbs (nonstdConj x) = nonstdAbs x :=
  Filter.Germ.inductionOn x fun f ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ Complex.norm_conj (f φ)

/-- Characterization of ${}^*\mathbb{R}$ inside ${}^*\mathbb{C}$ (`Definition D: Non-Standard
Numbers`): $\gamma \in \mathrm{range}\,\mathrm{ofNonstdReal} \iff \Im\gamma = 0$. -/
theorem mem_range_ofNonstdReal_iff {d : ℕ} [NeZero d] (γ : NonstdComplex d) :
    γ ∈ Set.range (ofNonstdReal (d := d)) ↔ nonstdIm γ = 0 := by
  refine ⟨fun ⟨α, hα⟩ ↦ hα ▸ nonstdIm_ofNonstdReal α, fun h ↦ ⟨nonstdRe γ, ?_⟩⟩
  induction γ using Filter.Germ.inductionOn with | h A =>
  rw [nonstdIm_coe, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq] at h
  exact Filter.Germ.coe_eq.mpr (h.mono fun _ hφ ↦ Complex.ext rfl hφ.symm)

/-- Ultrafilter representative characterization of ${}^*\mathbb{R}$ inside ${}^*\mathbb{C}$. -/
theorem mem_range_ofNonstdReal_iff_eventually_im_eq_zero {d : ℕ} [NeZero d] (γ : NonstdComplex d) :
    γ ∈ Set.range (ofNonstdReal (d := d)) ↔
      ∃ A : TestSpace d → ℂ, γ = (A : NonstdComplex d) ∧
        ∀ᶠ φ in (basicUltrafilter d : Filter (TestSpace d)), (A φ).im = 0 := by
  rw [mem_range_ofNonstdReal_iff]
  refine ⟨fun h ↦ ?_, fun ⟨A, hγ, hA⟩ ↦ ?_⟩
  · induction γ using Filter.Germ.inductionOn with | h A =>
    exact ⟨A, rfl, by rwa [nonstdIm_coe, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq] at h⟩
  · rwa [hγ, nonstdIm_coe, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq]

/-- Order characterization `ofNonstdReal α > 0 ↔ α > 0` under the lifted partial order on `ℂ`. -/
theorem ofNonstdReal_pos_iff {d : ℕ} [NeZero d] {α : NonstdReal d} :
    (let _ : PartialOrder ℂ := Complex.partialOrder
     (0 : NonstdComplex d) < ofNonstdReal α) ↔ 0 < α := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  induction α using Filter.Germ.inductionOn with | h f =>
  rw [ofNonstdReal_coe, Filter.Germ.coe_pos, Filter.Germ.coe_pos]
  exact Filter.eventually_congr <| Filter.Eventually.of_forall fun _ ↦ by simp [Complex.lt_def]

/-! ## 2. Field Properties of ${}^*\mathbb{C}$ and ${}^*\mathbb{R}$ -/

/-- `(i)` of `Theorem T: Field Properties`: $\gamma = \Re\gamma + (\Im\gamma) i$. -/
theorem nonstdComplex_re_add_im {d : ℕ} [NeZero d] (γ : NonstdComplex d) :
    γ = ofNonstdReal (nonstdRe γ) + ofNonstdReal (nonstdIm γ) * ofComplex Complex.I :=
  Filter.Germ.inductionOn γ fun C ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ (Complex.re_add_im (C φ)).symm

/-- `(i)` of `Theorem T: Field Properties` (uniqueness of real/imaginary parts). -/
theorem nonstdComplex_re_im_unique {d : ℕ} [NeZero d] {γ : NonstdComplex d}
    {α β : NonstdReal d}
    (h : γ = ofNonstdReal α + ofNonstdReal β * ofComplex Complex.I) :
    α = nonstdRe γ ∧ β = nonstdIm γ := by
  induction γ using Filter.Germ.inductionOn with | h C =>
  induction α using Filter.Germ.inductionOn with | h D =>
  induction β using Filter.Germ.inductionOn with | h E =>
  have hEq := Filter.Germ.coe_eq.mp (h : ((C : TestSpace d → ℂ) : NonstdComplex d) =
    ((fun φ ↦ (D φ : ℂ) + (E φ : ℂ) * Complex.I : TestSpace d → ℂ) : NonstdComplex d))
  exact ⟨Filter.Germ.coe_eq.mpr (hEq.mono fun _ hφ ↦ by simpa using (congr_arg Complex.re hφ).symm),
    Filter.Germ.coe_eq.mpr (hEq.mono fun _ hφ ↦ by simpa using (congr_arg Complex.im hφ).symm)⟩

/-- `(i)` of `Theorem T: Field Properties`: $|\gamma|^2 = (\Re\gamma)^2 + (\Im\gamma)^2$. -/
theorem nonstdAbs_sq {d : ℕ} [NeZero d] (γ : NonstdComplex d) :
    (nonstdAbs γ) ^ 2 = (nonstdRe γ) ^ 2 + (nonstdIm γ) ^ 2 :=
  Filter.Germ.inductionOn γ fun C ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ by
      change ‖C φ‖ ^ 2 = (C φ).re ^ 2 + (C φ).im ^ 2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- Lifted square root $\sqrt{\langle A_\varphi \rangle} = \langle \sqrt{A_\varphi} \rangle$. -/
@[expose] noncomputable def nonstdSqrt {d : ℕ} [NeZero d] : NonstdReal d → NonstdReal d :=
  Filter.Germ.map Real.sqrt

theorem nonstdSqrt_def {d : ℕ} [NeZero d] : (nonstdSqrt (d := d)) = Filter.Germ.map Real.sqrt :=
  rfl
@[simp] theorem nonstdSqrt_coe {d : ℕ} [NeZero d] (f : TestSpace d → ℝ) :
    nonstdSqrt (f : NonstdReal d) =
      ((fun φ ↦ Real.sqrt (f φ) : TestSpace d → ℝ) : NonstdReal d) := rfl

theorem nonstdSqrt_nonneg {d : ℕ} [NeZero d] (α : NonstdReal d) : 0 ≤ nonstdSqrt α :=
  Filter.Germ.inductionOn α fun f ↦
    Filter.Germ.coe_nonneg.mpr <| Filter.Eventually.of_forall fun φ ↦ Real.sqrt_nonneg (f φ)

theorem sq_nonstdSqrt {d : ℕ} [NeZero d] {α : NonstdReal d} (hα : 0 ≤ α) :
    (nonstdSqrt α) ^ 2 = α :=
  Filter.Germ.inductionOn α (fun _ (hf : 0 ≤ _) ↦
    Filter.Germ.coe_eq.mpr ((Filter.Germ.coe_nonneg.mp hf).mono fun _ hφ ↦ Real.sq_sqrt hφ)) hα

/-- `(i)` of `Theorem T: Field Properties`: $|\gamma| = \sqrt{(\Re\gamma)^2 + (\Im\gamma)^2}$. -/
theorem nonstdAbs_eq_sqrt {d : ℕ} [NeZero d] (γ : NonstdComplex d) :
    nonstdAbs γ = nonstdSqrt ((nonstdRe γ) ^ 2 + (nonstdIm γ) ^ 2) :=
  Filter.Germ.inductionOn γ fun C ↦
    Filter.Germ.coe_eq.mpr <| Filter.Eventually.of_forall fun φ ↦ by
      change ‖C φ‖ = Real.sqrt ((C φ).re ^ 2 + (C φ).im ^ 2)
      rw [Complex.norm_def, Complex.normSq_apply]; ring_nf

/-- `(ii)` of `Theorem T: Field Properties`: ${}^*\mathbb{C}$ is algebraically closed. -/
theorem nonstdComplex_isAlgClosed (d : ℕ) [NeZero d] : IsAlgClosed (NonstdComplex d) :=
  inferInstance

instance instCharZeroNonstdReal (d : ℕ) [NeZero d] : CharZero (NonstdReal d) :=
  ⟨fun m n h ↦ by
    have h' : ((m : ℝ) : NonstdReal d) = ((n : ℝ) : NonstdReal d) := by simpa using h
    exact Nat.cast_injective (Filter.Germ.const_inj.mp h')⟩

instance instCharZeroNonstdComplex (d : ℕ) [NeZero d] : CharZero (NonstdComplex d) :=
  ⟨fun m n h ↦ by
    have h' : ((m : ℂ) : NonstdComplex d) = ((n : ℂ) : NonstdComplex d) := by simpa using h
    exact Nat.cast_injective (Filter.Germ.const_inj.mp h')⟩

theorem ofComplex_injective (d : ℕ) [NeZero d] : Function.Injective (ofComplex (d := d)) :=
  fun _ _ h ↦ Filter.Germ.const_inj.mp h

/-- `(iii)` of `Theorem T: Field Properties`: ${}^*\mathbb{R}$ is real closed. -/
theorem nonstdReal_isRealClosed (d : ℕ) [NeZero d] : IsRealClosed (NonstdReal d) := inferInstance

theorem ofReal_strictMono (d : ℕ) [NeZero d] : StrictMono (ofReal (d := d)) :=
  fun _ _ h ↦ Filter.Germ.const_lt h

theorem ofReal_injective (d : ℕ) [NeZero d] : Function.Injective (ofReal (d := d)) :=
  (ofReal_strictMono d).injective

theorem ofReal_lt_ofReal {d : ℕ} [NeZero d] {r s : ℝ} :
    ofReal (d := d) r < ofReal (d := d) s ↔ r < s := (ofReal_strictMono d).lt_iff_lt
theorem ofReal_le_ofReal {d : ℕ} [NeZero d] {r s : ℝ} :
    ofReal (d := d) r ≤ ofReal (d := d) s ↔ r ≤ s := (ofReal_strictMono d).le_iff_le
theorem ofReal_inj {d : ℕ} [NeZero d] {r s : ℝ} :
    ofReal (d := d) r = ofReal (d := d) s ↔ r = s := (ofReal_injective d).eq_iff

/-- `(iii)` of `Theorem T: Field Properties`: $\alpha > 0 \iff \exists \beta \ne 0, \alpha =
\beta^2$. -/
theorem nonstdReal_pos_iff_exists_sq_ne_zero {d : ℕ} [NeZero d] {α : NonstdReal d} :
    0 < α ↔ ∃ β : NonstdReal d, β ≠ 0 ∧ α = β ^ 2 := by
  refine ⟨fun hα ↦ ⟨nonstdSqrt α, fun h0 ↦ hα.ne' ?_, (sq_nonstdSqrt hα.le).symm⟩, ?_⟩
  · rw [← sq_nonstdSqrt hα.le, h0, zero_pow two_ne_zero]
  · rintro ⟨β, hβ, rfl⟩; exact sq_pos_of_ne_zero hβ

/-! ## 3. Infinitesimal, Finite, and Infinitely Large Numbers -/

/-- Infinitesimal non-standard complex numbers $\mathcal{I}({}^*\mathbb{C})$. -/
@[expose] def nonstdInfinitesimal (d : ℕ) [NeZero d] : Set (NonstdComplex d) :=
  {x : NonstdComplex d | ∀ n : ℕ, 0 < n → nonstdAbs x < (n : NonstdReal d)⁻¹}

theorem nonstdInfinitesimal_def (d : ℕ) [NeZero d] :
    nonstdInfinitesimal d =
      {x : NonstdComplex d | ∀ n : ℕ, 0 < n → nonstdAbs x < (n : NonstdReal d)⁻¹} := rfl
@[simp] theorem mem_nonstdInfinitesimal_iff {d : ℕ} [NeZero d] {x : NonstdComplex d} :
    x ∈ nonstdInfinitesimal d ↔ ∀ n : ℕ, 0 < n → nonstdAbs x < (n : NonstdReal d)⁻¹ := Iff.rfl

/-- Finite non-standard complex numbers $\mathcal{F}({}^*\mathbb{C})$. -/
@[expose] def nonstdFinite (d : ℕ) [NeZero d] : Set (NonstdComplex d) :=
  {x : NonstdComplex d | ∃ n : ℕ, nonstdAbs x < (n : NonstdReal d)}

theorem nonstdFinite_def (d : ℕ) [NeZero d] :
    nonstdFinite d = {x : NonstdComplex d | ∃ n : ℕ, nonstdAbs x < (n : NonstdReal d)} := rfl
@[simp] theorem mem_nonstdFinite_iff {d : ℕ} [NeZero d] {x : NonstdComplex d} :
    x ∈ nonstdFinite d ↔ ∃ n : ℕ, nonstdAbs x < (n : NonstdReal d) := Iff.rfl

/-- Infinitely large non-standard complex numbers $\mathcal{L}({}^*\mathbb{C})$. -/
@[expose] def nonstdInfinitelyLarge (d : ℕ) [NeZero d] : Set (NonstdComplex d) :=
  {x : NonstdComplex d | ∀ n : ℕ, (n : NonstdReal d) < nonstdAbs x}

theorem nonstdInfinitelyLarge_def (d : ℕ) [NeZero d] :
    nonstdInfinitelyLarge d = {x : NonstdComplex d | ∀ n : ℕ, (n : NonstdReal d) < nonstdAbs x} :=
  rfl
@[simp] theorem mem_nonstdInfinitelyLarge_iff {d : ℕ} [NeZero d] {x : NonstdComplex d} :
    x ∈ nonstdInfinitelyLarge d ↔ ∀ n : ℕ, (n : NonstdReal d) < nonstdAbs x := Iff.rfl

/-- Infinitesimal non-standard real numbers $\mathcal{I}({}^*\mathbb{R})$. -/
@[expose] def nonstdRealInfinitesimal (d : ℕ) [NeZero d] : Set (NonstdReal d) :=
  {x : NonstdReal d | ∀ n : ℕ, 0 < n → |x| < (n : NonstdReal d)⁻¹}

theorem nonstdRealInfinitesimal_def (d : ℕ) [NeZero d] :
    nonstdRealInfinitesimal d =
      {x : NonstdReal d | ∀ n : ℕ, 0 < n → |x| < (n : NonstdReal d)⁻¹} := rfl
@[simp] theorem mem_nonstdRealInfinitesimal_iff {d : ℕ} [NeZero d] {x : NonstdReal d} :
    x ∈ nonstdRealInfinitesimal d ↔ ∀ n : ℕ, 0 < n → |x| < (n : NonstdReal d)⁻¹ := Iff.rfl

/-- Finite non-standard real numbers $\mathcal{F}({}^*\mathbb{R})$. -/
@[expose] def nonstdRealFinite (d : ℕ) [NeZero d] : Set (NonstdReal d) :=
  {x : NonstdReal d | ∃ n : ℕ, |x| < (n : NonstdReal d)}

theorem nonstdRealFinite_def (d : ℕ) [NeZero d] :
    nonstdRealFinite d = {x : NonstdReal d | ∃ n : ℕ, |x| < (n : NonstdReal d)} := rfl
@[simp] theorem mem_nonstdRealFinite_iff {d : ℕ} [NeZero d] {x : NonstdReal d} :
    x ∈ nonstdRealFinite d ↔ ∃ n : ℕ, |x| < (n : NonstdReal d) := Iff.rfl

/-- Infinitely large non-standard real numbers $\mathcal{L}({}^*\mathbb{R})$. -/
@[expose] def nonstdRealInfinitelyLarge (d : ℕ) [NeZero d] : Set (NonstdReal d) :=
  {x : NonstdReal d | ∀ n : ℕ, (n : NonstdReal d) < |x|}

theorem nonstdRealInfinitelyLarge_def (d : ℕ) [NeZero d] :
    nonstdRealInfinitelyLarge d = {x : NonstdReal d | ∀ n : ℕ, (n : NonstdReal d) < |x|} := rfl
@[simp] theorem mem_nonstdRealInfinitelyLarge_iff {d : ℕ} [NeZero d] {x : NonstdReal d} :
    x ∈ nonstdRealInfinitelyLarge d ↔ ∀ n : ℕ, (n : NonstdReal d) < |x| := Iff.rfl

theorem ofNonstdReal_mem_nonstdInfinitesimal_iff {d : ℕ} [NeZero d] {x : NonstdReal d} :
    ofNonstdReal x ∈ nonstdInfinitesimal d ↔ x ∈ nonstdRealInfinitesimal d := by
  simp [mem_nonstdInfinitesimal_iff, mem_nonstdRealInfinitesimal_iff]
theorem ofNonstdReal_mem_nonstdFinite_iff {d : ℕ} [NeZero d] {x : NonstdReal d} :
    ofNonstdReal x ∈ nonstdFinite d ↔ x ∈ nonstdRealFinite d := by
  simp [mem_nonstdFinite_iff, mem_nonstdRealFinite_iff]
theorem ofNonstdReal_mem_nonstdInfinitelyLarge_iff {d : ℕ} [NeZero d] {x : NonstdReal d} :
    ofNonstdReal x ∈ nonstdInfinitelyLarge d ↔ x ∈ nonstdRealInfinitelyLarge d := by
  simp [mem_nonstdInfinitelyLarge_iff, mem_nonstdRealInfinitelyLarge_iff]

theorem mem_nonstdRealFinite_iff_archimedeanClass_nonneg {d : ℕ} [NeZero d] {x : NonstdReal d} :
    x ∈ nonstdRealFinite d ↔ 0 ≤ ArchimedeanClass.mk x := by
  rw [mem_nonstdRealFinite_iff, ← ArchimedeanClass.mk_one, ArchimedeanClass.mk_le_mk]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, by simpa [abs_one, nsmul_eq_mul] using hn.le⟩,
    fun ⟨n, hn⟩ ↦ ⟨n + 1, ?_⟩⟩
  exact (show |x| ≤ n by simpa [abs_one, nsmul_eq_mul] using hn).trans_lt
    (by exact_mod_cast Nat.lt_succ_self n)

theorem mem_nonstdRealInfinitesimal_iff_archimedeanClass_pos {d : ℕ} [NeZero d]
    {x : NonstdReal d} :
    x ∈ nonstdRealInfinitesimal d ↔ 0 < ArchimedeanClass.mk x := by
  rw [mem_nonstdRealInfinitesimal_iff, ← ArchimedeanClass.mk_one, ArchimedeanClass.mk_lt_mk]
  refine ⟨fun hx n ↦ ?_, fun hx n hn ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : (0 : NonstdReal d) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hlt := mul_lt_mul_of_pos_left (hx n (Nat.pos_of_ne_zero hn)) hn_pos
      rw [mul_inv_cancel₀ hn_pos.ne'] at hlt
      simpa [abs_one, nsmul_eq_mul] using hlt
  · have hn_pos : (0 : NonstdReal d) < n := Nat.cast_pos.mpr hn
    have hlt : (n : NonstdReal d) * |x| < 1 := by simpa [abs_one, nsmul_eq_mul] using hx n
    exact ((lt_div_iff₀' hn_pos).mpr hlt).trans_eq (one_div _)

theorem mem_nonstdRealInfinitelyLarge_iff_notMem_nonstdRealFinite {d : ℕ} [NeZero d]
    {x : NonstdReal d} :
    x ∈ nonstdRealInfinitelyLarge d ↔ x ∉ nonstdRealFinite d := by
  rw [mem_nonstdRealInfinitelyLarge_iff, mem_nonstdRealFinite_iff]; push Not
  exact ⟨fun h n ↦ (h n).le,
    fun h n ↦ lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) (h (n + 1))⟩

theorem mem_nonstdRealInfinitelyLarge_iff_archimedeanClass_neg {d : ℕ} [NeZero d]
    {x : NonstdReal d} :
    x ∈ nonstdRealInfinitelyLarge d ↔ ArchimedeanClass.mk x < 0 := by
  rw [mem_nonstdRealInfinitelyLarge_iff_notMem_nonstdRealFinite,
    mem_nonstdRealFinite_iff_archimedeanClass_nonneg, not_le]

theorem nonstdInfinitesimal_subset_nonstdFinite (d : ℕ) [NeZero d] :
    nonstdInfinitesimal d ⊆ nonstdFinite d := fun _ hx ↦ ⟨1, by simpa using hx 1 zero_lt_one⟩
theorem nonstdRealInfinitesimal_subset_nonstdRealFinite (d : ℕ) [NeZero d] :
    nonstdRealInfinitesimal d ⊆ nonstdRealFinite d :=
  fun _ hx ↦ ⟨1, by simpa using hx 1 zero_lt_one⟩

private lemma nonstdAbs_le_abs_nonstdRe_add_abs_nonstdIm {d : ℕ} [NeZero d]
    (x : NonstdComplex d) : nonstdAbs x ≤ |nonstdRe x| + |nonstdIm x| :=
  Filter.Germ.inductionOn x fun f ↦ by
    rw [nonstdAbs_coe, nonstdRe_coe, nonstdIm_coe, Filter.Germ.abs_def, Filter.Germ.abs_def,
      Filter.Germ.map_coe, Filter.Germ.map_coe]
    exact Filter.Germ.coe_le.mpr <|
      Filter.Eventually.of_forall fun φ ↦ Complex.norm_le_abs_re_add_abs_im (f φ)

/-- A non-standard complex number is finite iff both its real and imaginary parts are finite. -/
theorem mem_nonstdFinite_iff_re_im {d : ℕ} [NeZero d] {x : NonstdComplex d} :
    x ∈ nonstdFinite d ↔ nonstdRe x ∈ nonstdRealFinite d ∧ nonstdIm x ∈ nonstdRealFinite d :=
  ⟨fun ⟨n, hn⟩ ↦ ⟨⟨n, (abs_nonstdRe_le_nonstdAbs x).trans_lt hn⟩,
      ⟨n, (abs_nonstdIm_le_nonstdAbs x).trans_lt hn⟩⟩, fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ ↦
      ⟨m + n, (nonstdAbs_le_abs_nonstdRe_add_abs_nonstdIm x).trans_lt (by
        push_cast; exact add_lt_add hm hn)⟩⟩

/-- A non-standard complex number is infinitesimal iff both its real and imaginary parts are
infinitesimal. -/
theorem mem_nonstdInfinitesimal_iff_re_im {d : ℕ} [NeZero d] {x : NonstdComplex d} :
    x ∈ nonstdInfinitesimal d ↔
      nonstdRe x ∈ nonstdRealInfinitesimal d ∧ nonstdIm x ∈ nonstdRealInfinitesimal d := by
  refine ⟨fun hx ↦ ⟨fun n hn ↦ (abs_nonstdRe_le_nonstdAbs x).trans_lt (hx n hn),
      fun n hn ↦ (abs_nonstdIm_le_nonstdAbs x).trans_lt (hx n hn)⟩, fun ⟨hre, him⟩ n hn ↦ ?_⟩
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos hn
  have hsum := (nonstdAbs_le_abs_nonstdRe_add_abs_nonstdIm x).trans_lt
    (add_lt_add (hre _ h2n) (him _ h2n))
  have hn0 : (n : NonstdReal d) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hhalf : ((2 * n : ℕ) : NonstdReal d)⁻¹ + ((2 * n : ℕ) : NonstdReal d)⁻¹ =
      (n : NonstdReal d)⁻¹ := by push_cast; field_simp [hn0]; ring
  rwa [hhalf] at hsum

theorem inv_mem_nonstdFinite_of_notMem_nonstdInfinitesimal {d : ℕ} [NeZero d]
    {x : NonstdComplex d} (hx : x ∉ nonstdInfinitesimal d) : x⁻¹ ∈ nonstdFinite d := by
  rw [mem_nonstdInfinitesimal_iff] at hx; push Not at hx
  obtain ⟨n, hn_pos, hn_le⟩ := hx
  have hinv_pos : (0 : NonstdReal d) < (n : NonstdReal d)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr hn_pos)
  refine ⟨n + 1, ?_⟩
  rw [nonstdAbs_inv]
  exact (show (nonstdAbs x)⁻¹ ≤ n by simpa [inv_inv] using inv_anti₀ hinv_pos hn_le).trans_lt
    (by exact_mod_cast Nat.lt_succ_self n)

theorem ofComplex_mem_nonstdFinite {d : ℕ} [NeZero d] (c : ℂ) :
    ofComplex (d := d) c ∈ nonstdFinite d :=
  let ⟨n, hn⟩ := exists_nat_gt ‖c‖
  ⟨n, by rw [ofComplex_apply, nonstdAbs_ofComplex]; exact Filter.Germ.const_lt hn⟩

theorem ofReal_mem_nonstdRealFinite {d : ℕ} [NeZero d] (r : ℝ) :
    ofReal (d := d) r ∈ nonstdRealFinite d :=
  (mem_nonstdRealFinite_iff_archimedeanClass_nonneg).mpr <|
    ArchimedeanClass.mk_map_nonneg_of_archimedean (ofReal (d := d)) r

theorem ofReal_mem_nonstdRealInfinitesimal_iff {d : ℕ} [NeZero d] {r : ℝ} :
    ofReal (d := d) r ∈ nonstdRealInfinitesimal d ↔ r = 0 := by
  rw [mem_nonstdRealInfinitesimal_iff_archimedeanClass_pos]
  refine ⟨fun h ↦ by_contra fun hr ↦ ?_, fun hr ↦ ?_⟩
  · rw [ArchimedeanClass.mk_map_of_archimedean' (ofReal (d := d)) hr] at h
    exact lt_irrefl 0 h
  · subst hr
    rw [map_zero, ArchimedeanClass.mk_zero]
    exact ArchimedeanClass.zero_ne_top.lt_top

theorem ofComplex_mem_nonstdInfinitesimal_iff {d : ℕ} [NeZero d] {c : ℂ} :
    ofComplex (d := d) c ∈ nonstdInfinitesimal d ↔ c = 0 := by
  rw [mem_nonstdInfinitesimal_iff_re_im, ofComplex_apply, nonstdRe_ofComplex, nonstdIm_ofComplex,
    ofReal_mem_nonstdRealInfinitesimal_iff, ofReal_mem_nonstdRealInfinitesimal_iff]
  exact ⟨fun ⟨hre, him⟩ ↦ Complex.ext hre him, fun hc ↦ by simp [hc]⟩

/-- $\mathcal{F}({}^*\mathbb{C})$ as a subring of ${}^*\mathbb{C}$. -/
@[expose] noncomputable def nonstdFiniteSubring (d : ℕ) [NeZero d] : Subring (NonstdComplex d) where
  carrier := nonstdFinite d
  mul_mem' {x y} := fun ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m * n, by
    rw [nonstdAbs_mul, Nat.cast_mul]
    exact mul_lt_mul'' hm hn (nonstdAbs_nonneg x) (nonstdAbs_nonneg y)⟩
  one_mem' := ⟨2, by simp⟩
  add_mem' {x y} := fun ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, (nonstdAbs_add_le x y).trans_lt (by
    push_cast; exact add_lt_add hm hn)⟩
  zero_mem' := ⟨1, by simp⟩
  neg_mem' := fun ⟨n, hn⟩ ↦ ⟨n, by rwa [nonstdAbs_neg]⟩

@[simp] theorem mem_nonstdFiniteSubring_iff {d : ℕ} [NeZero d] {x : NonstdComplex d} :
    x ∈ nonstdFiniteSubring d ↔ x ∈ nonstdFinite d := Iff.rfl
@[simp] theorem coe_nonstdFiniteSubring (d : ℕ) [NeZero d] :
    (nonstdFiniteSubring d : Set (NonstdComplex d)) = nonstdFinite d := rfl

/-- $\mathcal{I}({}^*\mathbb{C})$ as an ideal of $\mathcal{F}({}^*\mathbb{C})$. -/
@[expose] noncomputable def nonstdInfinitesimalIdeal (d : ℕ) [NeZero d] :
    Ideal (nonstdFiniteSubring d) where
  carrier := {x : nonstdFiniteSubring d | (x : NonstdComplex d) ∈ nonstdInfinitesimal d}
  add_mem' {x y} hx hy := by
    change (x.1 + y.1 : NonstdComplex d) ∈ nonstdInfinitesimal d
    obtain ⟨hx1, hx2⟩ := (mem_nonstdInfinitesimal_iff_re_im).mp hx
    obtain ⟨hy1, hy2⟩ := (mem_nonstdInfinitesimal_iff_re_im).mp hy
    rw [mem_nonstdInfinitesimal_iff_re_im, nonstdRe_add, nonstdIm_add,
      mem_nonstdRealInfinitesimal_iff_archimedeanClass_pos,
      mem_nonstdRealInfinitesimal_iff_archimedeanClass_pos]
    rw [mem_nonstdRealInfinitesimal_iff_archimedeanClass_pos] at hx1 hx2 hy1 hy2
    exact ⟨(lt_min hx1 hy1).trans_le (ArchimedeanClass.min_le_mk_add _ _),
      (lt_min hx2 hy2).trans_le (ArchimedeanClass.min_le_mk_add _ _)⟩
  zero_mem' := fun n hn ↦ by simpa using inv_pos.mpr (Nat.cast_pos.mpr hn : (0 : NonstdReal d) < n)
  smul_mem' c x hx n hn := by
    obtain ⟨m, hm⟩ := c.2
    have hm1 : 0 < m + 1 := Nat.succ_pos m
    have hc_lt : nonstdAbs c.1 < ((m + 1 : ℕ) : NonstdReal d) :=
      hm.trans (by exact_mod_cast Nat.lt_succ_self m)
    have hx_lt := hx ((m + 1) * n) (Nat.mul_pos hm1 hn)
    change nonstdAbs (c.1 * x.1) < (n : NonstdReal d)⁻¹
    rw [nonstdAbs_mul]
    have hm1_real : (0 : NonstdReal d) < ((m + 1 : ℕ) : NonstdReal d) := Nat.cast_pos.mpr hm1
    calc
      nonstdAbs c.1 * nonstdAbs x.1
        ≤ ((m + 1 : ℕ) : NonstdReal d) * nonstdAbs x.1 :=
          mul_le_mul_of_nonneg_right hc_lt.le (nonstdAbs_nonneg _)
      _ < ((m + 1 : ℕ) : NonstdReal d) * (((m + 1) * n : ℕ) : NonstdReal d)⁻¹ :=
          mul_lt_mul_of_pos_left hx_lt hm1_real
      _ = (n : NonstdReal d)⁻¹ := by
          push_cast; rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

@[simp] theorem mem_nonstdInfinitesimalIdeal_iff {d : ℕ} [NeZero d] {x : nonstdFiniteSubring d} :
    x ∈ nonstdInfinitesimalIdeal d ↔ (x : NonstdComplex d) ∈ nonstdInfinitesimal d := Iff.rfl

theorem isUnit_nonstdFiniteSubring_iff {d : ℕ} [NeZero d] {x : nonstdFiniteSubring d} :
    IsUnit x ↔ x ∉ nonstdInfinitesimalIdeal d := by
  refine ⟨fun ⟨u, hu⟩ hx ↦ ?_, fun hx ↦ ?_⟩
  · have hlt := (u.mul_inv ▸ (nonstdInfinitesimalIdeal d).mul_mem_right u.inv (hu ▸ hx)) 1
      zero_lt_one
    simp at hlt
  · rw [mem_nonstdInfinitesimalIdeal_iff] at hx
    have hx0 : (x : NonstdComplex d) ≠ 0 := fun h0 ↦
      hx (h0 ▸ (nonstdInfinitesimalIdeal d).zero_mem)
    exact isUnit_iff_exists_inv.mpr ⟨⟨x.1⁻¹, inv_mem_nonstdFinite_of_notMem_nonstdInfinitesimal hx⟩,
      Subtype.ext (mul_inv_cancel₀ hx0)⟩

/-- $\mathcal{I}({}^*\mathbb{C})$ is a maximal ideal in $\mathcal{F}({}^*\mathbb{C})$. -/
instance instIsMaximalNonstdInfinitesimalIdeal (d : ℕ) [NeZero d] :
    (nonstdInfinitesimalIdeal d).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ by have hlt := h1 1 zero_lt_one; simp at hlt, fun J x _ hx hJ ↦ ?_⟩
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv'.mp ((isUnit_nonstdFiniteSubring_iff).mpr hx)
  exact hy ▸ J.mul_mem_left y hJ

/-! ## 4. Canonical Infinitesimal $\rho = \langle R_\varphi \rangle$ -/

/-- Support radius $R_\varphi = \sup\{\|x\| : x \in \mathrm{supp}\,\varphi\}$ on
$\mathcal{D}(\mathbb{R}^d)$ (`Example E: Canonical infinitesimal`), guarded with `0` so
$R_0 = 0$. -/
@[expose] noncomputable def supportRadius {d : ℕ} (φ : TestSpace d) : ℝ :=
  sSup (insert 0 ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) ''
    tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ)))

theorem supportRadius_def {d : ℕ} (φ : TestSpace d) :
    supportRadius φ = sSup (insert 0 ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) ''
      tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ))) := rfl

private lemma bddAbove_insert_norm_tsupport {d : ℕ} (φ : TestSpace d) :
    BddAbove (insert (0 : ℝ) ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) ''
      tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ))) :=
  (φ.hasCompactSupport.isCompact.image continuous_norm).bddAbove.insert 0

theorem supportRadius_nonneg {d : ℕ} (φ : TestSpace d) : 0 ≤ supportRadius φ :=
  le_csSup (bddAbove_insert_norm_tsupport φ) (Set.mem_insert 0 _)

theorem norm_le_supportRadius_of_mem_tsupport {d : ℕ} (φ : TestSpace d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ)) :
    ‖x‖ ≤ supportRadius φ :=
  le_csSup (bddAbove_insert_norm_tsupport φ) (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩)

@[simp] theorem supportRadius_zero (d : ℕ) : supportRadius (0 : TestSpace d) = 0 := by
  simp [supportRadius]

/-- For nonzero $\varphi \in \mathcal{D}(\mathbb{R}^d)$ ($d \ge 1$), $R_\varphi > 0$. -/
theorem supportRadius_pos_of_ne_zero {d : ℕ} [NeZero d] {φ : TestSpace d} (hφ : φ ≠ 0) :
    0 < supportRadius φ := by
  have hex : ∃ y : EuclideanSpace ℝ (Fin d), φ y ≠ 0 := by
    by_contra hall; push Not at hall; exact hφ (TestFunction.ext hall)
  obtain ⟨y, hy⟩ := hex
  by_cases hy0 : y = 0
  · subst hy0
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
      (isOpen_compl_singleton.preimage φ.continuous) 0 hy
    let z : EuclideanSpace ℝ (Fin d) := (r / 2) • EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
    have hz_norm : ‖z‖ = r / 2 := by simp [z, norm_smul, Real.norm_of_nonneg (half_pos hr_pos).le]
    have hz_mem : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := by
      rw [Metric.mem_ball, dist_zero_right, hz_norm]; exact half_lt_self hr_pos
    exact (half_pos hr_pos).trans_le (hz_norm ▸ norm_le_supportRadius_of_mem_tsupport φ
      (subset_tsupport _ (Function.mem_support.mpr (hr_sub hz_mem))))
  · exact (norm_pos_iff.mpr hy0).trans_le
      (norm_le_supportRadius_of_mem_tsupport φ (subset_tsupport _ (Function.mem_support.mpr hy)))

theorem supportRadius_pos_of_mem_basicSet {d n : ℕ} [NeZero d] (hn : 0 < n) {φ : TestSpace d}
    (hφ : φ ∈ basicSet d n) : 0 < supportRadius φ :=
  supportRadius_pos_of_ne_zero fun hzero ↦ by
    have hint := integral_eq_one_of_mem_basicSet hn hφ; rw [hzero] at hint; simp at hint

theorem supportRadius_le_inv_of_mem_basicSet {d n : ℕ} (hn : 0 < n) {φ : TestSpace d}
    (hφ : φ ∈ basicSet d n) : supportRadius φ ≤ (n : ℝ)⁻¹ := by
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro _ (rfl | ⟨x, hx, rfl⟩)
  · exact inv_nonneg.mpr (Nat.cast_nonneg n)
  · have hsub : tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)⁻¹ := by
      refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
      rw [Function.mem_support] at hy; rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      exact hy (eq_zero_of_mem_basicSet_of_inv_le_norm hn hφ hgt.le)
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub hx

theorem supportRadius_lt_inv_of_mem_basicSet_succ {d n : ℕ} (hn : 0 < n)
    {φ : TestSpace d} (hφ : φ ∈ basicSet d (n + 1)) : supportRadius φ < (n : ℝ)⁻¹ :=
  (supportRadius_le_inv_of_mem_basicSet (Nat.succ_pos n) hφ).trans_lt
    (by push_cast; exact inv_strictAnti₀ (Nat.cast_pos.mpr hn) (by linarith))

/-- The canonical infinitesimal $\rho = \langle R_\varphi \rangle \in {}^*\mathbb{R}$. -/
@[expose] noncomputable def canonicalInfinitesimal (d : ℕ) [NeZero d] : NonstdReal d :=
  ((fun φ : TestSpace d ↦ supportRadius φ) : NonstdReal d)

theorem canonicalInfinitesimal_def (d : ℕ) [NeZero d] :
    canonicalInfinitesimal d = ((fun φ : TestSpace d ↦ supportRadius φ) : NonstdReal d) := rfl

theorem canonicalInfinitesimal_pos (d : ℕ) [NeZero d] : 0 < canonicalInfinitesimal d := by
  rw [canonicalInfinitesimal_def, Filter.Germ.coe_pos]
  exact Filter.mem_of_superset (basicSet_mem_basicUltrafilter d 1)
    fun _ hφ ↦ supportRadius_pos_of_mem_basicSet zero_lt_one hφ

theorem canonicalInfinitesimal_lt_inv_nat (d : ℕ) [NeZero d] (n : ℕ) (hn : 0 < n) :
    canonicalInfinitesimal d < (n : NonstdReal d)⁻¹ := by
  have hconst : ((n : NonstdReal d)⁻¹) = ((fun _ : TestSpace d ↦ (n : ℝ)⁻¹) : NonstdReal d) := rfl
  rw [canonicalInfinitesimal_def, hconst, Filter.Germ.coe_lt]
  exact Filter.mem_of_superset (basicSet_mem_basicUltrafilter d (n + 1))
    fun _ hφ ↦ supportRadius_lt_inv_of_mem_basicSet_succ hn hφ

theorem canonicalInfinitesimal_mem_nonstdRealInfinitesimal (d : ℕ) [NeZero d] :
    canonicalInfinitesimal d ∈ nonstdRealInfinitesimal d := fun n hn ↦ by
  rw [abs_of_pos (canonicalInfinitesimal_pos d)]
  exact canonicalInfinitesimal_lt_inv_nat d n hn

theorem canonicalInfinitesimal_mem_nonstdInfinitesimal (d : ℕ) [NeZero d] :
    ofNonstdReal (canonicalInfinitesimal d) ∈ nonstdInfinitesimal d :=
  (ofNonstdReal_mem_nonstdInfinitesimal_iff).mpr
    (canonicalInfinitesimal_mem_nonstdRealInfinitesimal d)

/-- `(ii)` & `(iii)` of `Theorem T: Field Properties`: ${}^*\mathbb{R}$ is non-Archimedean. -/
theorem nonstdReal_not_archimedean (d : ℕ) [NeZero d] : ¬ Archimedean (NonstdReal d) := by
  intro harch
  obtain ⟨n, hn⟩ := harch.arch 1 (canonicalInfinitesimal_pos d)
  rw [nsmul_eq_mul] at hn
  rcases eq_or_ne n 0 with rfl | hn0
  · simp at hn; linarith
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have hn_real : (0 : NonstdReal d) < n := Nat.cast_pos.mpr hn_pos
    have hlt := mul_lt_mul_of_pos_left (canonicalInfinitesimal_lt_inv_nat d n hn_pos) hn_real
    rw [mul_inv_cancel₀ hn_real.ne'] at hlt
    exact (hn.trans_lt hlt).false

/-- `(ii)` of `Theorem T: Field Properties`: ${}^*\mathbb{C}$ contains a nonzero infinitesimal. -/
theorem nonstdComplex_exists_nonzero_infinitesimal (d : ℕ) [NeZero d] :
    ∃ z : NonstdComplex d, z ≠ 0 ∧ z ∈ nonstdInfinitesimal d :=
  ⟨ofNonstdReal (canonicalInfinitesimal d),
    fun h ↦ (canonicalInfinitesimal_pos d).ne'
      (ofNonstdReal_injective (h.trans (map_zero _).symm)),
    canonicalInfinitesimal_mem_nonstdInfinitesimal d⟩

/-! ## 5. Standard Part Mapping and Asymptotic Expansion -/

/-- Extended-real standard part mapping $\mathrm{st} : {}^*\mathbb{R} \to \mathbb{R} \cup
\{\pm\infty\}$ (`Definition D: standard part mapping`). -/
@[expose] noncomputable def nonstdRealStdPart {d : ℕ} [NeZero d] (x : NonstdReal d) : EReal :=
  @ite _ (x ∈ nonstdRealFinite d) (Classical.propDecidable _)
    ((ArchimedeanClass.stdPart x : ℝ) : EReal)
    (@ite _ (0 < x) (Classical.propDecidable _) ⊤ ⊥)

theorem nonstdRealStdPart_def {d : ℕ} [NeZero d] (x : NonstdReal d) :
    nonstdRealStdPart x =
      @ite _ (x ∈ nonstdRealFinite d) (Classical.propDecidable _)
        ((ArchimedeanClass.stdPart x : ℝ) : EReal)
        (@ite _ (0 < x) (Classical.propDecidable _) ⊤ ⊥) := rfl

/-- Complex standard part mapping $\mathrm{st}(x + y i) = \mathrm{st}(x) + \mathrm{st}(y) i$ on
$\mathcal{F}({}^*\mathbb{C})$ (`Definition D: standard part mapping`). -/
@[expose] noncomputable def nonstdComplexStdPart {d : ℕ} [NeZero d] (x : NonstdComplex d) : ℂ :=
  ⟨ArchimedeanClass.stdPart (nonstdRe x), ArchimedeanClass.stdPart (nonstdIm x)⟩

theorem nonstdComplexStdPart_def {d : ℕ} [NeZero d] (x : NonstdComplex d) :
    nonstdComplexStdPart x =
      ⟨ArchimedeanClass.stdPart (nonstdRe x), ArchimedeanClass.stdPart (nonstdIm x)⟩ := rfl
@[simp] theorem nonstdComplexStdPart_re {d : ℕ} [NeZero d] (x : NonstdComplex d) :
    (nonstdComplexStdPart x).re = ArchimedeanClass.stdPart (nonstdRe x) := rfl
@[simp] theorem nonstdComplexStdPart_im {d : ℕ} [NeZero d] (x : NonstdComplex d) :
    (nonstdComplexStdPart x).im = ArchimedeanClass.stdPart (nonstdIm x) := rfl

theorem nonstdRealStdPart_of_mem_finite {d : ℕ} [NeZero d] {x : NonstdReal d}
    (hx : x ∈ nonstdRealFinite d) :
    nonstdRealStdPart x = ((ArchimedeanClass.stdPart x : ℝ) : EReal) := by
  classical
  rw [nonstdRealStdPart_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

theorem stdPart_eq_sSup_lt {d : ℕ} [NeZero d] (x : NonstdReal d) :
    ArchimedeanClass.stdPart x = sSup {r : ℝ | ofReal (d := d) r < x} :=
  ArchimedeanClass.stdPart_eq_sSup (ofReal (d := d)) x

theorem nonstdRealStdPart_eq_sSup_of_mem_finite {d : ℕ} [NeZero d] {x : NonstdReal d}
    (hx : x ∈ nonstdRealFinite d) :
    nonstdRealStdPart x = ((sSup {r : ℝ | ofReal (d := d) r < x} : ℝ) : EReal) := by
  rw [nonstdRealStdPart_of_mem_finite hx, stdPart_eq_sSup_lt]

theorem nonstdRealStdPart_of_infinitelyLarge_pos {d : ℕ} [NeZero d] {x : NonstdReal d}
    (hx : x ∈ nonstdRealInfinitelyLarge d) (hpos : 0 < x) : nonstdRealStdPart x = ⊤ := by
  classical
  have hnf := (mem_nonstdRealInfinitelyLarge_iff_notMem_nonstdRealFinite).mp hx
  rw [nonstdRealStdPart_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnf,
    ite_eq_left_iff.mpr fun h ↦ absurd hpos h]

theorem nonstdRealStdPart_of_infinitelyLarge_neg {d : ℕ} [NeZero d] {x : NonstdReal d}
    (hx : x ∈ nonstdRealInfinitelyLarge d) (hneg : x < 0) : nonstdRealStdPart x = ⊥ := by
  classical
  have hnf := (mem_nonstdRealInfinitelyLarge_iff_notMem_nonstdRealFinite).mp hx
  rw [nonstdRealStdPart_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnf,
    ite_eq_right_iff.mpr fun h ↦ absurd h hneg.not_gt]

@[simp] theorem nonstdRealStdPart_ofReal {d : ℕ} [NeZero d] (r : ℝ) :
    nonstdRealStdPart (↑r : NonstdReal d) = (r : EReal) := by
  rw [← ofReal_apply, nonstdRealStdPart_of_mem_finite (ofReal_mem_nonstdRealFinite r),
    ArchimedeanClass.stdPart_map_real (ofReal (d := d)) r]

@[simp] theorem nonstdComplexStdPart_ofComplex {d : ℕ} [NeZero d] (c : ℂ) :
    nonstdComplexStdPart (↑c : NonstdComplex d) = c := by
  apply Complex.ext
  · rw [nonstdComplexStdPart_re, nonstdRe_ofComplex, ArchimedeanClass.stdPart_map_real]
  · rw [nonstdComplexStdPart_im, nonstdIm_ofComplex, ArchimedeanClass.stdPart_map_real]

@[simp] theorem nonstdComplexStdPart_ofNonstdReal {d : ℕ} [NeZero d] (x : NonstdReal d) :
    nonstdComplexStdPart (ofNonstdReal x) = (ArchimedeanClass.stdPart x : ℂ) := by
  apply Complex.ext <;> simp [nonstdComplexStdPart]

/-- Real case of `Theorem T: asymptotic expansion`: for $x \in \mathcal{F}({}^*\mathbb{R})$,
$x - \mathrm{st}(x) \in \mathcal{I}({}^*\mathbb{R})$. -/
theorem nonstdReal_sub_stdPart_mem_infinitesimal {d : ℕ} [NeZero d] {x : NonstdReal d}
    (hx : x ∈ nonstdRealFinite d) :
    x - ofReal (ArchimedeanClass.stdPart x) ∈ nonstdRealInfinitesimal d :=
  (mem_nonstdRealInfinitesimal_iff_archimedeanClass_pos).mpr <|
    ArchimedeanClass.mk_sub_stdPart_pos (ofReal (d := d))
      ((mem_nonstdRealFinite_iff_archimedeanClass_nonneg).mp hx)

/-- Real case of `Theorem T: asymptotic expansion`: every $x \in \mathcal{F}({}^*\mathbb{R})$ has
a unique $r \in \mathbb{R}$ with $x - r \in \mathcal{I}({}^*\mathbb{R})$, namely
$r = \mathrm{st}(x)$. -/
theorem nonstdReal_asymptotic_expansion {d : ℕ} [NeZero d] {x : NonstdReal d}
    (hx : x ∈ nonstdRealFinite d) :
    ∃! r : ℝ, x - ofReal r ∈ nonstdRealInfinitesimal d := by
  refine ⟨ArchimedeanClass.stdPart x, nonstdReal_sub_stdPart_mem_infinitesimal hx, fun r hr ↦ ?_⟩
  dsimp only at hr
  rw [mem_nonstdRealInfinitesimal_iff_archimedeanClass_pos,
    ArchimedeanClass.mk_sub_pos_iff (ofReal (d := d))
      ((mem_nonstdRealFinite_iff_archimedeanClass_nonneg).mp hx)] at hr
  exact hr.symm

/-- Explicit decomposition form of `Theorem T: asymptotic expansion` on
$\mathcal{F}({}^*\mathbb{R})$. -/
theorem nonstdReal_asymptotic_expansion_decomp {d : ℕ} [NeZero d] {x : NonstdReal d}
    (hx : x ∈ nonstdRealFinite d) :
    ∃ r : ℝ, ∃ dx : NonstdReal d,
      dx ∈ nonstdRealInfinitesimal d ∧ x = ofReal r + dx ∧ r = ArchimedeanClass.stdPart x ∧
      ∀ (s : ℝ) (dy : NonstdReal d),
        dy ∈ nonstdRealInfinitesimal d → x = ofReal s + dy → s = r ∧ dy = dx := by
  refine ⟨ArchimedeanClass.stdPart x, x - ofReal (ArchimedeanClass.stdPart x),
    nonstdReal_sub_stdPart_mem_infinitesimal hx, (add_sub_cancel _ _).symm, rfl,
    fun s dy hdy hxy ↦ ?_⟩
  have hs_sub : x - ofReal s = dy := (eq_sub_of_add_eq' hxy.symm).symm
  have hs_eq : s = ArchimedeanClass.stdPart x :=
    (nonstdReal_asymptotic_expansion hx).unique (hs_sub.symm ▸ hdy)
      (nonstdReal_sub_stdPart_mem_infinitesimal hx)
  exact ⟨hs_eq, by rw [← hs_sub, hs_eq]⟩

/-- Complex case of `Theorem T: asymptotic expansion`: for $x \in \mathcal{F}({}^*\mathbb{C})$,
$x - \mathrm{st}(x) \in \mathcal{I}({}^*\mathbb{C})$. -/
theorem nonstdComplex_sub_stdPart_mem_infinitesimal {d : ℕ} [NeZero d] {x : NonstdComplex d}
    (hx : x ∈ nonstdFinite d) :
    x - ofComplex (nonstdComplexStdPart x) ∈ nonstdInfinitesimal d := by
  obtain ⟨hre, him⟩ := (mem_nonstdFinite_iff_re_im).mp hx
  rw [mem_nonstdInfinitesimal_iff_re_im, nonstdRe_sub, nonstdIm_sub, ofComplex_apply,
    nonstdRe_ofComplex, nonstdIm_ofComplex, nonstdComplexStdPart_re, nonstdComplexStdPart_im]
  exact ⟨nonstdReal_sub_stdPart_mem_infinitesimal hre,
    nonstdReal_sub_stdPart_mem_infinitesimal him⟩

/-- `Theorem T: asymptotic expansion`: every $x \in \mathcal{F}({}^*\mathbb{C})$ has a unique
$r \in \mathbb{C}$ such that $x - r \in \mathcal{I}({}^*\mathbb{C})$, namely
$r = \mathrm{st}(x)$. -/
theorem nonstdComplex_asymptotic_expansion {d : ℕ} [NeZero d] {x : NonstdComplex d}
    (hx : x ∈ nonstdFinite d) :
    ∃! r : ℂ, x - ofComplex r ∈ nonstdInfinitesimal d := by
  obtain ⟨hre, him⟩ := (mem_nonstdFinite_iff_re_im).mp hx
  refine ⟨nonstdComplexStdPart x, nonstdComplex_sub_stdPart_mem_infinitesimal hx, fun r hr ↦ ?_⟩
  dsimp only at hr
  rw [mem_nonstdInfinitesimal_iff_re_im, nonstdRe_sub, nonstdIm_sub, ofComplex_apply,
    nonstdRe_ofComplex, nonstdIm_ofComplex] at hr
  exact Complex.ext
    ((nonstdReal_asymptotic_expansion hre).unique hr.1
      (nonstdReal_sub_stdPart_mem_infinitesimal hre))
    ((nonstdReal_asymptotic_expansion him).unique hr.2
      (nonstdReal_sub_stdPart_mem_infinitesimal him))

/-- Full decomposition form of `Theorem T: asymptotic expansion` (`main.tex:989-1005`): every
$x \in \mathcal{F}({}^*\mathbb{C})$ decomposes uniquely as $x = r + dx$ with $r \in \mathbb{C}$
and $dx \in \mathcal{I}({}^*\mathbb{C})$, and in fact $r = \mathrm{st}(x)$. -/
theorem nonstdComplex_asymptotic_expansion_decomp {d : ℕ} [NeZero d] {x : NonstdComplex d}
    (hx : x ∈ nonstdFinite d) :
    ∃ r : ℂ, ∃ dx : NonstdComplex d,
      dx ∈ nonstdInfinitesimal d ∧ x = ofComplex r + dx ∧ r = nonstdComplexStdPart x ∧
      ∀ (s : ℂ) (dy : NonstdComplex d),
        dy ∈ nonstdInfinitesimal d → x = ofComplex s + dy → s = r ∧ dy = dx := by
  refine ⟨nonstdComplexStdPart x, x - ofComplex (nonstdComplexStdPart x),
    nonstdComplex_sub_stdPart_mem_infinitesimal hx, (add_sub_cancel _ _).symm, rfl,
    fun s dy hdy hxy ↦ ?_⟩
  have hs_sub : x - ofComplex s = dy := (eq_sub_of_add_eq' hxy.symm).symm
  have hs_eq : s = nonstdComplexStdPart x :=
    (nonstdComplex_asymptotic_expansion hx).unique (hs_sub.symm ▸ hdy)
      (nonstdComplex_sub_stdPart_mem_infinitesimal hx)
  exact ⟨hs_eq, by rw [← hs_sub, hs_eq]⟩

end Papers.arxiv_0809_4322
