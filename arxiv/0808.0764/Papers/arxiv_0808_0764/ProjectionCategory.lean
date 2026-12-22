module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Morrison, Emily Peters, Noah Snyder,
   "Skein theory for the D_{2n} planar algebras", arXiv:0808.0764 (v4),
   https://arxiv.org/abs/0808.0764. Original paper copyright (c) 2008 the authors, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0808_0764.Consistency
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Section 4.1 (Part 1): Projection Category `C_P`, Matrix Category `Mat(C_P)`, and Normal Forms

This module formalizes the general categorical infrastructure of Section 4.1 (`sec:category`) of
Morrison, Peters, and Snyder, *Skein theory for the $D_{2n}$ planar algebras*
(`arXiv:0808.0764v4`):

* **Definition 4.1**: `ProjObj P`, `ProjHom π₁ π₂`, `ProjObj.tensor`, `ProjObj.unit`, `ProjObj.X`,
  `ProjObj.dual`, Frobenius reciprocity (`ProjHom.tensorRightEquiv`), and `ProjHom.dualEquiv`.
* **Definition 4.2**: The matrix category `MatObj P`, `MatHom A B`, `MatIso A B`, direct sums
  (`MatIso.append`), right whiskering (`MatIso.whiskerRight`), and singleton lift (`MatIso.ofProj`).
* **Lemma 4.3**: `matIsoAddOrth` (orthogonal projections satisfy `π₁ ⊕ π₂ ≅ π₁ + π₂` in `Mat(C_P)`).
* **Definitions 4.4 to 4.6**: `IsMinimalProj`, `IsSemisimplePA`, and `principalGraphMult`.
* **Structural planar-algebra lemmas**: `comp_atPos_jwPA_of_cap_eq_zero`,
  `atPos_jwPA_comp_of_cup_eq_zero`, `rightMate_jwPA`, `comp_tlNormal_sandwich`, and
  `comp_tlNormal_twoBlocks`.

## Design note

`ProjObj`/`ProjHom` and `MatObj`/`MatHom` are hand-rolled analogues of Mathlib's idempotent
completion `CategoryTheory.Idempotents.Karoubi` and additive envelope `CategoryTheory.Mat_`.
They cannot be reused directly, because `UnshadedPlanarAlgebra` is not presented as a Mathlib
`Category`. This is design debt: the long-term fix is a `Category` (indeed a pivotal monoidal
category) instance on the objects `ℕ` of a planar algebra, after which `Karoubi` and `Mat_`
apply and this file can shrink to the lemmas specific to the paper.
-/

public section

namespace Papers.arxiv_0808_0764

open UnshadedPlanarAlgebra

/-! ### Part 1: Projection Category `C_P` (Definition 4.1) -/

/-- **Definition 4.1**: An object of the projection category `C_P` of an unshaded planar algebra
`P`:
a strand count `m` together with an idempotent `proj ∈ P.Hom m m`. -/
structure ProjObj (P : UnshadedPlanarAlgebra) where
  /-- Number of strands (the projection lives in `P.Hom strands strands`). -/
  strands : ℕ
  /-- The idempotent endomorphism `π ∈ P.Hom strands strands`. -/
  proj : P.Hom strands strands
  /-- Idempotence `π ∘ π = π`. -/
  idem : P.comp proj proj = proj

namespace ProjObj

variable {P : UnshadedPlanarAlgebra}

/-- Trivial (empty) projection `id 0 ∈ P.Hom 0 0`. -/
@[expose] def unit (P : UnshadedPlanarAlgebra) : ProjObj P :=
  ⟨0, P.id 0, P.id_comp _⟩

/-- Generating single-strand projection `X = id 1 ∈ P.Hom 1 1`. -/
@[expose] def X (P : UnshadedPlanarAlgebra) : ProjObj P :=
  ⟨1, P.id 1, P.id_comp _⟩

/-- The `m`-strand identity projection `id m ∈ P.Hom m m`. -/
@[expose] def idProj (P : UnshadedPlanarAlgebra) (m : ℕ) : ProjObj P :=
  ⟨m, P.id m, P.id_comp _⟩

/-- Tensor product `π₁ ⊗ π₂` of two projections (horizontal juxtaposition). -/
@[expose] def tensor (π₁ π₂ : ProjObj P) : ProjObj P where
  strands := π₁.strands + π₂.strands
  proj := P.tensor π₁.proj π₂.proj
  idem := by rw [P.tensor_comp, π₁.idem, π₂.idem]

/-- Dual `π̄` of a projection `π` (180-degree rotation `rightMate π`). -/
@[expose] def dual (π : ProjObj P) : ProjObj P where
  strands := π.strands
  proj := P.rightMate π.proj
  idem := by rw [← P.rightMate_comp, π.idem]

/-- Sum of two orthogonal projections on the same number of strands. -/
@[expose] def addOrth {m : ℕ} (p₁ p₂ : P.Hom m m) (h₁ : P.comp p₁ p₁ = p₁) (h₂ : P.comp p₂ p₂ = p₂)
    (h12 : P.comp p₁ p₂ = 0) (h21 : P.comp p₂ p₁ = 0) : ProjObj P where
  strands := m
  proj := p₁ + p₂
  idem := by
    rw [P.comp_add_left, P.comp_add_right, P.comp_add_right, h₁, h₂, h12, h21, add_zero, zero_add]

end ProjObj

/-- **Definition 4.1**: Morphism space `Hom(π₁, π₂)` in `C_P`: the `ℂ`-submodule of
`P.Hom π₁.strands π₂.strands` consisting of diagrams absorbed by `π₁` on bottom and `π₂` on top. -/
def ProjHom {P : UnshadedPlanarAlgebra} (π₁ π₂ : ProjObj P) :
    Submodule ℂ (P.Hom π₁.strands π₂.strands) where
  carrier := { f | P.comp π₁.proj f = f ∧ P.comp f π₂.proj = f }
  add_mem' := by
    rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    exact ⟨by rw [P.comp_add_right, hf1, hg1], by rw [P.comp_add_left, hf2, hg2]⟩
  zero_mem' := ⟨P.comp_zero_right _, P.comp_zero_left _⟩
  smul_mem' := by
    rintro c f ⟨hf1, hf2⟩
    exact ⟨by rw [P.comp_smul_right, hf1], by rw [P.comp_smul_left, hf2]⟩

namespace ProjHom

variable {P : UnshadedPlanarAlgebra}

lemma mem_iff {π₁ π₂ : ProjObj P} {f : P.Hom π₁.strands π₂.strands} :
    f ∈ ProjHom π₁ π₂ ↔ P.comp π₁.proj f = f ∧ P.comp f π₂.proj = f := by rfl

lemma ext {π₁ π₂ : ProjObj P} {f g : ProjHom π₁ π₂} (h : f.val = g.val) : f = g :=
  Subtype.ext h

/-- Identity morphism `π : π → π` in `C_P`. -/
def id (π : ProjObj P) : ProjHom π π :=
  ⟨π.proj, π.idem, π.idem⟩

@[simp] lemma id_val (π : ProjObj P) : (id π).val = π.proj := by rfl

/-- Composition in `C_P` (vertical stacking). -/
def comp {π₁ π₂ π₃ : ProjObj P} (f : ProjHom π₁ π₂) (g : ProjHom π₂ π₃) : ProjHom π₁ π₃ :=
  ⟨P.comp f.val g.val,
    by rw [← P.comp_assoc, f.property.left],
    by rw [P.comp_assoc, g.property.right]⟩

@[simp] lemma comp_val {π₁ π₂ π₃ : ProjObj P} (f : ProjHom π₁ π₂) (g : ProjHom π₂ π₃) :
    (comp f g).val = P.comp f.val g.val := by rfl

/-- Tensor product of morphisms in `C_P`. -/
def tensor {π₁ π₂ σ₁ σ₂ : ProjObj P} (f : ProjHom π₁ σ₁) (g : ProjHom π₂ σ₂) :
    ProjHom (π₁.tensor π₂) (σ₁.tensor σ₂) :=
  ⟨P.tensor f.val g.val,
    by change P.comp (P.tensor π₁.proj π₂.proj) (P.tensor f.val g.val) = _
       rw [P.tensor_comp, f.property.left, g.property.left],
    by change P.comp (P.tensor f.val g.val) (P.tensor σ₁.proj σ₂.proj) = _
       rw [P.tensor_comp, f.property.right, g.property.right]⟩

@[simp] lemma tensor_val {π₁ π₂ σ₁ σ₂ : ProjObj P} (f : ProjHom π₁ σ₁) (g : ProjHom π₂ σ₂) :
    (tensor f g).val = P.tensor f.val g.val := by rfl

/-- Transport a `ProjHom` across equalities of endpoints. -/
def eqCast {π₁ π₂ π₁' π₂' : ProjObj P} (h₁ : π₁ = π₁') (h₂ : π₂ = π₂') (f : ProjHom π₁ π₂) :
    ProjHom π₁' π₂' :=
  h₁ ▸ h₂ ▸ f

@[simp] lemma eqCast_rfl {π₁ π₂ : ProjObj P} (f : ProjHom π₁ π₂) : eqCast rfl rfl f = f := by rfl

@[simp] lemma eqCast_zero {π₁ π₂ π₁' π₂' : ProjObj P} (h₁ : π₁ = π₁') (h₂ : π₂ = π₂') :
    eqCast h₁ h₂ (0 : ProjHom π₁ π₂) = 0 := by subst h₁; subst h₂; rfl

@[simp] lemma eqCast_id {π π' : ProjObj P} (h : π = π') :
    eqCast h h (id π) = id π' := by subst h; rfl

lemma eqCast_eqCast {π₁ π₂ π₁' π₂' π₁'' π₂'' : ProjObj P}
    (h₁ : π₁ = π₁') (h₂ : π₂ = π₂') (h₁' : π₁' = π₁'') (h₂' : π₂' = π₂'')
    (f : ProjHom π₁ π₂) :
    eqCast h₁' h₂' (eqCast h₁ h₂ f) = eqCast (h₁.trans h₁') (h₂.trans h₂') f := by
  subst h₁; subst h₂; subst h₁'; subst h₂'; rfl

lemma eqCast_comp {π₁ π₂ π₃ π₁' π₂' π₃' : ProjObj P}
    (h₁ : π₁ = π₁') (h₂ : π₂ = π₂') (h₃ : π₃ = π₃')
    (f : ProjHom π₁ π₂) (g : ProjHom π₂ π₃) :
    comp (eqCast h₁ h₂ f) (eqCast h₂ h₃ g) = eqCast h₁ h₃ (comp f g) := by
  subst h₁; subst h₂; subst h₃; rfl

lemma eqCast_sum {ι : Type*} {π₁ π₂ π₁' π₂' : ProjObj P}
    (h₁ : π₁ = π₁') (h₂ : π₂ = π₂') (s : Finset ι) (f : ι → ProjHom π₁ π₂) :
    eqCast h₁ h₂ (∑ i ∈ s, f i) = ∑ i ∈ s, eqCast h₁ h₂ (f i) := by
  subst h₁; subst h₂; rfl

/-- Project any `f : P.Hom π₁.strands π₂.strands` into `ProjHom π₁ π₂` via `π₁ ∘ f ∘ π₂`. -/
def projOf (π₁ π₂ : ProjObj P) (f : P.Hom π₁.strands π₂.strands) : ProjHom π₁ π₂ :=
  ⟨P.comp π₁.proj (P.comp f π₂.proj),
    by rw [← P.comp_assoc, π₁.idem],
    by rw [P.comp_assoc, P.comp_assoc, π₂.idem]⟩

@[simp] lemma id_comp {π₁ π₂ : ProjObj P} (f : ProjHom π₁ π₂) : comp (id π₁) f = f :=
  ext f.property.left

@[simp] lemma comp_id {π₁ π₂ : ProjObj P} (f : ProjHom π₁ π₂) : comp f (id π₂) = f :=
  ext f.property.right

lemma comp_assoc {π₁ π₂ π₃ π₄ : ProjObj P}
    (f : ProjHom π₁ π₂) (g : ProjHom π₂ π₃) (h : ProjHom π₃ π₄) :
    comp (comp f g) h = comp f (comp g h) :=
  ext (P.comp_assoc _ _ _)

@[simp] lemma comp_zero_left {π₁ π₂ π₃ : ProjObj P} (g : ProjHom π₂ π₃) :
    comp (0 : ProjHom π₁ π₂) g = 0 :=
  ext (P.comp_zero_left _)

@[simp] lemma comp_zero_right {π₁ π₂ π₃ : ProjObj P} (f : ProjHom π₁ π₂) :
    comp f (0 : ProjHom π₂ π₃) = 0 :=
  ext (P.comp_zero_right _)

lemma comp_add_left {π₁ π₂ π₃ : ProjObj P} (f₁ f₂ : ProjHom π₁ π₂) (g : ProjHom π₂ π₃) :
    comp (f₁ + f₂) g = comp f₁ g + comp f₂ g :=
  ext (P.comp_add_left _ _ _)

lemma comp_add_right {π₁ π₂ π₃ : ProjObj P} (f : ProjHom π₁ π₂) (g₁ g₂ : ProjHom π₂ π₃) :
    comp f (g₁ + g₂) = comp f g₁ + comp f g₂ :=
  ext (P.comp_add_right _ _ _)

lemma comp_smul_left {π₁ π₂ π₃ : ProjObj P} (c : ℂ) (f : ProjHom π₁ π₂) (g : ProjHom π₂ π₃) :
    comp (c • f) g = c • comp f g :=
  ext (P.comp_smul_left _ _ _)

lemma comp_smul_right {π₁ π₂ π₃ : ProjObj P} (f : ProjHom π₁ π₂) (c : ℂ) (g : ProjHom π₂ π₃) :
    comp f (c • g) = c • comp f g :=
  ext (P.comp_smul_right _ _ _)

lemma comp_sum_left {ι : Type*} {π₁ π₂ π₃ : ProjObj P} (s : Finset ι)
    (f : ι → ProjHom π₁ π₂) (g : ProjHom π₂ π₃) :
    comp (∑ i ∈ s, f i) g = ∑ i ∈ s, comp (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, comp_add_left, ih]

lemma comp_sum_right {ι : Type*} {π₁ π₂ π₃ : ProjObj P} (f : ProjHom π₁ π₂) (s : Finset ι)
    (g : ι → ProjHom π₂ π₃) :
    comp f (∑ i ∈ s, g i) = ∑ i ∈ s, comp f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, comp_add_right, ih]

lemma tensor_comp {π₁ π₂ σ₁ σ₂ τ₁ τ₂ : ProjObj P}
    (f₁ : ProjHom π₁ σ₁) (f₂ : ProjHom π₂ σ₂) (g₁ : ProjHom σ₁ τ₁) (g₂ : ProjHom σ₂ τ₂) :
    comp (tensor f₁ f₂) (tensor g₁ g₂) = tensor (comp f₁ g₁) (comp f₂ g₂) :=
  ext (P.tensor_comp _ _ _ _)

lemma tensor_id (π₁ π₂ : ProjObj P) :
    tensor (id π₁) (id π₂) = id (π₁.tensor π₂) :=
  ext rfl

lemma tensor_zero_left {π₁ π₂ σ₁ σ₂ : ProjObj P} (g : ProjHom π₂ σ₂) :
    tensor (0 : ProjHom π₁ σ₁) g = 0 :=
  ext (P.tensor_zero_left _)

lemma tensor_add_left {π₁ π₂ σ₁ σ₂ : ProjObj P} (f₁ f₂ : ProjHom π₁ σ₁) (g : ProjHom π₂ σ₂) :
    tensor (f₁ + f₂) g = tensor f₁ g + tensor f₂ g :=
  ext (P.tensor_add_left _ _ _)

lemma tensor_sum_left {ι : Type*} {π₁ π₂ σ₁ σ₂ : ProjObj P} (s : Finset ι)
    (f : ι → ProjHom π₁ σ₁) (g : ProjHom π₂ σ₂) :
    tensor (∑ i ∈ s, f i) g = ∑ i ∈ s, tensor (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensor_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, tensor_add_left, ih]

private lemma tensor_eq_comp_atPos_swap {a₁ b₁ a₂ b₂ : ℕ} (f : P.Hom a₁ b₁) (g : P.Hom a₂ b₂) :
    P.tensor f g =
      P.comp (P.atPos a₁ g 0 (by omega) (by omega : a₁ + b₂ + 0 = a₁ + b₂))
        (P.atPos 0 f b₂ (by omega) (by omega)) := by
  rw [P.tensor_eq_comp_atPos]
  have h := P.atPos_comm 0 f 0 g 0
    (by omega : 0 + a₁ + (0 + a₂ + 0) = a₁ + a₂)
    (by omega : 0 + b₁ + (0 + a₂ + 0) = b₁ + a₂)
    (by omega : 0 + a₁ + 0 + b₂ + 0 = a₁ + b₂)
    (by omega : 0 + b₁ + 0 + b₂ + 0 = b₁ + b₂)
  rw [P.atPos_congr_lr rfl (by omega : 0 + a₂ + 0 = a₂),
    P.atPos_congr_lr (by omega : 0 + b₁ + 0 = b₁) rfl,
    P.atPos_congr_lr (by omega : 0 + a₁ + 0 = a₁) rfl,
    P.atPos_congr_lr rfl (by omega : 0 + b₂ + 0 = b₂)] at h
  exact h

private def projCat_tensorRightToRaw {a b c : ℕ} (fv : P.Hom (a + b) c) : P.Hom a (c + b) :=
  P.comp (P.atPos a (P.nestedCup b) 0 (by omega)
      (by omega : a + (b + b) + 0 = (a + b) + b))
    (P.atPos 0 fv b (by omega) (by omega))

private def projCat_tensorRightInvRaw {a b c : ℕ} (gv : P.Hom a (c + b)) : P.Hom (a + b) c :=
  P.comp (P.atPos 0 gv b (by omega)
      (by omega : 0 + (c + b) + b = c + (b + b)))
    (P.atPos c (P.nestedCap b) 0 (by omega) (by omega))

private lemma projCat_tensorRightToRaw_left {a b c : ℕ}
    {p₁ : P.Hom a a} (hp₁ : P.comp p₁ p₁ = p₁) {p₂ : P.Hom b b}
    {fv : P.Hom (a + b) c} (hf : P.comp (P.tensor p₁ p₂) fv = fv) :
    P.comp p₁ (projCat_tensorRightToRaw fv) = projCat_tensorRightToRaw fv := by
  dsimp only [projCat_tensorRightToRaw]
  have hcomm := P.atPos_comm 0 p₁ 0 (P.nestedCup b) 0
    (by omega : 0 + a + (0 + 0 + 0) = a)
    (by omega : 0 + a + (0 + 0 + 0) = a)
    (by omega : 0 + a + 0 + (b + b) + 0 = (a + b) + b)
    (by omega : 0 + a + 0 + (b + b) + 0 = (a + b) + b)
  rw [P.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0),
    P.atPos_congr_lr (by omega : 0 + a + 0 = a) rfl,
    P.atPos_congr_lr rfl (by omega : 0 + (b + b) + 0 = b + b),
    P.atPos_zero_zero] at hcomm
  have hπ1 : P.comp (P.atPos 0 p₁ (b + b)
        (by omega : 0 + a + (b + b) = (a + b) + b)
        (by omega : 0 + a + (b + b) = (a + b) + b))
      (P.atPos 0 fv b (by omega : 0 + (a + b) + b = (a + b) + b)
        (by omega : 0 + c + b = c + b)) =
      P.atPos 0 (P.comp (P.atPos 0 p₁ b (by omega : 0 + a + b = a + b)
          (by omega : 0 + a + b = a + b)) fv)
        b (by omega : 0 + (a + b) + b = (a + b) + b)
        (by omega : 0 + c + b = c + b) := by
    have hcomp := P.atPos_comp 0
      (P.atPos 0 p₁ b (by omega : 0 + a + b = a + b) (by omega : 0 + a + b = a + b)) fv b
      (by omega : 0 + (a + b) + b = (a + b) + b)
      (by omega : 0 + (a + b) + b = (a + b) + b)
      (by omega : 0 + c + b = c + b)
    rw [P.atPos_atPos,
      P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : b + b = b + b)] at hcomp
    exact hcomp
  have habs : P.comp (P.atPos 0 p₁ b (by omega : 0 + a + b = a + b)
      (by omega : 0 + a + b = a + b)) fv = fv := by
    rw [← hf, ← P.comp_assoc, P.tensor_eq_comp_atPos, ← P.comp_assoc, P.atPos_comp, hp₁]
  rw [← P.comp_assoc, hcomm, P.comp_assoc, hπ1, habs]

private lemma projCat_tensorRightToRaw_right {a b c : ℕ}
    {p₁ : P.Hom a a} {p₂ : P.Hom b b} (hp₂ : P.comp p₂ p₂ = p₂) {p₃ : P.Hom c c}
    {fv : P.Hom (a + b) c} (hf1 : P.comp (P.tensor p₁ p₂) fv = fv) (hf2 : P.comp fv p₃ = fv) :
    P.comp (projCat_tensorRightToRaw fv) (P.tensor p₃ (P.rightMate p₂)) =
      projCat_tensorRightToRaw fv := by
  dsimp only [projCat_tensorRightToRaw]
  rw [P.tensor_eq_comp_atPos, ← P.comp_assoc, P.comp_assoc (P.atPos a _ 0 _ _),
    P.atPos_comp, hf2]
  have hslide := congrArg (fun v : P.Hom 0 (b + b) ↦ P.atPos a v 0
      (by omega : a + 0 + 0 = a)
      (by omega : a + (b + b) + 0 = (a + b) + b))
    (P.rightMate_slide_cup_right p₂)
  rw [← P.atPos_comp a (P.nestedCup b)
        (P.atPos b (P.rightMate p₂) 0 (by omega) (by omega)) 0
        (by omega) (by omega : a + (b + b) + 0 = (a + b) + b) (by omega),
      ← P.atPos_comp a (P.nestedCup b)
        (P.atPos 0 p₂ b (by omega) (by omega)) 0
        (by omega) (by omega : a + (b + b) + 0 = (a + b) + b) (by omega),
      P.atPos_atPos, P.atPos_atPos,
      P.atPos_congr_lr (by omega : a + b = a + b) (by omega : 0 + 0 = 0),
      P.atPos_congr_lr (by omega : a + 0 = a) (by omega : b + 0 = b)] at hslide
  have hcomm2 := P.atPos_comm 0 fv 0 (P.rightMate p₂) 0
    (by omega : 0 + (a + b) + (0 + b + 0) = (a + b) + b)
    (by omega : 0 + c + (0 + b + 0) = c + b)
    (by omega : 0 + (a + b) + 0 + b + 0 = (a + b) + b)
    (by omega : 0 + c + 0 + b + 0 = c + b)
  rw [P.atPos_congr_lr rfl (by omega : 0 + b + 0 = b),
    P.atPos_congr_lr (by omega : 0 + c + 0 = c) rfl,
    P.atPos_congr_lr (by omega : 0 + (a + b) + 0 = a + b) rfl] at hcomm2
  have hπ2 : P.comp (P.atPos a p₂ b
        (by omega : a + b + b = (a + b) + b)
        (by omega : a + b + b = (a + b) + b))
      (P.atPos 0 fv b (by omega : 0 + (a + b) + b = (a + b) + b)
        (by omega : 0 + c + b = c + b)) =
      P.atPos 0 (P.comp (P.atPos a p₂ 0 (by omega : a + b + 0 = a + b)
          (by omega : a + b + 0 = a + b)) fv)
        b (by omega : 0 + (a + b) + b = (a + b) + b)
        (by omega : 0 + c + b = c + b) := by
    have hcomp := P.atPos_comp 0
      (P.atPos a p₂ 0 (by omega : a + b + 0 = a + b) (by omega : a + b + 0 = a + b)) fv b
      (by omega : 0 + (a + b) + b = (a + b) + b)
      (by omega : 0 + (a + b) + b = (a + b) + b)
      (by omega : 0 + c + b = c + b)
    rw [P.atPos_atPos,
      P.atPos_congr_lr (by omega : 0 + a = a) (by omega : 0 + b = b)] at hcomp
    exact hcomp
  have habs2 : P.comp (P.atPos a p₂ 0 (by omega : a + b + 0 = a + b)
      (by omega : a + b + 0 = a + b)) fv = fv := by
    rw [← hf1, ← P.comp_assoc, tensor_eq_comp_atPos_swap, ← P.comp_assoc, P.atPos_comp, hp₂]
  rw [P.comp_assoc, hcomm2, ← P.comp_assoc, hslide, P.comp_assoc, hπ2, habs2]

private lemma projCat_tensorRightInvRaw_left {a b c : ℕ}
    {p₁ : P.Hom a a} {p₂ : P.Hom b b} (hp₂ : P.comp p₂ p₂ = p₂) {p₃ : P.Hom c c}
    {gv : P.Hom a (c + b)} (hg1 : P.comp p₁ gv = gv)
    (hg2 : P.comp gv (P.tensor p₃ (P.rightMate p₂)) = gv) :
    P.comp (P.tensor p₁ p₂) (projCat_tensorRightInvRaw gv) = projCat_tensorRightInvRaw gv := by
  dsimp only [projCat_tensorRightInvRaw]
  rw [P.tensor_eq_comp_atPos, P.comp_assoc, ← P.comp_assoc (P.atPos 0 p₁ b _ _)]
  have h1 : P.comp (P.atPos 0 p₁ b (by omega : 0 + a + b = a + b)
        (by omega : 0 + a + b = a + b))
      (P.atPos 0 gv b (by omega : 0 + a + b = a + b)
        (by omega : 0 + (c + b) + b = c + (b + b))) =
      P.atPos 0 gv b (by omega : 0 + a + b = a + b)
        (by omega : 0 + (c + b) + b = c + (b + b)) := by
    rw [P.atPos_comp, hg1]
  have hcomm := P.atPos_comm 0 gv 0 p₂ 0
    (by omega : 0 + a + (0 + b + 0) = a + b)
    (by omega : 0 + (c + b) + (0 + b + 0) = c + (b + b))
    (by omega : 0 + a + 0 + b + 0 = a + b)
    (by omega : 0 + (c + b) + 0 + b + 0 = c + (b + b))
  rw [P.atPos_congr_lr rfl (by omega : 0 + b + 0 = b),
    P.atPos_congr_lr (by omega : 0 + a + 0 = a) rfl,
    P.atPos_congr_lr (by omega : 0 + (c + b) + 0 = c + b) rfl] at hcomm
  have hslide := congrArg (fun v : P.Hom (b + b) 0 ↦ P.atPos c v 0
      (by omega : c + (b + b) + 0 = c + (b + b))
      (by omega : c + 0 + 0 = c))
    (P.rightMate_slide_cap_right (P.rightMate p₂))
  rw [P.rightMate_rightMate,
      ← P.atPos_comp c (P.atPos b p₂ 0 (by omega) (by omega)) (P.nestedCap b) 0
        (by omega) (by omega : c + (b + b) + 0 = c + (b + b)) (by omega),
      ← P.atPos_comp c (P.atPos 0 (P.rightMate p₂) b (by omega) (by omega))
        (P.nestedCap b) 0 (by omega) (by omega : c + (b + b) + 0 = c + (b + b)) (by omega),
      P.atPos_atPos, P.atPos_atPos,
      P.atPos_congr_lr (by omega : c + b = c + b) (by omega : 0 + 0 = 0),
      P.atPos_congr_lr (by omega : c + 0 = c) (by omega : b + 0 = b)] at hslide
  have hπ2 : P.comp (P.atPos 0 gv b (by omega : 0 + a + b = a + b)
        (by omega : 0 + (c + b) + b = c + (b + b)))
      (P.atPos c (P.rightMate p₂) b (by omega : c + b + b = c + (b + b))
        (by omega : c + b + b = c + (b + b))) =
      P.atPos 0 (P.comp gv (P.atPos c (P.rightMate p₂) 0 (by omega : c + b + 0 = c + b)
        (by omega : c + b + 0 = c + b))) b (by omega : 0 + a + b = a + b)
        (by omega : 0 + (c + b) + b = c + (b + b)) := by
    have hcomp := P.atPos_comp 0 gv
      (P.atPos c (P.rightMate p₂) 0 (by omega : c + b + 0 = c + b)
        (by omega : c + b + 0 = c + b)) b
      (by omega : 0 + a + b = a + b)
      (by omega : 0 + (c + b) + b = c + (b + b))
      (by omega : 0 + (c + b) + b = c + (b + b))
    rw [P.atPos_atPos,
      P.atPos_congr_lr (by omega : 0 + c = c) (by omega : 0 + b = b)] at hcomp
    exact hcomp
  have habs2 : P.comp gv (P.atPos c (P.rightMate p₂) 0 (by omega : c + b + 0 = c + b)
      (by omega : c + b + 0 = c + b)) = gv := by
    rw [← hg2, P.comp_assoc, P.tensor_eq_comp_atPos, P.comp_assoc, P.atPos_comp,
      ← P.rightMate_comp, hp₂]
  rw [P.comp_assoc (P.atPos 0 p₁ b _ _), ← P.comp_assoc (P.atPos a p₂ 0 _ _), hcomm.symm,
    P.comp_assoc, hslide, ← P.comp_assoc, h1, ← P.comp_assoc, hπ2, habs2]

private lemma projCat_tensorRightInvRaw_right {a b c : ℕ}
    {p₂ : P.Hom b b} {p₃ : P.Hom c c} (hp₃ : P.comp p₃ p₃ = p₃)
    {gv : P.Hom a (c + b)} (hg2 : P.comp gv (P.tensor p₃ (P.rightMate p₂)) = gv) :
    P.comp (projCat_tensorRightInvRaw gv) p₃ = projCat_tensorRightInvRaw gv := by
  dsimp only [projCat_tensorRightInvRaw]
  have hcomm := P.atPos_comm 0 p₃ 0 (P.nestedCap b) 0
    (by omega : 0 + c + (0 + (b + b) + 0) = c + (b + b))
    (by omega : 0 + c + (0 + (b + b) + 0) = c + (b + b))
    (by omega : 0 + c + 0 + 0 + 0 = c)
    (by omega : 0 + c + 0 + 0 + 0 = c)
  rw [P.atPos_congr_lr rfl (by omega : 0 + (b + b) + 0 = b + b),
    P.atPos_congr_lr (by omega : 0 + c + 0 = c) rfl,
    P.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0), P.atPos_zero_zero] at hcomm
  have hπ3 : P.comp (P.atPos 0 gv b (by omega : 0 + a + b = a + b)
        (by omega : 0 + (c + b) + b = c + (b + b)))
      (P.atPos 0 p₃ (b + b) (by omega : 0 + c + (b + b) = c + (b + b))
        (by omega : 0 + c + (b + b) = c + (b + b))) =
      P.atPos 0 (P.comp gv (P.atPos 0 p₃ b (by omega : 0 + c + b = c + b)
          (by omega : 0 + c + b = c + b)))
        b (by omega : 0 + a + b = a + b)
        (by omega : 0 + (c + b) + b = c + (b + b)) := by
    have hcomp := P.atPos_comp 0 gv
      (P.atPos 0 p₃ b (by omega : 0 + c + b = c + b) (by omega : 0 + c + b = c + b)) b
      (by omega : 0 + a + b = a + b)
      (by omega : 0 + (c + b) + b = c + (b + b))
      (by omega : 0 + (c + b) + b = c + (b + b))
    rw [P.atPos_atPos,
      P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : b + b = b + b)] at hcomp
    exact hcomp
  have habs3 : P.comp gv (P.atPos 0 p₃ b (by omega : 0 + c + b = c + b)
      (by omega : 0 + c + b = c + b)) = gv := by
    rw [← hg2, P.comp_assoc, tensor_eq_comp_atPos_swap, P.comp_assoc, P.atPos_comp, hp₃]
  rw [P.comp_assoc, hcomm.symm, ← P.comp_assoc, hπ3, habs3]

private lemma projCat_tensorRightRaw_left_inv {a b c : ℕ} (fv : P.Hom (a + b) c) :
    projCat_tensorRightInvRaw (projCat_tensorRightToRaw fv) = fv := by
  dsimp only [projCat_tensorRightInvRaw, projCat_tensorRightToRaw]
  rw [← P.atPos_comp 0 (P.atPos a (P.nestedCup b) 0 (by omega)
        (by omega : a + (b + b) + 0 = (a + b) + b))
      (P.atPos 0 fv b (by omega : 0 + (a + b) + b = (a + b) + b) (by omega)) b
      (by omega : 0 + a + b = a + b)
      (by omega : 0 + ((a + b) + b) + b = (a + b) + (b + b))
      (by omega : 0 + (c + b) + b = c + (b + b)),
    P.atPos_atPos, P.atPos_atPos,
    P.atPos_congr_lr (by omega : 0 + a = a) (by omega : 0 + b = b),
    P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : b + b = b + b),
    P.comp_assoc]
  have hcomm := P.atPos_comm 0 fv 0 (P.nestedCap b) 0
    (by omega : 0 + (a + b) + (0 + (b + b) + 0) = (a + b) + (b + b))
    (by omega : 0 + c + (0 + (b + b) + 0) = c + (b + b))
    (by omega : 0 + (a + b) + 0 + 0 + 0 = a + b)
    (by omega : 0 + c + 0 + 0 + 0 = c)
  rw [P.atPos_congr_lr rfl (by omega : 0 + (b + b) + 0 = b + b),
    P.atPos_congr_lr (by omega : 0 + c + 0 = c) rfl,
    P.atPos_congr_lr (by omega : 0 + (a + b) + 0 = a + b) rfl,
    P.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0), P.atPos_zero_zero] at hcomm
  have hzig := congrArg (fun v : P.Hom b b ↦ P.atPos a v 0 (by omega : a + b + 0 = a + b)
      (by omega : a + b + 0 = a + b))
    (P.nested_zig_left b)
  rw [← P.atPos_comp a _ _ 0
        (by omega : a + b + 0 = a + b)
        (by omega : a + (b + (b + b)) + 0 = (a + b) + (b + b))
        (by omega : a + b + 0 = a + b),
      P.atPos_atPos, P.atPos_atPos, P.atPos_id,
      P.atPos_congr_lr (by omega : a + 0 = a) (by omega : b + 0 = b),
      P.atPos_congr_lr (by omega : a + b = a + b) (by omega : 0 + 0 = 0)] at hzig
  rw [hcomm, ← P.comp_assoc, hzig, P.id_comp]

private lemma projCat_tensorRightRaw_right_inv {a b c : ℕ} (gv : P.Hom a (c + b)) :
    projCat_tensorRightToRaw (projCat_tensorRightInvRaw gv) = gv := by
  dsimp only [projCat_tensorRightToRaw, projCat_tensorRightInvRaw]
  rw [← P.atPos_comp 0 (P.atPos 0 gv b (by omega : 0 + a + b = a + b)
        (by omega : 0 + (c + b) + b = c + (b + b)))
      (P.atPos c (P.nestedCap b) 0 (by omega : c + (b + b) + 0 = c + (b + b)) (by omega)) b
      (by omega : 0 + (a + b) + b = (a + b) + b)
      (by omega : 0 + (c + (b + b)) + b = c + ((b + b) + b))
      (by omega : 0 + c + b = c + b),
    P.atPos_atPos, P.atPos_atPos,
    P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : b + b = b + b),
    P.atPos_congr_lr (by omega : 0 + c = c) (by omega : 0 + b = b),
    ← P.comp_assoc]
  have hcomm := P.atPos_comm 0 gv 0 (P.nestedCup b) 0
    (by omega : 0 + a + (0 + 0 + 0) = a)
    (by omega : 0 + (c + b) + (0 + 0 + 0) = c + b)
    (by omega : 0 + a + 0 + (b + b) + 0 = (a + b) + b)
    (by omega : 0 + (c + b) + 0 + (b + b) + 0 = c + ((b + b) + b))
  rw [P.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0),
    P.atPos_congr_lr (by omega : 0 + (c + b) + 0 = c + b) rfl,
    P.atPos_congr_lr (by omega : 0 + a + 0 = a) rfl,
    P.atPos_congr_lr rfl (by omega : 0 + (b + b) + 0 = b + b),
    P.atPos_zero_zero] at hcomm
  have hzig := congrArg (fun v : P.Hom b b ↦ P.atPos c v 0 (by omega : c + b + 0 = c + b)
      (by omega : c + b + 0 = c + b))
    (P.nested_zig_right b)
  rw [← P.atPos_comp c (P.atPos b (P.nestedCup b) 0 _ _)
        (P.atPos 0 (P.nestedCap b) b _ _) 0
        (by omega : c + b + 0 = c + b)
        (by omega : c + ((b + b) + b) + 0 = c + ((b + b) + b))
        (by omega : c + b + 0 = c + b),
      P.atPos_atPos, P.atPos_atPos, P.atPos_id,
      P.atPos_congr_lr (by omega : c + b = c + b) (by omega : 0 + 0 = 0),
      P.atPos_congr_lr (by omega : c + 0 = c) (by omega : b + 0 = b)] at hzig
  rw [hcomm.symm, P.comp_assoc, hzig, P.comp_id]

private def tensorRightEquivAux {a b c : ℕ}
    (p₁ : P.Hom a a) (hp₁ : P.comp p₁ p₁ = p₁)
    (p₂ : P.Hom b b) (hp₂ : P.comp p₂ p₂ = p₂)
    (p₃ : P.Hom c c) (hp₃ : P.comp p₃ p₃ = p₃) :
    ProjHom (⟨a + b, P.tensor p₁ p₂, by rw [P.tensor_comp, hp₁, hp₂]⟩ : ProjObj P)
        ⟨c, p₃, hp₃⟩ ≃ₗ[ℂ]
      ProjHom (⟨a, p₁, hp₁⟩ : ProjObj P)
        ⟨c + b, P.tensor p₃ (P.rightMate p₂),
          by rw [P.tensor_comp, hp₃, ← P.rightMate_comp, hp₂]⟩ where
  toFun f :=
    ⟨projCat_tensorRightToRaw f.val,
      projCat_tensorRightToRaw_left hp₁ f.property.left,
      projCat_tensorRightToRaw_right hp₂ f.property.left f.property.right⟩
  map_add' f g := ext (by simp [projCat_tensorRightToRaw, P.atPos_add, P.comp_add_right])
  map_smul' r f := ext (by simp [projCat_tensorRightToRaw, P.atPos_smul, P.comp_smul_right])
  invFun g :=
    ⟨projCat_tensorRightInvRaw g.val,
      projCat_tensorRightInvRaw_left hp₂ g.property.left g.property.right,
      projCat_tensorRightInvRaw_right hp₃ g.property.right⟩
  left_inv f := ext (projCat_tensorRightRaw_left_inv f.val)
  right_inv g := ext (projCat_tensorRightRaw_right_inv g.val)

/-- Right Frobenius reciprocity in `C_P`: `Hom(π₁ ⊗ π₂, π₃) ≃ₗ[ℂ] Hom(π₁, π₃ ⊗ π₂̄)`. -/
def tensorRightEquiv : ∀ (π₁ π₂ π₃ : ProjObj P),
    ProjHom (π₁.tensor π₂) π₃ ≃ₗ[ℂ] ProjHom π₁ (π₃.tensor π₂.dual)
  | ⟨_, p₁, hp₁⟩, ⟨_, p₂, hp₂⟩, ⟨_, p₃, hp₃⟩ => tensorRightEquivAux p₁ hp₁ p₂ hp₂ p₃ hp₃

/-- Dualization equivalence on morphisms: `Hom(π₁, π₂) ≃ₗ[ℂ] Hom(π₂̄, π₁̄)`. -/
def dualEquiv : ∀ (π₁ π₂ : ProjObj P), ProjHom π₁ π₂ ≃ₗ[ℂ] ProjHom π₂.dual π₁.dual
  | ⟨a, p₁, hp₁⟩, ⟨b, p₂, hp₂⟩ =>
  { toFun := fun f ↦
      let fv : P.Hom a b := f.val
      ⟨P.rightMate fv,
        by
          have hf2 : P.comp fv p₂ = fv := f.property.right
          -- `rightMate fv` is absorbed by the dual projection `rightMate p₂`
          change P.comp (P.rightMate p₂) (P.rightMate fv) = P.rightMate fv
          rw [← P.rightMate_comp, hf2],
        by
          have hf1 : P.comp p₁ fv = fv := f.property.left
          -- `rightMate fv` absorbs the dual projection `rightMate p₁` on the right
          change P.comp (P.rightMate fv) (P.rightMate p₁) = P.rightMate fv
          rw [← P.rightMate_comp, hf1]⟩
    map_add' := fun _ _ ↦ ext (P.rightMate_add _ _)
    map_smul' := fun _ _ ↦ ext (P.rightMate_smul _ _)
    invFun := fun g ↦
      let gv : P.Hom b a := g.val
      ⟨P.rightMate gv,
        by
          have hg2 : P.comp gv (P.rightMate p₁) = gv := g.property.right
          have h := congrArg P.rightMate hg2
          rw [P.rightMate_comp, P.rightMate_rightMate] at h
          exact h,
        by
          have hg1 : P.comp (P.rightMate p₂) gv = gv := g.property.left
          have h := congrArg P.rightMate hg1
          rw [P.rightMate_comp, P.rightMate_rightMate] at h
          exact h⟩
    left_inv := fun f ↦ ext (P.rightMate_rightMate f.val)
    right_inv := fun g ↦ ext (P.rightMate_rightMate g.val) }

end ProjHom

/-! ### Part 2: Matrix Category `Mat(C_P)` and Lemma 4.3 -/

/-- **Definition 4.2**: An object of the matrix category `Mat(C_P)` is a formal finite direct sum
(represented as a `List`) of projections in `C_P`. -/
abbrev MatObj (P : UnshadedPlanarAlgebra) := List (ProjObj P)

/-- **Definition 4.2**: A morphism `A → B` in `Mat(C_P)` is a matrix whose `(i, j)`-th entry lies in
`ProjHom (A.get i) (B.get j)`. -/
abbrev MatHom {P : UnshadedPlanarAlgebra} (A B : MatObj P) :=
  ∀ (i : Fin A.length) (j : Fin B.length), ProjHom (A.get i) (B.get j)

namespace MatHom

variable {P : UnshadedPlanarAlgebra}

/-- Identity matrix morphism in `Mat(C_P)`. -/
def id (A : MatObj P) : MatHom A A := fun i j ↦
  if h : i = j then ProjHom.eqCast rfl (congrArg A.get h) (ProjHom.id (A.get i)) else 0

lemma id_apply (A : MatObj P) (i j : Fin A.length) :
    id A i j = if h : i = j then ProjHom.eqCast rfl (congrArg A.get h) (ProjHom.id (A.get i))
      else 0 := by rfl

/-- Matrix multiplication (composition) in `Mat(C_P)`. -/
def comp {A B C : MatObj P} (f : MatHom A B) (g : MatHom B C) : MatHom A C :=
  fun i k ↦ ∑ j : Fin B.length, ProjHom.comp (f i j) (g j k)

lemma comp_apply {A B C : MatObj P} (f : MatHom A B) (g : MatHom B C)
    (i : Fin A.length) (k : Fin C.length) :
    comp f g i k = ∑ j : Fin B.length, ProjHom.comp (f i j) (g j k) := by rfl

lemma id_comp {A B : MatObj P} (f : MatHom A B) : comp (id A) f = f := by
  funext i k; simp only [comp, id]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma comp_id {A B : MatObj P} (f : MatHom A B) : comp f (id B) = f := by
  funext i k; simp only [comp, id]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

lemma comp_assoc {A B C D : MatObj P} (f : MatHom A B) (g : MatHom B C) (h : MatHom C D) :
    comp (comp f g) h = comp f (comp g h) := by
  funext i l; simp only [comp, ProjHom.comp_sum_left, ProjHom.comp_sum_right, ProjHom.comp_assoc]
  exact Finset.sum_comm

private lemma list_get_append_left {α : Type*} {l₁ l₂ : List α} {i : Fin (l₁ ++ l₂).length}
    (hi : i.val < l₁.length) : (l₁ ++ l₂).get i = l₁.get ⟨i.val, hi⟩ :=
  List.getElem_append_left hi

private lemma list_get_append_right {α : Type*} {l₁ l₂ : List α} {i : Fin (l₁ ++ l₂).length}
    (hi : l₁.length ≤ i.val) :
    (l₁ ++ l₂).get i =
      l₂.get ⟨i.val - l₁.length, by
        have := i.isLt; simp only [List.length_append] at this; omega⟩ :=
  List.getElem_append_right hi

/-- Block-diagonal direct sum of two matrix morphisms. -/
def append {A₁ B₁ A₂ B₂ : MatObj P} (f₁ : MatHom A₁ B₁) (f₂ : MatHom A₂ B₂) :
    MatHom (A₁ ++ A₂) (B₁ ++ B₂) := fun i j ↦
  if hi : i.val < A₁.length then
    if hj : j.val < B₁.length then
      ProjHom.eqCast (list_get_append_left hi).symm (list_get_append_left hj).symm
        (f₁ ⟨i.val, hi⟩ ⟨j.val, hj⟩)
    else 0
  else
    if hj : j.val < B₁.length then 0
    else
      ProjHom.eqCast
        (list_get_append_right (Nat.not_lt.mp hi)).symm
        (list_get_append_right (Nat.not_lt.mp hj)).symm
        (f₂ ⟨i.val - A₁.length, by
              have := i.isLt; simp only [List.length_append] at this; omega⟩
          ⟨j.val - B₁.length, by
              have := j.isLt; simp only [List.length_append] at this; omega⟩)

lemma append_id (A₁ A₂ : MatObj P) : append (id A₁) (id A₂) = id (A₁ ++ A₂) := by
  funext i j; dsimp only [append, id]
  by_cases hi : i.val < A₁.length
  · by_cases hj : j.val < A₁.length
    · by_cases hij : i = j
      · subst hij; simp [hi]
      · have hij' : (⟨i.val, hi⟩ : Fin A₁.length) ≠ ⟨j.val, hj⟩ := fun h ↦
          hij (Fin.ext (by injection h))
        simp [hi, hj, hij, hij']
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp [hi, hj, hij]
  · by_cases hj : j.val < A₁.length
    · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp [hi, hj, hij]
    · by_cases hij : i = j
      · subst hij; simp [hi]
      · have hij' :
            (⟨i.val - A₁.length, by
                have := i.isLt; simp only [List.length_append] at this; omega⟩ :
              Fin A₂.length) ≠
            ⟨j.val - A₁.length, by
                have := j.isLt; simp only [List.length_append] at this; omega⟩ :=
          fun h ↦ by
          have hv : i.val - A₁.length = j.val - A₁.length := congrArg Fin.val h
          exact hij (Fin.ext (by omega))
        simp [hi, hj, hij, hij']

lemma append_comp {A₁ B₁ C₁ A₂ B₂ C₂ : MatObj P}
    (f₁ : MatHom A₁ B₁) (g₁ : MatHom B₁ C₁) (f₂ : MatHom A₂ B₂) (g₂ : MatHom B₂ C₂) :
    comp (append f₁ f₂) (append g₁ g₂) = append (comp f₁ g₁) (comp f₂ g₂) := by
  funext i k; simp only [comp, append]
  by_cases hi : i.val < A₁.length
  · by_cases hk : k.val < C₁.length
    · simp only [hi, hk, ↓reduceDIte]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (B₁ ++ B₂).length ↦ j.val < B₁.length)]
      have hzero : ∑ j ∈ Finset.univ.filter
            (fun j : Fin (B₁ ++ B₂).length ↦ ¬j.val < B₁.length),
          ProjHom.comp
            (if hj : j.val < B₁.length then
              ProjHom.eqCast (list_get_append_left hi).symm (list_get_append_left hj).symm
                (f₁ ⟨i.val, hi⟩ ⟨j.val, hj⟩)
            else 0)
            (if hj : j.val < B₁.length then
              ProjHom.eqCast (list_get_append_left hj).symm (list_get_append_left hk).symm
                (g₁ ⟨j.val, hj⟩ ⟨k.val, hk⟩)
            else 0) = 0 :=
        Finset.sum_eq_zero (fun j hj ↦ by
          have hj' : ¬j.val < B₁.length := (Finset.mem_filter.mp hj).right
          simp [hj'])
      rw [hzero, add_zero, ProjHom.eqCast_sum]
      refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).right⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by injection h))
        (fun j _ ↦ ⟨⟨j.val, by rw [List.length_append]; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        (fun j hj ↦ ?_)
      have hj' : j.val < B₁.length := (Finset.mem_filter.mp hj).right
      simp only [hj', ↓reduceDIte, ProjHom.eqCast_comp]
    · simp only [hi, hk, ↓reduceDIte]
      apply Finset.sum_eq_zero; intro j _
      by_cases hj : j.val < B₁.length <;> simp [hj]
  · by_cases hk : k.val < C₁.length
    · simp only [hi, hk, ↓reduceDIte]
      apply Finset.sum_eq_zero; intro j _
      by_cases hj : j.val < B₁.length <;> simp [hj]
    · simp only [hi, hk, ↓reduceDIte]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (B₁ ++ B₂).length ↦ j.val < B₁.length)]
      rw [Finset.sum_eq_zero (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [hj]), zero_add, ProjHom.eqCast_sum]
      refine Finset.sum_bij
        (fun j hj ↦ ⟨j.val - B₁.length, by
          have hlt := j.isLt; simp only [List.length_append] at hlt
          have hmem := (Finset.mem_filter.mp hj).right; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have h1 := (Finset.mem_filter.mp hj₁).right; have h2 := (Finset.mem_filter.mp hj₂).right
          have hv : j₁.val - B₁.length = j₂.val - B₁.length := by injection h
          exact Fin.ext (by omega))
        (fun j _ ↦ ⟨⟨B₁.length + j.val, by simp⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩)
        (fun j hj ↦ ?_)
      have hj' : ¬j.val < B₁.length := (Finset.mem_filter.mp hj).right
      simp only [hj', ↓reduceDIte, ProjHom.eqCast_comp]

/-- Right-whiskering a matrix morphism by a single projection `σ`. -/
def whiskerRight {A B : MatObj P} (f : MatHom A B) (σ : ProjObj P) :
    MatHom (A.map (·.tensor σ)) (B.map (·.tensor σ)) := fun i j ↦
  ProjHom.eqCast
    (by simp : (A.map (·.tensor σ)).get i = (A.get ⟨i.val, by simpa using i.isLt⟩).tensor σ).symm
    (by simp : (B.map (·.tensor σ)).get j = (B.get ⟨j.val, by simpa using j.isLt⟩).tensor σ).symm
    (ProjHom.tensor (f ⟨i.val, by simpa using i.isLt⟩ ⟨j.val, by simpa using j.isLt⟩)
      (ProjHom.id σ))

lemma whiskerRight_id (A : MatObj P) (σ : ProjObj P) :
    whiskerRight (id A) σ = id (A.map (·.tensor σ)) := by
  funext i j; simp only [whiskerRight, id]
  by_cases hij : i = j
  · subst hij; simp [ProjHom.tensor_id]
  · have hij' : (⟨i.val, by simpa using i.isLt⟩ : Fin A.length) ≠
        ⟨j.val, by simpa using j.isLt⟩ := fun h ↦ hij (Fin.ext (by injection h))
    simp [hij, hij', ProjHom.tensor_zero_left]

lemma whiskerRight_comp {A B C : MatObj P} (f : MatHom A B) (g : MatHom B C) (σ : ProjObj P) :
    comp (whiskerRight f σ) (whiskerRight g σ) = whiskerRight (comp f g) σ := by
  funext i k; simp only [comp, whiskerRight]
  rw [ProjHom.tensor_sum_left, ProjHom.eqCast_sum]
  refine Finset.sum_bij (fun j _ ↦ ⟨j.val, by simpa using j.isLt⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by injection h))
    (fun j _ ↦ ⟨⟨j.val, by simp⟩, Finset.mem_univ _, rfl⟩)
    (fun j _ ↦ ?_)
  rw [ProjHom.eqCast_comp, ProjHom.tensor_comp, ProjHom.id_comp]

end MatHom

/-- An isomorphism between two objects in `Mat(C_P)`. -/
structure MatIso {P : UnshadedPlanarAlgebra} (A B : MatObj P) where
  /-- Forward matrix morphism `A → B`. -/
  hom : MatHom A B
  /-- Inverse matrix morphism `B → A`. -/
  inv : MatHom B A
  /-- `hom ∘ inv = id A`. -/
  hom_inv : MatHom.comp hom inv = MatHom.id A
  /-- `inv ∘ hom = id B`. -/
  inv_hom : MatHom.comp inv hom = MatHom.id B

namespace MatIso

variable {P : UnshadedPlanarAlgebra}

/-- Reflexivity of isomorphism in `Mat(C_P)`. -/
def refl (A : MatObj P) : MatIso A A where
  hom := MatHom.id A
  inv := MatHom.id A
  hom_inv := MatHom.id_comp _
  inv_hom := MatHom.id_comp _

/-- Symmetry of isomorphism in `Mat(C_P)`. -/
def symm {A B : MatObj P} (e : MatIso A B) : MatIso B A where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

/-- Transitivity of isomorphism in `Mat(C_P)`. -/
def trans {A B C : MatObj P} (e₁ : MatIso A B) (e₂ : MatIso B C) : MatIso A C where
  hom := MatHom.comp e₁.hom e₂.hom
  inv := MatHom.comp e₂.inv e₁.inv
  hom_inv := by
    rw [MatHom.comp_assoc, ← MatHom.comp_assoc e₂.hom, e₂.hom_inv, MatHom.id_comp, e₁.hom_inv]
  inv_hom := by
    rw [MatHom.comp_assoc, ← MatHom.comp_assoc e₁.inv, e₁.inv_hom, MatHom.id_comp, e₂.inv_hom]

/-- Direct sum (concatenation) of two isomorphisms in `Mat(C_P)`. -/
def append {A₁ B₁ A₂ B₂ : MatObj P} (e₁ : MatIso A₁ B₁) (e₂ : MatIso A₂ B₂) :
    MatIso (A₁ ++ A₂) (B₁ ++ B₂) where
  hom := MatHom.append e₁.hom e₂.hom
  inv := MatHom.append e₁.inv e₂.inv
  hom_inv := by rw [MatHom.append_comp, e₁.hom_inv, e₂.hom_inv, MatHom.append_id]
  inv_hom := by rw [MatHom.append_comp, e₁.inv_hom, e₂.inv_hom, MatHom.append_id]

/-- Right-tensoring an isomorphism `A ≅ B` in `Mat(C_P)` with a single projection `σ`. -/
def whiskerRight {A B : MatObj P} (e : MatIso A B) (σ : ProjObj P) :
    MatIso (A.map (·.tensor σ)) (B.map (·.tensor σ)) where
  hom := MatHom.whiskerRight e.hom σ
  inv := MatHom.whiskerRight e.inv σ
  hom_inv := by rw [MatHom.whiskerRight_comp, e.hom_inv, MatHom.whiskerRight_id]
  inv_hom := by rw [MatHom.whiskerRight_comp, e.inv_hom, MatHom.whiskerRight_id]

/-- An isomorphism `A ≅ B` in `Mat(C_P)` induces `MatHom C A ≃ₗ[ℂ] MatHom C B`. -/
def postCompEquiv {A B C : MatObj P} (e : MatIso A B) : MatHom C A ≃ₗ[ℂ] MatHom C B where
  toFun f := MatHom.comp f e.hom
  map_add' f₁ f₂ := by
    funext i k; simp only [MatHom.comp, Pi.add_apply, ProjHom.comp_add_left, Finset.sum_add_distrib]
  map_smul' c f := by
    funext i k
    simp only [MatHom.comp, Pi.smul_apply, ProjHom.comp_smul_left, RingHom.id_apply,
      Finset.smul_sum]
  invFun g := MatHom.comp g e.inv
  left_inv f := by dsimp only []; rw [MatHom.comp_assoc, e.hom_inv, MatHom.comp_id]
  right_inv g := by dsimp only []; rw [MatHom.comp_assoc, e.inv_hom, MatHom.comp_id]

/-- An isomorphism `A ≅ B` in `Mat(C_P)` induces `MatHom A C ≃ₗ[ℂ] MatHom B C`. -/
def preCompEquiv {A B C : MatObj P} (e : MatIso A B) : MatHom A C ≃ₗ[ℂ] MatHom B C where
  toFun f := MatHom.comp e.inv f
  map_add' f₁ f₂ := by
    funext i k
    simp only [MatHom.comp, Pi.add_apply, ProjHom.comp_add_right, Finset.sum_add_distrib]
  map_smul' c f := by
    funext i k
    simp only [MatHom.comp, Pi.smul_apply, ProjHom.comp_smul_right, RingHom.id_apply,
      Finset.smul_sum]
  invFun g := MatHom.comp e.hom g
  left_inv f := by dsimp only []; rw [← MatHom.comp_assoc, e.hom_inv, MatHom.id_comp]
  right_inv g := by dsimp only []; rw [← MatHom.comp_assoc, e.inv_hom, MatHom.id_comp]

/-- Singleton lift: isomorphism `[π₁] ≅ [π₂]` from inverse morphisms in `ProjHom`. -/
def ofProj {π₁ π₂ : ProjObj P} (f : ProjHom π₁ π₂) (g : ProjHom π₂ π₁)
    (hfg : ProjHom.comp f g = ProjHom.id π₁) (hgf : ProjHom.comp g f = ProjHom.id π₂) :
    MatIso [π₁] [π₂] where
  hom i j := ProjHom.eqCast (by fin_cases i; rfl) (by fin_cases j; rfl) f
  inv i j := ProjHom.eqCast (by fin_cases i; rfl) (by fin_cases j; rfl) g
  hom_inv := by
    funext i k; fin_cases i; fin_cases k
    simpa [MatHom.comp, MatHom.id] using hfg
  inv_hom := by
    funext i k; fin_cases i; fin_cases k
    simpa [MatHom.comp, MatHom.id] using hgf

end MatIso

/-- **Lemma 4.3 (`lem:sum-is-direct-sum`)**: If `p₁, p₂ ∈ P.Hom m m` are orthogonal projections
(`p₁ ∘ p₂ = 0 = p₂ ∘ p₁`), then `[p₁, p₂] ≅ [p₁ + p₂]` in `Mat(C_P)`. -/
def matIsoAddOrth {P : UnshadedPlanarAlgebra} {m : ℕ} (p₁ p₂ : P.Hom m m)
    (h₁ : P.comp p₁ p₁ = p₁) (h₂ : P.comp p₂ p₂ = p₂)
    (h12 : P.comp p₁ p₂ = 0) (h21 : P.comp p₂ p₁ = 0) :
    MatIso [⟨m, p₁, h₁⟩, ⟨m, p₂, h₂⟩] [ProjObj.addOrth p₁ p₂ h₁ h₂ h12 h21] :=
  let π₁ : ProjObj P := ⟨m, p₁, h₁⟩
  let π₂ : ProjObj P := ⟨m, p₂, h₂⟩
  let πs : ProjObj P := ProjObj.addOrth p₁ p₂ h₁ h₂ h12 h21
  let f₁ : ProjHom π₁ πs :=
    ⟨p₁, h₁, by change P.comp p₁ (p₁ + p₂) = p₁; rw [P.comp_add_right, h₁, h12, add_zero]⟩
  let f₂ : ProjHom π₂ πs :=
    ⟨p₂, h₂, by change P.comp p₂ (p₁ + p₂) = p₂; rw [P.comp_add_right, h21, h₂, zero_add]⟩
  let g₁ : ProjHom πs π₁ :=
    ⟨p₁, by change P.comp (p₁ + p₂) p₁ = p₁; rw [P.comp_add_left, h₁, h21, add_zero], h₁⟩
  let g₂ : ProjHom πs π₂ :=
    ⟨p₂, by change P.comp (p₁ + p₂) p₂ = p₂; rw [P.comp_add_left, h12, h₂, zero_add], h₂⟩
  { hom := fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => f₁
      | ⟨1, _⟩, ⟨0, _⟩ => f₂
    inv := fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => g₁
      | ⟨0, _⟩, ⟨1, _⟩ => g₂
    hom_inv := by
      funext i k
      rcases i with ⟨_ | _ | i, hi⟩
      · rcases k with ⟨_ | _ | k, hk⟩
        · dsimp only [MatHom.comp, MatHom.id]
          change (∑ j : Fin 1, _) = _ -- the `MatHom.comp` entry is a sum over `Fin 1`
          rw [Fin.sum_univ_one]
          exact ProjHom.ext h₁
        · dsimp only [MatHom.comp, MatHom.id]
          change (∑ j : Fin 1, _) = _ -- the `MatHom.comp` entry is a sum over `Fin 1`
          rw [Fin.sum_univ_one]
          exact ProjHom.ext h12
        · simp only [List.length_cons, List.length_nil] at hk; omega
      · rcases k with ⟨_ | _ | k, hk⟩
        · dsimp only [MatHom.comp, MatHom.id]
          change (∑ j : Fin 1, _) = _ -- the `MatHom.comp` entry is a sum over `Fin 1`
          rw [Fin.sum_univ_one]
          exact ProjHom.ext h21
        · dsimp only [MatHom.comp, MatHom.id]
          change (∑ j : Fin 1, _) = _ -- the `MatHom.comp` entry is a sum over `Fin 1`
          rw [Fin.sum_univ_one]
          exact ProjHom.ext h₂
        · simp only [List.length_cons, List.length_nil] at hk; omega
      · simp only [List.length_cons, List.length_nil] at hi; omega
    inv_hom := by
      funext i k
      rcases i with ⟨_ | i, hi⟩
      · rcases k with ⟨_ | k, hk⟩
        · dsimp only [MatHom.comp, MatHom.id]
          change (∑ j : Fin 2, _) = _ -- the `MatHom.comp` entry is a sum over `Fin 2`
          rw [Fin.sum_univ_two]
          apply ProjHom.ext
          -- the entry's underlying `P.Hom`: `p₁ ∘ p₁ + p₂ ∘ p₂`
          change P.comp p₁ p₁ + P.comp p₂ p₂ = p₁ + p₂
          rw [h₁, h₂]
        · simp only [List.length_cons, List.length_nil] at hk; omega
      · simp only [List.length_cons, List.length_nil] at hi; omega }

/-- **Definition 4.4**: A projection `π ∈ C_P` is *minimal* if `Hom(π, π)` is 1-dimensional. -/
@[expose] def IsMinimalProj {P : UnshadedPlanarAlgebra} (π : ProjObj P) : Prop :=
  Module.finrank ℂ (ProjHom π π) = 1

/-- **Definition 4.5**: A planar algebra `P` is *semisimple* with complete set of minimal
projections indexed by `obj : ι → ProjObj P` if:
1. every `obj i` is minimal,
2. for `i ≠ j`, `Hom(obj i, obj j) = 0` (`Subsingleton`), and
3. every projection `π : ProjObj P` is isomorphic in `Mat(C_P)` to a finite direct sum of copies
   of `obj i` (in particular every identity, `IsSemisimplePA.id_decomposes`). -/
structure IsSemisimplePA (P : UnshadedPlanarAlgebra) (ι : Type*) (obj : ι → ProjObj P) : Prop where
  /-- Every `obj i` is a minimal projection. -/
  minimal : ∀ i, IsMinimalProj (obj i)
  /-- Distinct minimal projections have trivial morphism space. -/
  orthogonal : ∀ {i j}, i ≠ j → Subsingleton (ProjHom (obj i) (obj j))
  /-- Every projection `π : ProjObj P` decomposes as a finite direct sum of `obj i`. -/
  proj_decomposes : ∀ π : ProjObj P, ∃ l : List ι, Nonempty (MatIso [π] (l.map obj))

/-- In a semisimple planar algebra every `m`-strand identity `id m` decomposes as a finite direct
sum of the minimal projections. -/
theorem IsSemisimplePA.id_decomposes {P : UnshadedPlanarAlgebra} {ι : Type*}
    {obj : ι → ProjObj P} (h : IsSemisimplePA P ι obj) (m : ℕ) :
    ∃ l : List ι, Nonempty (MatIso [ProjObj.idProj P m] (l.map obj)) :=
  h.proj_decomposes (ProjObj.idProj P m)

/-- **Definition 4.6**: The multiplicity (number of edges) between `π₁` and `π₂` in the principal
graph of `P` is `dim_ℂ Hom(π₁ ⊗ X, π₂)`. -/
@[expose] noncomputable def principalGraphMult (P : UnshadedPlanarAlgebra) (π₁ π₂ : ProjObj P) :
    ℕ :=
  Module.finrank ℂ (ProjHom (π₁.tensor (ProjObj.X P)) π₂)

/-! ### Part 3: Jones-Wenzl Absorption, `rightMate_jwPA`, and Normal-Form Sandwich Lemmas -/

/-- General absorption of `atPos k (jwPA n m) _` on the right by any `f : a → M` whose top
adjacent cappings in `[k, k + m)` all vanish. -/
theorem comp_atPos_jwPA_of_cap_eq_zero (P : UnshadedPlanarAlgebra) (n : ℕ) :
    ∀ {a M k m : ℕ} (hkm : k + m ≤ M) (f : P.Hom a M),
      (∀ (j : ℕ) (hj : j + 2 ≤ m),
        P.comp f (P.atPos (k + j) P.cap (M - (k + j) - 2) (by omega)
          (by omega : (k + j) + 0 + (M - (k + j) - 2) = M - 2)) = 0) →
      P.comp f (P.atPos k (P.jwPA n m) (M - k - m) (by omega) (by omega)) = f
  | _, _, _, 0, _, f, _ => by rw [P.jwPA_zero, P.atPos_id, P.comp_id]
  | _, _, _, 1, _, f, _ => by rw [P.jwPA_one, P.atPos_id, P.comp_id]
  | a, M, k, m + 2, hkm, f, hcap => by
    have ih := comp_atPos_jwPA_of_cap_eq_zero P n (a := a) (M := M) (k := k) (m := m + 1)
      (by omega) f (fun j hj ↦ hcap j (by omega))
    have he : P.comp f (P.eAt M (k + m) (by omega)) = 0 := by
      rw [P.eAt_eq_comp_cap_cup, ← P.comp_assoc, hcap m (by omega), P.comp_zero_left]
    rw [P.jwPA_succ_succ, P.atPos_sub, P.atPos_smul, P.comp_sub_right, P.comp_smul_right,
      P.atPos_atPos,
      P.atPos_congr_lr (by omega : k + 0 = k) (by omega : 1 + (M - k - (m + 2)) = M - k - (m + 1)),
      ← P.atPos_comp k (P.atPos 0 (P.jwPA n (m + 1)) 1 (by omega) (by omega)) _ (M - k - (m + 2))
        (by omega) (by omega : k + (m + 2) + (M - k - (m + 2)) = M) (by omega),
      ← P.atPos_comp k (P.eAt (m + 2) m (by omega))
        (P.atPos 0 (P.jwPA n (m + 1)) 1 (by omega) (by omega)) (M - k - (m + 2))
        (by omega) (by omega : k + (m + 2) + (M - k - (m + 2)) = M) (by omega),
      P.atPos_atPos,
      P.atPos_congr_lr (by omega : k + 0 = k) (by omega : 1 + (M - k - (m + 2)) = M - k - (m + 1))]
    have he_eq : P.atPos k (P.eAt (m + 2) m (by omega)) (M - k - (m + 2))
        (by omega) (by omega) = P.eAt M (k + m) (by omega) := by
      rw [P.eAt_def, P.eAt_def, P.atPos_atPos,
        P.atPos_congr_lr (by omega : k + m = k + m)
          (by omega : (m + 2 - m - 2) + (M - k - (m + 2)) = M - (k + m) - 2)]
    rw [he_eq, ← P.comp_assoc, ih, ← P.comp_assoc, he, P.comp_zero_left, smul_zero, sub_zero]

/-- Dual absorption of `atPos k (jwPA n m) _` on the left by any `g : M → b` whose bottom
adjacent cups in `[k, k + m)` all vanish. -/
theorem atPos_jwPA_comp_of_cup_eq_zero (P : UnshadedPlanarAlgebra) (n : ℕ) :
    ∀ {M b k m : ℕ} (hkm : k + m ≤ M) (g : P.Hom M b),
      (∀ (j : ℕ) (hj : j + 2 ≤ m),
        P.comp (P.atPos (k + j) P.cup (M - (k + j) - 2)
          (by omega : (k + j) + 0 + (M - (k + j) - 2) = M - 2) (by omega)) g = 0) →
      P.comp (P.atPos k (P.jwPA n m) (M - k - m) (by omega) (by omega)) g = g
  | _, _, _, 0, _, g, _ => by rw [P.jwPA_zero, P.atPos_id, P.id_comp]
  | _, _, _, 1, _, g, _ => by rw [P.jwPA_one, P.atPos_id, P.id_comp]
  | M, b, k, m + 2, hkm, g, hcup => by
    have ih := atPos_jwPA_comp_of_cup_eq_zero P n (M := M) (b := b) (k := k) (m := m + 1)
      (by omega) g (fun j hj ↦ hcup j (by omega))
    have he : P.comp (P.eAt M (k + m) (by omega)) g = 0 := by
      rw [P.eAt_eq_comp_cap_cup, P.comp_assoc, hcup m (by omega), P.comp_zero_right]
    rw [P.jwPA_succ_succ, P.atPos_sub, P.atPos_smul, P.comp_sub_left, P.comp_smul_left,
      P.atPos_atPos,
      P.atPos_congr_lr (by omega : k + 0 = k) (by omega : 1 + (M - k - (m + 2)) = M - k - (m + 1)),
      ← P.atPos_comp k (P.atPos 0 (P.jwPA n (m + 1)) 1 (by omega) (by omega)) _ (M - k - (m + 2))
        (by omega) (by omega : k + (m + 2) + (M - k - (m + 2)) = M) (by omega),
      ← P.atPos_comp k (P.eAt (m + 2) m (by omega))
        (P.atPos 0 (P.jwPA n (m + 1)) 1 (by omega) (by omega)) (M - k - (m + 2))
        (by omega) (by omega : k + (m + 2) + (M - k - (m + 2)) = M) (by omega),
      P.atPos_atPos,
      P.atPos_congr_lr (by omega : k + 0 = k) (by omega : 1 + (M - k - (m + 2)) = M - k - (m + 1))]
    have he_eq : P.atPos k (P.eAt (m + 2) m (by omega)) (M - k - (m + 2))
        (by omega) (by omega) = P.eAt M (k + m) (by omega) := by
      rw [P.eAt_def, P.eAt_def, P.atPos_atPos,
        P.atPos_congr_lr (by omega : k + m = k + m)
          (by omega : (m + 2 - m - 2) + (M - k - (m + 2)) = M - (k + m) - 2)]
    rw [he_eq, P.comp_assoc, P.comp_assoc, ih, he, P.comp_zero_right, smul_zero, sub_zero]

/-- In any unshaded planar algebra with loop value `d2nDelta n`, every Jones-Wenzl projection
`jwPA n m` (`m ≤ 4n - 3`) is invariant under 180-degree rotation (`rightMate`). -/
theorem rightMate_jwPA (P : UnshadedPlanarAlgebra) {n : ℕ}
    (hδ : P.comp P.cup P.cap = d2nDelta n • P.id 0) {m : ℕ} (hm : m ≤ 4 * n - 3) :
    P.rightMate (P.jwPA n m) = P.jwPA n m := by
  have hrm_cap : ∀ (j : ℕ) (hj : j + 2 ≤ m),
      P.comp (P.rightMate (P.jwPA n m))
        (P.atPos (0 + j) P.cap (m - (0 + j) - 2) (by omega)
          (by omega : (0 + j) + 0 + (m - (0 + j) - 2) = m - 2)) = 0 := by
    intro j hj
    have hcup := congrArg P.rightMate
      (P.atPos_cup_comp_jwPA hδ hm (i := m - j - 2) (by omega))
    rw [P.rightMate_comp, P.rightMate_atPos, P.rightMate_cup, P.rightMate_zero,
      P.atPos_congr_lr (by omega : m - (m - j - 2) - 2 = 0 + j)
        (by omega : m - j - 2 = m - (0 + j) - 2)] at hcup
    exact hcup
  have h1 : P.comp (P.rightMate (P.jwPA n m)) (P.jwPA n m) = P.rightMate (P.jwPA n m) := by
    have h := comp_atPos_jwPA_of_cap_eq_zero P n (k := 0) (m := m) (by omega)
      (P.rightMate (P.jwPA n m)) hrm_cap
    rwa [P.atPos_congr_lr rfl (by omega : m - 0 - m = 0), P.atPos_zero_zero] at h
  have h2 := congrArg P.rightMate h1
  rw [P.rightMate_comp, P.rightMate_rightMate, h1] at h2
  exact h2

/-- Sandwiching any Temperley-Lieb normal-form diagram `t ∈ tlNormal a b` between `π₁` (killing
top caps) and `π₂` (killing bottom cups) gives `0` when `a ≠ b`, and a scalar multiple of
`π₁ ∘ π₂` when `a = b`. -/
theorem comp_tlNormal_sandwich (P : UnshadedPlanarAlgebra) {a b : ℕ}
    {π₁ : P.Hom a a} {π₂ : P.Hom b b}
    (hcap : ∀ (i : ℕ) (hi : i + 1 < a),
      P.comp π₁ (P.atPos i P.cap (a - i - 2) (by omega)
        (by omega : i + 0 + (a - i - 2) = a - 2)) = 0)
    (hcup : ∀ (j : ℕ) (hj : j + 1 < b),
      P.comp (P.atPos j P.cup (b - j - 2)
        (by omega : j + 0 + (b - j - 2) = b - 2) (by omega)) π₂ = 0)
    {t : P.Hom a b} (ht : t ∈ P.tlNormal a b) :
    (a ≠ b → P.comp π₁ (P.comp t π₂) = 0) ∧
    (∀ h : a = b, ∃ c : ℂ, P.comp π₁ (P.comp t π₂) = c • P.comp π₁ (P.castHom h.symm rfl π₂)) := by
  refine tlNormal_induction (motive := fun t ↦ (a ≠ b → P.comp π₁ (P.comp t π₂) = 0) ∧
      (∀ h : a = b, ∃ c : ℂ, P.comp π₁ (P.comp t π₂) = c • P.comp π₁ (P.castHom h.symm rfl π₂)))
    ?_ ?_ ?_ ?_ ht
  · intro f hf
    cases hf with
    | id k =>
      exact ⟨fun hne ↦ absurd rfl hne,
        fun _ ↦ ⟨1, by rw [one_smul, P.castHom_rfl, P.id_comp]⟩⟩
    | preCap i r h₁ h₂ _ =>
      rename_i a' g' _
      have hae : a' = a - 2 := h₂.symm.trans (by omega : i + 0 + r = a - 2)
      subst hae
      have hz : P.comp π₁ (P.comp (P.comp (P.atPos i P.cap r h₁ h₂) g') π₂) = 0 := by
        rw [← P.comp_assoc, ← P.comp_assoc, P.atPos_congr_lr rfl (by omega : r = a - i - 2),
          hcap i (by omega), P.comp_zero_left, P.comp_zero_left]
      exact ⟨fun _ ↦ hz, fun _ ↦ ⟨0, by rw [zero_smul, hz]⟩⟩
    | postCup j r h₁ h₂ _ =>
      rename_i b' f' _
      have hbe : b' = b - 2 := h₁.symm.trans (by omega : j + 0 + r = b - 2)
      subst hbe
      have hz : P.comp π₁ (P.comp (P.comp f' (P.atPos j P.cup r h₁ h₂)) π₂) = 0 := by
        rw [P.comp_assoc f', P.atPos_congr_lr rfl (by omega : r = b - j - 2),
          hcup j (by omega), P.comp_zero_right, P.comp_zero_right]
      exact ⟨fun _ ↦ hz, fun _ ↦ ⟨0, by rw [zero_smul, hz]⟩⟩
  · exact ⟨fun _ ↦ by rw [P.comp_zero_left, P.comp_zero_right],
      fun _ ↦ ⟨0, by rw [zero_smul, P.comp_zero_left, P.comp_zero_right]⟩⟩
  · rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨fun hne ↦ by rw [P.comp_add_left, P.comp_add_right, hx1 hne, hy1 hne, add_zero],
      fun h ↦ ?_⟩
    rcases hx2 h with ⟨c₁, hc₁⟩; rcases hy2 h with ⟨c₂, hc₂⟩
    exact ⟨c₁ + c₂, by rw [add_smul, P.comp_add_left, P.comp_add_right, hc₁, hc₂]⟩
  · rintro c x ⟨hx1, hx2⟩
    refine ⟨fun hne ↦ by rw [P.comp_smul_left, P.comp_smul_right, hx1 hne, smul_zero],
      fun h ↦ ?_⟩
    rcases hx2 h with ⟨c₁, hc₁⟩
    exact ⟨c * c₁, by rw [mul_smul, P.comp_smul_left, P.comp_smul_right, hc₁]⟩

private lemma comp_tlNormalGen_twoBlocks (P : UnshadedPlanarAlgebra) :
    ∀ {N b : ℕ} {g : P.Hom N b}, IsTLNormalGen P g →
      ∀ {c m r : ℕ} (hN : m + r = N) (X : P.Hom c N) (π₂ : P.Hom b b),
        (∀ (i : ℕ) (hi : i + 2 ≤ m),
          P.comp X (P.atPos i P.cap (N - i - 2) (by omega)
            (by omega : i + 0 + (N - i - 2) = N - 2)) = 0) →
        (∀ (i : ℕ) (hi : i + 2 ≤ r),
          P.comp X (P.atPos (m + i) P.cap (N - (m + i) - 2) (by omega)
            (by omega : (m + i) + 0 + (N - (m + i) - 2) = N - 2)) = 0) →
        (∀ (j : ℕ) (hj : j + 1 < b),
          P.comp (P.atPos j P.cup (b - j - 2)
            (by omega : j + 0 + (b - j - 2) = b - 2) (by omega)) π₂ = 0) →
        (b + r < m → P.comp X (P.comp g π₂) = 0) ∧
        (∀ _heq : m = b + r,
          P.comp X (P.comp g π₂) = 0 ∨
          P.comp X (P.comp g π₂) =
            P.comp X (P.comp (P.atPos b (P.nestedCap r) 0 (by omega) (by omega)) π₂))
  | _, _, _, .id N, c, m, r, hN, X, π₂, _, _, _ => by
    refine ⟨fun hlt ↦ by omega, fun heq ↦ ?_⟩
    have hr0 : r = 0 := by omega
    subst hr0
    right
    rw [P.nestedCap_zero, P.atPos_id, P.id_comp]
  | _, b, _, .postCup (f := f') j s h₁ h₂ _, c, m, r, hN, X, π₂, _, _, hcup => by
    have hbe : _ = b - 2 := h₁.symm.trans (by omega : j + 0 + s = b - 2)
    subst hbe
    have hz : P.comp X (P.comp (P.comp f' (P.atPos j P.cup s h₁ h₂)) π₂) = 0 := by
      rw [P.comp_assoc f', P.atPos_congr_lr rfl (by omega : s = b - j - 2),
        hcup j (by omega), P.comp_zero_right, P.comp_zero_right]
    exact ⟨fun _ ↦ hz, fun _ ↦ Or.inl hz⟩
  | N, b, _, .preCap (g := g) i s h₁ h₂ hg, c, m, r, hN, X, π₂, hcapL, hcapR, hcup => by
    by_cases hiL : i + 2 ≤ m
    · have hae : _ = N - 2 := h₂.symm.trans (by omega : i + 0 + s = N - 2)
      subst hae
      have hz : P.comp X (P.comp (P.comp (P.atPos i P.cap s h₁ h₂) g) π₂) = 0 := by
        rw [← P.comp_assoc, ← P.comp_assoc, P.atPos_congr_lr rfl (by omega : s = N - i - 2),
          hcapL i hiL, P.comp_zero_left, P.comp_zero_left]
      exact ⟨fun _ ↦ hz, fun _ ↦ Or.inl hz⟩
    · by_cases hiR : m ≤ i
      · have hae : _ = N - 2 := h₂.symm.trans (by omega : i + 0 + s = N - 2)
        subst hae
        have hz : P.comp X (P.comp (P.comp (P.atPos i P.cap s h₁ h₂) g) π₂) = 0 := by
          have hiR' : (i - m) + 2 ≤ r := by omega
          rw [← P.comp_assoc, ← P.comp_assoc,
            P.atPos_congr_lr (by omega : i = m + (i - m)) (by omega : s = N - (m + (i - m)) - 2),
            hcapR (i - m) hiR', P.comp_zero_left, P.comp_zero_left]
        exact ⟨fun _ ↦ hz, fun _ ↦ Or.inl hz⟩
      · subst h₂
        have hm1 : 1 ≤ m := by omega
        have hr1 : 1 ≤ r := by omega
        have hi_eq : i = m - 1 := by omega
        let X' : P.Hom c (i + 0 + s) := P.comp X (P.atPos i P.cap s h₁ rfl)
        have hcapL' : ∀ (j : ℕ) (hj : j + 2 ≤ m - 1),
            P.comp X' (P.atPos j P.cap ((i + 0 + s) - j - 2) (by omega)
              (by omega : j + 0 + ((i + 0 + s) - j - 2) = (i + 0 + s) - 2)) = 0 := by
          intro j hj
          dsimp only [X']
          have hcomm := P.atPos_comm j P.cap (i - j - 2) P.cap s
            (by omega : j + 2 + ((i - j - 2) + 2 + s) = N)
            (by omega : j + 0 + ((i - j - 2) + 2 + s) = N - 2)
            (by omega : j + 2 + (i - j - 2) + 0 + s = i + 0 + s)
            (by omega : j + 0 + (i - j - 2) + 0 + s = (i + 0 + s) - 2)
          rw [P.atPos_congr_lr rfl (by omega : (i - j - 2) + 2 + s = N - j - 2),
            P.atPos_congr_lr (by omega : j + 2 + (i - j - 2) = i) rfl,
            P.atPos_congr_lr (by omega : j + 0 + (i - j - 2) = i - 2) rfl,
            P.atPos_congr_lr rfl (by omega : (i - j - 2) + 0 + s = (i + 0 + s) - j - 2)] at hcomm
          rw [P.comp_assoc, hcomm.symm, ← P.comp_assoc, hcapL j (by omega), P.comp_zero_left]
        have hcapR' : ∀ (j : ℕ) (hj : j + 2 ≤ r - 1),
            P.comp X' (P.atPos ((m - 1) + j) P.cap ((i + 0 + s) - ((m - 1) + j) - 2) (by omega)
              (by omega : ((m - 1) + j) + 0 + ((i + 0 + s) - ((m - 1) + j) - 2) =
                (i + 0 + s) - 2)) = 0 := by
          intro j hj
          dsimp only [X']
          have hcomm := P.atPos_comm i P.cap j P.cap (s - j - 2)
            (by omega : i + 2 + (j + 2 + (s - j - 2)) = N)
            (by omega : i + 0 + (j + 2 + (s - j - 2)) = i + 0 + s)
            (by omega : i + 2 + j + 0 + (s - j - 2) = N - 2)
            (by omega : i + 0 + j + 0 + (s - j - 2) = (i + 0 + s) - 2)
          rw [P.atPos_congr_lr rfl (by omega : j + 2 + (s - j - 2) = s),
            P.atPos_congr_lr (by omega : i + 0 + j = (m - 1) + j)
              (by omega : s - j - 2 = (i + 0 + s) - ((m - 1) + j) - 2),
            P.atPos_congr_lr (by omega : i + 2 + j = m + (j + 1))
              (by omega : s - j - 2 = N - (m + (j + 1)) - 2),
            P.atPos_congr_lr rfl (by omega : j + 0 + (s - j - 2) = s - 2)] at hcomm
          rw [P.comp_assoc, hcomm, ← P.comp_assoc, hcapR (j + 1) (by omega), P.comp_zero_left]
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        have ih := comp_tlNormalGen_twoBlocks P hg (m := m - 1) (r := r') (by omega) X' π₂
          hcapL' (fun j hj ↦ hcapR' j (by omega)) hcup
        refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_⟩
        · rw [P.comp_assoc (P.atPos i P.cap s h₁ rfl), ← P.comp_assoc X]
          exact ih.left (by omega)
        · rw [P.comp_assoc (P.atPos i P.cap s h₁ rfl), ← P.comp_assoc X]
          rcases ih.right (by omega) with h0 | hnc
          · exact Or.inl h0
          · right
            rw [hnc]
            dsimp only [X']
            rw [P.comp_assoc]
            congr 1
            have hcap_step : P.comp (P.atPos i P.cap s h₁ rfl)
                (P.atPos b (P.nestedCap r') 0
                  (by omega : b + (r' + r') + 0 = i + 0 + s)
                  (by omega : b + 0 + 0 = b)) =
                P.atPos b (P.nestedCap (r' + 1)) 0
                  (by omega : b + ((r' + 1) + (r' + 1)) + 0 = N)
                  (by omega : b + 0 + 0 = b) := by
              have hstep := congrArg (fun v : P.Hom ((r' + 1) + (r' + 1)) 0 ↦
                P.atPos b v 0 (by omega : b + ((r' + 1) + (r' + 1)) + 0 = N)
                  (by omega : b + 0 + 0 = b)) (P.nestedCap_succ r')
              rw [← P.atPos_comp b (P.atPos r' P.cap r' (by omega) (by omega))
                  (P.nestedCap r') 0
                  (by omega : b + ((r' + 1) + (r' + 1)) + 0 = N)
                  (by omega : b + (r' + r') + 0 = i + 0 + s)
                  (by omega : b + 0 + 0 = b),
                P.atPos_atPos,
                P.atPos_congr_lr (by omega : b + r' = i) (by omega : r' + 0 = s)]
                at hstep
              exact hstep.symm
            rw [← P.comp_assoc, hcap_step]

/-- Two-block Temperley-Lieb normal-form theorem: if `X : c → m + r` kills all internal caps in
`[0, m)` and in `[m, m + r)`, and `π₂ : b → b` kills all bottom cups, then for every
`g ∈ tlNormal (m + r) b`:
1. If `b + r < m`, then `X ∘ g ∘ π₂ = 0`.
2. If `m = b + r`, then `X ∘ g ∘ π₂` is a scalar multiple of `X ∘ (id b ⊗ nestedCap r) ∘ π₂`. -/
theorem comp_tlNormal_twoBlocks (P : UnshadedPlanarAlgebra) {c m r b : ℕ}
    (X : P.Hom c (m + r)) (π₂ : P.Hom b b)
    (hcapL : ∀ (i : ℕ) (hi : i + 2 ≤ m),
      P.comp X (P.atPos i P.cap ((m + r) - i - 2) (by omega)
        (by omega : i + 0 + ((m + r) - i - 2) = (m + r) - 2)) = 0)
    (hcapR : ∀ (i : ℕ) (hi : i + 2 ≤ r),
      P.comp X (P.atPos (m + i) P.cap ((m + r) - (m + i) - 2) (by omega)
        (by omega : (m + i) + 0 + ((m + r) - (m + i) - 2) = (m + r) - 2)) = 0)
    (hcup : ∀ (j : ℕ) (hj : j + 1 < b),
      P.comp (P.atPos j P.cup (b - j - 2)
        (by omega : j + 0 + (b - j - 2) = b - 2) (by omega)) π₂ = 0)
    {g : P.Hom (m + r) b} (hg : g ∈ P.tlNormal (m + r) b) :
    (b + r < m → P.comp X (P.comp g π₂) = 0) ∧
    (∀ _heq : m = b + r, ∃ α : ℂ, P.comp X (P.comp g π₂) =
      α • P.comp X (P.comp (P.atPos b (P.nestedCap r) 0 (by omega) (by omega)) π₂)) := by
  refine tlNormal_induction (motive := fun g ↦
      (b + r < m → P.comp X (P.comp g π₂) = 0) ∧
      (∀ _heq : m = b + r, ∃ α : ℂ, P.comp X (P.comp g π₂) =
        α • P.comp X (P.comp (P.atPos b (P.nestedCap r) 0 (by omega) (by omega)) π₂)))
    ?_ ?_ ?_ ?_ hg
  · intro f hf
    have h := comp_tlNormalGen_twoBlocks P hf rfl X π₂ hcapL hcapR hcup
    refine ⟨h.left, fun heq ↦ ?_⟩
    rcases h.right heq with h0 | h1
    · exact ⟨0, by rw [zero_smul, h0]⟩
    · exact ⟨1, by rw [one_smul, h1]⟩
  · exact ⟨fun _ ↦ by rw [P.comp_zero_left, P.comp_zero_right],
      fun _ ↦ ⟨0, by rw [zero_smul, P.comp_zero_left, P.comp_zero_right]⟩⟩
  · rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨fun hlt ↦ by rw [P.comp_add_left, P.comp_add_right, hx1 hlt, hy1 hlt, add_zero],
      fun heq ↦ ?_⟩
    rcases hx2 heq with ⟨α₁, hα₁⟩; rcases hy2 heq with ⟨α₂, hα₂⟩
    exact ⟨α₁ + α₂, by rw [add_smul, P.comp_add_left, P.comp_add_right, hα₁, hα₂]⟩
  · rintro a x ⟨hx1, hx2⟩
    refine ⟨fun hlt ↦ by rw [P.comp_smul_left, P.comp_smul_right, hx1 hlt, smul_zero],
      fun heq ↦ ?_⟩
    rcases hx2 heq with ⟨α, hα⟩
    exact ⟨a * α, by rw [mul_smul, P.comp_smul_left, P.comp_smul_right, hα]⟩

end Papers.arxiv_0808_0764
