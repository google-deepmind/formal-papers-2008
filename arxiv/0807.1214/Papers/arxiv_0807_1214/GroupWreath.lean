module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Araújo and Csaba Schneider,
   "The Rank of the Endomorphism Monoid of a Partition", arXiv:0807.1214 (v1),
   https://arxiv.org/abs/0807.1214. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0807_1214.WreathMonoid
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Wreath Products of Permutation Groups (`arXiv:0807.1214v1`)

This module formalizes under standard Lean axioms the group structure and calculation identities
on the transformation wreath product $G \wr H$ of arbitrary right-acting permutation groups
$G \le \mathrm{S}(Y)$ and $H \le \mathrm{S}(Z)$, the semidirect-product isomorphism
$G \wr H \simeq G^Z \rtimes H$ (`TauCeti.PermSubgroupWreathProduct`), the specialization to full
symmetric groups (`TauCeti.WreathProduct`) and product-partition symmetry submonoids, and the
corresponding calculation and power formulas on `TauCeti.PermutationWreathProduct`, from Section 4
of João Araújo and Csaba Schneider, *The Rank of the Endomorphism Monoid of a Partition*
(`arXiv:0807.1214v1`).

## Main declarations

- **Right-acting permutation group submonoids (`Semigroup`)**: `IsPermGroupSubmonoid`,
  `instGroupOfIsPermGroupSubmonoid`, `permGroupSubmonoid_inv_unop_apply`,
  `instIsPermGroupSubmonoidSym`, `permOpToEndOp`, `permOpSubgroupSubmonoid`,
  `permOpSubgroupSubmonoid_top`, `instIsPermGroupSubmonoidPermOpSubgroup`,
  `permOpSubgroupSubmonoidMulEquiv`, `permToEndOp`, `permSubgroupSubmonoid`,
  `permSubgroupSubmonoid_top`, `instIsPermGroupSubmonoidPermSubgroup`,
  `permSubgroupSubmonoidMulEquiv`, `isPermGroupSubmonoid_partitionSymSubmonoid`.
- **Group wreath products and semidirect-product equivalences (`Semigroup`)**:
  `instGroupTransWreath`, `TransWreath.inv_base_apply`, `TransWreath.inv_top`,
  `TransWreath.mul_eq_conj`, `TransWreath.inv_eq_conj`, `TransWreath.inv_eq_wreathVartheta`,
  `TransWreath.pow_eq_list_prod_conj`, `TransWreath.projTopHom_baseHom_mul_topHom`,
  `transWreathPermSubgroupMulEquiv`, `transWreathSymMulEquivWreathProduct`,
  `partitionSymSubmonoidProdSndMulEquivWreathProduct`.
- **Semidirect-product wreath calculation and power formulas (`PermutationWreathProduct`)**:
  `inl_mul_inr_mul_inl_mul_inr`, `inl_mul_inr_inv`, `inl_mul_inr_pow`, `pow_left_eq_list_prod`,
  `pow_left_eq_finset_prod`, `map_pow_left_eq_finset_prod`.

## Source correspondence

- Section 4 (`main.tex`, lines 619–647): semidirect-product identification
  $G \wr H \cong G^m \rtimes H$ (lines 622–627, `Semigroup.transWreathPermSubgroupMulEquiv` and
  `Semigroup.transWreathSymMulEquivWreathProduct`) and Lemma 4.3 (lines 631–647)
  `(i)`–`(iii)` together with the top-projection homomorphism $\varrho : G \wr H \to H$
  (`Semigroup.TransWreath.mul_eq_conj`, `Semigroup.TransWreath.inv_eq_conj`,
  `Semigroup.TransWreath.pow_eq_list_prod_conj`,
  `Semigroup.TransWreath.projTopHom_baseHom_mul_topHom`,
  `PermutationWreathProduct.inl_mul_inr_mul_inl_mul_inr`,
  `PermutationWreathProduct.inl_mul_inr_inv`,
  `PermutationWreathProduct.inl_mul_inr_pow`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_0807_1214

namespace Semigroup

section PermGroupSubmonoids

/-- A submonoid $G \le \mathrm{T}(X)$ of right-acting transformations is a *permutation group
submonoid* if every member of $G$ acts bijectively on $X$ and $G$ is closed under set-theoretic
inverses. -/
class IsPermGroupSubmonoid {X : Type*} (G : Submonoid (Function.End X)ᵐᵒᵖ) : Prop where
  /-- Every transformation in $G$ is bijective on $X$. -/
  bijective_of_mem : ∀ ⦃f : (Function.End X)ᵐᵒᵖ⦄, f ∈ G → Function.Bijective f.unop
  /-- The inverse bijection of every member of $G$ also belongs to $G$. -/
  inv_mem : ∀ ⦃f : (Function.End X)ᵐᵒᵖ⦄ (hf : f ∈ G),
    MulOpposite.op (⇑(Equiv.ofBijective f.unop (bijective_of_mem hf)).symm : Function.End X) ∈ G

/-- Group structure on any permutation group submonoid `G ≤ (Function.End X)ᵐᵒᵖ` extending its
submonoid multiplication. -/
noncomputable instance instGroupOfIsPermGroupSubmonoid {X : Type*}
    (G : Submonoid (Function.End X)ᵐᵒᵖ) [IsPermGroupSubmonoid G] : Group G :=
  { (inferInstance : Monoid G) with
    inv := fun f ↦
      let e := Equiv.ofBijective f.1.unop (IsPermGroupSubmonoid.bijective_of_mem f.2)
      ⟨MulOpposite.op (⇑e.symm : Function.End X), IsPermGroupSubmonoid.inv_mem f.2⟩
    inv_mul_cancel := fun f ↦
      let e := Equiv.ofBijective f.1.unop (IsPermGroupSubmonoid.bijective_of_mem f.2)
      Subtype.ext (MulOpposite.unop_injective (funext e.apply_symm_apply)) }

@[simp, grind =] theorem permGroupSubmonoid_inv_unop_apply {X : Type*}
    {G : Submonoid (Function.End X)ᵐᵒᵖ} [IsPermGroupSubmonoid G] (f : G) (x : X) :
    (f⁻¹ : G).1.unop x =
      (Equiv.ofBijective f.1.unop (IsPermGroupSubmonoid.bijective_of_mem f.2)).symm x := rfl

/-- The full symmetry submonoid `Semigroup.symSubmonoid X` is a permutation group submonoid. -/
instance instIsPermGroupSubmonoidSym (X : Type*) : IsPermGroupSubmonoid (symSubmonoid X) where
  bijective_of_mem _ hf := mem_symSubmonoid_iff_bijective.mp hf
  inv_mem _ hf := mem_symSubmonoid_iff_bijective.mpr
    (Equiv.ofBijective _ (mem_symSubmonoid_iff_bijective.mp hf)).symm.bijective

/-- Canonical monoid embedding `(Equiv.Perm X)ᵐᵒᵖ →* (Function.End X)ᵐᵒᵖ` sending a right-acting
permutation `g` to `MulOpposite.op (⇑g.unop)`. -/
def permOpToEndOp (X : Type*) : (Equiv.Perm X)ᵐᵒᵖ →* (Function.End X)ᵐᵒᵖ where
  toFun g := MulOpposite.op (⇑g.unop : Function.End X)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma permOpToEndOp_def (X : Type*) (g : (Equiv.Perm X)ᵐᵒᵖ) :
    permOpToEndOp X g = MulOpposite.op (⇑g.unop : Function.End X) := rfl

@[simp, grind =] theorem permOpToEndOp_unop_apply {X : Type*} (g : (Equiv.Perm X)ᵐᵒᵖ) (x : X) :
    (permOpToEndOp X g).unop x = g.unop x := rfl

/-- `Semigroup.permOpToEndOp X` is injective. -/
theorem permOpToEndOp_injective (X : Type*) : Function.Injective (permOpToEndOp X) :=
  fun _ _ h ↦ MulOpposite.unop_injective (Equiv.ext (congrFun (congrArg MulOpposite.unop h)))

/-- Right-acting transformation submonoid of `(Function.End X)ᵐᵒᵖ` corresponding to a subgroup
`G ≤ (Equiv.Perm X)ᵐᵒᵖ`. -/
def permOpSubgroupSubmonoid {X : Type*} (G : Subgroup (Equiv.Perm X)ᵐᵒᵖ) :
    Submonoid (Function.End X)ᵐᵒᵖ :=
  G.toSubmonoid.map (permOpToEndOp X)

lemma permOpSubgroupSubmonoid_def {X : Type*} (G : Subgroup (Equiv.Perm X)ᵐᵒᵖ) :
    permOpSubgroupSubmonoid G = G.toSubmonoid.map (permOpToEndOp X) := rfl

@[simp, grind =] theorem mem_permOpSubgroupSubmonoid_iff {X : Type*}
    {G : Subgroup (Equiv.Perm X)ᵐᵒᵖ} {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ permOpSubgroupSubmonoid G ↔
      ∃ g ∈ G, MulOpposite.op (⇑g.unop : Function.End X) = f := Iff.rfl

@[simp, grind =] theorem permOpSubgroupSubmonoid_top {X : Type*} :
    permOpSubgroupSubmonoid (⊤ : Subgroup (Equiv.Perm X)ᵐᵒᵖ) = symSubmonoid X := by
  ext f
  simp only [mem_permOpSubgroupSubmonoid_iff, Subgroup.mem_top, true_and,
    mem_symSubmonoid_iff_bijective]
  exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.unop.bijective,
    fun hbij ↦ ⟨MulOpposite.op (Equiv.ofBijective f.unop hbij), rfl⟩⟩

/-- For any subgroup `G ≤ (Equiv.Perm X)ᵐᵒᵖ`, `Semigroup.permOpSubgroupSubmonoid G` is a
permutation group submonoid. -/
instance instIsPermGroupSubmonoidPermOpSubgroup {X : Type*}
    (G : Subgroup (Equiv.Perm X)ᵐᵒᵖ) : IsPermGroupSubmonoid (permOpSubgroupSubmonoid G) where
  bijective_of_mem := by rintro _ ⟨g, -, rfl⟩; exact g.unop.bijective
  inv_mem := by
    rintro _ ⟨g, hg, rfl⟩
    let e := Equiv.ofBijective (⇑g.unop) g.unop.bijective
    refine ⟨g⁻¹, G.inv_mem hg, MulOpposite.unop_injective (funext fun x ↦ ?_)⟩
    exact ((e.symm_apply_eq).mpr (g.unop.apply_symm_apply x).symm).symm

/-- Multiplicative equivalence `Semigroup.permOpSubgroupSubmonoid G ≃* G` for any subgroup
`G ≤ (Equiv.Perm X)ᵐᵒᵖ`. -/
noncomputable def permOpSubgroupSubmonoidMulEquiv {X : Type*}
    (G : Subgroup (Equiv.Perm X)ᵐᵒᵖ) : permOpSubgroupSubmonoid G ≃* G where
  toFun f :=
    ⟨MulOpposite.op (Equiv.ofBijective f.1.unop (IsPermGroupSubmonoid.bijective_of_mem f.2)), by
      rcases f.2 with ⟨g, hg, hgf⟩
      have heq : MulOpposite.op
          (Equiv.ofBijective f.1.unop (IsPermGroupSubmonoid.bijective_of_mem f.2)) = g :=
        MulOpposite.unop_injective (Equiv.ext fun x ↦
          congrFun (congrArg MulOpposite.unop hgf.symm) x)
      exact heq ▸ hg⟩
  invFun g := ⟨permOpToEndOp X g.1, ⟨g.1, g.2, rfl⟩⟩
  left_inv _ := Subtype.ext <| MulOpposite.unop_injective <| funext fun _ ↦ rfl
  right_inv _ := Subtype.ext <| MulOpposite.unop_injective <| Equiv.ext fun _ ↦ rfl
  map_mul' _ _ := Subtype.ext <| MulOpposite.unop_injective <| Equiv.ext fun _ ↦ rfl

@[simp, grind =] theorem permOpSubgroupSubmonoidMulEquiv_apply_unop {X : Type*}
    (G : Subgroup (Equiv.Perm X)ᵐᵒᵖ) (f : permOpSubgroupSubmonoid G) (x : X) :
    (permOpSubgroupSubmonoidMulEquiv G f).1.unop x = f.1.unop x := rfl

@[simp, grind =] theorem permOpSubgroupSubmonoidMulEquiv_symm_coe {X : Type*}
    (G : Subgroup (Equiv.Perm X)ᵐᵒᵖ) (g : G) :
    ((permOpSubgroupSubmonoidMulEquiv G).symm g : (Function.End X)ᵐᵒᵖ) =
      MulOpposite.op (⇑g.1.unop : Function.End X) := rfl

/-- Monoid embedding `Equiv.Perm X →* (Function.End X)ᵐᵒᵖ` sending a left-acting permutation `σ`
to the right-acting transformation `MulOpposite.op (⇑σ.symm)`. -/
def permToEndOp (X : Type*) : Equiv.Perm X →* (Function.End X)ᵐᵒᵖ where
  toFun σ := MulOpposite.op (⇑σ.symm : Function.End X)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma permToEndOp_def (X : Type*) (σ : Equiv.Perm X) :
    permToEndOp X σ = MulOpposite.op (⇑σ.symm : Function.End X) := rfl

@[simp, grind =] theorem permToEndOp_unop_apply {X : Type*} (σ : Equiv.Perm X) (x : X) :
    (permToEndOp X σ).unop x = σ.symm x := rfl

/-- `Semigroup.permToEndOp X` is injective. -/
theorem permToEndOp_injective (X : Type*) : Function.Injective (permToEndOp X) :=
  fun _ _ h ↦ Equiv.symm_bijective.injective
    (Equiv.ext (congrFun (congrArg MulOpposite.unop h)))

/-- Right-acting transformation submonoid of `(Function.End X)ᵐᵒᵖ` corresponding to a subgroup
`G ≤ Equiv.Perm X` via `σ ↦ MulOpposite.op (⇑σ.symm)`. -/
def permSubgroupSubmonoid {X : Type*} (G : Subgroup (Equiv.Perm X)) :
    Submonoid (Function.End X)ᵐᵒᵖ :=
  G.toSubmonoid.map (permToEndOp X)

lemma permSubgroupSubmonoid_def {X : Type*} (G : Subgroup (Equiv.Perm X)) :
    permSubgroupSubmonoid G = G.toSubmonoid.map (permToEndOp X) := rfl

@[simp, grind =] theorem mem_permSubgroupSubmonoid_iff {X : Type*}
    {G : Subgroup (Equiv.Perm X)} {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ permSubgroupSubmonoid G ↔
      ∃ σ ∈ G, MulOpposite.op (⇑σ.symm : Function.End X) = f := Iff.rfl

@[simp, grind =] theorem permSubgroupSubmonoid_top {X : Type*} :
    permSubgroupSubmonoid (⊤ : Subgroup (Equiv.Perm X)) = symSubmonoid X := by
  ext f
  simp only [mem_permSubgroupSubmonoid_iff, Subgroup.mem_top, true_and,
    mem_symSubmonoid_iff_bijective]
  exact ⟨fun ⟨σ, hσ⟩ ↦ hσ ▸ σ.symm.bijective,
    fun hbij ↦ ⟨(Equiv.ofBijective f.unop hbij).symm, rfl⟩⟩

/-- For any subgroup `G ≤ Equiv.Perm X`, `Semigroup.permSubgroupSubmonoid G` is a permutation
group submonoid. -/
instance instIsPermGroupSubmonoidPermSubgroup {X : Type*}
    (G : Subgroup (Equiv.Perm X)) : IsPermGroupSubmonoid (permSubgroupSubmonoid G) where
  bijective_of_mem := by rintro _ ⟨σ, -, rfl⟩; exact σ.symm.bijective
  inv_mem := by
    rintro _ ⟨σ, hσ, rfl⟩
    let e := Equiv.ofBijective (⇑σ.symm) σ.symm.bijective
    refine ⟨σ⁻¹, G.inv_mem hσ, MulOpposite.unop_injective (funext fun x ↦ ?_)⟩
    exact ((e.symm_apply_eq).mpr (σ.symm_apply_apply x).symm).symm

/-- Multiplicative equivalence `Semigroup.permSubgroupSubmonoid G ≃* G` for any subgroup
`G ≤ Equiv.Perm X`. -/
noncomputable def permSubgroupSubmonoidMulEquiv {X : Type*}
    (G : Subgroup (Equiv.Perm X)) : permSubgroupSubmonoid G ≃* G where
  toFun f :=
    ⟨(Equiv.ofBijective f.1.unop (IsPermGroupSubmonoid.bijective_of_mem f.2)).symm, by
      rcases f.2 with ⟨σ, hσ, hσf⟩
      have heq : (Equiv.ofBijective f.1.unop
          (IsPermGroupSubmonoid.bijective_of_mem f.2)).symm = σ :=
        Equiv.ext fun x ↦ (Equiv.symm_apply_eq _).mpr
          ((congrFun (congrArg MulOpposite.unop hσf) (σ x)).symm.trans (σ.symm_apply_apply x)).symm
      exact heq ▸ hσ⟩
  invFun σ := ⟨permToEndOp X σ.1, ⟨σ.1, σ.2, rfl⟩⟩
  left_inv _ := Subtype.ext <| MulOpposite.unop_injective <| funext fun _ ↦ rfl
  right_inv σ := Subtype.ext <| Equiv.ext fun x ↦
    (Equiv.symm_apply_eq _).mpr (σ.1.symm_apply_apply x).symm
  map_mul' f₁ f₂ := by
    apply Subtype.ext; apply Equiv.ext; intro x
    let b₁ := Equiv.ofBijective f₁.1.unop (IsPermGroupSubmonoid.bijective_of_mem f₁.2)
    let b₂ := Equiv.ofBijective f₂.1.unop (IsPermGroupSubmonoid.bijective_of_mem f₂.2)
    let b₁₂ := Equiv.ofBijective (f₁ * f₂).1.unop
      (IsPermGroupSubmonoid.bijective_of_mem (f₁ * f₂).2)
    have hb : b₁₂ = b₂ * b₁ := Equiv.ext fun _ ↦ rfl
    change b₁₂.symm x = (b₁.symm * b₂.symm) x
    rw [hb]; rfl

@[simp, grind =] theorem permSubgroupSubmonoidMulEquiv_coe {X : Type*}
    (G : Subgroup (Equiv.Perm X)) (f : permSubgroupSubmonoid G) :
    (permSubgroupSubmonoidMulEquiv G f : Equiv.Perm X) =
      (Equiv.ofBijective f.1.unop (IsPermGroupSubmonoid.bijective_of_mem f.2)).symm := rfl

@[simp, grind =] theorem permSubgroupSubmonoidMulEquiv_symm_coe_unop {X : Type*}
    (G : Subgroup (Equiv.Perm X)) (σ : G) (x : X) :
    ((permSubgroupSubmonoidMulEquiv G).symm σ : (Function.End X)ᵐᵒᵖ).unop x = σ.1.symm x := rfl

/-- On a finite type $X$ equipped with a partition $\mathcal{P}$, the partition symmetry submonoid
`Semigroup.partitionSymSubmonoid P` is a permutation group submonoid. -/
theorem isPermGroupSubmonoid_partitionSymSubmonoid {X : Type*} [Finite X] {P : Set (Set X)}
    (hP : Setoid.IsPartition P) : IsPermGroupSubmonoid (partitionSymSubmonoid P) where
  bijective_of_mem _ hf := mem_symSubmonoid_iff_bijective.mp hf.2
  inv_mem f hf := by
    let e := Equiv.ofBijective f.unop (mem_symSubmonoid_iff_bijective.mp hf.2)
    have hg : MulOpposite.op e ∈ partitionSymGroup P :=
      (mem_partitionSymGroup_iff_of_finite hP).mpr hf.1
    exact ⟨hg.2, mem_symSubmonoid_iff_bijective.mpr e.symm.bijective⟩

end PermGroupSubmonoids

section GroupWreath

/-- Group structure on `Semigroup.TransWreath G H` for right-acting permutation group submonoids
`G ≤ (Function.End Y)ᵐᵒᵖ` and `H ≤ (Function.End Z)ᵐᵒᵖ`. -/
noncomputable instance instGroupTransWreath {Y Z : Type*}
    {G : Submonoid (Function.End Y)ᵐᵒᵖ} {H : Submonoid (Function.End Z)ᵐᵒᵖ}
    [IsPermGroupSubmonoid G] [IsPermGroupSubmonoid H] : Group (TransWreath G H) :=
  { (inferInstance : Monoid (TransWreath G H)) with
    inv := fun w ↦ ⟨fun z ↦ (w.base ((w.top⁻¹).1.unop z))⁻¹, w.top⁻¹⟩
    inv_mul_cancel := fun w ↦ TransWreath.ext
      (funext fun z ↦ inv_mul_cancel (w.base ((w.top⁻¹).1.unop z))) (inv_mul_cancel w.top) }

namespace TransWreath

section Projection
variable {Y Z : Type*} {S : Submonoid (Function.End Y)ᵐᵒᵖ} {R : Submonoid (Function.End Z)ᵐᵒᵖ}

/-- The top projection homomorphism $\varrho$ sends a factored element $\pi \sigma$ to $\sigma$. -/
@[grind =] theorem projTopHom_baseHom_mul_topHom (π : Z → S) (σ : R) :
    projTopHom (baseHom π * topHom σ) = σ := by
  simp

end Projection

section GroupCalculationIdentities
variable {Y Z : Type*} {G : Submonoid (Function.End Y)ᵐᵒᵖ} {H : Submonoid (Function.End Z)ᵐᵒᵖ}
  [IsPermGroupSubmonoid G] [IsPermGroupSubmonoid H]

@[simp, grind =] theorem inv_base_apply (w : TransWreath G H) (z : Z) :
    (w⁻¹).base z = (w.base ((w.top⁻¹).1.unop z))⁻¹ := rfl

@[simp, grind =] theorem inv_top (w : TransWreath G H) : (w⁻¹).top = w.top⁻¹ := rfl

/-- Multiplication formula $\pi_1 \sigma_1 \pi_2 \sigma_2 = \pi_1 (\pi_2)^{\sigma_1^{-1}} \sigma_1
\sigma_2$ in `Semigroup.TransWreath G H`. -/
theorem mul_eq_conj (π₁ π₂ : Z → G) (σ₁ σ₂ : H) :
    (baseHom π₁ * topHom σ₁) * (baseHom π₂ * topHom σ₂) =
      baseHom π₁ * (topHom σ₁ * baseHom π₂ * (topHom σ₁)⁻¹) * (topHom σ₁ * topHom σ₂) := by
  simp only [mul_assoc, inv_mul_cancel_left]

/-- Inversion formula $(\pi \sigma)^{-1} = (\pi^{-1})^\sigma \sigma^{-1}$ in
`Semigroup.TransWreath G H`. -/
theorem inv_eq_conj (π : Z → G) (σ : H) : (baseHom π * topHom σ)⁻¹ =
      ((topHom σ)⁻¹ * (baseHom π)⁻¹ * topHom σ) * (topHom σ)⁻¹ := by
  rw [mul_inv_rev]; simp only [mul_assoc, mul_inv_cancel, mul_one]

/-- Inversion formula in `Semigroup.TransWreath G H` expressed via `Semigroup.wreathVartheta`. -/
theorem inv_eq_wreathVartheta (π : Z → G) (σ : H) :
    (baseHom π * topHom σ)⁻¹ =
      baseHom (wreathVartheta G H σ⁻¹ π⁻¹) * topHom σ⁻¹ := by
  rw [baseHom_mul_topHom, baseHom_mul_topHom]; rfl

/-- Power formula $(\pi \sigma)^n = \pi \pi^{\sigma^{-1}} \cdots \pi^{\sigma^{-(n-1)}} \sigma^n$ in
`Semigroup.TransWreath G H`. -/
theorem pow_eq_list_prod_conj (π : Z → G) (σ : H) (n : ℕ) :
    (baseHom π * topHom σ) ^ n =
      (((List.range n).map fun k ↦
        topHom (σ ^ k) * baseHom π * (topHom (σ ^ k))⁻¹).prod) * topHom (σ ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, pow_succ, map_mul]
    simp only [mul_assoc, inv_mul_cancel_left]

end GroupCalculationIdentities
end TransWreath

section TauCetiEquivalences
variable {Y Z : Type*}

/-- Multiplicative equivalence between `TransWreath (permSubgroupSubmonoid G)
(permSubgroupSubmonoid H)` and the semidirect product
`TauCeti.PermSubgroupWreathProduct G Z H` ($G^Z \rtimes H$) for arbitrary permutation subgroups
`G ≤ Equiv.Perm Y` and `H ≤ Equiv.Perm Z`. -/
noncomputable def transWreathPermSubgroupMulEquiv
    (G : Subgroup (Equiv.Perm Y)) (H : Subgroup (Equiv.Perm Z)) :
    TransWreath (permSubgroupSubmonoid G) (permSubgroupSubmonoid H) ≃*
      TauCeti.PermSubgroupWreathProduct G Z H where
  toFun w :=
    ⟨fun z ↦ permSubgroupSubmonoidMulEquiv G (w.base z),
      permSubgroupSubmonoidMulEquiv H w.top⟩
  invFun v :=
    ⟨fun z ↦ (permSubgroupSubmonoidMulEquiv G).symm (v.left z),
      (permSubgroupSubmonoidMulEquiv H).symm v.right⟩
  left_inv w := TransWreath.ext
    (funext fun z ↦ (permSubgroupSubmonoidMulEquiv G).symm_apply_apply (w.base z))
    ((permSubgroupSubmonoidMulEquiv H).symm_apply_apply w.top)
  right_inv v := SemidirectProduct.ext
    (funext fun z ↦ (permSubgroupSubmonoidMulEquiv G).apply_symm_apply (v.left z))
    ((permSubgroupSubmonoidMulEquiv H).apply_symm_apply v.right)
  map_mul' w₁ w₂ := by
    apply SemidirectProduct.ext
    · funext z
      rw [TauCeti.PermutationWreathProduct.mul_left]
      dsimp only
      rw [TransWreath.mul_base_apply, map_mul]
      rfl
    · exact map_mul (permSubgroupSubmonoidMulEquiv H) w₁.top w₂.top

@[simp, grind =] theorem transWreathPermSubgroupMulEquiv_left
    (G : Subgroup (Equiv.Perm Y)) (H : Subgroup (Equiv.Perm Z))
    (w : TransWreath (permSubgroupSubmonoid G) (permSubgroupSubmonoid H)) (z : Z) :
    ((transWreathPermSubgroupMulEquiv G H w).left z : Equiv.Perm Y) =
      (Equiv.ofBijective (w.base z).1.unop
        (IsPermGroupSubmonoid.bijective_of_mem (w.base z).2)).symm := rfl

@[simp, grind =] theorem transWreathPermSubgroupMulEquiv_right
    (G : Subgroup (Equiv.Perm Y)) (H : Subgroup (Equiv.Perm Z))
    (w : TransWreath (permSubgroupSubmonoid G) (permSubgroupSubmonoid H)) :
    ((transWreathPermSubgroupMulEquiv G H w).right : Equiv.Perm Z) =
      (Equiv.ofBijective w.top.1.unop
        (IsPermGroupSubmonoid.bijective_of_mem w.top.2)).symm := rfl

@[simp, grind =] theorem transWreathPermSubgroupMulEquiv_symm_base_unop
    (G : Subgroup (Equiv.Perm Y)) (H : Subgroup (Equiv.Perm Z))
    (v : TauCeti.PermSubgroupWreathProduct G Z H) (z : Z) (y : Y) :
    (((transWreathPermSubgroupMulEquiv G H).symm v).base z).1.unop y =
      (v.left z : Equiv.Perm Y).symm y := rfl

@[simp, grind =] theorem transWreathPermSubgroupMulEquiv_symm_top_unop
    (G : Subgroup (Equiv.Perm Y)) (H : Subgroup (Equiv.Perm Z))
    (v : TauCeti.PermSubgroupWreathProduct G Z H) (z : Z) :
    ((transWreathPermSubgroupMulEquiv G H).symm v).top.1.unop z =
      (v.right : Equiv.Perm Z).symm z := rfl

/-- Multiplicative equivalence between `TransWreath (symSubmonoid Y) (symSubmonoid Z)` and
`TauCeti.WreathProduct (Equiv.Perm Y) Z`. -/
noncomputable def transWreathSymMulEquivWreathProduct :
    TransWreath (symSubmonoid Y) (symSubmonoid Z) ≃* TauCeti.WreathProduct (Equiv.Perm Y) Z where
  toFun w :=
    ⟨fun z ↦ (Equiv.ofBijective (w.base z).1.unop
        (mem_symSubmonoid_iff_bijective.mp (w.base z).2)).symm,
      (Equiv.ofBijective w.top.1.unop (mem_symSubmonoid_iff_bijective.mp w.top.2)).symm⟩
  invFun v :=
    ⟨fun z ↦ ⟨MulOpposite.op (⇑(v.left z).symm : Function.End Y),
        mem_symSubmonoid_iff_bijective.mpr (v.left z).symm.bijective⟩,
      ⟨MulOpposite.op (⇑v.right.symm : Function.End Z),
        mem_symSubmonoid_iff_bijective.mpr v.right.symm.bijective⟩⟩
  left_inv _ := TransWreath.ext
    (funext fun _ ↦ Subtype.ext <| MulOpposite.unop_injective <| funext fun _ ↦ rfl)
    (Subtype.ext <| MulOpposite.unop_injective <| funext fun _ ↦ rfl)
  right_inv v := SemidirectProduct.ext
    (funext fun z ↦ Equiv.ext fun y ↦
      (Equiv.symm_apply_eq _).mpr ((v.left z).symm_apply_apply y).symm)
    (Equiv.ext fun z ↦ (Equiv.symm_apply_eq _).mpr (v.right.symm_apply_apply z).symm)
  map_mul' w₁ w₂ := by
    let e₁ := Equiv.ofBijective w₁.top.1.unop (mem_symSubmonoid_iff_bijective.mp w₁.top.2)
    let e₂ := Equiv.ofBijective w₂.top.1.unop (mem_symSubmonoid_iff_bijective.mp w₂.top.2)
    apply SemidirectProduct.ext
    · funext z; rw [TauCeti.PermutationWreathProduct.mul_left]; apply Equiv.ext; intro y
      let b₁ := Equiv.ofBijective (w₁.base z).1.unop
        (mem_symSubmonoid_iff_bijective.mp (w₁.base z).2)
      let b₂ := Equiv.ofBijective (w₂.base (w₁.top.1.unop z)).1.unop
        (mem_symSubmonoid_iff_bijective.mp (w₂.base (w₁.top.1.unop z)).2)
      let b₁₂ := Equiv.ofBijective ((w₁ * w₂).base z).1.unop
        (mem_symSubmonoid_iff_bijective.mp ((w₁ * w₂).base z).2)
      have hb_eq : b₁₂ = b₂ * b₁ := Equiv.ext fun _ ↦ rfl
      have hsmul : (e₁.symm⁻¹ • z : Z) = w₁.top.1.unop z := rfl
      change b₁₂.symm y = b₁.symm ((Equiv.ofBijective (w₂.base (e₁.symm⁻¹ • z)).1.unop
        (mem_symSubmonoid_iff_bijective.mp (w₂.base (e₁.symm⁻¹ • z)).2)).symm y)
      rw [hsmul, hb_eq]; rfl
    · apply Equiv.ext; intro z
      let e₁₂ := Equiv.ofBijective (w₁ * w₂).top.1.unop
        (mem_symSubmonoid_iff_bijective.mp (w₁ * w₂).top.2)
      have he_eq : e₁₂ = e₂ * e₁ := Equiv.ext fun _ ↦ rfl
      change e₁₂.symm z = (e₁.symm * e₂.symm) z; rw [he_eq]; rfl

@[simp, grind =] theorem transWreathSymMulEquivWreathProduct_left
    (w : TransWreath (symSubmonoid Y) (symSubmonoid Z)) (z : Z) :
    (transWreathSymMulEquivWreathProduct w).left z =
      (Equiv.ofBijective (w.base z).1.unop
        (mem_symSubmonoid_iff_bijective.mp (w.base z).2)).symm := rfl

@[simp, grind =] theorem transWreathSymMulEquivWreathProduct_right
    (w : TransWreath (symSubmonoid Y) (symSubmonoid Z)) :
    (transWreathSymMulEquivWreathProduct w).right =
      (Equiv.ofBijective w.top.1.unop (mem_symSubmonoid_iff_bijective.mp w.top.2)).symm := rfl

@[simp, grind =] theorem transWreathSymMulEquivWreathProduct_symm_base_unop
    (v : TauCeti.WreathProduct (Equiv.Perm Y) Z) (z : Z) (y : Y) :
    ((transWreathSymMulEquivWreathProduct.symm v).base z).1.unop y = (v.left z).symm y := rfl

@[simp, grind =] theorem transWreathSymMulEquivWreathProduct_symm_top_unop
    (v : TauCeti.WreathProduct (Equiv.Perm Y) Z) (z : Z) :
    (transWreathSymMulEquivWreathProduct.symm v).top.1.unop z = v.right.symm z := rfl

/-- Multiplicative equivalence `partitionSymSubmonoid (prodSndPartition Y Z) ≃*
TauCeti.WreathProduct (Equiv.Perm Y) Z` when $Y$ is nonempty and $Y, Z$ are finite. -/
noncomputable def partitionSymSubmonoidProdSndMulEquivWreathProduct [Nonempty Y] [Finite Y]
    [Finite Z] :
    partitionSymSubmonoid (Setoid.prodSndPartition Y Z) ≃*
      TauCeti.WreathProduct (Equiv.Perm Y) Z :=
  (MulEquiv.submonoidCongr partitionSymSubmonoid_prodSndPartition).trans <|
    TransWreath.mulEquivWreathSubmonoid.symm.trans transWreathSymMulEquivWreathProduct

end TauCetiEquivalences
end GroupWreath
end Semigroup

namespace PermutationWreathProduct

private lemma list_prod_map_range_eq_finset_prod {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).prod = ∏ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, Finset.prod_range_succ, ih]

/-- Product formula $(\pi_1 \sigma_1)(\pi_2 \sigma_2) = \pi_1 (\sigma_1 \pi_2 \sigma_1^{-1})
(\sigma_1 \sigma_2)$ in `TauCeti.PermutationWreathProduct D Q X`. -/
theorem inl_mul_inr_mul_inl_mul_inr {D Q X : Type*} [Group D] [Group Q] [MulAction Q X]
    (π₁ π₂ : X → D) (σ₁ σ₂ : Q) :
    (SemidirectProduct.inl π₁ * SemidirectProduct.inr σ₁ :
      TauCeti.PermutationWreathProduct D Q X) *
      (SemidirectProduct.inl π₂ * SemidirectProduct.inr σ₂) =
    SemidirectProduct.inl π₁ *
      (SemidirectProduct.inr σ₁ * SemidirectProduct.inl π₂ * (SemidirectProduct.inr σ₁)⁻¹) *
      (SemidirectProduct.inr σ₁ * SemidirectProduct.inr σ₂) := by
  simp only [mul_assoc, inv_mul_cancel_left]

/-- Inversion formula $(\pi \sigma)^{-1} = ((\sigma^{-1}) \pi^{-1} \sigma) \sigma^{-1}$ in
`TauCeti.PermutationWreathProduct D Q X`. -/
theorem inl_mul_inr_inv {D Q X : Type*} [Group D] [Group Q] [MulAction Q X]
    (π : X → D) (σ : Q) :
    (SemidirectProduct.inl π * SemidirectProduct.inr σ :
      TauCeti.PermutationWreathProduct D Q X)⁻¹ =
    ((SemidirectProduct.inr σ)⁻¹ * (SemidirectProduct.inl π)⁻¹ * SemidirectProduct.inr σ) *
      (SemidirectProduct.inr σ)⁻¹ := by
  rw [mul_inv_rev]; simp only [mul_assoc, mul_inv_cancel, mul_one]

/-- Power formula $(\pi \sigma)^n = \prod_{k=0}^{n-1} (\sigma^k \pi \sigma^{-k}) \cdot \sigma^n$
in `TauCeti.PermutationWreathProduct D Q X`. -/
theorem inl_mul_inr_pow {D Q X : Type*} [Group D] [Group Q] [MulAction Q X]
    (π : X → D) (σ : Q) (n : ℕ) :
    (SemidirectProduct.inl π * SemidirectProduct.inr σ :
      TauCeti.PermutationWreathProduct D Q X) ^ n =
    (((List.range n).map fun k ↦
      SemidirectProduct.inr (σ ^ k) * SemidirectProduct.inl π *
        (SemidirectProduct.inr (σ ^ k))⁻¹).prod) *
      SemidirectProduct.inr (σ ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, pow_succ, map_mul]
    simp only [mul_assoc, inv_mul_cancel_left]

/-- Base coordinate of $w^n$ in `TauCeti.PermutationWreathProduct D Q X` over `List.range n`. -/
theorem pow_left_eq_list_prod {D Q X : Type*} [Group D] [Group Q] [MulAction Q X]
    (w : TauCeti.PermutationWreathProduct D Q X) (n : ℕ) (x : X) :
    (w ^ n).left x = ((List.range n).map fun k ↦ w.left ((w.right⁻¹ ^ k) • x)).prod := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hright : (w ^ n).right = w.right ^ n := map_pow SemidirectProduct.rightHom w n
    rw [pow_succ, TauCeti.PermutationWreathProduct.mul_left, ih, hright, ← inv_pow,
      List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]

/-- When $D$ is commutative, `(w ^ n).left x = ∏ k ∈ Finset.range n, w.left ((w.right⁻¹ ^ k) • x)`.
-/
theorem pow_left_eq_finset_prod {D Q X : Type*} [CommGroup D] [Group Q] [MulAction Q X]
    (w : TauCeti.PermutationWreathProduct D Q X) (n : ℕ) (x : X) :
    (w ^ n).left x = ∏ k ∈ Finset.range n, w.left ((w.right⁻¹ ^ k) • x) := by
  rw [pow_left_eq_list_prod, list_prod_map_range_eq_finset_prod]

/-- Image of `(w ^ n).left x` under $\varphi : D \to M$ into a commutative monoid $M$, written over
`Finset.range n`. -/
theorem map_pow_left_eq_finset_prod {D Q X M : Type*} [Group D] [Group Q] [MulAction Q X]
    [CommMonoid M] (φ : D →* M) (w : TauCeti.PermutationWreathProduct D Q X) (n : ℕ) (x : X) :
    φ ((w ^ n).left x) = ∏ k ∈ Finset.range n, φ (w.left ((w.right⁻¹ ^ k) • x)) := by
  rw [pow_left_eq_list_prod, map_list_prod, List.map_map, list_prod_map_range_eq_finset_prod]; rfl

end PermutationWreathProduct

end Papers.arxiv_0807_1214
