module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Ren, Ni Cao, "Finding Short Cycles in
   an Embedded Graph in Polynomial Time", arXiv:0807.1620, https://arxiv.org/abs/0807.1620.
   Original paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0807_1620.Defs
public import PaperLib.Combinatorics.SurfaceEmbedding.Basic
public import PaperLib.Combinatorics.SurfaceEmbedding.Examples
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Deck
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.FundamentalGroup.Basic
public import TauCeti.Topology.Circle.Loop
public import TauCeti.Topology.MappingSpace.FreeLoop
public import Mathlib.Topology.Homotopy.Lifting

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projective-Plane Embeddings, Covering Monodromy, and Contractible Cycles

This module connects the combinatorial generalized embedding schemes $\Pi = (\pi, \lambda)$ of
Ren and Cao (`arXiv:0807.1620`) to genuine topological graph embeddings in the real projective
plane $\mathbb{RP}^2$ (`TauCeti.RealProjectiveSpace 2`):

1. **Projective-plane drawings (`RP2Drawing`, `RP2Drawing.IsTopologicalEmbedding`)**: maps
   vertices injectively into `RealProjectiveSpace 2` with chosen unit-sphere lifts on $S^2$,
   continuous edge paths respecting direction reversal, and a compatible rotation system.
2. **Covering-lift edge signature (`RP2Drawing.edgeDirSign`, `RP2Drawing.edgeSign`,
   `RP2Drawing.toScheme`)**: defines the `ℤˣ`-valued edge signature via the monodromy of the
   antipodal covering map `RealProjectiveSpace.mk 2 : S² → RP²` and lifts walks to paths
   (`RP2Drawing.walkPath`, `RP2Drawing.monodromy_walkPath`).
3. **Contractible-cycle equivalence (`isTwosided_iff_cycleLoop_mem_contractibleLoops`)**: proves
   for every simple cycle `γ` and representative walk `c` that `γ` is `Φ.toScheme`-twosided if
   and only if the circle loop `(Φ.walkPath c).toCircle` lies in
   `TauCeti.contractibleLoops (RealProjectiveSpace 2)`, yielding the conditional projective-plane
   corollary (`corollary_shortestContractible_rp2_of_theoremB`).
4. **Concrete witnesses (`rp2C6ChordGraph`, `exists_rp2Drawing_c6Chord_contractible_witness`)**:
   explicitly embeds $C_6 + \{0, 3\}$ crossing-free in `RealProjectiveSpace 2` and links
   `SimpleGraph.completeGraphFin4SurfaceEmbedding` with an upper-hemisphere drawing of $K_4$.

## Source correspondence

`main.tex` (`arXiv:0807.1620`, Section 1, Corollary):
* Projective-plane identification of $\Pi$-twosided cycles with contractible cycles and the
  resulting polynomial-time shortest contractible cycle corollary.
-/

public section

namespace Papers.arxiv_0807_1620

open Metric SimpleGraph TauCeti
open scoped unitInterval

/-! ### 1. Projective-Plane Drawings and Covering-Lift Edge Signatures -/

section RP2Drawings

/-- A topological graph drawing `Φ` of a simple graph `G` in `TauCeti.RealProjectiveSpace 2`,
carrying injective vertex placements `embV`, unit-sphere lifts `liftV` on $S^2$, symmetric
edge paths `edgePath`, and a vertex rotation system `rot`. -/
@[ext]
structure RP2Drawing {V : Type*} (G : SimpleGraph V) where
  /-- Placement of each vertex in `RealProjectiveSpace 2`. -/
  embV : V → RealProjectiveSpace 2
  /-- Vertex placements are pairwise distinct. -/
  embV_inj : Function.Injective embV
  /-- Chosen unit-sphere lift of each vertex placement in $S^2$. -/
  liftV : V → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  /-- Each chosen sphere lift projects to the corresponding vertex placement. -/
  mk_liftV : ∀ v : V, RealProjectiveSpace.mk 2 (liftV v) = embV v
  /-- Continuous path in `RealProjectiveSpace 2` realizing each directed edge. -/
  edgePath : ∀ {u v : V}, G.Adj u v → Path (embV u) (embV v)
  /-- Reversing an adjacency reverses the edge path. -/
  edgePath_symm : ∀ {u v : V} (h : G.Adj u v), edgePath h.symm = (edgePath h).symm
  /-- Cyclic rotation permutation on darts of `G`. -/
  rot : Equiv.Perm G.Dart
  /-- Witness that `rot` is a valid graph rotation system on `G`. -/
  isGraphRotation : G.IsGraphRotation rot

/-- A drawing `Φ : RP2Drawing G` is a **topological embedding** (crossing-free) if each edge
path is injective, no interior point of an edge path meets any vertex placement, and distinct
edges meet only at shared endpoints. -/
def RP2Drawing.IsTopologicalEmbedding {V : Type*} {G : SimpleGraph V}
    (Φ : RP2Drawing G) : Prop :=
  (∀ {u v : V} (h : G.Adj u v), Function.Injective (Φ.edgePath h)) ∧
  (∀ {u v : V} (h : G.Adj u v) (t : unitInterval) (w : V),
    Φ.edgePath h t = Φ.embV w → (w = u ∧ t = 0) ∨ (w = v ∧ t = 1)) ∧
  (∀ {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
    s(u₁, v₁) ≠ s(u₂, v₂) → ∀ t₁ t₂ : unitInterval,
      Φ.edgePath h₁ t₁ = Φ.edgePath h₂ t₂ → (t₁ = 0 ∨ t₁ = 1) ∧ (t₂ = 0 ∨ t₂ = 1))

lemma RP2Drawing.isTopologicalEmbedding_def {V : Type*} {G : SimpleGraph V}
    (Φ : RP2Drawing G) :
    Φ.IsTopologicalEmbedding =
      ((∀ {u v : V} (h : G.Adj u v), Function.Injective (Φ.edgePath h)) ∧
       (∀ {u v : V} (h : G.Adj u v) (t : unitInterval) (w : V),
         Φ.edgePath h t = Φ.embV w → (w = u ∧ t = 0) ∨ (w = v ∧ t = 1)) ∧
       (∀ {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
         s(u₁, v₁) ≠ s(u₂, v₂) → ∀ t₁ t₂ : unitInterval,
           Φ.edgePath h₁ t₁ = Φ.edgePath h₂ t₂ → (t₁ = 0 ∨ t₁ = 1) ∧ (t₂ = 0 ∨ t₂ = 1))) := by
  rfl

variable {V : Type*} {G : SimpleGraph V} (Φ : RP2Drawing G)

/-- Directed edge signature `edgeDirSign h ∈ {1, -1}` obtained by lifting `Φ.edgePath h` from
`Φ.liftV u` to the fiber over `Φ.embV v` via `(RealProjectiveSpace.isCoveringMap_mk 2).monodromy`:
`+1` when the lifted endpoint equals `Φ.liftV v`, and `-1` when it equals `-Φ.liftV v`. -/
noncomputable def RP2Drawing.edgeDirSign {u v : V} (h : G.Adj u v) : ℤˣ :=
  let _ := Classical.decEq (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  if ((RealProjectiveSpace.isCoveringMap_mk 2).monodromy (.mk (Φ.edgePath h))
      ⟨Φ.liftV u, Φ.mk_liftV u⟩ : _) = Φ.liftV v
  then 1 else -1

private lemma rp2_sphere_smul_eq_iff (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (s : ℤˣ) (h : x = y ∨ x = -y) :
    (let _ := Classical.decEq (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
     if x = y then (1 : ℤˣ) else -1) = s ↔ x = s • y := by
  have hne : y ≠ -y := ne_neg_of_mem_sphere ℝ one_ne_zero y
  rcases h with rfl | rfl
  · simp only [↓reduceIte]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp
    · simp only [TauCeti.Sphere.neg_one_smul]
      exact ⟨fun h1 ↦ absurd h1 (by decide), fun h2 ↦ (hne h2).elim⟩
  · simp only [hne.symm, ↓reduceIte]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp only [one_smul]
      exact ⟨fun h1 ↦ absurd h1 (by decide), fun h2 ↦ (hne.symm h2).elim⟩
    · simp

/-- Exact monodromy characterization of `RP2Drawing.edgeDirSign`: the monodromy of
`Φ.edgePath h` sends the chosen lift `Φ.liftV u` to `(Φ.edgeDirSign h) • Φ.liftV v`. -/
theorem RP2Drawing.edgeDirSign_eq_iff {u v : V} (h : G.Adj u v) (s : ℤˣ) :
    Φ.edgeDirSign h = s ↔
      ((RealProjectiveSpace.isCoveringMap_mk 2).monodromy (.mk (Φ.edgePath h))
        ⟨Φ.liftV u, Φ.mk_liftV u⟩ : _) = s • Φ.liftV v := by
  let endPt := (RealProjectiveSpace.isCoveringMap_mk 2).monodromy (.mk (Φ.edgePath h))
    ⟨Φ.liftV u, Φ.mk_liftV u⟩
  have hmk : RealProjectiveSpace.mk 2 (endPt : _) = RealProjectiveSpace.mk 2 (Φ.liftV v) :=
    endPt.2.trans (Φ.mk_liftV v).symm
  have hor := (RealProjectiveSpace.mk_eq_mk_iff 2 _ _).mp hmk
  rw [RP2Drawing.edgeDirSign]
  convert rp2_sphere_smul_eq_iff (endPt : _) (Φ.liftV v) s hor

/-- Monodromy along `Φ.edgePath h` evaluates to `Φ.edgeDirSign h • Φ.liftV v`. -/
theorem RP2Drawing.monodromy_edgePath {u v : V} (h : G.Adj u v) :
    ((RealProjectiveSpace.isCoveringMap_mk 2).monodromy (.mk (Φ.edgePath h))
      ⟨Φ.liftV u, Φ.mk_liftV u⟩ : _) = Φ.edgeDirSign h • Φ.liftV v :=
  (Φ.edgeDirSign_eq_iff h (Φ.edgeDirSign h)).mp rfl

/-- Directed edge signs are symmetric: reversing an edge preserves `edgeDirSign`. -/
theorem RP2Drawing.edgeDirSign_symm {u v : V} (h : G.Adj u v) :
    Φ.edgeDirSign h.symm = Φ.edgeDirSign h := by
  let cov := RealProjectiveSpace.isCoveringMap_mk 2
  let Γ : C(unitInterval, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    cov.liftPath (Φ.edgePath h) (Φ.liftV u) ((Φ.edgePath h).source.trans (Φ.mk_liftV u).symm)
  have hΓ_lifts : RealProjectiveSpace.mk 2 ∘ Γ = Φ.edgePath h := cov.liftPath_lifts ..
  have hΓ_zero : Γ 0 = Φ.liftV u := cov.liftPath_zero ..
  have hΓ_one : Γ 1 = Φ.edgeDirSign h • Φ.liftV v :=
    (cov.monodromy_eq_apply_one (e := ⟨Φ.liftV u, Φ.mk_liftV u⟩) hΓ_lifts hΓ_zero).symm.trans
      (Φ.monodromy_edgePath h)
  let s : ℤˣ := Φ.edgeDirSign h
  let Γ' : C(unitInterval, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun t ↦ s • Γ (σ t),
      (continuous_const_smul s).comp (Γ.continuous.comp unitInterval.continuous_symm)⟩
  have hΓ'_lifts : RealProjectiveSpace.mk 2 ∘ Γ' = Φ.edgePath h.symm := by
    ext t
    have hmk : RealProjectiveSpace.mk 2 (s • Γ (σ t)) = RealProjectiveSpace.mk 2 (Γ (σ t)) := by
      rcases Int.units_eq_one_or s with hs | hs <;> simp [hs]
    rw [Function.comp_apply]
    change RealProjectiveSpace.mk 2 (s • Γ (σ t)) = (Φ.edgePath h.symm) t
    rw [hmk, Φ.edgePath_symm h, Path.symm_apply]
    exact congr_fun hΓ_lifts (σ t)
  have hΓ'_zero : Γ' 0 = Φ.liftV v := by
    change s • Γ (σ 0) = Φ.liftV v
    rw [unitInterval.symm_zero, hΓ_one, ← mul_smul, Int.units_mul_self, one_smul]
  have hΓ'_one : Γ' 1 = s • Φ.liftV u := by
    change s • Γ (σ 1) = s • Φ.liftV u
    rw [unitInterval.symm_one, hΓ_zero]
  exact (Φ.edgeDirSign_eq_iff h.symm s).mpr
    ((cov.monodromy_eq_apply_one (e := ⟨Φ.liftV v, Φ.mk_liftV v⟩) hΓ'_lifts hΓ'_zero).trans
      hΓ'_one)

/-- Undirected `ℤˣ`-valued edge signature induced by `Φ` on `Sym2 V` via `Sym2.lift`
(taking `+1` on non-edges). -/
noncomputable def RP2Drawing.edgeSign : Sym2 V → ℤˣ :=
  Sym2.lift ⟨fun u v ↦
    let _ := Classical.propDecidable (G.Adj u v)
    if h : G.Adj u v then Φ.edgeDirSign h else 1,
    fun u v ↦ by
      classical
      dsimp only
      by_cases h : G.Adj u v
      · simp [h, h.symm, Φ.edgeDirSign_symm h]
      · have h' : ¬ G.Adj v u := fun hvu ↦ h hvu.symm
        simp [h, h']⟩

lemma RP2Drawing.edgeSign_def :
    Φ.edgeSign =
      Sym2.lift ⟨fun u v ↦
        let _ := Classical.propDecidable (G.Adj u v)
        if h : G.Adj u v then Φ.edgeDirSign h else 1,
        fun u v ↦ by
          classical
          dsimp only
          by_cases h : G.Adj u v
          · simp [h, h.symm, Φ.edgeDirSign_symm h]
          · have h' : ¬ G.Adj v u := fun hvu ↦ h hvu.symm
            simp [h, h']⟩ := by
  rfl

@[simp]
lemma RP2Drawing.edgeSign_mk {u v : V} (h : G.Adj u v) :
    Φ.edgeSign s(u, v) = Φ.edgeDirSign h := by
  classical
  rw [RP2Drawing.edgeSign_def, Sym2.lift_mk]
  change (if h' : G.Adj u v then Φ.edgeDirSign h' else 1) = Φ.edgeDirSign h
  simp [h]

lemma RP2Drawing.edgeSign_eq_one_of_not_adj {u v : V} (h : ¬ G.Adj u v) :
    Φ.edgeSign s(u, v) = 1 := by
  classical
  rw [RP2Drawing.edgeSign_def, Sym2.lift_mk]
  change (if h' : G.Adj u v then Φ.edgeDirSign h' else 1) = 1
  simp [h]

/-- The generalized embedding scheme `Π = (Φ.rot, Φ.edgeSign)` induced on `G` by an
`RP²`-drawing `Φ`. -/
noncomputable def RP2Drawing.toScheme : GeneralizedEmbeddingScheme G where
  rot := Φ.rot
  isGraphRotation := Φ.isGraphRotation
  sig := Φ.edgeSign

lemma RP2Drawing.toScheme_rot : Φ.toScheme.rot = Φ.rot := by rfl

@[simp]
lemma RP2Drawing.toScheme_sig : Φ.toScheme.sig = Φ.edgeSign := by rfl

end RP2Drawings

/-! ### 2. Walk Paths, Covering Monodromy, and Contractible-Cycle Equivalence -/

section MonodromyAndContractibility

variable {V : Type*} {G : SimpleGraph V} (Φ : RP2Drawing G)

/-- Concatenate the `RP²` edge paths of `Φ` along a graph walk `p : G.Walk u v`. -/
noncomputable def RP2Drawing.walkPath : ∀ {u v : V}, G.Walk u v → Path (Φ.embV u) (Φ.embV v)
  | u, _, .nil => Path.refl (Φ.embV u)
  | _, _, .cons h p => (Φ.edgePath h).trans (walkPath p)

@[simp]
lemma RP2Drawing.walkPath_nil (u : V) :
    Φ.walkPath (.nil : G.Walk u u) = Path.refl (Φ.embV u) := by rfl

@[simp]
lemma RP2Drawing.walkPath_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    Φ.walkPath (.cons h p) = (Φ.edgePath h).trans (Φ.walkPath p) := by rfl

/-- Monodromy of `RealProjectiveSpace.mk 2` along `Φ.walkPath p` multiplies the endpoint lift
`Φ.liftV v` by the walk signature `walkSign Φ.toScheme.sig p`. -/
theorem RP2Drawing.monodromy_walkPath {u v : V} (p : G.Walk u v) :
    ((RealProjectiveSpace.isCoveringMap_mk 2).monodromy (.mk (Φ.walkPath p))
      ⟨Φ.liftV u, Φ.mk_liftV u⟩ : _) = walkSign Φ.toScheme.sig p • Φ.liftV v := by
  let cov := RealProjectiveSpace.isCoveringMap_mk 2
  let qcov := RealProjectiveSpace.isQuotientCoveringMap_mk 2
  induction p with
  | nil =>
    rw [walkPath_nil, Path.Homotopic.Quotient.mk_refl, cov.monodromy_refl]
    simp
  | @cons a b c hadj q ih =>
    rw [walkPath_cons, Path.Homotopic.Quotient.mk_trans, cov.monodromy_trans_apply,
      walkSign_cons, RP2Drawing.toScheme_sig, RP2Drawing.edgeSign_mk Φ hadj]
    have hstep :
        cov.monodromy (.mk (Φ.edgePath hadj)) ⟨Φ.liftV a, Φ.mk_liftV a⟩ =
          qcov.toPermFiber (Φ.embV b) (Φ.edgeDirSign hadj) ⟨Φ.liftV b, Φ.mk_liftV b⟩ := by
      apply Subtype.ext
      simpa using Φ.monodromy_edgePath hadj
    rw [hstep, IsQuotientCoveringMap.monodromy_toPermFiber]
    change Φ.edgeDirSign hadj •
        ((cov.monodromy (.mk (Φ.walkPath q)) ⟨Φ.liftV b, Φ.mk_liftV b⟩ : _) :
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      (Φ.edgeDirSign hadj * walkSign Φ.toScheme.sig q) • Φ.liftV c
    rw [ih, mul_smul]

/-- A loop `ω : Path p p` in `RealProjectiveSpace n` (`2 ≤ n`) represents a contractible free
loop in `TauCeti.contractibleLoops (RealProjectiveSpace n)` if and only if covering monodromy
along `ω` fixes a chosen sphere lift `e : (RealProjectiveSpace.mk n) ⁻¹' {p}`. -/
theorem loop_toCircle_mem_contractibleLoops_iff_monodromy_eq
    {n : ℕ} (hn : 2 ≤ n) {p : RealProjectiveSpace n}
    (e : (RealProjectiveSpace.mk n) ⁻¹' {p}) (ω : Path p p) :
    ω.toCircle ∈ TauCeti.contractibleLoops (RealProjectiveSpace n) ↔
      (RealProjectiveSpace.isCoveringMap_mk n).monodromy (.mk ω) e = e := by
  let cov := RealProjectiveSpace.isCoveringMap_mk n
  constructor
  · intro hmem
    obtain ⟨q, ⟨P⟩⟩ := TauCeti.mem_contractibleLoops_iff.mp hmem
    obtain ⟨qLift, hqLift⟩ := RealProjectiveSpace.mk_surjective n q
    let Hmap : C(unitInterval × unitInterval, RealProjectiveSpace n) :=
      (ContinuousMap.uncurry P.toContinuousMap).comp
        ((ContinuousMap.mk σ unitInterval.continuous_symm).prodMap TauCeti.unitToCircle)
    have hH0 : ∀ s : unitInterval, Hmap (0, s) = RealProjectiveSpace.mk n qLift := fun s ↦ by
      change P (σ 0) (TauCeti.unitToCircle s) = RealProjectiveSpace.mk n qLift
      rw [unitInterval.symm_zero, P.target, ContinuousMap.const_apply, hqLift]
    let L := cov.liftHomotopy Hmap (ContinuousMap.const unitInterval qLift) hH0
    have hl : ∀ x, RealProjectiveSpace.mk n (L x) = Hmap x :=
      congr_fun (cov.liftHomotopy_lifts Hmap (ContinuousMap.const unitInterval qLift) hH0)
    let g₀ : C(unitInterval, sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      L.comp ((ContinuousMap.id unitInterval).prodMk (ContinuousMap.const unitInterval 0))
    let g₁ : C(unitInterval, sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      L.comp ((ContinuousMap.id unitInterval).prodMk (ContinuousMap.const unitInterval 1))
    have hcomp : RealProjectiveSpace.mk n ∘ g₀ = RealProjectiveSpace.mk n ∘ g₁ := by
      ext1 t
      change RealProjectiveSpace.mk n (L (t, 0)) = RealProjectiveSpace.mk n (L (t, 1))
      rw [hl (t, 0), hl (t, 1)]
      change P (σ t) (TauCeti.unitToCircle 0) = P (σ t) (TauCeti.unitToCircle 1)
      rw [TauCeti.unitToCircle_zero, TauCeti.unitToCircle_one]
    have hg0 : g₀ 0 = g₁ 0 :=
      (cov.liftHomotopy_zero Hmap (ContinuousMap.const unitInterval qLift) hH0 0).trans
        (cov.liftHomotopy_zero Hmap (ContinuousMap.const unitInterval qLift) hH0 1).symm
    have hg_eq : g₀ = g₁ :=
      DFunLike.coe_injective (cov.eq_of_comp_eq g₀.continuous g₁.continuous hcomp 0 hg0)
    have hL1 : L (1, 0) = L (1, 1) := congr_fun (congrArg DFunLike.coe hg_eq) 1
    have hmk10 : RealProjectiveSpace.mk n (L (1, 0)) = RealProjectiveSpace.mk n e.1 := by
      rw [hl (1, 0)]
      change P (σ 1) (TauCeti.unitToCircle 0) = RealProjectiveSpace.mk n e.1
      rw [unitInterval.symm_one, P.source, TauCeti.unitToCircle_zero, ω.toCircle_one, e.2]
    obtain ⟨u, hu⟩ : ∃ u : ℤˣ, u • L (1, 0) = e.1 := by
      rcases (RealProjectiveSpace.mk_eq_mk_iff n (L (1, 0)) e.1).mp hmk10 with heq | heq
      · exact ⟨1, by simpa using heq⟩
      · exact ⟨-1, by rw [TauCeti.Sphere.neg_one_smul, heq, neg_neg]⟩
    let Γ : C(unitInterval, sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      ⟨fun s ↦ u • L (1, s),
        (continuous_const_smul u).comp (L.continuous.comp (.prodMk_right 1))⟩
    have hΓ_lifts : RealProjectiveSpace.mk n ∘ Γ = ω := by
      ext1 s
      have hmk : RealProjectiveSpace.mk n (u • L (1, s)) = RealProjectiveSpace.mk n (L (1, s)) :=
        by rcases Int.units_eq_one_or u with hu1 | hu1 <;> simp [hu1]
      change RealProjectiveSpace.mk n (u • L (1, s)) = ω s
      rw [hmk, hl (1, s)]
      change P (σ 1) (TauCeti.unitToCircle s) = ω s
      rw [unitInterval.symm_one, P.source, ω.toCircle_unitToCircle]
    have hΓ_one : Γ 1 = e.1 := by change u • L (1, 1) = e.1; rw [← hL1, hu]
    exact Subtype.ext ((cov.monodromy_eq_apply_one (e := e) hΓ_lifts hu).trans hΓ_one)
  · intro hmono
    let α : FundamentalGroup (RealProjectiveSpace n) p := FundamentalGroup.fromPath (.mk ω)
    have hα_one : RealProjectiveSpace.fundamentalGroupMulEquiv n hn e α = 1 :=
      (RealProjectiveSpace.fundamentalGroupMulEquiv_eq_one_iff n hn e α).mpr hmono
    have hα : α = 1 :=
      (RealProjectiveSpace.fundamentalGroupMulEquiv n hn e).injective
        (hα_one.trans (map_one _).symm)
    obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath hα)
    let γPath : C(unitInterval, C(Circle, RealProjectiveSpace n)) :=
      ⟨fun t ↦ ((TauCeti.basedMapCircleOneHomeomorphPath p).symm (H.eval t)).1,
        continuous_subtype_val.comp
          ((TauCeti.basedMapCircleOneHomeomorphPath p).symm.continuous.comp
            (continuous_induced_rng.2 H.toHomotopy.curry.continuous))⟩
    have h0 : γPath 0 = ω.toCircle := by
      change ((TauCeti.basedMapCircleOneHomeomorphPath p).symm (H.eval 0)).1 = ω.toCircle
      rw [H.eval_zero, TauCeti.coe_basedMapCircleOneHomeomorphPath_symm]
    have h1 : γPath 1 = ContinuousMap.const Circle p := by
      change ((TauCeti.basedMapCircleOneHomeomorphPath p).symm (H.eval 1)).1 =
        ContinuousMap.const Circle p
      rw [H.eval_one, TauCeti.basedMapCircleOneHomeomorphPath_symm_refl]
    exact TauCeti.mem_contractibleLoops_iff.mpr ⟨p, ⟨⟨γPath, h0, h1⟩⟩⟩

/-- **Projective-Plane Twosidedness Equivalence**: for any drawing `Φ : RP2Drawing G`, any
simple cycle `γ : SimpleCycle G`, and any closed cycle walk `c : G.Walk x x` representing `γ`
(`SimpleCycle.ofWalk c hc = γ`), `γ` is `Φ.toScheme`-twosided if and only if the geometric loop
`(Φ.walkPath c).toCircle` belongs to `TauCeti.contractibleLoops (RealProjectiveSpace 2)`. -/
theorem isTwosided_iff_cycleLoop_mem_contractibleLoops {x : V} {c : G.Walk x x} (hc : c.IsCycle)
    {γ : SimpleCycle G} (hγ : SimpleCycle.ofWalk c hc = γ) :
    Φ.toScheme.IsTwosided γ ↔
      (Φ.walkPath c).toCircle ∈ TauCeti.contractibleLoops (RealProjectiveSpace 2) := by
  classical
  have htw : Φ.toScheme.IsTwosided γ ↔ walkSign Φ.edgeSign c = 1 := by
    rw [GeneralizedEmbeddingScheme.isTwosided_iff, ← hγ, SimpleCycle.edges_ofWalk_eq_toFinset,
      walkSign_eq_edgeFinsetSign_of_isTrail _ hc.isTrail, RP2Drawing.toScheme_sig]
  rw [htw, loop_toCircle_mem_contractibleLoops_iff_monodromy_eq le_rfl
    ⟨Φ.liftV x, Φ.mk_liftV x⟩ (Φ.walkPath c), Subtype.ext_iff, Φ.monodromy_walkPath,
    RP2Drawing.toScheme_sig]
  have hne : Φ.liftV x ≠ -Φ.liftV x := ne_neg_of_mem_sphere ℝ one_ne_zero (Φ.liftV x)
  rcases Int.units_eq_one_or (walkSign Φ.edgeSign c) with h | h
  · simp [h]
  · simp [h, TauCeti.Sphere.neg_one_smul, hne.symm]

/-- A simple cycle `γ` of `G` is **contractible** under `Φ : RP2Drawing G` if for some
(equivalently, every) representative closed cycle walk `c`, the loop `(Φ.walkPath c).toCircle`
belongs to `TauCeti.contractibleLoops (RealProjectiveSpace 2)`. -/
def RP2Drawing.IsContractibleCycle (γ : SimpleCycle G) : Prop :=
  ∃ (x : V) (c : G.Walk x x) (hc : c.IsCycle),
    SimpleCycle.ofWalk c hc = γ ∧
      (Φ.walkPath c).toCircle ∈ TauCeti.contractibleLoops (RealProjectiveSpace 2)

lemma RP2Drawing.isContractibleCycle_def (γ : SimpleCycle G) :
    Φ.IsContractibleCycle γ =
      (∃ (x : V) (c : G.Walk x x) (hc : c.IsCycle),
        SimpleCycle.ofWalk c hc = γ ∧
          (Φ.walkPath c).toCircle ∈ TauCeti.contractibleLoops (RealProjectiveSpace 2)) := by
  rfl

/-- `Φ.IsContractibleCycle γ` is independent of the choice of representative cycle walk `c`. -/
theorem RP2Drawing.isContractibleCycle_ofWalk_iff {x : V} {c : G.Walk x x} (hc : c.IsCycle)
    {γ : SimpleCycle G} (hγ : SimpleCycle.ofWalk c hc = γ) :
    Φ.IsContractibleCycle γ ↔
      (Φ.walkPath c).toCircle ∈ TauCeti.contractibleLoops (RealProjectiveSpace 2) := by
  constructor
  · rintro ⟨x', c', hc', hγ', hmem⟩
    exact (isTwosided_iff_cycleLoop_mem_contractibleLoops Φ hc hγ).mp
      ((isTwosided_iff_cycleLoop_mem_contractibleLoops Φ hc' hγ').mpr hmem)
  · exact fun hmem ↦ ⟨x, c, hc, hγ, hmem⟩

/-- A simple cycle `γ` is `Φ.toScheme`-twosided if and only if it is contractible in
`RealProjectiveSpace 2`. -/
theorem RP2Drawing.isTwosided_iff_isContractibleCycle (γ : SimpleCycle G) :
    Φ.toScheme.IsTwosided γ ↔ Φ.IsContractibleCycle γ := by
  obtain ⟨x, c, hc, hγ⟩ := γ.exists_ofWalk_eq
  rw [Φ.isContractibleCycle_ofWalk_iff hc hγ]
  exact isTwosided_iff_cycleLoop_mem_contractibleLoops Φ hc hγ

/-- A simple cycle `γ` is a **shortest contractible cycle** in `G` with respect to `Φ` if
`Φ.IsContractibleCycle γ` and `γ.length ≤ γ'.length` for every contractible simple cycle `γ'`. -/
def RP2Drawing.IsShortestContractible (γ : SimpleCycle G) : Prop :=
  Φ.IsContractibleCycle γ ∧ ∀ γ' : SimpleCycle G, Φ.IsContractibleCycle γ' → γ.length ≤ γ'.length

lemma RP2Drawing.isShortestContractible_def (γ : SimpleCycle G) :
    Φ.IsShortestContractible γ =
      (Φ.IsContractibleCycle γ ∧
        ∀ γ' : SimpleCycle G, Φ.IsContractibleCycle γ' → γ.length ≤ γ'.length) := by
  rfl

/-- Shortest `Φ.toScheme`-twosided cycles coincide with shortest contractible cycles in `RP²`. -/
theorem RP2Drawing.isShortestTwosided_iff_isShortestContractible (γ : SimpleCycle G) :
    IsShortestTwosided G Φ.toScheme γ ↔ Φ.IsShortestContractible γ := by
  rw [isShortestTwosided_iff, RP2Drawing.isShortestContractible_def,
    Φ.isTwosided_iff_isContractibleCycle]
  refine and_congr_right fun _ ↦ ⟨fun h γ' hγ' ↦ ?_, fun h γ' hγ' ↦ ?_⟩
  · exact h γ' ((Φ.isTwosided_iff_isContractibleCycle γ').mpr hγ')
  · exact h γ' ((Φ.isTwosided_iff_isContractibleCycle γ').mp hγ')

/-- **Conditional Projective-Plane Corollary**: given an `RP²`-drawing `Φ` and any procedure
output `found : Option (SimpleCycle G)` satisfying Theorem B for `Φ.toScheme` (returning `some γ`
iff a `Φ.toScheme`-twosided cycle exists, and returning a shortest `Φ.toScheme`-twosided cycle),
`found` decides existence of and returns a shortest contractible cycle of `G` in `RP²`. -/
theorem corollary_shortestContractible_rp2_of_theoremB (found : Option (SimpleCycle G))
    (hThmB : ((∃ γ : SimpleCycle G, Φ.toScheme.IsTwosided γ) ↔ found.isSome) ∧
      ∀ γ : SimpleCycle G, found = some γ → IsShortestTwosided G Φ.toScheme γ) :
    ((∃ γ : SimpleCycle G, Φ.IsContractibleCycle γ) ↔ found.isSome) ∧
      ∀ γ : SimpleCycle G, found = some γ → Φ.IsShortestContractible γ := by
  refine ⟨⟨?_, ?_⟩, fun γ hγ ↦ (Φ.isShortestTwosided_iff_isShortestContractible γ).mp
    (hThmB.2 γ hγ)⟩
  · rintro ⟨γ, hγ⟩
    exact hThmB.1.mp ⟨γ, (Φ.isTwosided_iff_isContractibleCycle γ).mpr hγ⟩
  · intro hs
    obtain ⟨γ, hγ⟩ := hThmB.1.mpr hs
    exact ⟨γ, (Φ.isTwosided_iff_isContractibleCycle γ).mp hγ⟩

end MonodromyAndContractibility

/-! ### 3. Concrete Non-Vacuity Witnesses in `RealProjectiveSpace 2` -/

section ConcreteWitnesses

/-- The 6-vertex cycle graph $C_6$ on `Fin 6` augmented with the antipodal chord `s(0, 3)`. -/
def rp2C6ChordGraph : SimpleGraph (Fin 6) where
  Adj i j := j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)
  symm := ⟨fun _ _ h ↦ by rcases h with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun i h ↦ by revert h; fin_cases i <;> decide⟩

lemma rp2C6ChordGraph_adj_iff (i j : Fin 6) :
    rp2C6ChordGraph.Adj i j ↔
      j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) := by
  rfl

/-- Local decidability instance for `rp2C6ChordGraph.Adj`. -/
local instance instDecidableRelRp2C6ChordGraphAdj : DecidableRel rp2C6ChordGraph.Adj :=
  fun i j ↦ decidable_of_iff
    (j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0))
    (rp2C6ChordGraph_adj_iff i j).symm

/-- `rp2C6ChordGraph` is connected. -/
theorem rp2C6ChordGraph_connected : rp2C6ChordGraph.Connected := by
  have hstep : ∀ k : Fin 6, rp2C6ChordGraph.Adj k (k + 1) := fun k ↦ Or.inl rfl
  have h0 : ∀ w : Fin 6, rp2C6ChordGraph.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact Reachable.refl 0
    · exact (hstep 0).reachable
    · exact (hstep 0).reachable.trans (hstep 1).reachable
    · exact (hstep 0).reachable.trans ((hstep 1).reachable.trans (hstep 2).reachable)
    · exact (hstep 5).symm.reachable.trans (hstep 4).symm.reachable
    · exact (hstep 5).symm.reachable
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

private noncomputable def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (fun i : Fin 3 ↦ if i = 0 then x else if i = 1 then y else z)

private lemma vec3_zero (x y z : ℝ) : vec3 x y z 0 = x := by rfl
private lemma vec3_one (x y z : ℝ) : vec3 x y z 1 = y := by rfl
private lemma vec3_two (x y z : ℝ) : vec3 x y z 2 = z := by rfl

private lemma norm_sq_vec3 (x y z : ℝ) : ‖vec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [vec3_zero, vec3_one, vec3_two, Real.norm_eq_abs, sq_abs]

private noncomputable def linSeg (a b : EuclideanSpace ℝ (Fin 3)) :
    C(unitInterval, EuclideanSpace ℝ (Fin 3)) where
  toFun t := (1 - (t : ℝ)) • a + (t : ℝ) • b
  continuous_toFun := by fun_prop

private lemma linSeg_zero (a b : EuclideanSpace ℝ (Fin 3)) : linSeg a b 0 = a := by
  change (1 - (0 : ℝ)) • a + (0 : ℝ) • b = a; simp

private lemma linSeg_one (a b : EuclideanSpace ℝ (Fin 3)) : linSeg a b 1 = b := by
  change (1 - (1 : ℝ)) • a + (1 : ℝ) • b = b; simp

private lemma linSeg_symm (a b : EuclideanSpace ℝ (Fin 3)) (t : unitInterval) :
    linSeg b a t = linSeg a b (σ t) := by
  change (1 - (t : ℝ)) • b + (t : ℝ) • a =
    (1 - ((1 : ℝ) - t)) • a + ((1 : ℝ) - t) • b
  abel_nf

private noncomputable def normalizeSphere (p : C(unitInterval, EuclideanSpace ℝ (Fin 3)))
    (hp : ∀ t, p t ≠ 0) : C(unitInterval, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun t := ⟨‖p t‖⁻¹ • p t, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hp t))]⟩
  continuous_toFun := Continuous.subtype_mk
    (Continuous.smul (Continuous.inv₀ p.continuous.norm fun t ↦ norm_ne_zero_iff.mpr (hp t))
      p.continuous) _

private lemma normalizeSphere_coord (p : C(unitInterval, EuclideanSpace ℝ (Fin 3)))
    (hp : ∀ t, p t ≠ 0) (t : unitInterval) (i : Fin 3) :
    (normalizeSphere p hp t : EuclideanSpace ℝ (Fin 3)) i = ‖p t‖⁻¹ * p t i := rfl

private lemma normalizeSphere_end (p : C(unitInterval, EuclideanSpace ℝ (Fin 3)))
    (hp : ∀ t, p t ≠ 0) (t : unitInterval) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (h : p t = u.1) : normalizeSphere p hp t = u := by
  apply Subtype.ext
  change ‖p t‖⁻¹ • p t = u.1
  rw [h, mem_sphere_zero_iff_norm.mp u.2, inv_one, one_smul]

private noncomputable def sphereArcPath {a b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hne : ∀ t, linSeg a.1 b.1 t ≠ 0) :
    Path (RealProjectiveSpace.mk 2 a) (RealProjectiveSpace.mk 2 b) where
  toContinuousMap := ⟨fun t ↦ RealProjectiveSpace.mk 2 (normalizeSphere _ hne t),
    (RealProjectiveSpace.continuous_mk 2).comp (normalizeSphere _ hne).continuous⟩
  source' :=
    congr_arg (RealProjectiveSpace.mk 2) (normalizeSphere_end _ hne 0 a (linSeg_zero _ _))
  target' :=
    congr_arg (RealProjectiveSpace.mk 2) (normalizeSphere_end _ hne 1 b (linSeg_one _ _))

private lemma sphereArcPath_symm {a b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hab : ∀ t, linSeg a.1 b.1 t ≠ 0) (hba : ∀ t, linSeg b.1 a.1 t ≠ 0) :
    sphereArcPath hba = (sphereArcPath hab).symm := by
  ext t
  change RealProjectiveSpace.mk 2 (normalizeSphere _ hba t) =
    RealProjectiveSpace.mk 2 (normalizeSphere _ hab (σ t))
  congr 1; apply Subtype.ext
  change ‖linSeg b.1 a.1 t‖⁻¹ • linSeg b.1 a.1 t =
    ‖linSeg a.1 b.1 (σ t)‖⁻¹ • linSeg a.1 b.1 (σ t)
  rw [linSeg_symm]

private noncomputable def s3 : ℝ := Real.sqrt 3
private lemma s3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma s3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)

private noncomputable def rp2C6X : Fin 6 → ℝ
  | 0 => 1 / 2 | 1 => 1 / 4 | 2 => -(1 / 4)
  | 3 => -(1 / 2) | 4 => -(1 / 4) | 5 => 1 / 4

private noncomputable def rp2C6YCoeff : Fin 6 → ℝ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => -1 | 5 => -1

private lemma rp2C6XY_sq_sum (k : Fin 6) :
    rp2C6X k ^ 2 + (rp2C6YCoeff k * (s3 / 4)) ^ 2 = 1 / 4 := by
  have hs := s3_sq
  fin_cases k <;> dsimp [rp2C6X, rp2C6YCoeff] <;> ring_nf <;> simp only [hs] <;> ring

/-- Explicit unit-sphere vertex lifts on $S^2$ for `rp2C6ChordGraph` in the upper hemisphere
`z = √3 / 2`. -/
noncomputable def rp2C6LiftV (k : Fin 6) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨vec3 (rp2C6X k) (rp2C6YCoeff k * (s3 / 4)) (s3 / 2), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖vec3 (rp2C6X k) (rp2C6YCoeff k * (s3 / 4)) (s3 / 2)‖ ^ 2 = 1 := by
      rw [norm_sq_vec3, rp2C6XY_sq_sum]; nlinarith [s3_sq]
    nlinarith [norm_nonneg (vec3 (rp2C6X k) (rp2C6YCoeff k * (s3 / 4)) (s3 / 2))]⟩

private lemma rp2C6LiftV_zero (k : Fin 6) :
    (rp2C6LiftV k : EuclideanSpace ℝ (Fin 3)) 0 = rp2C6X k := rfl

private lemma rp2C6LiftV_one (k : Fin 6) :
    (rp2C6LiftV k : EuclideanSpace ℝ (Fin 3)) 1 = rp2C6YCoeff k * (s3 / 4) := rfl

private lemma rp2C6LiftV_two (k : Fin 6) :
    (rp2C6LiftV k : EuclideanSpace ℝ (Fin 3)) 2 = s3 / 2 := rfl

private noncomputable def rp2C6EmbV (k : Fin 6) : RealProjectiveSpace 2 :=
  RealProjectiveSpace.mk 2 (rp2C6LiftV k)

private lemma rp2C6EmbV_inj : Function.Injective rp2C6EmbV := by
  intro j k hjk
  rw [rp2C6EmbV, rp2C6EmbV, RealProjectiveSpace.mk_eq_mk_iff] at hjk
  rcases hjk with h | h
  · have hx := congr_arg (fun w : sphere _ 1 ↦ (w : EuclideanSpace ℝ (Fin 3)) 0) h
    have hy := congr_arg (fun w : sphere _ 1 ↦ (w : EuclideanSpace ℝ (Fin 3)) 1) h
    rw [rp2C6LiftV_zero, rp2C6LiftV_zero] at hx
    rw [rp2C6LiftV_one, rp2C6LiftV_one] at hy
    have hy' := mul_right_cancel₀ (div_pos s3_pos (by norm_num : (0 : ℝ) < 4)).ne' hy
    fin_cases j <;> fin_cases k <;> simp_all [rp2C6X, rp2C6YCoeff] <;> norm_num at *
  · exfalso
    have hz := congr_arg (fun w : sphere _ 1 ↦ (w : EuclideanSpace ℝ (Fin 3)) 2) h
    change s3 / 2 = -(s3 / 2) at hz
    linarith [s3_pos]

private lemma c6Seg_two (u v : Fin 6) (t : unitInterval) :
    linSeg (rp2C6LiftV u).1 (rp2C6LiftV v).1 t 2 = s3 / 2 := by
  change (1 - (t : ℝ)) * (rp2C6LiftV u : EuclideanSpace ℝ (Fin 3)) 2 +
    (t : ℝ) * (rp2C6LiftV v : EuclideanSpace ℝ (Fin 3)) 2 = s3 / 2
  rw [rp2C6LiftV_two, rp2C6LiftV_two]; ring

private lemma c6Seg_ne_zero (u v : Fin 6) (t : unitInterval) :
    linSeg (rp2C6LiftV u).1 (rp2C6LiftV v).1 t ≠ 0 := fun h ↦ by
  have hz := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) h
  rw [c6Seg_two] at hz
  change s3 / 2 = 0 at hz
  linarith [s3_pos]

private noncomputable def c6SphereArc (u v : Fin 6) :
    C(unitInterval, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  normalizeSphere (linSeg (rp2C6LiftV u).1 (rp2C6LiftV v).1) (c6Seg_ne_zero u v)

private lemma chordSeg_zero_coord (t : unitInterval) :
    linSeg (rp2C6LiftV 0).1 (-(rp2C6LiftV 3).1) t 0 = 1 / 2 := by
  change (1 - (t : ℝ)) * rp2C6X 0 + (t : ℝ) * -(rp2C6X 3) = 1 / 2
  dsimp [rp2C6X]; ring

private lemma chordSeg_one_coord (t : unitInterval) :
    linSeg (rp2C6LiftV 0).1 (-(rp2C6LiftV 3).1) t 1 = 0 := by
  change (1 - (t : ℝ)) * (rp2C6YCoeff 0 * (s3 / 4)) +
    (t : ℝ) * -(rp2C6YCoeff 3 * (s3 / 4)) = 0
  dsimp [rp2C6YCoeff]; ring

private lemma chordSeg_two_coord (t : unitInterval) :
    linSeg (rp2C6LiftV 0).1 (-(rp2C6LiftV 3).1) t 2 = (1 - 2 * (t : ℝ)) * (s3 / 2) := by
  change (1 - (t : ℝ)) * (rp2C6LiftV 0 : EuclideanSpace ℝ (Fin 3)) 2 +
    (t : ℝ) * (-(rp2C6LiftV 3 : EuclideanSpace ℝ (Fin 3)) 2) = _
  rw [rp2C6LiftV_two, rp2C6LiftV_two]; ring

private lemma chordSeg_ne_zero (t : unitInterval) :
    linSeg (rp2C6LiftV 0).1 (-(rp2C6LiftV 3).1) t ≠ 0 := fun h ↦ by
  have hx := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) h
  rw [chordSeg_zero_coord] at hx
  norm_num at hx

private noncomputable def chordSphereArc :
    C(unitInterval, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  normalizeSphere (linSeg (rp2C6LiftV 0).1 (-(rp2C6LiftV 3).1)) chordSeg_ne_zero

private noncomputable def chordPath03 : Path (rp2C6EmbV 0) (rp2C6EmbV 3) where
  toContinuousMap := ⟨fun t ↦ RealProjectiveSpace.mk 2 (chordSphereArc t),
    (RealProjectiveSpace.continuous_mk 2).comp chordSphereArc.continuous⟩
  source' := congr_arg (RealProjectiveSpace.mk 2)
    (normalizeSphere_end _ _ 0 (rp2C6LiftV 0) (linSeg_zero _ _))
  target' := by
    have hneg : RealProjectiveSpace.mk 2 (-rp2C6LiftV 3) = rp2C6EmbV 3 := by
      rw [RealProjectiveSpace.mk_neg]; rfl
    rw [← hneg]
    exact congr_arg (RealProjectiveSpace.mk 2)
      (normalizeSphere_end _ _ 1 (-rp2C6LiftV 3) (linSeg_one _ _))

private noncomputable def rp2C6EdgePath {u v : Fin 6} (_ : rp2C6ChordGraph.Adj u v) :
    Path (rp2C6EmbV u) (rp2C6EmbV v) :=
  if h03 : u = 0 ∧ v = 3 then h03.1 ▸ h03.2 ▸ chordPath03
  else if h30 : u = 3 ∧ v = 0 then h30.1 ▸ h30.2 ▸ chordPath03.symm
  else sphereArcPath (c6Seg_ne_zero u v)

private lemma rp2C6EdgePath_03 (h : rp2C6ChordGraph.Adj 0 3) :
    rp2C6EdgePath h = chordPath03 := by
  simp [rp2C6EdgePath]

private lemma rp2C6EdgePath_30 (h : rp2C6ChordGraph.Adj 3 0) :
    rp2C6EdgePath h = chordPath03.symm := by
  simp [rp2C6EdgePath]

private lemma rp2C6EdgePath_c6 {u v : Fin 6} (h : rp2C6ChordGraph.Adj u v)
    (hne : s(u, v) ≠ s(0, 3)) :
    rp2C6EdgePath h = sphereArcPath (c6Seg_ne_zero u v) := by
  have h03 : ¬ (u = 0 ∧ v = 3) := fun ⟨h1, h2⟩ ↦ hne (by subst h1 h2; rfl)
  have h30 : ¬ (u = 3 ∧ v = 0) := fun ⟨h1, h2⟩ ↦ hne (by subst h1 h2; exact Sym2.eq_swap)
  simp only [rp2C6EdgePath, h03, h30, ↓reduceDIte]
  rfl

private lemma rp2C6EdgePath_symm {u v : Fin 6} (h : rp2C6ChordGraph.Adj u v) :
    rp2C6EdgePath h.symm = (rp2C6EdgePath h).symm := by
  by_cases h03 : u = 0 ∧ v = 3
  · rcases h03 with ⟨rfl, rfl⟩; rw [rp2C6EdgePath_30, rp2C6EdgePath_03]
  · by_cases h30 : u = 3 ∧ v = 0
    · rcases h30 with ⟨rfl, rfl⟩; rw [rp2C6EdgePath_03, rp2C6EdgePath_30, Path.symm_symm]
    · have hne : s(u, v) ≠ s(0, 3) := by
        intro heq; rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h03 ⟨rfl, rfl⟩
        · exact h30 ⟨rfl, rfl⟩
      rw [rp2C6EdgePath_c6 h.symm (by rwa [Sym2.eq_swap]), rp2C6EdgePath_c6 h hne]
      exact sphereArcPath_symm (c6Seg_ne_zero u v) (c6Seg_ne_zero v u)

private def rp2C6RotNext : Fin 6 → Fin 6 → Fin 6
  | 0 => fun v ↦ if v = 3 then 1 else if v = 1 then 5 else 3
  | 1 => fun v ↦ if v = 0 then 2 else 0
  | 2 => fun v ↦ if v = 1 then 3 else 1
  | 3 => fun v ↦ if v = 4 then 2 else if v = 2 then 0 else 4
  | 4 => fun v ↦ if v = 3 then 5 else 3
  | 5 => fun v ↦ if v = 4 then 0 else 4

private def rp2C6RotPrev : Fin 6 → Fin 6 → Fin 6
  | 0 => fun v ↦ if v = 1 then 3 else if v = 5 then 1 else 5
  | 1 => fun v ↦ if v = 2 then 0 else 2
  | 2 => fun v ↦ if v = 3 then 1 else 3
  | 3 => fun v ↦ if v = 2 then 4 else if v = 0 then 2 else 0
  | 4 => fun v ↦ if v = 5 then 3 else 5
  | 5 => fun v ↦ if v = 0 then 4 else 0

private def rp2C6Rot : Equiv.Perm rp2C6ChordGraph.Dart where
  toFun d := ⟨(d.fst, rp2C6RotNext d.fst d.snd), by
    rcases d with ⟨⟨u, v⟩, hadj⟩; fin_cases u <;> fin_cases v <;> revert hadj <;> decide⟩
  invFun d := ⟨(d.fst, rp2C6RotPrev d.fst d.snd), by
    rcases d with ⟨⟨u, v⟩, hadj⟩; fin_cases u <;> fin_cases v <;> revert hadj <;> decide⟩
  left_inv d := by
    rcases d with ⟨⟨u, v⟩, hadj⟩; fin_cases u <;> fin_cases v <;> revert hadj <;> decide
  right_inv d := by
    rcases d with ⟨⟨u, v⟩, hadj⟩; fin_cases u <;> fin_cases v <;> revert hadj <;> decide

private lemma rp2C6Rot_isGraphRotation : rp2C6ChordGraph.IsGraphRotation rp2C6Rot := by
  rw [SimpleGraph.isGraphRotation_iff]
  intro ⟨⟨u₁, v₁⟩, h₁⟩ ⟨⟨u₂, v₂⟩, h₂⟩
  constructor
  · rintro ⟨k, hk⟩
    have hfst : ∀ (m : ℤ) (d : rp2C6ChordGraph.Dart), ((rp2C6Rot ^ m) d).fst = d.fst := by
      intro m
      induction m using Int.induction_on with
      | zero => intro d; rfl
      | succ n ih => intro d; rw [zpow_add_one, Equiv.Perm.mul_apply, ih]; rfl
      | pred n ih => intro d; rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]; rfl
    rw [← hk, hfst]
  · intro heq; dsimp only at heq; subst heq
    suffices h : ∃ n : Fin 3, (rp2C6Rot ^ (n : ℤ)) ⟨(u₁, v₁), h₁⟩ = ⟨(u₁, v₂), h₂⟩ from
      ⟨h.choose, h.choose_spec⟩
    fin_cases u₁ <;> fin_cases v₁ <;> fin_cases v₂ <;>
      first | (exfalso; revert h₁; decide) | (exfalso; revert h₂; decide) |
        exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩

/-- Explicit crossing-free `RP2Drawing` of `rp2C6ChordGraph` ($C_6 + \{0, 3\}$) in
`TauCeti.RealProjectiveSpace 2`: $C_6$ arcs stay in the upper-hemisphere cap `z ≥ √3 / 2`,
while chord `0-3` passes along the meridian `y = 0, x ≥ 1/2` through `(1, 0, 0)` to
`-rp2C6LiftV 3`. -/
noncomputable def rp2C6ChordDrawing : RP2Drawing rp2C6ChordGraph where
  embV := rp2C6EmbV
  embV_inj := rp2C6EmbV_inj
  liftV := rp2C6LiftV
  mk_liftV _ := rfl
  edgePath := rp2C6EdgePath
  edgePath_symm := rp2C6EdgePath_symm
  rot := rp2C6Rot
  isGraphRotation := rp2C6Rot_isGraphRotation

private lemma sphere_eq_of_mk_eq_of_coord_pos {i : Fin 3}
    {a b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (ha : 0 < (a : EuclideanSpace ℝ (Fin 3)) i) (hb : 0 < (b : EuclideanSpace ℝ (Fin 3)) i)
    (hmk : RealProjectiveSpace.mk 2 a = RealProjectiveSpace.mk 2 b) : a = b := by
  rw [RealProjectiveSpace.mk_eq_mk_iff] at hmk
  rcases hmk with h | h
  · exact h
  · exfalso
    have hi := congr_arg (fun w : sphere _ 1 ↦ (w : EuclideanSpace ℝ (Fin 3)) i) h
    change (a : EuclideanSpace ℝ (Fin 3)) i = -((b : EuclideanSpace ℝ (Fin 3)) i) at hi
    linarith

private lemma c6SphereArc_mk_eq_imp_linSeg_eq {u₁ v₁ u₂ v₂ : Fin 6} {t₁ t₂ : unitInterval}
    (heq : RealProjectiveSpace.mk 2 (c6SphereArc u₁ v₁ t₁) =
      RealProjectiveSpace.mk 2 (c6SphereArc u₂ v₂ t₂)) :
    linSeg (rp2C6LiftV u₁).1 (rp2C6LiftV v₁).1 t₁ =
      linSeg (rp2C6LiftV u₂).1 (rp2C6LiftV v₂).1 t₂ := by
  have hpos : ∀ u v t, 0 < (c6SphereArc u v t : EuclideanSpace ℝ (Fin 3)) 2 := fun u v t ↦ by
    dsimp only [c6SphereArc]; rw [normalizeSphere_coord, c6Seg_two]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (c6Seg_ne_zero u v t))) (half_pos s3_pos)
  have hsphere := sphere_eq_of_mk_eq_of_coord_pos (hpos u₁ v₁ t₁) (hpos u₂ v₂ t₂) heq
  have hz := congr_arg (fun w : sphere _ 1 ↦ (w : EuclideanSpace ℝ (Fin 3)) 2) hsphere
  dsimp only [c6SphereArc] at hz
  rw [normalizeSphere_coord, normalizeSphere_coord, c6Seg_two, c6Seg_two] at hz
  have hnorm : ‖linSeg (rp2C6LiftV u₁).1 (rp2C6LiftV v₁).1 t₁‖ =
      ‖linSeg (rp2C6LiftV u₂).1 (rp2C6LiftV v₂).1 t₂‖ :=
    inv_injective (mul_right_cancel₀ (half_pos s3_pos).ne' hz)
  have hvec := congr_arg (fun w : sphere _ 1 ↦ (w : EuclideanSpace ℝ (Fin 3))) hsphere
  change ‖linSeg _ _ t₁‖⁻¹ • linSeg _ _ t₁ = ‖linSeg _ _ t₂‖⁻¹ • linSeg _ _ t₂ at hvec
  rw [hnorm] at hvec
  have hpn : ‖linSeg (rp2C6LiftV u₂).1 (rp2C6LiftV v₂).1 t₂‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (c6Seg_ne_zero u₂ v₂ t₂)
  simpa [smul_smul, mul_inv_cancel₀ hpn] using
    congr_arg (‖linSeg (rp2C6LiftV u₂).1 (rp2C6LiftV v₂).1 t₂‖ • ·) hvec

private lemma c6Path_inj {u v : Fin 6} (hne : u ≠ v) :
    Function.Injective (sphereArcPath (c6Seg_ne_zero u v)) := by
  intro t₁ t₂ ht
  have hseg := c6SphereArc_mk_eq_imp_linSeg_eq ht
  have hdiff : ((t₁ : ℝ) - (t₂ : ℝ)) • ((rp2C6LiftV v).1 - (rp2C6LiftV u).1) =
      linSeg (rp2C6LiftV u).1 (rp2C6LiftV v).1 t₁ -
        linSeg (rp2C6LiftV u).1 (rp2C6LiftV v).1 t₂ := by
    dsimp [linSeg]; simp only [sub_smul, smul_sub, one_smul]; abel
  rw [hseg, sub_self] at hdiff
  rcases smul_eq_zero.mp hdiff with ht0 | hvec0
  · exact Subtype.ext (sub_eq_zero.mp ht0)
  · exfalso
    exact hne (rp2C6EmbV_inj (congr_arg (RealProjectiveSpace.mk 2)
      (Subtype.ext (sub_eq_zero.mp hvec0).symm)))

private lemma chordPath03_inj : Function.Injective chordPath03 := by
  intro t₁ t₂ ht
  have hpos : ∀ t : unitInterval, 0 < (chordSphereArc t : EuclideanSpace ℝ (Fin 3)) 0 :=
    fun t ↦ by
      dsimp only [chordSphereArc]; rw [normalizeSphere_coord, chordSeg_zero_coord]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (chordSeg_ne_zero t))) (by norm_num)
  have heq := sphere_eq_of_mk_eq_of_coord_pos (hpos t₁) (hpos t₂) ht
  have hx := congr_arg (fun w : sphere _ 1 ↦ (w : EuclideanSpace ℝ (Fin 3)) 0) heq
  have hz := congr_arg (fun w : sphere _ 1 ↦ (w : EuclideanSpace ℝ (Fin 3)) 2) heq
  dsimp only [chordSphereArc] at hx hz
  rw [normalizeSphere_coord, normalizeSphere_coord,
    chordSeg_zero_coord, chordSeg_zero_coord] at hx
  have hinv := mul_right_cancel₀ (by norm_num : (1 / 2 : ℝ) ≠ 0) hx
  rw [normalizeSphere_coord, normalizeSphere_coord, chordSeg_two_coord, chordSeg_two_coord,
    hinv] at hz
  have h12 := mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr (chordSeg_ne_zero t₂))) hz
  have h12' := mul_right_cancel₀ (half_pos s3_pos).ne' h12
  exact Subtype.ext (by linarith)

private lemma chordSphereArc_two_sq_le (t : unitInterval) :
    ((chordSphereArc t : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 ≤ 3 / 4 ∧
    (((chordSphereArc t : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 = 3 / 4 → t = 0 ∨ t = 1) := by
  let q := linSeg (rp2C6LiftV 0).1 (-(rp2C6LiftV 3).1) t
  have hnorm_sq : ‖q‖ ^ 2 = 1 / 4 + 3 / 4 * (1 - 2 * (t : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, q, chordSeg_zero_coord, chordSeg_one_coord,
      chordSeg_two_coord]
    have hs := s3_sq; ring_nf; simp only [hs]; ring
  have hnorm_pos : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (chordSeg_ne_zero t))
  have hcoord : ((chordSphereArc t : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 =
      (3 / 4 * (1 - 2 * (t : ℝ)) ^ 2) / ‖q‖ ^ 2 := by
    dsimp only [chordSphereArc]; rw [normalizeSphere_coord, chordSeg_two_coord, mul_pow, inv_pow,
      div_eq_mul_inv, mul_comm (‖q‖ ^ 2)⁻¹]
    congr 1; have hs := s3_sq; ring_nf; simp only [hs]; ring
  have hu : (1 - 2 * (t : ℝ)) ^ 2 ≤ 1 := by
    have := t.2.1; have := t.2.2; nlinarith
  refine ⟨by rw [hcoord, div_le_iff₀ hnorm_pos, hnorm_sq]; linarith, fun heq ↦ ?_⟩
  rw [hcoord, div_eq_iff hnorm_pos.ne', hnorm_sq] at heq
  rcases sq_eq_one_iff.mp (by linarith : (1 - 2 * (t : ℝ)) ^ 2 = 1) with h | h
  · exact Or.inl (Subtype.ext (by change (t : ℝ) = 0; linarith))
  · exact Or.inr (Subtype.ext (by change (t : ℝ) = 1; linarith))

private lemma c6SphereArc_two_sq_ge (k : Fin 6) (t : unitInterval) :
    3 / 4 ≤ ((c6SphereArc k (k + 1) t : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 ∧
    (((c6SphereArc k (k + 1) t : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 = 3 / 4 → t = 0 ∨ t = 1) := by
  let p := linSeg (rp2C6LiftV k).1 (rp2C6LiftV (k + 1)).1 t
  have hxy : p 0 ^ 2 + p 1 ^ 2 = (1 - (t : ℝ) + (t : ℝ) ^ 2) / 4 := by
    change ((1 - (t : ℝ)) * rp2C6X k + (t : ℝ) * rp2C6X (k + 1)) ^ 2 +
      ((1 - (t : ℝ)) * (rp2C6YCoeff k * (s3 / 4)) +
        (t : ℝ) * (rp2C6YCoeff (k + 1) * (s3 / 4))) ^ 2 = _
    have hs := s3_sq
    fin_cases k <;> dsimp [rp2C6X, rp2C6YCoeff] <;> ring_nf <;> simp only [hs] <;> ring
  have hnorm_sq : ‖p‖ ^ 2 = (4 - (t : ℝ) + (t : ℝ) ^ 2) / 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h2 : p 2 ^ 2 = 3 / 4 := by
      dsimp only [p]; rw [c6Seg_two]; have hs := s3_sq; ring_nf; simp only [hs]; ring
    linarith [hxy, h2]
  have hnorm_pos : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (c6Seg_ne_zero k (k + 1) t))
  have hcoord : ((c6SphereArc k (k + 1) t : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 =
      (3 / 4) / ‖p‖ ^ 2 := by
    dsimp only [c6SphereArc]; rw [normalizeSphere_coord, c6Seg_two, mul_pow, inv_pow,
      div_eq_mul_inv, mul_comm (‖p‖ ^ 2)⁻¹]
    congr 1; have hs := s3_sq; ring_nf; simp only [hs]; ring
  have ht01 : (t : ℝ) ^ 2 ≤ (t : ℝ) := by have := t.2.1; have := t.2.2; nlinarith
  refine ⟨by rw [hcoord, le_div_iff₀ hnorm_pos, hnorm_sq]; linarith, fun heq ↦ ?_⟩
  rw [hcoord, div_eq_iff hnorm_pos.ne', hnorm_sq] at heq
  rcases mul_eq_zero.mp (by linarith : (t : ℝ) * (1 - (t : ℝ)) = 0) with ht0 | ht1
  · exact Or.inl (Subtype.ext ht0)
  · exact Or.inr (Subtype.ext (by change (t : ℝ) = 1; linarith))

private lemma c6SphereArc_inter_disjoint {k₁ k₂ : Fin 6} (hne : k₁ ≠ k₂)
    (t₁ t₂ : unitInterval)
    (heq : RealProjectiveSpace.mk 2 (c6SphereArc k₁ (k₁ + 1) t₁) =
      RealProjectiveSpace.mk 2 (c6SphereArc k₂ (k₂ + 1) t₂)) :
    (t₁ = 0 ∨ t₁ = 1) ∧ (t₂ = 0 ∨ t₂ = 1) := by
  have hseg := c6SphereArc_mk_eq_imp_linSeg_eq heq
  have hx := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hseg
  have hy := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hseg
  change (1 - (t₁ : ℝ)) * rp2C6X k₁ + (t₁ : ℝ) * rp2C6X (k₁ + 1) =
    (1 - (t₂ : ℝ)) * rp2C6X k₂ + (t₂ : ℝ) * rp2C6X (k₂ + 1) at hx
  have hy' : ((1 - (t₁ : ℝ)) * rp2C6YCoeff k₁ + (t₁ : ℝ) * rp2C6YCoeff (k₁ + 1)) * (s3 / 4) =
      ((1 - (t₂ : ℝ)) * rp2C6YCoeff k₂ + (t₂ : ℝ) * rp2C6YCoeff (k₂ + 1)) * (s3 / 4) := by
    have h1 : linSeg (rp2C6LiftV k₁).1 (rp2C6LiftV (k₁ + 1)).1 t₁ 1 =
        ((1 - (t₁ : ℝ)) * rp2C6YCoeff k₁ + (t₁ : ℝ) * rp2C6YCoeff (k₁ + 1)) * (s3 / 4) := by
      change (1 - (t₁ : ℝ)) * (rp2C6YCoeff k₁ * (s3 / 4)) +
        (t₁ : ℝ) * (rp2C6YCoeff (k₁ + 1) * (s3 / 4)) = _; ring
    have h2 : linSeg (rp2C6LiftV k₂).1 (rp2C6LiftV (k₂ + 1)).1 t₂ 1 =
        ((1 - (t₂ : ℝ)) * rp2C6YCoeff k₂ + (t₂ : ℝ) * rp2C6YCoeff (k₂ + 1)) * (s3 / 4) := by
      change (1 - (t₂ : ℝ)) * (rp2C6YCoeff k₂ * (s3 / 4)) +
        (t₂ : ℝ) * (rp2C6YCoeff (k₂ + 1) * (s3 / 4)) = _; ring
    linarith [hy]
  have hy'' := mul_right_cancel₀ (div_pos s3_pos (by norm_num : (0 : ℝ) < 4)).ne' hy'
  have ht1_0 := t₁.2.1; have ht1_1 := t₁.2.2; have ht2_0 := t₂.2.1; have ht2_1 := t₂.2.2
  have hbd : ∀ t : unitInterval, (0 < (t : ℝ) ∧ (t : ℝ) < 1) ∨ (t = 0 ∨ t = 1) := fun t ↦ by
    rcases lt_or_eq_of_le t.2.1 with h0 | h0
    · rcases lt_or_eq_of_le t.2.2 with h1 | h1
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr (Or.inr (Subtype.ext h1))
    · exact Or.inr (Or.inl (Subtype.ext h0.symm))
  suffices hopen : ¬ (0 < (t₁ : ℝ) ∧ (t₁ : ℝ) < 1) ∧ ¬ (0 < (t₂ : ℝ) ∧ (t₂ : ℝ) < 1) from
    ⟨(hbd t₁).resolve_left hopen.1, (hbd t₂).resolve_left hopen.2⟩
  refine ⟨fun ⟨ha, hb⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩ <;>
    fin_cases k₁ <;> fin_cases k₂ <;>
    first | exact absurd rfl hne | (dsimp [rp2C6X, rp2C6YCoeff] at hx hy''; linarith)

private lemma rp2C6EdgePath_canonical {u v : Fin 6} (h : rp2C6ChordGraph.Adj u v)
    (t : unitInterval) :
    (s(u, v) = s(0, 3) ∧ ∃ t' : unitInterval, (t = 0 ∨ t = 1 ↔ t' = 0 ∨ t' = 1) ∧
      rp2C6EdgePath h t = RealProjectiveSpace.mk 2 (chordSphereArc t')) ∨
    (∃ k : Fin 6, s(u, v) = s(k, k + 1) ∧ ∃ t' : unitInterval,
      (t = 0 ∨ t = 1 ↔ t' = 0 ∨ t' = 1) ∧
      rp2C6EdgePath h t = RealProjectiveSpace.mk 2 (c6SphereArc k (k + 1) t')) := by
  have hsym : t = 0 ∨ t = 1 ↔ σ t = 0 ∨ σ t = 1 := by
    constructor <;> rintro (h | h)
    · rw [h, unitInterval.symm_zero]; exact Or.inr rfl
    · rw [h, unitInterval.symm_one]; exact Or.inl rfl
    · exact Or.inr (unitInterval.symm_bijective.1 (h.trans unitInterval.symm_one.symm))
    · exact Or.inl (unitInterval.symm_bijective.1 (h.trans unitInterval.symm_zero.symm))
  by_cases h03 : u = 0 ∧ v = 3
  · rcases h03 with ⟨rfl, rfl⟩
    exact Or.inl ⟨rfl, t, Iff.rfl, by rw [rp2C6EdgePath_03]; rfl⟩
  · by_cases h30 : u = 3 ∧ v = 0
    · rcases h30 with ⟨rfl, rfl⟩
      exact Or.inl ⟨Sym2.eq_swap, σ t, hsym, by rw [rp2C6EdgePath_30]; rfl⟩
    · have hne : s(u, v) ≠ s(0, 3) := by
        intro heq; rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h03 ⟨rfl, rfl⟩
        · exact h30 ⟨rfl, rfl⟩
      have hc6 : v = u + 1 ∨ u = v + 1 := by
        rcases (rp2C6ChordGraph_adj_iff u v).mp h with h' | h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
        · exact absurd h' h03
        · exact absurd h' h30
      rcases hc6 with rfl | rfl
      · exact Or.inr ⟨u, rfl, t, Iff.rfl, by rw [rp2C6EdgePath_c6 h hne]; rfl⟩
      · refine Or.inr ⟨v, Sym2.eq_swap, σ t, hsym, ?_⟩
        rw [rp2C6EdgePath_c6 h hne]
        change RealProjectiveSpace.mk 2 (c6SphereArc (v + 1) v t) =
          RealProjectiveSpace.mk 2 (c6SphereArc v (v + 1) (σ t))
        congr 1; apply Subtype.ext
        change ‖linSeg _ _ t‖⁻¹ • linSeg _ _ t = ‖linSeg _ _ (σ t)‖⁻¹ • linSeg _ _ (σ t)
        rw [linSeg_symm]

private lemma rp2C6EdgePath_disjoint_of_ne {u₁ v₁ u₂ v₂ : Fin 6}
    (h₁ : rp2C6ChordGraph.Adj u₁ v₁) (h₂ : rp2C6ChordGraph.Adj u₂ v₂)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) (t₁ t₂ : unitInterval)
    (heq : rp2C6EdgePath h₁ t₁ = rp2C6EdgePath h₂ t₂) :
    (t₁ = 0 ∨ t₁ = 1) ∧ (t₂ = 0 ∨ t₂ = 1) := by
  have hz_eq : ∀ {a b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1},
      RealProjectiveSpace.mk 2 a = RealProjectiveSpace.mk 2 b →
      ((a : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 = ((b : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 := by
    intro a b hab
    rw [RealProjectiveSpace.mk_eq_mk_iff] at hab
    rcases hab with rfl | rfl <;> simp
  rcases rp2C6EdgePath_canonical h₁ t₁ with ⟨hs₁, t₁', ht₁, hp₁⟩ | ⟨k₁, hs₁, t₁', ht₁, hp₁⟩ <;>
    rcases rp2C6EdgePath_canonical h₂ t₂ with ⟨hs₂, t₂', ht₂, hp₂⟩ | ⟨k₂, hs₂, t₂', ht₂, hp₂⟩
  · exact absurd (hs₁.trans hs₂.symm) hne
  · rw [hp₁, hp₂] at heq
    have hz := hz_eq heq
    have hle := chordSphereArc_two_sq_le t₁'
    have hge := c6SphereArc_two_sq_ge k₂ t₂'
    exact ⟨ht₁.mpr (hle.2 (by linarith)), ht₂.mpr (hge.2 (by linarith))⟩
  · rw [hp₁, hp₂] at heq
    have hz := hz_eq heq
    have hge := c6SphereArc_two_sq_ge k₁ t₁'
    have hle := chordSphereArc_two_sq_le t₂'
    exact ⟨ht₁.mpr (hge.2 (by linarith)), ht₂.mpr (hle.2 (by linarith))⟩
  · have hk : k₁ ≠ k₂ := fun hk ↦ hne (by rw [hs₁, hs₂, hk])
    rw [hp₁, hp₂] at heq
    obtain ⟨h1, h2⟩ := c6SphereArc_inter_disjoint hk t₁' t₂' heq
    exact ⟨ht₁.mpr h1, ht₂.mpr h2⟩

private lemma rp2C6_adj_add_five (w : Fin 6) : rp2C6ChordGraph.Adj w (w + 5) :=
  Or.inr (Or.inl (by revert w; decide))

private lemma rp2C6_pair_add_one_ne_add_five (w : Fin 6) : s(w, w + 1) ≠ s(w, w + 5) := by
  revert w; decide

/-- `rp2C6ChordDrawing` is a crossing-free topological embedding of `rp2C6ChordGraph` in
`TauCeti.RealProjectiveSpace 2`. -/
theorem rp2C6ChordDrawing_isTopologicalEmbedding : rp2C6ChordDrawing.IsTopologicalEmbedding := by
  refine ⟨?_, ?_, rp2C6EdgePath_disjoint_of_ne⟩
  · intro u v h
    by_cases h03 : u = 0 ∧ v = 3
    · rcases h03 with ⟨rfl, rfl⟩
      change Function.Injective (rp2C6EdgePath h)
      rw [rp2C6EdgePath_03]; exact chordPath03_inj
    · by_cases h30 : u = 3 ∧ v = 0
      · rcases h30 with ⟨rfl, rfl⟩
        change Function.Injective (rp2C6EdgePath h)
        rw [rp2C6EdgePath_30]
        intro t₁ t₂ ht; exact unitInterval.symm_bijective.1 (chordPath03_inj ht)
      · have hne : s(u, v) ≠ s(0, 3) := by
          intro heq; rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h03 ⟨rfl, rfl⟩
          · exact h30 ⟨rfl, rfl⟩
        change Function.Injective (rp2C6EdgePath h)
        rw [rp2C6EdgePath_c6 h hne]; exact c6Path_inj h.ne
  · intro u v h t w htw
    have hother : ∃ w' : Fin 6, rp2C6ChordGraph.Adj w w' ∧ s(w, w') ≠ s(u, v) := by
      by_cases h1 : s(w, w + 1) = s(u, v)
      · exact ⟨w + 5, rp2C6_adj_add_five w, fun h2 ↦
          rp2C6_pair_add_one_ne_add_five w (h1.trans h2.symm)⟩
      · exact ⟨w + 1, Or.inl rfl, h1⟩
    obtain ⟨w', hw', hne_e⟩ := hother
    have hpt : rp2C6EdgePath h t = rp2C6EdgePath hw' 0 := by
      change rp2C6ChordDrawing.edgePath h t = rp2C6ChordDrawing.edgePath hw' 0
      rw [htw, (rp2C6ChordDrawing.edgePath hw').source]
    rcases (rp2C6EdgePath_disjoint_of_ne h hw' hne_e.symm t 0 hpt).1 with rfl | rfl
    · exact Or.inl ⟨(rp2C6ChordDrawing.embV_inj (by simpa using htw)).symm, rfl⟩
    · exact Or.inr ⟨(rp2C6ChordDrawing.embV_inj (by simpa using htw)).symm, rfl⟩

/-- Every $C_6$ edge of `rp2C6ChordGraph` has signature `+1` under `rp2C6ChordDrawing`. -/
theorem rp2C6ChordDrawing_edgeSign_c6 {u v : Fin 6} (h : rp2C6ChordGraph.Adj u v)
    (hne : s(u, v) ≠ s(0, 3)) :
    rp2C6ChordDrawing.edgeSign s(u, v) = 1 := by
  rw [RP2Drawing.edgeSign_mk rp2C6ChordDrawing h, RP2Drawing.edgeDirSign_eq_iff]
  have hLifts : RealProjectiveSpace.mk 2 ∘ (c6SphereArc u v) = rp2C6ChordDrawing.edgePath h := by
    change RealProjectiveSpace.mk 2 ∘ (c6SphereArc u v) = rp2C6EdgePath h
    rw [rp2C6EdgePath_c6 h hne]; rfl
  have h0 : c6SphereArc u v 0 = rp2C6ChordDrawing.liftV u :=
    normalizeSphere_end _ _ 0 (rp2C6LiftV u) (linSeg_zero _ _)
  have h1 : c6SphereArc u v 1 = (1 : ℤˣ) • rp2C6ChordDrawing.liftV v := by
    rw [one_smul]; exact normalizeSphere_end _ _ 1 (rp2C6LiftV v) (linSeg_one _ _)
  exact ((RealProjectiveSpace.isCoveringMap_mk 2).monodromy_eq_apply_one
    (e := ⟨rp2C6ChordDrawing.liftV u, rp2C6ChordDrawing.mk_liftV u⟩) hLifts h0).trans h1

/-- The antipodal chord `s(0, 3)` has signature `-1` under `rp2C6ChordDrawing`. -/
theorem rp2C6ChordDrawing_edgeSign_chord :
    rp2C6ChordDrawing.edgeSign s(0, 3) = -1 := by
  have h03 : rp2C6ChordGraph.Adj 0 3 := by decide
  rw [RP2Drawing.edgeSign_mk rp2C6ChordDrawing h03, RP2Drawing.edgeDirSign_eq_iff]
  have h0 : chordSphereArc 0 = rp2C6ChordDrawing.liftV 0 :=
    normalizeSphere_end _ _ 0 (rp2C6LiftV 0) (linSeg_zero _ _)
  have h1 : chordSphereArc 1 = (-1 : ℤˣ) • rp2C6ChordDrawing.liftV 3 := by
    rw [TauCeti.Sphere.neg_one_smul]
    exact normalizeSphere_end _ _ 1 (-rp2C6LiftV 3) (linSeg_one _ _)
  exact ((RealProjectiveSpace.isCoveringMap_mk 2).monodromy_eq_apply_one
    (e := ⟨rp2C6ChordDrawing.liftV 0, rp2C6ChordDrawing.mk_liftV 0⟩) rfl h0).trans h1

/-- The canonical 6-cycle walk `0 → 1 → 2 → 3 → 4 → 5 → 0` in `rp2C6ChordGraph`. -/
def rp2C6Walk : rp2C6ChordGraph.Walk 0 0 :=
  Walk.cons (by decide : rp2C6ChordGraph.Adj 0 1)
    (Walk.cons (by decide : rp2C6ChordGraph.Adj 1 2)
      (Walk.cons (by decide : rp2C6ChordGraph.Adj 2 3)
        (Walk.cons (by decide : rp2C6ChordGraph.Adj 3 4)
          (Walk.cons (by decide : rp2C6ChordGraph.Adj 4 5)
            (Walk.cons (by decide : rp2C6ChordGraph.Adj 5 0) .nil)))))

lemma rp2C6Walk_isCycle : rp2C6Walk.IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def]
  exact ⟨by decide, by simp [rp2C6Walk], by decide⟩

/-- The upper 4-cycle walk `0 → 1 → 2 → 3 → 0` using the chord `s(0, 3)`. -/
def rp2FourCycleUpperWalk : rp2C6ChordGraph.Walk 0 0 :=
  Walk.cons (by decide : rp2C6ChordGraph.Adj 0 1)
    (Walk.cons (by decide : rp2C6ChordGraph.Adj 1 2)
      (Walk.cons (by decide : rp2C6ChordGraph.Adj 2 3)
        (Walk.cons (by decide : rp2C6ChordGraph.Adj 3 0) .nil)))

lemma rp2FourCycleUpperWalk_isCycle : rp2FourCycleUpperWalk.IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def]
  exact ⟨by decide, by simp [rp2FourCycleUpperWalk], by decide⟩

/-- The lower 4-cycle walk `0 → 5 → 4 → 3 → 0` using the chord `s(0, 3)`. -/
def rp2FourCycleLowerWalk : rp2C6ChordGraph.Walk 0 0 :=
  Walk.cons (by decide : rp2C6ChordGraph.Adj 0 5)
    (Walk.cons (by decide : rp2C6ChordGraph.Adj 5 4)
      (Walk.cons (by decide : rp2C6ChordGraph.Adj 4 3)
        (Walk.cons (by decide : rp2C6ChordGraph.Adj 3 0) .nil)))

lemma rp2FourCycleLowerWalk_isCycle : rp2FourCycleLowerWalk.IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def]
  exact ⟨by decide, by simp [rp2FourCycleLowerWalk], by decide⟩

/-- The outer 6-cycle `C_6` in `rp2C6ChordGraph`. -/
noncomputable def rp2C6Cycle : SimpleCycle rp2C6ChordGraph :=
  SimpleCycle.ofWalk rp2C6Walk rp2C6Walk_isCycle

lemma rp2C6Cycle_def :
    rp2C6Cycle = SimpleCycle.ofWalk rp2C6Walk rp2C6Walk_isCycle := by rfl

lemma rp2C6Cycle_length : rp2C6Cycle.length = 6 := by
  rw [rp2C6Cycle_def, SimpleCycle.length_ofWalk]; rfl

/-- The upper 4-cycle `0 - 1 - 2 - 3 - 0` in `rp2C6ChordGraph`. -/
noncomputable def rp2FourCycleUpper : SimpleCycle rp2C6ChordGraph :=
  SimpleCycle.ofWalk rp2FourCycleUpperWalk rp2FourCycleUpperWalk_isCycle

lemma rp2FourCycleUpper_def :
    rp2FourCycleUpper =
      SimpleCycle.ofWalk rp2FourCycleUpperWalk rp2FourCycleUpperWalk_isCycle := by rfl

lemma rp2FourCycleUpper_length : rp2FourCycleUpper.length = 4 := by
  rw [rp2FourCycleUpper_def, SimpleCycle.length_ofWalk]; rfl

/-- The lower 4-cycle `0 - 5 - 4 - 3 - 0` in `rp2C6ChordGraph`. -/
noncomputable def rp2FourCycleLower : SimpleCycle rp2C6ChordGraph :=
  SimpleCycle.ofWalk rp2FourCycleLowerWalk rp2FourCycleLowerWalk_isCycle

lemma rp2FourCycleLower_def :
    rp2FourCycleLower =
      SimpleCycle.ofWalk rp2FourCycleLowerWalk rp2FourCycleLowerWalk_isCycle := by rfl

lemma rp2FourCycleLower_length : rp2FourCycleLower.length = 4 := by
  rw [rp2FourCycleLower_def, SimpleCycle.length_ofWalk]; rfl

private lemma rp2C6Cycle_edges :
    rp2C6Cycle.edges = ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 0)} :
      Finset (Sym2 (Fin 6))) := by
  ext e
  rw [rp2C6Cycle_def, SimpleCycle.mem_edges_ofWalk_iff]
  induction e using Sym2.ind with | _ a b => fin_cases a <;> fin_cases b <;> decide

private lemma rp2C6Cycle_eq_of_notMem_chord (γ : SimpleCycle rp2C6ChordGraph)
    (hnot : s(0, 3) ∉ γ.edges) : γ = rp2C6Cycle := by
  have hsub : γ.edges ⊆ rp2C6Cycle.edges := by
    intro e he
    have hadj := γ.edges_subset_edgeSet he
    rw [rp2C6Cycle_edges]
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, rp2C6ChordGraph_adj_iff] at hadj
      have hne_ch : s(a, b) ≠ s(0, 3) := fun heq ↦ hnot (heq ▸ he)
      fin_cases a <;> fin_cases b <;> revert hadj hne_ch <;> decide
  obtain ⟨e₀, he₀⟩ : γ.edges.Nonempty := by
    rw [← Finset.card_pos, ← SimpleCycle.length_def]; have := γ.three_le_length; omega
  have hv₀ : e₀.out.1 ∈ cycleVerts γ :=
    (mem_cycleVerts_iff γ e₀.out.1).mpr ⟨e₀, he₀, Sym2.out_fst_mem e₀⟩
  have hflt_eq : ∀ v : Fin 6, v ∈ cycleVerts γ →
      (γ.edges.filter fun e' ↦ v ∈ e') = (rp2C6Cycle.edges.filter fun e' ↦ v ∈ e') := by
    intro v hv
    obtain ⟨e, he, hve⟩ := (mem_cycleVerts_iff γ v).mp hv
    have hcardγ : (γ.edges.filter fun e' ↦ v ∈ e').card = 2 :=
      γ.card_edges_incident_of_mem ⟨e, he, hve⟩
    have hcard6 : (rp2C6Cycle.edges.filter fun e' ↦ v ∈ e').card = 2 := by
      rw [rp2C6Cycle_edges]; fin_cases v <;> decide
    exact Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hsub) (by omega)
  have hstep : ∀ v : Fin 6, v ∈ cycleVerts γ → v + 1 ∈ cycleVerts γ := fun v hv ↦ by
    have hin6 : s(v, v + 1) ∈ rp2C6Cycle.edges := by rw [rp2C6Cycle_edges]; fin_cases v <;> decide
    have hmem : s(v, v + 1) ∈ (γ.edges.filter fun e' ↦ v ∈ e') := by
      rw [hflt_eq v hv, Finset.mem_filter]; exact ⟨hin6, Sym2.mem_mk_left _ _⟩
    exact (mem_cycleVerts_iff γ (v + 1)).mpr
      ⟨s(v, v + 1), (Finset.mem_filter.mp hmem).1, Sym2.mem_mk_right _ _⟩
  have hiter : ∀ k : ℕ, (· + 1)^[k] e₀.out.1 ∈ cycleVerts γ := fun k ↦ by
    induction k with
    | zero => exact hv₀
    | succ k ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
  have hall : ∀ v : Fin 6, v ∈ cycleVerts γ := fun v ↦ by
    have hreach : ∃ k ≤ 5, (· + 1)^[k] e₀.out.1 = v := by
      generalize e₀.out.1 = a
      fin_cases a <;> fin_cases v <;>
        first | exact ⟨0, by decide, rfl⟩ | exact ⟨1, by decide, rfl⟩ |
          exact ⟨2, by decide, rfl⟩ | exact ⟨3, by decide, rfl⟩ |
          exact ⟨4, by decide, rfl⟩ | exact ⟨5, by decide, rfl⟩
    obtain ⟨k, _, rfl⟩ := hreach
    exact hiter k
  apply SimpleCycle.ext; refine Finset.Subset.antisymm hsub fun e he ↦ ?_
  have hmem : e ∈ (γ.edges.filter fun e'' ↦ e.out.1 ∈ e'') := by
    rw [hflt_eq e.out.1 (hall e.out.1), Finset.mem_filter]; exact ⟨he, Sym2.out_fst_mem e⟩
  exact (Finset.mem_filter.mp hmem).1

/-- **Concrete Projective-Plane Non-Vacuity Witness**: in `rp2C6ChordDrawing` of
`rp2C6ChordGraph` ($C_6 + \{0, 3\}$) inside `TauCeti.RealProjectiveSpace 2`:
1. `rp2C6ChordDrawing` is a crossing-free topological embedding;
2. the outer 6-cycle `rp2C6Cycle` is contractible in `RealProjectiveSpace 2`;
3. both 4-cycles (`rp2FourCycleUpper`, `rp2FourCycleLower`) are non-contractible in
   `RealProjectiveSpace 2` (even though they are strictly shorter than `rp2C6Cycle`);
4. `rp2C6Cycle` is a shortest contractible cycle (`IsShortestContractible`) of length `6`. -/
theorem exists_rp2Drawing_c6Chord_contractible_witness :
    rp2C6ChordDrawing.IsTopologicalEmbedding ∧
      (rp2C6ChordDrawing.walkPath rp2C6Walk).toCircle ∈
        TauCeti.contractibleLoops (RealProjectiveSpace 2) ∧
      (rp2C6ChordDrawing.walkPath rp2FourCycleUpperWalk).toCircle ∉
        TauCeti.contractibleLoops (RealProjectiveSpace 2) ∧
      (rp2C6ChordDrawing.walkPath rp2FourCycleLowerWalk).toCircle ∉
        TauCeti.contractibleLoops (RealProjectiveSpace 2) ∧
      rp2C6ChordDrawing.IsShortestContractible rp2C6Cycle ∧
      rp2FourCycleUpper.length < rp2C6Cycle.length := by
  have hc6_tw : rp2C6ChordDrawing.toScheme.IsTwosided rp2C6Cycle := by
    rw [GeneralizedEmbeddingScheme.isTwosided_iff, edgeFinsetSign_def, rp2C6Cycle_edges]
    refine Finset.prod_eq_one fun e he ↦ ?_
    rw [RP2Drawing.toScheme_sig]
    rcases (by simpa using he :
        e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) ∨
        e = s(3, 4) ∨ e = s(4, 5) ∨ e = s(5, 0)) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact rp2C6ChordDrawing_edgeSign_c6 (by decide) (by decide)
  have honeside : ∀ w : rp2C6ChordGraph.Walk 0 0, ∀ hw : w.IsCycle,
      w.edges.toFinset = {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} ∨
      w.edges.toFinset = {s(0, 5), s(5, 4), s(4, 3), s(3, 0)} →
      ¬ rp2C6ChordDrawing.toScheme.IsTwosided (SimpleCycle.ofWalk w hw) := by
    intro w hw hset
    rw [GeneralizedEmbeddingScheme.isTwosided_iff, edgeFinsetSign_def,
      SimpleCycle.edges_ofWalk_eq_toFinset, RP2Drawing.toScheme_sig]
    rcases hset with hset | hset <;> rw [hset, Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      rp2C6ChordDrawing_edgeSign_c6 (by decide) (by decide),
      rp2C6ChordDrawing_edgeSign_c6 (by decide) (by decide),
      rp2C6ChordDrawing_edgeSign_c6 (by decide) (by decide),
      Sym2.eq_swap (a := (3 : Fin 6)) (b := 0), rp2C6ChordDrawing_edgeSign_chord] <;> decide
  have hu_one := honeside rp2FourCycleUpperWalk rp2FourCycleUpperWalk_isCycle
    (Or.inl (by decide))
  have hl_one := honeside rp2FourCycleLowerWalk rp2FourCycleLowerWalk_isCycle
    (Or.inr (by decide))
  have hshort : rp2C6ChordDrawing.IsShortestContractible rp2C6Cycle := by
    rw [← RP2Drawing.isShortestTwosided_iff_isShortestContractible, isShortestTwosided_iff]
    refine ⟨hc6_tw, fun γ' hγ' ↦ ?_⟩
    have hnot : s(0, 3) ∉ γ'.edges := fun hmem ↦ by
      have hsub : γ'.edges.prod rp2C6ChordDrawing.toScheme.sig = -1 := by
        rw [← Finset.mul_prod_erase γ'.edges _ hmem, RP2Drawing.toScheme_sig,
          rp2C6ChordDrawing_edgeSign_chord]
        have hrest : (γ'.edges.erase s(0, 3)).prod rp2C6ChordDrawing.edgeSign = 1 := by
          refine Finset.prod_eq_one fun e he ↦ ?_
          have hne := Finset.ne_of_mem_erase he
          have hadj := γ'.edges_subset_edgeSet (Finset.mem_of_mem_erase he)
          induction e using Sym2.ind with | _ a b => exact rp2C6ChordDrawing_edgeSign_c6 hadj hne
        rw [hrest, mul_one]
      rw [GeneralizedEmbeddingScheme.isTwosided_iff, edgeFinsetSign_def] at hγ'
      rw [hsub] at hγ'; exact absurd hγ' (by decide)
    rw [rp2C6Cycle_eq_of_notMem_chord γ' hnot]
  have hlen4 : rp2FourCycleUpper.length < rp2C6Cycle.length := by
    rw [rp2FourCycleUpper, rp2C6Cycle, SimpleCycle.length_ofWalk, SimpleCycle.length_ofWalk]
    decide
  refine ⟨rp2C6ChordDrawing_isTopologicalEmbedding, ?_, ?_, ?_, hshort, hlen4⟩
  · exact (isTwosided_iff_cycleLoop_mem_contractibleLoops rp2C6ChordDrawing
      rp2C6Walk_isCycle rfl).mp hc6_tw
  · exact mt (isTwosided_iff_cycleLoop_mem_contractibleLoops rp2C6ChordDrawing
      rp2FourCycleUpperWalk_isCycle rfl).mpr hu_one
  · exact mt (isTwosided_iff_cycleLoop_mem_contractibleLoops rp2C6ChordDrawing
      rp2FourCycleLowerWalk_isCycle rfl).mpr hl_one

private noncomputable def k4LiftV : Fin 4 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  | 0 => ⟨vec3 0 0 1, by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖vec3 0 0 1‖ ^ 2 = 1 := by rw [norm_sq_vec3]; norm_num
      nlinarith [norm_nonneg (vec3 0 0 1)]⟩
  | 1 => rp2C6LiftV 0
  | 2 => rp2C6LiftV 2
  | 3 => rp2C6LiftV 4

private lemma k4LiftV_two_pos (k : Fin 4) : 0 < (k4LiftV k : EuclideanSpace ℝ (Fin 3)) 2 := by
  fin_cases k <;> first | exact zero_lt_one | exact half_pos s3_pos

private noncomputable def k4EmbV (k : Fin 4) : RealProjectiveSpace 2 :=
  RealProjectiveSpace.mk 2 (k4LiftV k)

private lemma k4EmbV_inj : Function.Injective k4EmbV := by
  intro j k hjk
  rw [k4EmbV, k4EmbV, RealProjectiveSpace.mk_eq_mk_iff] at hjk
  rcases hjk with h | h
  · have hx := congr_arg (fun w : sphere _ 1 ↦ (w : EuclideanSpace ℝ (Fin 3)) 0) h
    have hy := congr_arg (fun w : sphere _ 1 ↦ (w : EuclideanSpace ℝ (Fin 3)) 1) h
    fin_cases j <;> fin_cases k <;> first
      | rfl
      | (dsimp [k4LiftV, rp2C6LiftV] at hx hy
         rw [vec3_zero, vec3_zero] at hx; rw [vec3_one, vec3_one] at hy
         dsimp [rp2C6X, rp2C6YCoeff] at hx hy
         nlinarith [s3_pos])
  · exfalso
    have hz := congr_arg (fun w : sphere _ 1 ↦ (w : EuclideanSpace ℝ (Fin 3)) 2) h
    have hj := k4LiftV_two_pos j; have hk := k4LiftV_two_pos k
    change (k4LiftV j : EuclideanSpace ℝ (Fin 3)) 2 =
      -((k4LiftV k : EuclideanSpace ℝ (Fin 3)) 2) at hz
    linarith

private lemma k4Seg_ne_zero (u v : Fin 4) (t : unitInterval) :
    linSeg (k4LiftV u).1 (k4LiftV v).1 t ≠ 0 := fun h ↦ by
  have hz := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) h
  change (1 - (t : ℝ)) * (k4LiftV u : EuclideanSpace ℝ (Fin 3)) 2 +
    (t : ℝ) * (k4LiftV v : EuclideanSpace ℝ (Fin 3)) 2 = 0 at hz
  have hu := k4LiftV_two_pos u; have hv := k4LiftV_two_pos v
  have := t.2.1; have := t.2.2
  rcases eq_or_lt_of_le t.2.1 with h0 | h0 <;> nlinarith

/-- Explicit upper-hemisphere `RP2Drawing` of $K_4$ (`⊤ : SimpleGraph (Fin 4)`), realizing all
edges in the contractible upper hemisphere `z > 0`. -/
noncomputable def k4UpperCapRP2Drawing : RP2Drawing (⊤ : SimpleGraph (Fin 4)) where
  embV := k4EmbV
  embV_inj := k4EmbV_inj
  liftV := k4LiftV
  mk_liftV _ := rfl
  edgePath {u v} _ := sphereArcPath (k4Seg_ne_zero u v)
  edgePath_symm {u v} _ := sphereArcPath_symm (k4Seg_ne_zero u v) (k4Seg_ne_zero v u)
  rot := Classical.choose (SimpleGraph.exists_isGraphRotation (⊤ : SimpleGraph (Fin 4)))
  isGraphRotation :=
    Classical.choose_spec (SimpleGraph.exists_isGraphRotation (⊤ : SimpleGraph (Fin 4)))

/-- Link between the orientable genus-0 strong surface embedding
`SimpleGraph.completeGraphFin4SurfaceEmbedding` of $K_4$ and its contractible upper-hemisphere
`RP²`-drawing `k4UpperCapRP2Drawing` (in which every edge has signature `+1` and every simple
cycle is contractible in `RealProjectiveSpace 2`). -/
theorem completeGraphFin4_rp2_and_surfaceEmbedding :
    SimpleGraph.completeGraphFin4SurfaceEmbedding.IsOrientable ∧
      SimpleGraph.completeGraphFin4SurfaceEmbedding.IsStrong ∧
      SimpleGraph.completeGraphFin4SurfaceEmbedding.genus = 0 ∧
      (∀ e : Sym2 (Fin 4), k4UpperCapRP2Drawing.edgeSign e = 1) ∧
      (∀ γ : SimpleCycle (⊤ : SimpleGraph (Fin 4)),
        k4UpperCapRP2Drawing.IsContractibleCycle γ) := by
  have hsig : ∀ e : Sym2 (Fin 4), k4UpperCapRP2Drawing.edgeSign e = 1 := fun e ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      by_cases hadj : (⊤ : SimpleGraph (Fin 4)).Adj u v
      · rw [RP2Drawing.edgeSign_mk k4UpperCapRP2Drawing hadj, RP2Drawing.edgeDirSign_eq_iff]
        have h0 : normalizeSphere (linSeg (k4LiftV u).1 (k4LiftV v).1) (k4Seg_ne_zero u v) 0 =
            k4UpperCapRP2Drawing.liftV u :=
          normalizeSphere_end _ _ 0 (k4LiftV u) (linSeg_zero _ _)
        have h1 : normalizeSphere (linSeg (k4LiftV u).1 (k4LiftV v).1) (k4Seg_ne_zero u v) 1 =
            (1 : ℤˣ) • k4UpperCapRP2Drawing.liftV v := by
          rw [one_smul]; exact normalizeSphere_end _ _ 1 (k4LiftV v) (linSeg_one _ _)
        exact ((RealProjectiveSpace.isCoveringMap_mk 2).monodromy_eq_apply_one
          (e := ⟨k4UpperCapRP2Drawing.liftV u, k4UpperCapRP2Drawing.mk_liftV u⟩) rfl h0).trans h1
      · exact RP2Drawing.edgeSign_eq_one_of_not_adj k4UpperCapRP2Drawing hadj
  refine ⟨SimpleGraph.isOrientable_completeGraphFin4SurfaceEmbedding,
    SimpleGraph.isStrong_completeGraphFin4SurfaceEmbedding,
    SimpleGraph.genus_completeGraphFin4SurfaceEmbedding, hsig, fun γ ↦ ?_⟩
  rw [← RP2Drawing.isTwosided_iff_isContractibleCycle,
    GeneralizedEmbeddingScheme.isTwosided_iff, edgeFinsetSign_def, RP2Drawing.toScheme_sig]
  exact Finset.prod_eq_one fun e _ ↦ hsig e

end ConcreteWitnesses

end Papers.arxiv_0807_1620
