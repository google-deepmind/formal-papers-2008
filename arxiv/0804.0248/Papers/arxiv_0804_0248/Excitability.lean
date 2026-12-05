module

public import PaperLib.Topology.JordanCurve.Enclosure
public import Papers.arxiv_0804_0248.Defs

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Topology.JordanCurve.Path

/-!
# Excitable Trajectories and Landmarks (`arXiv:0804.0248v1`, Section 3.1)

Formalization of backward trajectory uniqueness in $\mathbb{R}^{2+}$, the $n$-excitable
trajectory definition (Definition 3.2, `\label{def_excite}`), landmarks ($t_r, M, t_m, t_M$),
regions ($G, L, S, T, \hat{T}$), and Jordan-curve enclosure properties from Section 3.1
(`\label{sub: basic}`) of Judy Day, Jonathan Rubin, and Carson C. Chow, *Competition between
transients in the rate of approach to a fixed point* (`arXiv:0804.0248v1`, DOI
`10.1137/080718929`, `Day_Article.tex`).

## Main declarations

- `Papers.«arxiv-0804.0248».traj_eq_of_eq_nonnegQuad`: backward/forward orbit uniqueness in
  $\mathbb{R}^{2+}$.
- `Papers.«arxiv-0804.0248».IsExcitable`, `Papers.«arxiv-0804.0248».IsOneExcitable`:
  Definition 3.2 (`\label{def_excite}`).
- `Papers.«arxiv-0804.0248».excitableReturnTime`, `Papers.«arxiv-0804.0248».excitableMaxX`,
  `Papers.«arxiv-0804.0248».excitableMaxMinTime`, `Papers.«arxiv-0804.0248».excitableMaxMaxTime`:
  landmarks $t_r, M, t_m, t_M$ (Definitions 3.3 and 3.7).
- `Papers.«arxiv-0804.0248».excitableGraphSegment`,
  `Papers.«arxiv-0804.0248».excitableLeftSegment`,
  `Papers.«arxiv-0804.0248».excitableBoundaryCurve`,
  `Papers.«arxiv-0804.0248».excitableRegionS`, `Papers.«arxiv-0804.0248».excitableRegionT`,
  `Papers.«arxiv-0804.0248».excitableRegionTHat`: regions $G, L, S, T, \hat{T}$.
- `Papers.«arxiv-0804.0248».IsExcitable.landmarks`,
  `Papers.«arxiv-0804.0248».IsExcitable.isJordanCurve_boundaryCurve`: structural and
  Jordan-curve theorems for $n$-excitable trajectories.

## Source correspondence

- `Day_Article.tex`:
  - Section 3.1 (`\label{sub: basic}`, lines 273–382): Definition 3.2 (`\label{def_excite}`),
    Definitions 3.3 and 3.7 ($t_r, M, t_m, t_M$), Definition 3.4 (`\label{DEF: G}`),
    Definition 3.5 (`\label{DEF: S}`), Definition 3.6 (`\label{DEF: Sbar}`),
    Definition 3.9 (`\label{DEF: Shat}`).

## Formalization notes

None for the declarations in this module.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_0804_0248

/-! ### 1. Backward Uniqueness on `nonnegQuad` -/

section BackwardUniqueness

private lemma locallyLipschitzOn_neg_planarField {f g : ℝ → ℝ → ℝ}
    (hv : LocallyLipschitzOn nonnegQuad (planarField f g)) :
    LocallyLipschitzOn nonnegQuad (planarField (fun x y ↦ -f x y) (fun x y ↦ -g x y)) := by
  intro x hx
  obtain ⟨K, t, ht, hL⟩ := hv hx
  refine ⟨K, t, ht, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  have h1 : planarField (fun x y ↦ -f x y) (fun x y ↦ -g x y) a = -(planarField f g a) := by
    simp [planarField_apply]
  have h2 : planarField (fun x y ↦ -f x y) (fun x y ↦ -g x y) b = -(planarField f g b) := by
    simp [planarField_apply]
  rw [h1, h2, dist_neg_neg]
  exact hL.dist_le_mul a ha b hb

private lemma isSolOn_reverse {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ} {T : ℝ}
    (hφ : IsSolOn f g (Icc 0 T) φ) :
    IsSolOn (fun x y ↦ -f x y) (fun x y ↦ -g x y) (Icc 0 T) (fun u ↦ φ (T - u)) := by
  refine IsSolOn.of_forall fun u hu ↦ ?_
  have hmaps : MapsTo (fun r ↦ T - r) (Icc 0 T) (Icc 0 T) := fun r hr ↦
    ⟨sub_nonneg.mpr hr.2, sub_le_self T hr.1⟩
  have htu : T - u ∈ Icc 0 T := hmaps hu
  have hd : HasDerivWithinAt (fun r ↦ T - r) (-1) (Icc 0 T) u :=
    ((hasDerivAt_const u T).sub (hasDerivAt_id u)).hasDerivWithinAt.congr_deriv (by ring)
  have hcomp := (hφ.hasDerivWithinAt htu).scomp u hd hmaps
  exact hcomp.congr_deriv (by simp [planarField_apply])

/-- **Trajectory non-crossing (orbit uniqueness)**: if `φ` and `ψ` are forward solutions in
`nonnegQuad` of a locally Lipschitz planar vector field and `φ s = ψ t` (`0 ≤ s`, `0 ≤ t`), then
either `s ≤ t` and `φ 0 = ψ (t - s)`, or `t ≤ s` and `φ (s - t) = ψ 0`. -/
theorem traj_eq_of_eq_nonnegQuad {f g : ℝ → ℝ → ℝ}
    (hv : LocallyLipschitzOn nonnegQuad (planarField f g))
    {φ ψ : ℝ → ℝ × ℝ} (hφ : IsForwardSol f g φ) (hψ : IsForwardSol f g ψ)
    (hφ_nn : ∀ r ≥ 0, φ r ∈ nonnegQuad) (hψ_nn : ∀ r ≥ 0, ψ r ∈ nonnegQuad)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (heq : φ s = ψ t) :
    (s ≤ t ∧ φ 0 = ψ (t - s)) ∨ (t ≤ s ∧ φ (s - t) = ψ 0) := by
  have hv_neg := locallyLipschitzOn_neg_planarField hv
  have hφ_rev : IsSolOn (fun x y ↦ -f x y) (fun x y ↦ -g x y) (Icc 0 (min s t))
      (fun u ↦ φ (s - u)) :=
    (isSolOn_reverse (hφ.mono Icc_subset_Ici_self)).mono
      (Icc_subset_Icc_right (min_le_left s t))
  have hψ_rev : IsSolOn (fun x y ↦ -f x y) (fun x y ↦ -g x y) (Icc 0 (min s t))
      (fun u ↦ ψ (t - u)) :=
    (isSolOn_reverse (hψ.mono Icc_subset_Ici_self)).mono
      (Icc_subset_Icc_right (min_le_right s t))
  have heq_rev := eqOn_Icc_of_locallyLipschitzOn_nonnegQuad hv_neg hφ_rev hψ_rev
    (fun u hu ↦ hφ_nn (s - u) (by linarith [hu.2, min_le_left s t]))
    (fun u hu ↦ hψ_nn (t - u) (by linarith [hu.2, min_le_right s t]))
    (by simpa using heq)
  rcases le_total s t with hst | hts
  · left
    refine ⟨hst, ?_⟩
    have h0 : s ∈ Icc 0 (min s t) := ⟨hs, le_min le_rfl hst⟩
    simpa [sub_self] using heq_rev h0
  · right
    refine ⟨hts, ?_⟩
    have h0 : t ∈ Icc 0 (min s t) := ⟨ht, le_min hts le_rfl⟩
    simpa [sub_self] using heq_rev h0

end BackwardUniqueness

/-! ### 2. $n$-Excitable Trajectories and Landmarks (`def_excite`, $t_r, M, t_m, t_M$) -/

section ExcitableDefs

/-- Switching-time witnesses for an `n`-excitable trajectory (Definition 3.2). -/
def IsExcitableAt (n : ℕ) (f g : ℝ → ℝ → ℝ) (φ : ℝ → ℝ × ℝ) (te : Fin (2 * n) → ℝ) : Prop :=
  ∃ hn : 0 < n,
    te ⟨0, by omega⟩ = 0 ∧
    StrictMono te ∧
    (∀ i : Fin (2 * n), i.1 ≠ 0 → (φ 0).1 < (φ (te i)).1) ∧
    (∀ t ∈ Icc 0 (te ⟨2 * n - 1, by omega⟩), 0 < g (φ t).1 (φ t).2) ∧
    (∀ t ∈ Ico 0 (te ⟨1, by omega⟩), 0 < f (φ t).1 (φ t).2) ∧
    (∀ i : Fin n, i.1 ≠ 0 →
      ∀ t ∈ Ioo (te ⟨2 * i.1, by omega⟩) (te ⟨2 * i.1 + 1, by omega⟩), 0 < f (φ t).1 (φ t).2) ∧
    (∀ i : Fin (n - 1),
      ∀ t ∈ Ioo (te ⟨2 * i.1 + 1, by omega⟩) (te ⟨2 * (i.1 + 1), by omega⟩),
        f (φ t).1 (φ t).2 < 0) ∧
    (∀ t > te ⟨2 * n - 1, by omega⟩, f (φ t).1 (φ t).2 < 0)

/-- Characterization of `IsExcitableAt`. -/
@[grind =]
theorem isExcitableAt_iff {n : ℕ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ} {te : Fin (2 * n) → ℝ} :
    IsExcitableAt n f g φ te ↔
      ∃ hn : 0 < n,
        te ⟨0, by omega⟩ = 0 ∧
        StrictMono te ∧
        (∀ i : Fin (2 * n), i.1 ≠ 0 → (φ 0).1 < (φ (te i)).1) ∧
        (∀ t ∈ Icc 0 (te ⟨2 * n - 1, by omega⟩), 0 < g (φ t).1 (φ t).2) ∧
        (∀ t ∈ Ico 0 (te ⟨1, by omega⟩), 0 < f (φ t).1 (φ t).2) ∧
        (∀ i : Fin n, i.1 ≠ 0 →
          ∀ t ∈ Ioo (te ⟨2 * i.1, by omega⟩) (te ⟨2 * i.1 + 1, by omega⟩),
            0 < f (φ t).1 (φ t).2) ∧
        (∀ i : Fin (n - 1),
          ∀ t ∈ Ioo (te ⟨2 * i.1 + 1, by omega⟩) (te ⟨2 * (i.1 + 1), by omega⟩),
            f (φ t).1 (φ t).2 < 0) ∧
        (∀ t > te ⟨2 * n - 1, by omega⟩, f (φ t).1 (φ t).2 < 0) := by rfl

/-- Definition 3.2 (`\label{def_excite}`): a trajectory `φ` is `n`-excitable (`n > 0`) for
`(f, g)` if there exist switching times `0 = t_{e_0} < t_{e_1} < ... < t_{e_{2n-1}}` such that:
- `(a)` `φ₁(t_{e_i}) > φ₁(0)` for all `i > 0`;
- `(b)` `g(φ(t)) > 0` on `[0, t_{e_{2n-1}}]`;
- `(c)` `f(φ(t)) > 0` on `[0, t_{e_1})` and `(t_{e_{2i}}, t_{e_{2i+1}})` (`1 ≤ i < n`), and
  `f(φ(t)) < 0` on `(t_{e_{2i+1}}, t_{e_{2(i+1)}})` (`0 ≤ i < n - 1`) and `(t_{e_{2n-1}}, ∞)`. -/
def IsExcitable (n : ℕ) (f g : ℝ → ℝ → ℝ) (φ : ℝ → ℝ × ℝ) : Prop :=
  ∃ te : Fin (2 * n) → ℝ, IsExcitableAt n f g φ te

/-- Definitional unfolding of `IsExcitable`. -/
theorem isExcitable_def (n : ℕ) (f g : ℝ → ℝ → ℝ) (φ : ℝ → ℝ × ℝ) :
    IsExcitable n f g φ = ∃ te : Fin (2 * n) → ℝ, IsExcitableAt n f g φ te := by rfl

/-- Characterization of `IsExcitable`. -/
@[grind =]
theorem isExcitable_iff {n : ℕ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ} :
    IsExcitable n f g φ ↔ ∃ te : Fin (2 * n) → ℝ, IsExcitableAt n f g φ te := by rfl

/-- An `excitable` trajectory is a `1`-excitable trajectory (Definition 3.2). -/
def IsOneExcitable (f g : ℝ → ℝ → ℝ) (φ : ℝ → ℝ × ℝ) : Prop :=
  IsExcitable 1 f g φ

/-- Definitional unfolding of `IsOneExcitable`. -/
theorem isOneExcitable_def (f g : ℝ → ℝ → ℝ) (φ : ℝ → ℝ × ℝ) :
    IsOneExcitable f g φ = IsExcitable 1 f g φ := by rfl

/-- Characterization of `IsOneExcitable`. -/
@[simp, grind =]
theorem isOneExcitable_iff {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ} :
    IsOneExcitable f g φ ↔ IsExcitable 1 f g φ := by rfl

/-- First positive return time `t_r > 0` where `φ₁(t_r) = φ₁(0)`. -/
noncomputable def excitableReturnTime (φ : ℝ → ℝ × ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ (φ t).1 = (φ 0).1}

/-- Explicit defining formula for `excitableReturnTime`. -/
theorem excitableReturnTime_def (φ : ℝ → ℝ × ℝ) :
    excitableReturnTime φ = sInf {t : ℝ | 0 < t ∧ (φ t).1 = (φ 0).1} := by rfl

/-- Maximum `x`-coordinate `M = sup_{t ≥ 0} φ₁(t)` along a trajectory. -/
noncomputable def excitableMaxX (φ : ℝ → ℝ × ℝ) : ℝ :=
  sSup ((fun t ↦ (φ t).1) '' Ici 0)

/-- Explicit defining formula for `excitableMaxX`. -/
theorem excitableMaxX_def (φ : ℝ → ℝ × ℝ) :
    excitableMaxX φ = sSup ((fun t ↦ (φ t).1) '' Ici 0) := by rfl

/-- Minimal nonnegative time `t_m` where `φ₁` attains `M = excitableMaxX φ`. -/
noncomputable def excitableMaxMinTime (φ : ℝ → ℝ × ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ (φ t).1 = excitableMaxX φ}

/-- Explicit defining formula for `excitableMaxMinTime`. -/
theorem excitableMaxMinTime_def (φ : ℝ → ℝ × ℝ) :
    excitableMaxMinTime φ = sInf {t : ℝ | 0 ≤ t ∧ (φ t).1 = excitableMaxX φ} := by rfl

/-- Maximal nonnegative time `t_M` where `φ₁` attains `M = excitableMaxX φ`. -/
noncomputable def excitableMaxMaxTime (φ : ℝ → ℝ × ℝ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ (φ t).1 = excitableMaxX φ}

/-- Explicit defining formula for `excitableMaxMaxTime`. -/
theorem excitableMaxMaxTime_def (φ : ℝ → ℝ × ℝ) :
    excitableMaxMaxTime φ = sSup {t : ℝ | 0 ≤ t ∧ (φ t).1 = excitableMaxX φ} := by rfl

/-- Definition 3.4 (`\label{DEF: G}`): graph segment `G = {φ(t) | t ∈ (0, t_r]}`. -/
noncomputable def excitableGraphSegment (φ : ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  φ '' Ioc 0 (excitableReturnTime φ)

/-- Explicit defining formula for `excitableGraphSegment`. -/
theorem excitableGraphSegment_def (φ : ℝ → ℝ × ℝ) :
    excitableGraphSegment φ = φ '' Ioc 0 (excitableReturnTime φ) := by rfl

/-- Membership characterization for `excitableGraphSegment`. -/
@[simp, grind =]
theorem mem_excitableGraphSegment_iff {φ : ℝ → ℝ × ℝ} {p : ℝ × ℝ} :
    p ∈ excitableGraphSegment φ ↔ ∃ t ∈ Ioc 0 (excitableReturnTime φ), φ t = p := by rfl

/-- Definition 3.5 (`\label{DEF: S}`): vertical segment `L = {x_r} × (y_r, φ₂(t_r)]`. -/
noncomputable def excitableLeftSegment (φ : ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {(φ 0).1} ×ˢ Ioc (φ 0).2 (φ (excitableReturnTime φ)).2

/-- Explicit defining formula for `excitableLeftSegment`. -/
theorem excitableLeftSegment_def (φ : ℝ → ℝ × ℝ) :
    excitableLeftSegment φ = {(φ 0).1} ×ˢ Ioc (φ 0).2 (φ (excitableReturnTime φ)).2 := by rfl

/-- Membership characterization for `excitableLeftSegment`. -/
@[simp, grind =]
theorem mem_excitableLeftSegment_iff {φ : ℝ → ℝ × ℝ} {p : ℝ × ℝ} :
    p ∈ excitableLeftSegment φ ↔
      p.1 = (φ 0).1 ∧ p.2 ∈ Ioc (φ 0).2 (φ (excitableReturnTime φ)).2 := by
  simp [excitableLeftSegment_def]

/-- Closed boundary curve `φ([0, t_r]) ∪ ({x_r} × [y_r, φ₂(t_r)])` in `ℂ` associated to an
excitable trajectory `φ`. -/
noncomputable def excitableBoundaryCurve (φ : ℝ → ℝ × ℝ) : Set ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.symm ''
    ((φ '' Icc 0 (excitableReturnTime φ)) ∪
      ({(φ 0).1} ×ˢ Icc (φ 0).2 (φ (excitableReturnTime φ)).2))

/-- Explicit defining formula for `excitableBoundaryCurve`. -/
theorem excitableBoundaryCurve_def (φ : ℝ → ℝ × ℝ) :
    excitableBoundaryCurve φ =
      Complex.equivRealProdCLM.toHomeomorph.symm ''
        ((φ '' Icc 0 (excitableReturnTime φ)) ∪
          ({(φ 0).1} ×ˢ Icc (φ 0).2 (φ (excitableReturnTime φ)).2)) := by rfl

/-- Decomposition of `excitableBoundaryCurve` as a union of its arc and vertical segment. -/
theorem excitableBoundaryCurve_eq_union (φ : ℝ → ℝ × ℝ) :
    excitableBoundaryCurve φ =
      Complex.equivRealProdCLM.toHomeomorph.symm '' (φ '' Icc 0 (excitableReturnTime φ)) ∪
        Complex.equivRealProdCLM.toHomeomorph.symm ''
          ({(φ 0).1} ×ˢ Icc (φ 0).2 (φ (excitableReturnTime φ)).2) := by
  rw [excitableBoundaryCurve_def, image_union]

/-- Membership characterization for `excitableBoundaryCurve`. -/
theorem mem_excitableBoundaryCurve_iff {φ : ℝ → ℝ × ℝ} {z : ℂ} :
    z ∈ excitableBoundaryCurve φ ↔
      ∃ p ∈ (φ '' Icc 0 (excitableReturnTime φ)) ∪
        ({(φ 0).1} ×ˢ Icc (φ 0).2 (φ (excitableReturnTime φ)).2),
        Complex.equivRealProdCLM.toHomeomorph.symm p = z := by rfl

/-- Definition 3.5 (`\label{DEF: S}`): region `S = L ∪ Int(G ∪ L)` when `y_r < φ₂(t_r)` (and `L`
otherwise). -/
noncomputable def excitableRegionS (φ : ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  excitableLeftSegment φ ∪
    if (φ 0).2 < (φ (excitableReturnTime φ)).2 then
      Complex.equivRealProdCLM.toHomeomorph '' TauCeti.jordanInside (excitableBoundaryCurve φ)
    else ∅

/-- Explicit defining formula for `excitableRegionS`. -/
theorem excitableRegionS_def (φ : ℝ → ℝ × ℝ) :
    excitableRegionS φ =
      excitableLeftSegment φ ∪
        if (φ 0).2 < (φ (excitableReturnTime φ)).2 then
          Complex.equivRealProdCLM.toHomeomorph '' TauCeti.jordanInside (excitableBoundaryCurve φ)
        else ∅ := by rfl

/-- Membership characterization for `excitableRegionS`. -/
@[simp, grind =]
theorem mem_excitableRegionS_iff {φ : ℝ → ℝ × ℝ} {p : ℝ × ℝ} :
    p ∈ excitableRegionS φ ↔
      p ∈ excitableLeftSegment φ ∨
        ((φ 0).2 < (φ (excitableReturnTime φ)).2 ∧
          Complex.equivRealProdCLM.toHomeomorph.symm p ∈
            TauCeti.jordanInside (excitableBoundaryCurve φ)) := by
  rw [excitableRegionS_def]
  split_ifs with hy
  · simp only [mem_union, mem_image]
    constructor
    · rintro (hL | ⟨z, hz, rfl⟩)
      · exact Or.inl hL
      · exact Or.inr ⟨hy, by simpa only [Homeomorph.symm_apply_apply] using hz⟩
    · rintro (hL | ⟨_, hp⟩)
      · exact Or.inl hL
      · exact Or.inr ⟨Complex.equivRealProdCLM.toHomeomorph.symm p, hp,
          Homeomorph.apply_symm_apply _ p⟩
  · simp [hy]

/-- Definition 3.6 (`\label{DEF: Sbar}`): region `T = G ∪ S`. -/
noncomputable def excitableRegionT (φ : ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  excitableGraphSegment φ ∪ excitableRegionS φ

/-- Explicit defining formula for `excitableRegionT`. -/
theorem excitableRegionT_def (φ : ℝ → ℝ × ℝ) :
    excitableRegionT φ = excitableGraphSegment φ ∪ excitableRegionS φ := by rfl

/-- Membership characterization for `excitableRegionT`. -/
@[simp, grind =]
theorem mem_excitableRegionT_iff {φ : ℝ → ℝ × ℝ} {p : ℝ × ℝ} :
    p ∈ excitableRegionT φ ↔ p ∈ excitableGraphSegment φ ∨ p ∈ excitableRegionS φ := by rfl

/-- Definition 3.9 (`\label{DEF: Shat}`): region
`T̂ = (((x_r, M) × (φ₂(t_M), ∞)) \ T) ∩ Γ^{x_r}_{(0,0)}`. -/
noncomputable def excitableRegionTHat (f g : ℝ → ℝ → ℝ) (φ : ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  ((Ioo (φ 0).1 (excitableMaxX φ) ×ˢ Ioi (φ (excitableMaxMaxTime φ)).2) \ excitableRegionT φ) ∩
    basinPosRight f g (φ 0).1

/-- Explicit defining formula for `excitableRegionTHat`. -/
theorem excitableRegionTHat_def (f g : ℝ → ℝ → ℝ) (φ : ℝ → ℝ × ℝ) :
    excitableRegionTHat f g φ =
      ((Ioo (φ 0).1 (excitableMaxX φ) ×ˢ Ioi (φ (excitableMaxMaxTime φ)).2) \ excitableRegionT φ) ∩
        basinPosRight f g (φ 0).1 := by rfl

/-- Membership characterization for `excitableRegionTHat`. -/
@[simp, grind =]
theorem mem_excitableRegionTHat_iff {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ} {p : ℝ × ℝ} :
    p ∈ excitableRegionTHat f g φ ↔
      (p.1 ∈ Ioo (φ 0).1 (excitableMaxX φ) ∧
        (φ (excitableMaxMaxTime φ)).2 < p.2 ∧
        p ∉ excitableRegionT φ ∧
        p ∈ basinPosRight f g (φ 0).1) := by
  rw [excitableRegionTHat_def]
  simp [and_assoc]

end ExcitableDefs

/-! ### 3. Landmarks and Jordan-Curve Geometry for Excitable Trajectories -/

section ExcitableProps

private lemma strictMonoOn_fst_of_pos {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hφ : IsForwardSol f g φ) (ha : 0 ≤ a)
    (hpos : ∀ t ∈ Ioo a b, 0 < f (φ t).1 (φ t).2) :
    StrictMonoOn (fun t ↦ (φ t).1) (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b)
    (hφ.continuousOn_fst.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  exact (hφ.hasDerivAt_fst_of_pos (ha.trans_lt ht.1)).deriv ▸ hpos t ht

private lemma strictAntiOn_fst_of_neg {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hφ : IsForwardSol f g φ) (ha : 0 ≤ a)
    (hneg : ∀ t ∈ Ioo a b, f (φ t).1 (φ t).2 < 0) :
    StrictAntiOn (fun t ↦ (φ t).1) (Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b)
    (hφ.continuousOn_fst.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  exact (hφ.hasDerivAt_fst_of_pos (ha.trans_lt ht.1)).deriv ▸ hneg t ht

private lemma strictAntiOn_fst_Ici_of_neg {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ} {a : ℝ}
    (hφ : IsForwardSol f g φ) (ha : 0 ≤ a) (hneg : ∀ t > a, f (φ t).1 (φ t).2 < 0) :
    StrictAntiOn (fun t ↦ (φ t).1) (Ici a) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici a)
    (hφ.continuousOn_fst.mono (Ici_subset_Ici.mpr ha)) fun t ht ↦ ?_
  rw [interior_Ici] at ht
  exact (hφ.hasDerivAt_fst_of_pos (ha.trans_lt ht)).deriv ▸ hneg t ht

private lemma strictMonoOn_snd_of_pos {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hφ : IsForwardSol f g φ) (ha : 0 ≤ a)
    (hpos : ∀ t ∈ Icc a b, 0 < g (φ t).1 (φ t).2) :
    StrictMonoOn (fun t ↦ (φ t).2) (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b)
    (hφ.continuousOn_snd.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  exact (hφ.hasDerivAt_snd_of_pos (ha.trans_lt ht.1)).deriv ▸ hpos t (Ioo_subset_Icc_self ht)

private lemma te_nonneg_of_isExcitableAt {n : ℕ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    {te : Fin (2 * n) → ℝ} (hex : IsExcitableAt n f g φ te) (k : Fin (2 * n)) : 0 ≤ te k := by
  rcases hex with ⟨hn, h0, hmono, _⟩
  rw [← h0]
  exact hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))

private lemma te_last_pos_of_isExcitableAt {n : ℕ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    {te : Fin (2 * n) → ℝ} (hex : IsExcitableAt n f g φ te) :
    0 < te ⟨2 * n - 1, by obtain ⟨hn, _⟩ := hex; omega⟩ := by
  rcases hex with ⟨hn, h0, hmono, _⟩
  calc (0 : ℝ) = te ⟨0, by omega⟩ := h0.symm
    _ < te ⟨2 * n - 1, by omega⟩ := hmono (Fin.mk_lt_mk.mpr (by omega))

private lemma fst_gt_init_on_Ioc_last_of_te {n : ℕ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    {te : Fin (2 * n) → ℝ} (hφ : IsForwardSol f g φ) (hex : IsExcitableAt n f g φ te) :
    ∀ t ∈ Ioc 0 (te ⟨2 * n - 1, by obtain ⟨hn, _⟩ := hex; omega⟩), (φ 0).1 < (φ t).1 := by
  obtain ⟨hn, hte0, hmono_te, hgt_xr, _, hf_init, hf_odd, hf_even, _⟩ := hex
  have h0_le : ∀ (k : ℕ) (hk : k < 2 * n), 0 ≤ te ⟨k, hk⟩ := fun k hk ↦
    calc (0 : ℝ) = te ⟨0, by omega⟩ := hte0.symm
      _ ≤ te ⟨k, hk⟩ := hmono_te.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k))
  have hind : ∀ k : ℕ, (hk : k < 2 * n) →
      ∀ t ∈ Ioc 0 (te ⟨k, hk⟩), (φ 0).1 < (φ t).1 := by
    intro k
    induction k with
    | zero =>
      intro hk t ht
      rw [hte0] at ht
      linarith [ht.1, ht.2]
    | succ k ih =>
      intro hk t ht
      have hk' : k < 2 * n := Nat.lt_of_succ_lt hk
      rcases le_or_gt t (te ⟨k, hk'⟩) with hle | hgt
      · exact ih hk' t ⟨ht.1, hle⟩
      · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have hm : m < n := by omega
          by_cases hm0 : m = 0
          · subst hm0
            have hmono : StrictMonoOn (fun s ↦ (φ s).1) (Icc 0 (te ⟨0 + 0 + 1, hk⟩)) :=
              strictMonoOn_fst_of_pos hφ le_rfl fun s hs ↦ by
                have h1 : te ⟨0 + 0 + 1, hk⟩ = te ⟨1, by omega⟩ :=
                  congrArg te (Fin.ext rfl)
                exact hf_init s ⟨hs.1.le, lt_of_lt_of_eq hs.2 h1⟩
            exact hmono ⟨le_rfl, h0_le (0 + 0 + 1) hk⟩ ⟨ht.1.le, ht.2⟩ ht.1
          · have hmono :
                StrictMonoOn (fun s ↦ (φ s).1) (Icc (te ⟨m + m, hk'⟩) (te ⟨m + m + 1, hk⟩)) :=
              strictMonoOn_fst_of_pos hφ (h0_le (m + m) hk') fun s hs ↦ by
                have h1 : te ⟨m + m, hk'⟩ = te ⟨2 * m, by omega⟩ :=
                  congrArg te (Fin.ext (by dsimp; omega))
                have h2 : te ⟨m + m + 1, hk⟩ = te ⟨2 * m + 1, by omega⟩ :=
                  congrArg te (Fin.ext (by dsimp; omega))
                rw [h1, h2] at hs
                exact hf_odd ⟨m, hm⟩ hm0 s hs
            have hte_lt := hgt_xr ⟨m + m, hk'⟩ (by dsimp; omega)
            have hle_t := hmono.monotoneOn
              ⟨le_rfl, hmono_te.monotone (Fin.mk_le_mk.mpr (by omega))⟩ ⟨hgt.le, ht.2⟩ hgt.le
            exact hte_lt.trans_le hle_t
        · have hm : m < n - 1 := by omega
          have hanti :
              StrictAntiOn (fun s ↦ (φ s).1)
                (Icc (te ⟨2 * m + 1, hk'⟩) (te ⟨2 * m + 1 + 1, hk⟩)) :=
            strictAntiOn_fst_of_neg hφ (h0_le (2 * m + 1) hk') fun s hs ↦ by
              have h2 : te ⟨2 * m + 1 + 1, hk⟩ = te ⟨2 * (m + 1), by omega⟩ :=
                congrArg te (Fin.ext (by dsimp; omega))
              rw [h2] at hs
              exact hf_even ⟨m, hm⟩ s hs
          have hte_gt := hgt_xr ⟨2 * m + 1 + 1, hk⟩ (by dsimp; omega)
          have hle_t := hanti.antitoneOn ⟨hgt.le, ht.2⟩
            ⟨hmono_te.monotone (Fin.mk_le_mk.mpr (by omega)), le_rfl⟩ ht.2
          exact hte_gt.trans_le hle_t
  exact hind (2 * n - 1) (by omega)

/-- Summary of landmark properties for an `n`-excitable trajectory satisfying `(A1)-(A2)` with
switching-time vector `te`:
- `te_{2n-1} < t_r`, `(φ t_r).1 = (φ 0).1`,
- `φ₁(t) > φ₁(0)` on `(0, t_r)` and `φ₁(t) < φ₁(0)` on `(t_r, ∞)`,
- `0 < t_m ≤ t_M ≤ te_{2n-1} < t_r`,
- `φ₁(t_m) = φ₁(t_M) = M > φ₁(0)`, `φ₁(t) ≤ M` for all `t ≥ 0`, `φ₁(t) < M` for `t > t_M`,
- `φ₂` is strictly increasing on `[0, te_{2n-1}]` (so `(φ 0).2 < (φ t_M).2`). -/
theorem isExcitableAt_landmarks {n : ℕ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    {te : Fin (2 * n) → ℝ} (hφ : IsForwardSol f g φ) (hφ_init : 0 < (φ 0).1)
    (hφ_lim : Tendsto φ atTop (𝓝 (0, 0))) (hex : IsExcitableAt n f g φ te) :
    let t_last := te ⟨2 * n - 1, by obtain ⟨hn, _⟩ := hex; omega⟩
    let t_r := excitableReturnTime φ
    let M := excitableMaxX φ
    let t_m := excitableMaxMinTime φ
    let t_M := excitableMaxMaxTime φ
    t_last < t_r ∧ (φ t_r).1 = (φ 0).1 ∧
      (∀ t ∈ Ioo 0 t_r, (φ 0).1 < (φ t).1) ∧ (∀ t > t_r, (φ t).1 < (φ 0).1) ∧
      (φ 0).1 < M ∧ (∀ t ≥ 0, (φ t).1 ≤ M) ∧
      0 < t_m ∧ t_m ≤ t_M ∧ t_M ≤ t_last ∧
      (φ t_m).1 = M ∧ (φ t_M).1 = M ∧
      (∀ t > t_M, (φ t).1 < M) ∧ (φ 0).2 < (φ t_M).2 := by
  intro t_last t_r M t_m t_M
  have hlast_pos : 0 < t_last := te_last_pos_of_isExcitableAt hex
  have hlast_gt : (φ 0).1 < (φ t_last).1 :=
    fst_gt_init_on_Ioc_last_of_te hφ hex t_last ⟨hlast_pos, le_rfl⟩
  have hlim_fst : Tendsto (fun t ↦ (φ t).1) atTop (𝓝 0) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim_fst.eventually (gt_mem_nhds hφ_init))
  let T' : ℝ := max (t_last + 1) T
  have hT'_gt : t_last < T' := by linarith [le_max_left (t_last + 1) T]
  have hT'_lt : (φ T').1 < (φ 0).1 := hT T' (le_max_right _ _)
  have hcont_seg : ContinuousOn (fun t ↦ (φ t).1) (Icc t_last T') :=
    hφ.continuousOn_fst.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hlast_pos.le))
  obtain ⟨t_ret, ht_ret_mem, ht_ret_eq⟩ :=
    intermediate_value_Icc' hT'_gt.le hcont_seg ⟨hT'_lt.le, hlast_gt.le⟩
  dsimp only at ht_ret_eq
  have ⟨_, _, _, _, hg_pos, _, _, _, hf_tail⟩ := hex
  have hanti_tail : StrictAntiOn (fun t ↦ (φ t).1) (Ici t_last) :=
    strictAntiOn_fst_Ici_of_neg hφ hlast_pos.le hf_tail
  have hret_gt_last : t_last < t_ret := lt_of_le_of_ne ht_ret_mem.1 fun heq ↦ by
    linarith [heq ▸ ht_ret_eq, hlast_gt]
  have ht_ret_uniq : ∀ t > 0, (φ t).1 = (φ 0).1 → t = t_ret := fun t ht hteq ↦ by
    rcases le_or_gt t t_last with hle | hgt
    · exact absurd hteq (ne_of_gt (fst_gt_init_on_Ioc_last_of_te hφ hex t ⟨ht, hle⟩))
    · rcases lt_trichotomy t t_ret with hlt | heq | hgt'
      · have h1 := hanti_tail hgt.le hret_gt_last.le hlt
        change (φ t_ret).1 < (φ t).1 at h1
        rw [hteq, ht_ret_eq] at h1
        exact absurd h1 (lt_irrefl _)
      · exact heq
      · have h1 := hanti_tail hret_gt_last.le hgt.le hgt'
        change (φ t).1 < (φ t_ret).1 at h1
        rw [hteq, ht_ret_eq] at h1
        exact absurd h1 (lt_irrefl _)
  have htr_eq : t_r = t_ret := by
    have hset : {t : ℝ | 0 < t ∧ (φ t).1 = (φ 0).1} = {t_ret} := by
      ext t
      refine ⟨fun ⟨ht, heq⟩ ↦ ht_ret_uniq t ht heq, ?_⟩
      rintro rfl
      exact ⟨hlast_pos.trans hret_gt_last, ht_ret_eq⟩
    simp [t_r, excitableReturnTime_def, hset]
  have htr_gt_last : t_last < t_r := htr_eq ▸ hret_gt_last
  have htr_eq_init : (φ t_r).1 = (φ 0).1 := htr_eq ▸ ht_ret_eq
  have hgt_Ioo : ∀ t ∈ Ioo 0 t_r, (φ 0).1 < (φ t).1 := fun t ht ↦ by
    rcases le_or_gt t t_last with hle | hgt
    · exact fst_gt_init_on_Ioc_last_of_te hφ hex t ⟨ht.1, hle⟩
    · rw [← htr_eq_init]
      exact hanti_tail hgt.le htr_gt_last.le ht.2
  have hlt_tail : ∀ t > t_r, (φ t).1 < (φ 0).1 := fun t ht ↦ by
    rw [← htr_eq_init]
    exact hanti_tail htr_gt_last.le (htr_gt_last.le.trans ht.le) ht
  have hne_tr : (Icc 0 t_r).Nonempty := ⟨0, le_rfl, (hlast_pos.trans htr_gt_last).le⟩
  obtain ⟨t_max, ht_max_mem, ht_max_isMax⟩ :=
    isCompact_Icc.exists_isMaxOn hne_tr (hφ.continuousOn_fst.mono Icc_subset_Ici_self)
  have hbdd : BddAbove ((fun t ↦ (φ t).1) '' Ici 0) := by
    refine ⟨(φ t_max).1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases le_or_gt t t_r with hle | hgt
    · exact ht_max_isMax ⟨ht, hle⟩
    · exact (hlt_tail t hgt).le.trans
        (ht_max_isMax ⟨le_rfl, (hlast_pos.trans htr_gt_last).le⟩)
  have hM_eq : M = (φ t_max).1 := by
    refine le_antisymm ?_ (le_csSup hbdd ⟨t_max, ht_max_mem.1, rfl⟩)
    refine csSup_le (nonempty_Ici.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    rcases le_or_gt t t_r with hle | hgt
    · exact ht_max_isMax ⟨ht, hle⟩
    · exact (hlt_tail t hgt).le.trans
        (ht_max_isMax ⟨le_rfl, (hlast_pos.trans htr_gt_last).le⟩)
  have hM_gt_init : (φ 0).1 < M :=
    hlast_gt.trans_le (hM_eq ▸ ht_max_isMax ⟨hlast_pos.le, htr_gt_last.le⟩)
  have hle_M : ∀ t ≥ 0, (φ t).1 ≤ M := fun t ht ↦ hM_eq ▸ by
    rcases le_or_gt t t_r with hle | hgt
    · exact ht_max_isMax ⟨ht, hle⟩
    · exact (hlt_tail t hgt).le.trans
        (ht_max_isMax ⟨le_rfl, (hlast_pos.trans htr_gt_last).le⟩)
  let S_max : Set ℝ := {t : ℝ | 0 ≤ t ∧ (φ t).1 = M}
  have hSmax_sub : S_max ⊆ Ioc 0 t_last := fun t ⟨ht0, hteq⟩ ↦ by
    have hgt0 : 0 < t := lt_of_le_of_ne ht0 fun heq ↦ by linarith [heq ▸ hteq, hM_gt_init]
    have hle_last : t ≤ t_last := by
      by_contra hgt_last
      push Not at hgt_last
      have h1 : (φ t).1 < (φ t_last).1 := hanti_tail le_rfl hgt_last.le hgt_last
      linarith [hle_M t_last hlast_pos.le]
    exact ⟨hgt0, hle_last⟩
  have hSmax_eq : S_max = {t ∈ Icc 0 t_last | (φ t).1 = M} := by
    ext t
    exact ⟨fun ht ↦ ⟨⟨(hSmax_sub ht).1.le, (hSmax_sub ht).2⟩, ht.2⟩, fun ht ↦ ⟨ht.1.1, ht.2⟩⟩
  have hSmax_closed : IsClosed S_max := by
    rw [hSmax_eq]
    exact (hφ.continuousOn_fst.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have hSmax_ne : S_max.Nonempty := ⟨t_max, ht_max_mem.1, hM_eq.symm⟩
  have hSmax_bddBelow : BddBelow S_max := ⟨0, fun _ ht ↦ ht.1⟩
  have hSmax_bddAbove : BddAbove S_max := ⟨t_last, fun _ ht ↦ (hSmax_sub ht).2⟩
  have htm_mem : t_m ∈ S_max := hSmax_closed.csInf_mem hSmax_ne hSmax_bddBelow
  have htM_mem : t_M ∈ S_max := hSmax_closed.csSup_mem hSmax_ne hSmax_bddAbove
  have htm_pos : 0 < t_m := (hSmax_sub htm_mem).1
  have htm_le_tM : t_m ≤ t_M := le_csSup hSmax_bddAbove htm_mem
  have htM_le_last : t_M ≤ t_last := (hSmax_sub htM_mem).2
  have hlt_after_tM : ∀ t > t_M, (φ t).1 < M := fun t ht ↦ by
    refine lt_of_le_of_ne (hle_M t ((htm_pos.le.trans htm_le_tM).trans ht.le)) fun heq ↦ ?_
    exact not_lt_of_ge (le_csSup hSmax_bddAbove ⟨(htm_pos.le.trans htm_le_tM).trans ht.le, heq⟩) ht
  have hsnd_mono := strictMonoOn_snd_of_pos hφ le_rfl hg_pos
  have hy_0_tM : (φ 0).2 < (φ t_M).2 :=
    hsnd_mono ⟨le_rfl, hlast_pos.le⟩ ⟨(htm_pos.trans_le htm_le_tM).le, htM_le_last⟩
      (htm_pos.trans_le htm_le_tM)
  exact ⟨htr_gt_last, htr_eq_init, hgt_Ioo, hlt_tail, hM_gt_init, hle_M, htm_pos, htm_le_tM,
    htM_le_last, htm_mem.2, htM_mem.2, hlt_after_tM, hy_0_tM⟩

/-- Landmark properties for an `n`-excitable trajectory satisfying `(A1)-(A2)`, independent of
the specific choice of switching-time vector. -/
theorem IsExcitable.landmarks {n : ℕ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    (hex : IsExcitable n f g φ) (hφ : IsForwardSol f g φ) (hφ_init : 0 < (φ 0).1)
    (hφ_lim : Tendsto φ atTop (𝓝 (0, 0))) :
    let t_r := excitableReturnTime φ
    let M := excitableMaxX φ
    let t_m := excitableMaxMinTime φ
    let t_M := excitableMaxMaxTime φ
    0 < t_r ∧ (φ t_r).1 = (φ 0).1 ∧
      (∀ t ∈ Ioo 0 t_r, (φ 0).1 < (φ t).1) ∧ (∀ t > t_r, (φ t).1 < (φ 0).1) ∧
      (φ 0).1 < M ∧ (∀ t ≥ 0, (φ t).1 ≤ M) ∧
      0 < t_m ∧ t_m ≤ t_M ∧ t_M < t_r ∧
      (φ t_m).1 = M ∧ (φ t_M).1 = M ∧
      (∀ t > t_M, (φ t).1 < M) ∧ (φ 0).2 < (φ t_M).2 := by
  obtain ⟨te, hte⟩ := hex
  have hl := isExcitableAt_landmarks hφ hφ_init hφ_lim hte
  have hlast_pos : 0 < te ⟨2 * n - 1, by obtain ⟨hn, _⟩ := hte; omega⟩ :=
    te_last_pos_of_isExcitableAt hte
  exact ⟨hlast_pos.trans hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1,
    hl.2.2.2.2.2.1, hl.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2.1,
    hl.2.2.2.2.2.2.2.2.1.trans_lt hl.1, hl.2.2.2.2.2.2.2.2.2.1,
    hl.2.2.2.2.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2.2.2.2.2.1,
    hl.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Along an `n`-excitable trajectory satisfying `(A1)-(A2)`, the second coordinate `t ↦ (φ t).2`
is strictly increasing on `[0, excitableMaxMaxTime φ]`. -/
theorem IsExcitable.strictMonoOn_snd {n : ℕ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    (hex : IsExcitable n f g φ) (hφ : IsForwardSol f g φ) (hφ_init : 0 < (φ 0).1)
    (hφ_lim : Tendsto φ atTop (𝓝 (0, 0))) :
    StrictMonoOn (fun t ↦ (φ t).2) (Icc 0 (excitableMaxMaxTime φ)) := by
  obtain ⟨te, hte⟩ := hex
  have hl := isExcitableAt_landmarks hφ hφ_init hφ_lim hte
  obtain ⟨_, _, _, _, hg_pos, _⟩ := hte
  exact (strictMonoOn_snd_of_pos hφ le_rfl hg_pos).mono
    (Icc_subset_Icc_right hl.2.2.2.2.2.2.2.2.1)

/-- On `[0, t_r]`, an `n`-excitable forward trajectory in `nonnegQuad` is injective. -/
theorem IsExcitable.injOn_Icc {n : ℕ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    (hex : IsExcitable n f g φ) (hv : LocallyLipschitzOn nonnegQuad (planarField f g))
    (hφ : IsForwardSol f g φ) (hφ_nn : ∀ t ≥ 0, φ t ∈ nonnegQuad)
    (hφ_init : 0 < (φ 0).1) (hφ_lim : Tendsto φ atTop (𝓝 (0, 0))) :
    InjOn φ (Icc 0 (excitableReturnTime φ)) := by
  intro s hs t ht heq
  by_contra hne
  wlog hst : s < t
  · exact this hex hv hφ hφ_nn hφ_init hφ_lim ht hs heq.symm (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.mp hst) (Ne.symm hne))
  have hl := hex.landmarks hφ hφ_init hφ_lim
  have hgt_Ioo : ∀ t ∈ Ioo 0 (excitableReturnTime φ), (φ 0).1 < (φ t).1 := hl.2.2.1
  have hshift : IsForwardSol f g (fun u ↦ φ (s + u)) := by
    simpa only [add_comm] using hφ.shift_forward hs.1
  have hshift_nn : ∀ u ≥ 0, φ (s + u) ∈ nonnegQuad := fun u hu ↦ hφ_nn (s + u) (by linarith [hs.1])
  have hshift2 : IsForwardSol f g (fun u ↦ φ (t + u)) := by
    simpa only [add_comm] using hφ.shift_forward ht.1
  have hshift2_nn : ∀ u ≥ 0, φ (t + u) ∈ nonnegQuad := fun u hu ↦ hφ_nn (t + u) (by linarith [ht.1])
  have hper : ∀ u ≥ 0, φ (s + u) = φ (t + u) :=
    eqOn_Ici_of_locallyLipschitzOn_nonnegQuad hv (hshift.mono Subset.rfl) (hshift2.mono Subset.rfl)
      hshift_nn hshift2_nn (by simpa using heq)
  let p : ℝ := t - s
  have hp : 0 < p := sub_pos.mpr hst
  have hpow : ∀ k : ℕ, φ (s + (k : ℝ) * p) = φ s := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hper ((k : ℝ) * p) (mul_nonneg (Nat.cast_nonneg k) hp.le)
      rw [show s + ((k + 1 : ℕ) : ℝ) * p = t + (k : ℝ) * p by push_cast; dsimp [p]; ring]
      rw [← hstep, ih]
  have htend_top : Tendsto (fun k : ℕ ↦ s + (k : ℝ) * p) atTop atTop :=
    tendsto_atTop_add_const_left atTop s ((tendsto_natCast_atTop_atTop).atTop_mul_const hp)
  have hlim_k : Tendsto (fun k : ℕ ↦ φ (s + (k : ℝ) * p)) atTop (𝓝 (0, 0)) :=
    hφ_lim.comp htend_top
  have hlim_const : Tendsto (fun k : ℕ ↦ φ (s + (k : ℝ) * p)) atTop (𝓝 (φ s)) := by
    simp only [hpow]; exact tendsto_const_nhds
  have hzero : φ s = (0, 0) := tendsto_nhds_unique hlim_const hlim_k
  rcases hs.1.eq_or_lt with hs0 | hs_pos
  · linarith [congrArg Prod.fst hzero, hs0 ▸ hφ_init]
  · have := hgt_Ioo s ⟨hs_pos, hst.trans_le ht.2⟩
    linarith [congrArg Prod.fst hzero]

private lemma isJordanCurve_arc_union_vertical {φ : ℝ → ℝ × ℝ}
    {a b : ℝ} (hab : a < b) (hcont : ContinuousOn φ (Icc a b)) (hinj : InjOn φ (Icc a b))
    {x₀ : ℝ} (ha_fst : (φ a).1 = x₀) (hb_fst : (φ b).1 = x₀)
    (hinter_fst : ∀ t ∈ Ioo a b, (φ t).1 ≠ x₀) (hy : (φ a).2 < (φ b).2) :
    let e := Complex.equivRealProdCLM.toHomeomorph
    TauCeti.IsJordanCurve
      (e.symm '' ((φ '' Icc a b) ∪ ({x₀} ×ˢ Icc (φ a).2 (φ b).2))) := by
  intro e
  let γ₁ : Path (e.symm (φ a)) (e.symm (φ b)) :=
    { toFun := fun u ↦ e.symm (φ ((1 - (u : ℝ)) * a + (u : ℝ) * b))
      continuous_toFun := by
        refine e.symm.continuous.comp (hcont.comp_continuous ?_ fun u ↦ ?_)
        · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)
        · constructor <;> nlinarith [u.2.1, u.2.2, hab.le]
      source' := by simp
      target' := by simp }
  let γ₂ : Path (e.symm (φ a)) (e.symm (φ b)) :=
    { toFun := fun u ↦ e.symm (x₀, (1 - (u : ℝ)) * (φ a).2 + (u : ℝ) * (φ b).2)
      continuous_toFun := by
        refine e.symm.continuous.comp (continuous_const.prodMk ?_)
        exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)
      source' := by apply congrArg e.symm; apply Prod.ext <;> simp [ha_fst]
      target' := by apply congrArg e.symm; apply Prod.ext <;> simp [hb_fst] }
  have hγ₁_inj : Function.Injective γ₁ := by
    intro u₁ u₂ hu
    have hmem₁ : (1 - (u₁ : ℝ)) * a + (u₁ : ℝ) * b ∈ Icc a b :=
      ⟨by nlinarith [u₁.2.1, u₁.2.2, hab.le], by nlinarith [u₁.2.1, u₁.2.2, hab.le]⟩
    have hmem₂ : (1 - (u₂ : ℝ)) * a + (u₂ : ℝ) * b ∈ Icc a b :=
      ⟨by nlinarith [u₂.2.1, u₂.2.2, hab.le], by nlinarith [u₂.2.1, u₂.2.2, hab.le]⟩
    have hφeq := hinj hmem₁ hmem₂ (e.symm.injective hu)
    apply Subtype.ext
    have hmul : ((u₁ : ℝ) - u₂) * (b - a) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · linarith
    · exact absurd h (sub_pos.mpr hab).ne'
  have hγ₂_inj : Function.Injective γ₂ := by
    intro u₁ u₂ hu
    have h2 := congrArg Prod.snd (e.symm.injective hu)
    dsimp [γ₂] at h2
    apply Subtype.ext
    have hmul : ((u₁ : ℝ) - u₂) * ((φ b).2 - (φ a).2) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · linarith
    · exact absurd h (sub_pos.mpr hy).ne'
  have hγ₁_range : range γ₁ = e.symm '' (φ '' Icc a b) := by
    ext z
    simp only [mem_range, mem_image, γ₁]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨φ ((1 - (u : ℝ)) * a + (u : ℝ) * b), ⟨_,
        ⟨by nlinarith [u.2.1, u.2.2, hab.le], by nlinarith [u.2.1, u.2.2, hab.le]⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have hba : 0 < b - a := sub_pos.mpr hab
      let u : unitInterval := ⟨(t - a) / (b - a), div_nonneg (sub_nonneg.mpr ht.1) hba.le,
        (div_le_one hba).mpr (by linarith [ht.2])⟩
      refine ⟨u, congrArg e.symm (congrArg φ ?_)⟩
      dsimp [u]
      field_simp [hba.ne']
      ring
  have hγ₂_range : range γ₂ = e.symm '' ({x₀} ×ˢ Icc (φ a).2 (φ b).2) := by
    ext z
    simp only [mem_range, mem_image, mem_prod, mem_singleton_iff, γ₂]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨rfl, ⟨by nlinarith [u.2.1, u.2.2, hy.le],
        by nlinarith [u.2.1, u.2.2, hy.le]⟩⟩, rfl⟩
    · rintro ⟨p, ⟨rfl, hy1, hy2⟩, rfl⟩
      have hdy : 0 < (φ b).2 - (φ a).2 := sub_pos.mpr hy
      let u : unitInterval := ⟨(p.2 - (φ a).2) / ((φ b).2 - (φ a).2),
        div_nonneg (sub_nonneg.mpr hy1) hdy.le, (div_le_one hdy).mpr (by linarith)⟩
      refine ⟨u, congrArg e.symm (Prod.ext rfl ?_)⟩
      dsimp [u]
      field_simp [hdy.ne']
      ring
  have hmeet : range γ₁ ∩ range γ₂ = {e.symm (φ a), e.symm (φ b)} := by
    apply Subset.antisymm
    · rw [hγ₁_range, hγ₂_range]
      rintro z ⟨⟨_, ⟨t, ht, rfl⟩, rfl⟩, ⟨p, ⟨hp1, _⟩, hp_eq⟩⟩
      have heq := e.symm.injective hp_eq
      have hfst : (φ t).1 = x₀ := (congrArg Prod.fst heq).symm.trans hp1
      rcases eq_or_lt_of_le ht.1 with rfl | ht_a
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le ht.2 with rfl | ht_b
        · exact Or.inr rfl
        · exact absurd hfst (hinter_fst t ⟨ht_a, ht_b⟩)
    · rintro z (rfl | rfl)
      · exact ⟨γ₁.source_mem_range, γ₂.source_mem_range⟩
      · exact ⟨γ₁.target_mem_range, γ₂.target_mem_range⟩
  have hjc := TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair hγ₁_inj hγ₂_inj hmeet
  rw [hγ₁_range, hγ₂_range, ← image_union] at hjc
  exact hjc

/-- If `(φ 0).2 < (φ (excitableReturnTime φ)).2`, then `excitableBoundaryCurve φ` is a Jordan
curve in `ℂ`. -/
theorem IsExcitable.isJordanCurve_boundaryCurve {n : ℕ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    (hex : IsExcitable n f g φ) (hv : LocallyLipschitzOn nonnegQuad (planarField f g))
    (hφ : IsForwardSol f g φ) (hφ_nn : ∀ t ≥ 0, φ t ∈ nonnegQuad)
    (hφ_init : 0 < (φ 0).1) (hφ_lim : Tendsto φ atTop (𝓝 (0, 0)))
    (hy : (φ 0).2 < (φ (excitableReturnTime φ)).2) :
    TauCeti.IsJordanCurve (excitableBoundaryCurve φ) := by
  have hl := hex.landmarks hφ hφ_init hφ_lim
  rw [excitableBoundaryCurve_def]
  exact isJordanCurve_arc_union_vertical hl.1 (hφ.continuousOn.mono Icc_subset_Ici_self)
    (hex.injOn_Icc hv hφ hφ_nn hφ_init hφ_lim) rfl hl.2.1
    (fun t ht ↦ ne_of_gt (hl.2.2.1 t ht)) hy

private lemma convex_linear_lt (L : ℂ →ₗ[ℝ] ℝ) (a : ℝ) : Convex ℝ {z : ℂ | L z < a} :=
  (convex_Iio a).linear_preimage L

private lemma convex_linear_gt (L : ℂ →ₗ[ℝ] ℝ) (a : ℝ) : Convex ℝ {z : ℂ | a < L z} :=
  (convex_Ioi a).linear_preimage L

/-- Any open left half-plane `{z : ℂ | z.re < a}` disjoint from a Jordan curve `C` lies in
`TauCeti.jordanOutside C`. -/
theorem halfplane_lt_re_subset_jordanOutside {C : Set ℂ}
    (hC : TauCeti.IsJordanCurve C) {a : ℝ} (hdisj : ∀ z ∈ C, a ≤ z.re) :
    {z : ℂ | z.re < a} ⊆ TauCeti.jordanOutside C := by
  have hconv : Convex ℝ {z : ℂ | z.re < a} := convex_linear_lt Complex.reCLM.toLinearMap a
  have hdisj' : Disjoint {z : ℂ | z.re < a} C :=
    disjoint_left.mpr fun z hz hzC ↦ not_le_of_gt hz (hdisj z hzC)
  rcases hC.subset_jordanInside_or_jordanOutside hconv.isPreconnected hdisj' with hin | hout
  · exfalso
    obtain ⟨R, hR⟩ := hC.isBounded_jordanInside.subset_closedBall (0 : ℂ)
    let w : ℂ := ((min (a - 1) (-R - 1) : ℝ) : ℂ)
    have hw_mem : w ∈ {z : ℂ | z.re < a} := by
      change min (a - 1) (-R - 1) < a
      linarith [min_le_left (a - 1) (-R - 1)]
    have hw_ball := mem_closedBall_zero_iff.mp (hR (hin hw_mem))
    have hnorm : R + 1 ≤ ‖w‖ := by
      calc R + 1 ≤ |min (a - 1) (-R - 1)| := by
            rw [abs_of_nonpos
              (by linarith [min_le_right (a - 1) (-R - 1), norm_nonneg w, hw_ball])]
            linarith [min_le_right (a - 1) (-R - 1)]
        _ = ‖w‖ := by simp [w]
    linarith
  · exact hout

/-- Any open right half-plane `{z : ℂ | b < z.re}` disjoint from a Jordan curve `C` lies in
`TauCeti.jordanOutside C`. -/
theorem halfplane_gt_re_subset_jordanOutside {C : Set ℂ}
    (hC : TauCeti.IsJordanCurve C) {b : ℝ} (hdisj : ∀ z ∈ C, z.re ≤ b) :
    {z : ℂ | b < z.re} ⊆ TauCeti.jordanOutside C := by
  have hconv : Convex ℝ {z : ℂ | b < z.re} := convex_linear_gt Complex.reCLM.toLinearMap b
  have hdisj' : Disjoint {z : ℂ | b < z.re} C :=
    disjoint_left.mpr fun z hz hzC ↦ not_le_of_gt hz (hdisj z hzC)
  rcases hC.subset_jordanInside_or_jordanOutside hconv.isPreconnected hdisj' with hin | hout
  · exfalso
    obtain ⟨R, hR⟩ := hC.isBounded_jordanInside.subset_closedBall (0 : ℂ)
    let w : ℂ := ((max (b + 1) (R + 1) : ℝ) : ℂ)
    have hw_mem : w ∈ {z : ℂ | b < z.re} := by
      change b < max (b + 1) (R + 1)
      linarith [le_max_left (b + 1) (R + 1)]
    have hw_ball := mem_closedBall_zero_iff.mp (hR (hin hw_mem))
    have hnorm : R + 1 ≤ ‖w‖ := by
      have hpos : 0 ≤ max (b + 1) (R + 1) := by
        have hr0 : 0 ≤ R := (norm_nonneg w).trans hw_ball
        linarith [le_max_right (b + 1) (R + 1)]
      calc R + 1 ≤ |max (b + 1) (R + 1)| := by
            rw [abs_of_nonneg hpos]; exact le_max_right _ _
        _ = ‖w‖ := by simp [w]
    linarith
  · exact hout

/-- Any open lower half-plane `{z : ℂ | z.im < c}` disjoint from a Jordan curve `C` lies in
`TauCeti.jordanOutside C`. -/
theorem halfplane_lt_im_subset_jordanOutside {C : Set ℂ}
    (hC : TauCeti.IsJordanCurve C) {c : ℝ} (hdisj : ∀ z ∈ C, c ≤ z.im) :
    {z : ℂ | z.im < c} ⊆ TauCeti.jordanOutside C := by
  have hconv : Convex ℝ {z : ℂ | z.im < c} := convex_linear_lt Complex.imCLM.toLinearMap c
  have hdisj' : Disjoint {z : ℂ | z.im < c} C :=
    disjoint_left.mpr fun z hz hzC ↦ not_le_of_gt hz (hdisj z hzC)
  rcases hC.subset_jordanInside_or_jordanOutside hconv.isPreconnected hdisj' with hin | hout
  · exfalso
    obtain ⟨R, hR⟩ := hC.isBounded_jordanInside.subset_closedBall (0 : ℂ)
    let w : ℂ := ((min (c - 1) (-R - 1) : ℝ) : ℂ) * Complex.I
    have hw_mem : w ∈ {z : ℂ | z.im < c} := by
      change w.im < c
      simp only [w, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
      linarith [min_le_left (c - 1) (-R - 1)]
    have hw_ball := mem_closedBall_zero_iff.mp (hR (hin hw_mem))
    have hnorm : R + 1 ≤ ‖w‖ := by
      have hneg : min (c - 1) (-R - 1) ≤ 0 := by
        have hr0 : 0 ≤ R := (norm_nonneg w).trans hw_ball
        linarith [min_le_right (c - 1) (-R - 1)]
      calc R + 1 ≤ |min (c - 1) (-R - 1)| := by
            rw [abs_of_nonpos hneg]; linarith [min_le_right (c - 1) (-R - 1)]
        _ = ‖w‖ := by simp [w]
    linarith
  · exact hout

/-- Every point on `excitableBoundaryCurve φ` has real part at least `(φ 0).1`. -/
theorem IsExcitable.boundaryCurve_re_ge {n : ℕ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    (hex : IsExcitable n f g φ) (hφ : IsForwardSol f g φ) (hφ_init : 0 < (φ 0).1)
    (hφ_lim : Tendsto φ atTop (𝓝 (0, 0))) :
    ∀ z ∈ excitableBoundaryCurve φ, (φ 0).1 ≤ z.re := by
  have hl := hex.landmarks hφ hφ_init hφ_lim
  rintro z hz
  rw [mem_excitableBoundaryCurve_iff] at hz
  rcases hz with ⟨p, hp, rfl⟩
  change (φ 0).1 ≤ p.1
  rcases hp with ⟨t, ht, rfl⟩ | ⟨hp1, _⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact le_rfl
    · rcases eq_or_lt_of_le ht.2 with rfl | ht_tr
      · exact hl.2.1.ge
      · exact (hl.2.2.1 t ⟨ht0, ht_tr⟩).le
  · exact hp1.ge

/-- A point `((φ 0).1, y)` with `y ∈ ((φ 0).2, (φ t_r).2)` does not lie on the closed trajectory
arc `φ([0, t_r])`. -/
theorem IsExcitable.not_mem_arc_of_fst_eq {n : ℕ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    (hex : IsExcitable n f g φ) (hφ : IsForwardSol f g φ) (hφ_init : 0 < (φ 0).1)
    (hφ_lim : Tendsto φ atTop (𝓝 (0, 0))) {p : ℝ × ℝ} (hp1 : p.1 = (φ 0).1)
    (hp2 : p.2 ∈ Ioo (φ 0).2 (φ (excitableReturnTime φ)).2) :
    Complex.equivRealProdCLM.toHomeomorph.symm p ∉
      Complex.equivRealProdCLM.toHomeomorph.symm '' (φ '' Icc 0 (excitableReturnTime φ)) := by
  have hl := hex.landmarks hφ hφ_init hφ_lim
  rintro ⟨_, ⟨t, ht, rfl⟩, hpeq⟩
  have hteq : φ t = p := Complex.equivRealProdCLM.toHomeomorph.symm.injective hpeq
  have hfst : (φ t).1 = (φ 0).1 := (congrArg Prod.fst hteq).trans hp1
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · linarith [congrArg Prod.snd hteq, hp2.1]
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_tr
    · linarith [congrArg Prod.snd hteq, hp2.2]
    · exact (hl.2.2.1 t ⟨ht0, ht_tr⟩).ne' hfst

private lemma mem_ball_sub_of_pos {z c : ℂ} {r : ℝ} (hr : 0 < r) (hc : ‖c‖ = r / 2) :
    z - c ∈ ball z r := by
  rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hc]
  exact half_lt_self hr

private lemma mem_ball_add_of_pos {z c : ℂ} {r : ℝ} (hr : 0 < r) (hc : ‖c‖ = r / 2) :
    z + c ∈ ball z r := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hc]
  exact half_lt_self hr

/-- The Jordan interior of `excitableBoundaryCurve φ` projects into `(x_r, M) × (0, ∞)`. -/
theorem IsExcitable.jordanInside_boundaryCurve_subset {n : ℕ} {f g : ℝ → ℝ → ℝ}
    {φ : ℝ → ℝ × ℝ} (hex : IsExcitable n f g φ)
    (hv : LocallyLipschitzOn nonnegQuad (planarField f g))
    (hφ : IsForwardSol f g φ) (hφ_nn : ∀ t ≥ 0, φ t ∈ nonnegQuad)
    (hφ_init : 0 < (φ 0).1) (hφ_lim : Tendsto φ atTop (𝓝 (0, 0)))
    (hy : (φ 0).2 < (φ (excitableReturnTime φ)).2) :
    Complex.equivRealProdCLM.toHomeomorph '' TauCeti.jordanInside (excitableBoundaryCurve φ) ⊆
      Ioo (φ 0).1 (excitableMaxX φ) ×ˢ Ioi 0 := by
  have hC := hex.isJordanCurve_boundaryCurve hv hφ hφ_nn hφ_init hφ_lim hy
  have hl := hex.landmarks hφ hφ_init hφ_lim
  have hC_re_ge := hex.boundaryCurve_re_ge hφ hφ_init hφ_lim
  have hC_re_le : ∀ z ∈ excitableBoundaryCurve φ, z.re ≤ excitableMaxX φ := by
    rintro z hz
    rw [mem_excitableBoundaryCurve_iff] at hz
    rcases hz with ⟨p, hp, rfl⟩
    change p.1 ≤ excitableMaxX φ
    rcases hp with ⟨t, ht, rfl⟩ | ⟨hp1, _⟩
    · exact hl.2.2.2.2.2.1 t ht.1
    · rw [hp1]; exact hl.2.2.2.2.1.le
  have hC_im_ge : ∀ z ∈ excitableBoundaryCurve φ, 0 ≤ z.im := by
    rintro z hz
    rw [mem_excitableBoundaryCurve_iff] at hz
    rcases hz with ⟨p, hp, rfl⟩
    change 0 ≤ p.2
    rcases hp with ⟨t, ht, rfl⟩ | ⟨_, hp2⟩
    · exact (mem_nonnegQuad_iff.mp (hφ_nn t ht.1)).2
    · exact (mem_nonnegQuad_iff.mp (hφ_nn 0 le_rfl)).2.trans hp2.1
  have hout_left := halfplane_lt_re_subset_jordanOutside hC hC_re_ge
  have hout_right := halfplane_gt_re_subset_jordanOutside hC hC_re_le
  have hout_bot := halfplane_lt_im_subset_jordanOutside hC hC_im_ge
  rintro p ⟨z, hz, rfl⟩
  have hnot_out : z ∉ TauCeti.jordanOutside (excitableBoundaryCurve φ) := fun ho ↦
    disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _) hz ho
  have hre_ge : (φ 0).1 ≤ z.re := by_contra fun h ↦ hnot_out (hout_left (not_le.mp h))
  have hre_le : z.re ≤ excitableMaxX φ := by_contra fun h ↦ hnot_out (hout_right (not_le.mp h))
  have him_ge : 0 ≤ z.im := by_contra fun h ↦ hnot_out (hout_bot (not_le.mp h))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hC.isOpen_jordanInside z hz
  have hnorm_re : ‖((r / 2 : ℝ) : ℂ)‖ = r / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
  have hnorm_im : ‖((r / 2 : ℝ) : ℂ) * Complex.I‖ = r / 2 := by
    rw [norm_mul, Complex.norm_I, mul_one, hnorm_re]
  refine ⟨⟨lt_of_le_of_ne hre_ge ?_, lt_of_le_of_ne hre_le ?_⟩, lt_of_le_of_ne him_ge ?_⟩
  · intro heq
    have heq' : z.re = (φ 0).1 := by simpa using heq.symm
    have hz' := hball (mem_ball_sub_of_pos hr hnorm_re)
    have ho' : z - ((r / 2 : ℝ) : ℂ) ∈ TauCeti.jordanOutside (excitableBoundaryCurve φ) :=
      hout_left (show (z - ((r / 2 : ℝ) : ℂ)).re < (φ 0).1 by simp [heq', half_pos hr])
    exact disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _) hz' ho'
  · intro heq
    have heq' : z.re = excitableMaxX φ := by simpa using heq
    have hz' := hball (mem_ball_add_of_pos hr hnorm_re)
    have ho' : z + ((r / 2 : ℝ) : ℂ) ∈ TauCeti.jordanOutside (excitableBoundaryCurve φ) :=
      hout_right (show excitableMaxX φ < (z + ((r / 2 : ℝ) : ℂ)).re by simp [heq', half_pos hr])
    exact disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _) hz' ho'
  · intro heq
    have heq' : z.im = 0 := by simpa using heq.symm
    have hz' := hball (mem_ball_sub_of_pos hr hnorm_im)
    have ho' : z - ((r / 2 : ℝ) : ℂ) * Complex.I ∈
        TauCeti.jordanOutside (excitableBoundaryCurve φ) :=
      hout_bot (show (z - ((r / 2 : ℝ) : ℂ) * Complex.I).im < 0 by simp [heq', half_pos hr])
    exact disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _) hz' ho'

/-- For a Jordan curve `K ∪ ({x₀} × [a, b])` whose exterior contains `{re z < x₀}`, any interior
point `(x₀, y₀)` (`a < y₀ < b`) outside `K` admits a right half-ball inside the Jordan interior. -/
theorem exists_ball_right_subset_jordanInside_of_vertical
    {K : Set ℂ} (hK : IsCompact K) {x₀ a b : ℝ}
    (hC : TauCeti.IsJordanCurve
      (K ∪ Complex.equivRealProdCLM.toHomeomorph.symm '' ({x₀} ×ˢ Icc a b)))
    (hout_left : {z : ℂ | z.re < x₀} ⊆
      TauCeti.jordanOutside
        (K ∪ Complex.equivRealProdCLM.toHomeomorph.symm '' ({x₀} ×ˢ Icc a b)))
    {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo a b)
    (hp₀ : Complex.equivRealProdCLM.toHomeomorph.symm (x₀, y₀) ∉ K) :
    let e := Complex.equivRealProdCLM.toHomeomorph
    ∃ r > 0, {z ∈ ball (e.symm (x₀, y₀)) r | x₀ < z.re} ⊆
      TauCeti.jordanInside (K ∪ e.symm '' ({x₀} ×ˢ Icc a b)) := by
  intro e
  let C := K ∪ e.symm '' ({x₀} ×ˢ Icc a b)
  let p₀ : ℂ := e.symm (x₀, y₀)
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl p₀ hp₀
  let r : ℝ := min r₀ (min (y₀ - a) (b - y₀))
  have hr : 0 < r := lt_min hr₀ (lt_min (sub_pos.mpr hy₀.1) (sub_pos.mpr hy₀.2))
  let H : Set ℂ := {z ∈ ball p₀ r | x₀ < z.re}
  have hH_conv : Convex ℝ H :=
    (convex_ball p₀ r).inter (convex_linear_gt Complex.reCLM.toLinearMap x₀)
  have hH_disj : Disjoint H C := by
    refine disjoint_left.mpr fun z ⟨hz_ball, hz_re⟩ hzC ↦ ?_
    rcases hzC with hzK | ⟨q, ⟨hq1, _⟩, rfl⟩
    · exact hball₀ (ball_subset_ball (min_le_left _ _) hz_ball) hzK
    · have hre : (e.symm q).re = q.1 := rfl
      rw [mem_singleton_iff] at hq1
      linarith [hre, hq1]
  refine ⟨r, hr, ?_⟩
  rcases hC.subset_jordanInside_or_jordanOutside hH_conv.isPreconnected hH_disj with hin | hout
  · exact hin
  · exfalso
    have hball_sub : ball p₀ r ⊆ (TauCeti.jordanInside C)ᶜ := by
      intro z hz
      rw [← TauCeti.self_union_jordanOutside C]
      rcases lt_trichotomy z.re x₀ with hlt | heq | hgt
      · exact Or.inr (hout_left hlt)
      · refine Or.inl (Or.inr ⟨e z, ⟨?_, ?_⟩, e.symm_apply_apply z⟩)
        · change z.re = x₀; exact heq
        · have him : |z.im - y₀| < r := by
            have h1 : |z.im - p₀.im| ≤ ‖z - p₀‖ := by simpa using Complex.abs_im_le_norm (z - p₀)
            have hp₀_im : p₀.im = y₀ := rfl
            rw [hp₀_im] at h1
            exact h1.trans_lt (mem_ball_iff_norm.mp hz)
          have him' := abs_lt.mp him
          have hmin1 : r ≤ y₀ - a := (min_le_right _ _).trans (min_le_left _ _)
          have hmin2 : r ≤ b - y₀ := (min_le_right _ _).trans (min_le_right _ _)
          have he2 : (e z).2 = z.im := rfl
          rw [he2]
          exact ⟨by linarith, by linarith⟩
      · exact Or.inr (hout ⟨hz, hgt⟩)
    have hp₀_C : p₀ ∈ C := Or.inr ⟨(x₀, y₀), ⟨rfl, hy₀.1.le, hy₀.2.le⟩, rfl⟩
    have hp₀_fr : p₀ ∈ frontier (TauCeti.jordanInside C) := hC.frontier_jordanInside.symm ▸ hp₀_C
    obtain ⟨w, hw_in, hw_ball⟩ := Metric.mem_closure_iff.mp hp₀_fr.1 r hr
    exact hball_sub (by simpa [mem_ball, dist_comm] using hw_ball) hw_in

end ExcitableProps

end Papers.arxiv_0804_0248
