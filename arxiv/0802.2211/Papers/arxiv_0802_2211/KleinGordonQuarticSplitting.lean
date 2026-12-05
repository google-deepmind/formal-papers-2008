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

public import Papers.arxiv_0802_2211.KleinGordonQuarticTerm
public import Papers.arxiv_0802_2211.KleinGordonTrilinearBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quartic Splitting Remainder `H₂₁ = f₂ - H₂₀` (`Corollary 3.4`, `\label{C.l.11}`)

This module formalizes the quartic splitting remainders `H₂₁^{PBC}` and `H₂₁^{skew}` and proves
**Corollary 3.4 (`\label{C.l.11}`)** bounding `‖castSymmVecField H₂₁‖ ≤ C₉ μ^{s₁}` and
`‖X_{H₂₁}(z)‖_{s - s₁, σ} ≤ C₉ μ^{s₁} ‖z‖_{s,σ}³` for both periodic and skew-symmetric Dirichlet
boundary conditions, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0802.2211».quarticRemPBCConst`, `quarticRemDBCConst`: explicit `N`-independent
  remainder constants `C₉(s, s₁, a, α, β)` for PBC and DBC.
* `Papers.«arxiv-0802.2211».hamH21PBC`, `hamH21Skew`: quartic splitting remainders `f₂ - H₂₀`.
* `Papers.«arxiv-0802.2211».norm_castSymmVecField_hamH21PBC_le`,
  `norm_phaseCast_hamiltonianVectorField_hamH21PBC_le`,
  `norm_castSymmVecField_hamH21Skew_le`,
  `norm_phaseCast_hamiltonianVectorField_hamH21Skew_le`: **Corollary 3.4 (`\label{C.l.11}`)**.
-/

public section

namespace Papers.arxiv_0802_2211

section Corollary310

/-- Constant `C₉(s, s₁, a, α, β)` for `Corollary 3.4` (`\label{C.l.11}`) and `Corollary 3.5`
(`\label{C.l.2}`) under periodic boundary conditions. -/
noncomputable def quarticRemPBCConst (s s₁ a α β : ℝ) : ℝ :=
  (cubicPBCHamConst s + cubicPBCHamConst (s - s₁)) * (Real.pi / 2) * |α| *
      ((cubicPBCHamConst s + 2 * cubicPBCHamConst (s - s₁)) * |α| * a) +
    (cubicPBCHamConst (s - s₁) + cubicPBCHamConst s) * |α| * (chi1rPBCConst s s₁ a * |α|) +
    (9 / 2 : ℝ) * (quarticHamConst s + (27 / 2 : ℝ) * quarticHamConst (s - s₁)) * |β| * a

lemma quarticRemPBCConst_def (s s₁ a α β : ℝ) :
    quarticRemPBCConst s s₁ a α β =
      (cubicPBCHamConst s + cubicPBCHamConst (s - s₁)) * (Real.pi / 2) * |α| *
          ((cubicPBCHamConst s + 2 * cubicPBCHamConst (s - s₁)) * |α| * a) +
        (cubicPBCHamConst (s - s₁) + cubicPBCHamConst s) * |α| * (chi1rPBCConst s s₁ a * |α|) +
        (9 / 2 : ℝ) * (quarticHamConst s + (27 / 2 : ℝ) * quarticHamConst (s - s₁)) * |β| * a := by
  rfl

/-- Constant `C₉^{DBC}(s, s₁, a, α, β)` for `Corollary 3.4` and `Corollary 3.5` under
Dirichlet/skew-symmetric boundary conditions. -/
noncomputable def quarticRemDBCConst (s s₁ a α β : ℝ) : ℝ :=
  (cubicDBCHamConst s + cubicDBCHamConst (s - s₁)) * (Real.pi / 2) * |α| *
      ((cubicDBCHamConst s + 2 * cubicDBCHamConst (s - s₁)) * |α| * a) +
    (cubicDBCHamConst (s - s₁) + cubicDBCHamConst s) * |α| * (chi1rDBCConst s s₁ a * |α|) +
    (9 / 2 : ℝ) * (quarticHamConst s + (27 / 2 : ℝ) * quarticHamConst (s - s₁)) * |β| * a

lemma quarticRemDBCConst_def (s s₁ a α β : ℝ) :
    quarticRemDBCConst s s₁ a α β =
      (cubicDBCHamConst s + cubicDBCHamConst (s - s₁)) * (Real.pi / 2) * |α| *
          ((cubicDBCHamConst s + 2 * cubicDBCHamConst (s - s₁)) * |α| * a) +
        (cubicDBCHamConst (s - s₁) + cubicDBCHamConst s) * |α| * (chi1rDBCConst s s₁ a * |α|) +
        (9 / 2 : ℝ) * (quarticHamConst s + (27 / 2 : ℝ) * quarticHamConst (s - s₁)) * |β| * a := by
  rfl

/-- Quartic splitting remainder `H₂₁^{PBC} = f₂^{PBC} - H₂₀^{PBC}` in rescaled PBC variables. -/
noncomputable def hamH21PBC {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ)
    (z : PhaseSpace N s σ) : ℝ :=
  let L := (fromRescaledFourier N s σ a ha0).toLinearMap.toContinuousLinearMap
  let H₁res : PhaseSpace N s σ → ℝ := fun w ↦ hamH1PBC α (L w)
  let hH1 : IsHomogHamClass N s σ 1 H₁res := (isHomogHamClass_hamH1PBC N s σ α).comp_clm L
  ((1 / 2 : ℝ) * (phaseSymplecticForm N s σ).poissonBracket H₁res (birkhoffGen1 ha0 ha1 hH1) z +
    hamH2 β (fromRescaledFourier N s σ a ha0 z)) - hamH20PBC α β z

lemma hamH21PBC_def {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ)
    (z : PhaseSpace N s σ) :
    hamH21PBC ha0 ha1 α β z =
      let L := (fromRescaledFourier N s σ a ha0).toLinearMap.toContinuousLinearMap
      let H₁res : PhaseSpace N s σ → ℝ := fun w ↦ hamH1PBC α (L w)
      let hH1 : IsHomogHamClass N s σ 1 H₁res := (isHomogHamClass_hamH1PBC N s σ α).comp_clm L
      ((1 / 2 : ℝ) *
          (phaseSymplecticForm N s σ).poissonBracket H₁res (birkhoffGen1 ha0 ha1 hH1) z +
        hamH2 β (fromRescaledFourier N s σ a ha0 z)) - hamH20PBC α β z := by
  rfl

theorem isHomogHamClass_hamH21PBC {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (α β : ℝ) : IsHomogHamClass N s σ 2 (hamH21PBC (N := N) (s := s) (σ := σ) ha0 ha1 α β) := by
  let L := (fromRescaledFourier N s σ a ha0).toLinearMap.toContinuousLinearMap
  let H₁res : PhaseSpace N s σ → ℝ := fun w ↦ hamH1PBC α (L w)
  have hH1 : IsHomogHamClass N s σ 1 H₁res := (isHomogHamClass_hamH1PBC N s σ α).comp_clm L
  let H₂res : PhaseSpace N s σ → ℝ := fun w ↦ hamH2 β (L w)
  have hH2 : IsHomogHamClass N s σ 2 H₂res := (isHomogHamClass_hamH2 N s σ β).comp_clm L
  have hH2' : IsHomogHamClass N s σ 2 (fun w ↦ hamH2 β (fromRescaledFourier N s σ a ha0 w)) := by
    convert hH2 using 1
    ext w; simp [H₂res, L]
  exact (((hH1.poissonBracket (birkhoffGen1_isHomog ha0 ha1 hH1)).smul (1 / 2 : ℝ)).add hH2').sub
    (isHomogHamClass_hamH20PBC N s σ α β)

/-- Quartic splitting remainder `H₂₁^{skew} = f₂^{skew} - H₂₀^{skew}` in rescaled DBC
coordinates. -/
noncomputable def hamH21Skew {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ)
    (z : PhaseSpace N s σ) : ℝ :=
  let L := (fromRescaledFourier N s σ a ha0).toLinearMap.toContinuousLinearMap
  let H₁res : PhaseSpace N s σ → ℝ := fun w ↦ hamH1Skew α (L w)
  let hH1 : IsHomogHamClass N s σ 1 H₁res := (isHomogHamClass_hamH1Skew N s σ α).comp_clm L
  ((1 / 2 : ℝ) * (phaseSymplecticForm N s σ).poissonBracket H₁res (birkhoffGen1 ha0 ha1 hH1) z +
    hamH2 β (fromRescaledFourier N s σ a ha0 z)) - hamH20Skew α β z

lemma hamH21Skew_def {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ)
    (z : PhaseSpace N s σ) :
    hamH21Skew ha0 ha1 α β z =
      let L := (fromRescaledFourier N s σ a ha0).toLinearMap.toContinuousLinearMap
      let H₁res : PhaseSpace N s σ → ℝ := fun w ↦ hamH1Skew α (L w)
      let hH1 : IsHomogHamClass N s σ 1 H₁res := (isHomogHamClass_hamH1Skew N s σ α).comp_clm L
      ((1 / 2 : ℝ) *
          (phaseSymplecticForm N s σ).poissonBracket H₁res (birkhoffGen1 ha0 ha1 hH1) z +
        hamH2 β (fromRescaledFourier N s σ a ha0 z)) - hamH20Skew α β z := by
  rfl

theorem isHomogHamClass_hamH21Skew {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (α β : ℝ) :
    IsHomogHamClass N s σ 2 (hamH21Skew (N := N) (s := s) (σ := σ) ha0 ha1 α β) := by
  let L := (fromRescaledFourier N s σ a ha0).toLinearMap.toContinuousLinearMap
  let H₁res : PhaseSpace N s σ → ℝ := fun w ↦ hamH1Skew α (L w)
  have hH1 : IsHomogHamClass N s σ 1 H₁res := (isHomogHamClass_hamH1Skew N s σ α).comp_clm L
  let H₂res : PhaseSpace N s σ → ℝ := fun w ↦ hamH2 β (L w)
  have hH2 : IsHomogHamClass N s σ 2 H₂res := (isHomogHamClass_hamH2 N s σ β).comp_clm L
  have hH2' : IsHomogHamClass N s σ 2 (fun w ↦ hamH2 β (fromRescaledFourier N s σ a ha0 w)) := by
    convert hH2 using 1
    ext w; simp [H₂res, L]
  exact (((hH1.poissonBracket (birkhoffGen1_isHomog ha0 ha1 hH1)).smul (1 / 2 : ℝ)).add hH2').sub
    (isHomogHamClass_hamH20Skew N s σ α β)

/-- **Corollary 3.4 (`\label{C.l.11}`, PBC)**:
`‖castSymmVecField H₂₁^{PBC}‖ ≤ C₉ μ^{s₁}` for `1/2 < s`, `σ ≥ 0`, `0 ≤ s₁ < s - 1/2`,
`s₁ ≤ 2`, `0 ≤ a < 1/3`. -/
theorem norm_castSymmVecField_hamH21PBC_le (N : ℕ) {s σ a s₁ : ℝ} (hs' : 1 / 2 < s - s₁)
    (hσ : 0 ≤ σ) (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (hs0 : 0 ≤ s₁) (hs2 : s₁ ≤ 2) (α β : ℝ) :
    ‖castSymmVecField N s σ (s - s₁) σ
        ⟨hamH21PBC ha0 ha1 α β, isHomogHamClass_hamH21PBC ha0 ha1 α β⟩‖ ≤
      quarticRemPBCConst s s₁ a α β * (latticeSpacing N) ^ s₁ := by
  have hs : 1 / 2 < s := by linarith
  let symp := phaseSymplecticForm N s σ
  let L := (fromRescaledFourier N s σ a ha0).toLinearMap.toContinuousLinearMap
  let L' := (fromRescaledFourier N (s - s₁) σ a ha0).toLinearMap.toContinuousLinearMap
  let H₁res : HomogHamSpace N s σ 1 :=
    ⟨fun w ↦ hamH1PBC α (L w), (isHomogHamClass_hamH1PBC N s σ α).comp_clm L⟩
  let H₁res' : HomogHamSpace N (s - s₁) σ 1 :=
    ⟨fun w ↦ hamH1PBC α (L' w), (isHomogHamClass_hamH1PBC N (s - s₁) σ α).comp_clm L'⟩
  let H₁ : HomogHamSpace N s σ 1 := ⟨hamH1PBC α, isHomogHamClass_hamH1PBC N s σ α⟩
  let χ₁₀ : HomogHamSpace N s σ 1 := ⟨chi10PBC α, isHomogHamClass_chi10PBC N s σ α⟩
  let χ₁₀' : HomogHamSpace N (s - s₁) σ 1 := ⟨chi10PBC α, isHomogHamClass_chi10PBC N (s - s₁) σ α⟩
  let χ₁ᵣ : HomogHamSpace N s σ 1 := ⟨chi1rPBC ha0 ha1 α, isHomogHamClass_chi1rPBC ha0 ha1 α⟩
  let D₁ : HomogHamSpace N s σ 1 := ⟨fun w ↦ H₁res w - H₁ w, H₁res.isHomog.sub H₁.isHomog⟩
  let D₂ : HomogHamSpace N s σ 2 :=
    ⟨fun w ↦ hamH2 β (fromRescaledFourier N s σ a ha0 w) - hamH2 β w,
      ((isHomogHamClass_hamH2 N s σ β).comp_clm L).sub (isHomogHamClass_hamH2 N s σ β)⟩
  let T₁ : HomogHamSpace N s σ 2 :=
    ⟨symp.poissonBracket D₁ χ₁₀, D₁.isHomog.poissonBracket χ₁₀.isHomog⟩
  let T₂ : HomogHamSpace N s σ 2 :=
    ⟨symp.poissonBracket H₁res χ₁ᵣ, H₁res.isHomog.poissonBracket χ₁ᵣ.isHomog⟩
  have hsplit : (⟨hamH21PBC ha0 ha1 α β, isHomogHamClass_hamH21PBC ha0 ha1 α β⟩ :
      HomogHamSpace N s σ 2) = (1 / 2 : ℝ) • T₁ + (1 / 2 : ℝ) • T₂ + D₂ := by
    ext z
    have hχ : birkhoffGen1 ha0 ha1 H₁res.isHomog = fun y ↦ χ₁₀ y + χ₁ᵣ y := funext fun y ↦ by
      change birkhoffGen1 ha0 ha1 H₁res.isHomog y = chi10PBC α y + chi1rPBC ha0 ha1 α y
      rw [chi1rPBC_def, Pi.sub_apply]; ring
    have hpb1 := symp.poissonBracket_sub_right H₁res.toFun
      (χ₁₀.isHomog.differentiable z) (χ₁ᵣ.isHomog.neg.differentiable z)
    have hχ_fun : (χ₁₀.toFun - -χ₁ᵣ.toFun) = birkhoffGen1 ha0 ha1 H₁res.isHomog :=
      funext fun w ↦ by rw [hχ, Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add]
    rw [hχ_fun, symp.poissonBracket_neg_right, sub_neg_eq_add] at hpb1
    have hpb2 := symp.poissonBracket_sub_left χ₁₀.toFun
      (H₁res.isHomog.differentiable z) (H₁.isHomog.differentiable z)
    change hamH21PBC ha0 ha1 α β z =
      (1 / 2 : ℝ) * symp.poissonBracket D₁ χ₁₀ z +
        (1 / 2 : ℝ) * symp.poissonBracket H₁res χ₁ᵣ z + D₂ z
    rw [hamH21PBC_def, hamH20PBC_def]
    change (1 / 2 : ℝ) * symp.poissonBracket H₁res (birkhoffGen1 ha0 ha1 H₁res.isHomog) z +
        hamH2 β (fromRescaledFourier N s σ a ha0 z) -
        ((1 / 2 : ℝ) * symp.poissonBracket H₁ χ₁₀ z + hamH2 β z) = _
    rw [hpb1]
    have hD1 : symp.poissonBracket D₁ χ₁₀ z =
        symp.poissonBracket H₁res χ₁₀ z - symp.poissonBracket H₁ χ₁₀ z := hpb2
    change (1 / 2 : ℝ) * (symp.poissonBracket H₁res χ₁₀ z + symp.poissonBracket H₁res χ₁ᵣ z) +
        hamH2 β (fromRescaledFourier N s σ a ha0 z) -
        ((1 / 2 : ℝ) * symp.poissonBracket H₁ χ₁₀ z + hamH2 β z) =
      (1 / 2 : ℝ) * symp.poissonBracket D₁ χ₁₀ z +
        (1 / 2 : ℝ) * symp.poissonBracket H₁res χ₁ᵣ z +
        (hamH2 β (fromRescaledFourier N s σ a ha0 z) - hamH2 β z)
    rw [hD1]; ring
  have hχ10_eq : ∀ z, χ₁₀' (phaseCast N s σ (s - s₁) σ z) = χ₁₀ z := fun z ↦ by
    change chi10PBC α (phaseCast N s σ (s - s₁) σ z) = chi10PBC α z
    simp only [chi10PBC_def, phaseCast_fst, phaseCast_snd, toSiteSeq_weightedCast]
  have hH1_eq : ∀ z, H₁res' (phaseCast N s σ (s - s₁) σ z) = H₁res z := fun z ↦ by
    change hamH1PBC α (L' (phaseCast N s σ (s - s₁) σ z)) = hamH1PBC α (L z)
    simp only [L', L, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
      hamH1PBC_def, ← phaseCast_fromRescaledFourier, phaseCast_snd, toSiteSeq_weightedCast]
  have hT1 : ‖castSymmVecField N s σ (s - s₁) σ T₁‖ ≤
      2 * (cubicPBCHamConst s + cubicPBCHamConst (s - s₁)) * (Real.pi / 2) * |α| *
        ((cubicPBCHamConst s + 2 * cubicPBCHamConst (s - s₁)) * |α| * a) *
          (latticeSpacing N) ^ s₁ := by
    have hpb := norm_castSymmVecField_poissonBracket_left (by linarith : s - s₁ ≤ s) le_rfl
      D₁ χ₁₀ χ₁₀' hχ10_eq
    have hD1 : ‖castSymmVecField N s σ (s - s₁) σ D₁‖ ≤
        (cubicPBCHamConst s + 2 * cubicPBCHamConst (s - s₁)) * |α| * a *
          (latticeSpacing N) ^ s₁ := by
      convert norm_castSymmVecField_hamH1PBC_rescaled_sub_le N hs' hσ ha0 hs0 hs2 α using 3
      ext w; simp [D₁, H₁res, H₁, L]
    have hc1 := hamVecNorm_chi10PBC_le N hs hσ α
    have hc2 := hamVecNorm_chi10PBC_le N hs' hσ α
    have hcoeff : (((1 : ℕ) : ℝ) + 1) * hamVecNorm N (s - s₁) σ χ₁₀' +
        (((1 : ℕ) : ℝ) + 1) * hamVecNorm N s σ χ₁₀ ≤
        2 * (cubicPBCHamConst s + cubicPBCHamConst (s - s₁)) * (Real.pi / 2) * |α| := by
      push_cast; linarith
    exact hpb.trans ((mul_le_mul hcoeff hD1 (norm_nonneg _)
      (by have := (cubicPBCHamConst_pos hs).le; have := (cubicPBCHamConst_pos hs').le
          positivity)).trans_eq (by ring))
  have hT2 : ‖castSymmVecField N s σ (s - s₁) σ T₂‖ ≤
      2 * (cubicPBCHamConst (s - s₁) + cubicPBCHamConst s) * |α| *
        (chi1rPBCConst s s₁ a * |α|) * (latticeSpacing N) ^ s₁ := by
    have hpb := norm_castSymmVecField_poissonBracket_right (by linarith : s - s₁ ≤ s) le_rfl
      H₁res H₁res' hH1_eq χ₁ᵣ
    have hχr := norm_castSymmVecField_chi1rPBC_le N hs' hσ ha0 ha1 hs0 hs2 α
    have hh1 : hamVecNorm N s σ H₁res ≤ cubicPBCHamConst s * |α| := by
      rw [H₁res.isHomog.hamVecNorm_le_iff]; intro z
      convert norm_hamiltonianVectorField_hamH1PBC_fromRescaledFourier_le N hs hσ ha0 α z
      simp [L]
    have hh2 : hamVecNorm N (s - s₁) σ H₁res' ≤ cubicPBCHamConst (s - s₁) * |α| := by
      rw [H₁res'.isHomog.hamVecNorm_le_iff]; intro z
      convert norm_hamiltonianVectorField_hamH1PBC_fromRescaledFourier_le N hs' hσ ha0 α z
      simp [L']
    have hcoeff : (((1 : ℕ) : ℝ) + 1) * hamVecNorm N (s - s₁) σ H₁res' +
        (((1 : ℕ) : ℝ) + 1) * hamVecNorm N s σ H₁res ≤
        2 * (cubicPBCHamConst (s - s₁) + cubicPBCHamConst s) * |α| := by
      push_cast; linarith
    exact hpb.trans ((mul_le_mul hcoeff hχr (norm_nonneg _)
      (by have := (cubicPBCHamConst_pos hs).le; have := (cubicPBCHamConst_pos hs').le
          positivity)).trans_eq (by ring))
  have hD2 : ‖castSymmVecField N s σ (s - s₁) σ D₂‖ ≤
      (9 / 2 : ℝ) * (quarticHamConst s + (27 / 2 : ℝ) * quarticHamConst (s - s₁)) *
        |β| * a * (latticeSpacing N) ^ s₁ := by
    convert norm_castSymmVecField_hamH2_rescaled_sub_le N hs' hσ ha0 hs0 hs2 β using 3
  rw [hsplit, castSymmVecField_add, castSymmVecField_add, castSymmVecField_smul,
    castSymmVecField_smul]
  have htri : ‖(1 / 2 : ℝ) • castSymmVecField N s σ (s - s₁) σ T₁ +
        (1 / 2 : ℝ) • castSymmVecField N s σ (s - s₁) σ T₂ +
        castSymmVecField N s σ (s - s₁) σ D₂‖ ≤
      (1 / 2 : ℝ) * ‖castSymmVecField N s σ (s - s₁) σ T₁‖ +
        (1 / 2 : ℝ) * ‖castSymmVecField N s σ (s - s₁) σ T₂‖ +
        ‖castSymmVecField N s σ (s - s₁) σ D₂‖ := by
    calc _ ≤ ‖(1 / 2 : ℝ) • castSymmVecField N s σ (s - s₁) σ T₁ +
              (1 / 2 : ℝ) • castSymmVecField N s σ (s - s₁) σ T₂‖ +
            ‖castSymmVecField N s σ (s - s₁) σ D₂‖ := norm_add_le _ _
      _ ≤ (‖(1 / 2 : ℝ) • castSymmVecField N s σ (s - s₁) σ T₁‖ +
            ‖(1 / 2 : ℝ) • castSymmVecField N s σ (s - s₁) σ T₂‖) +
            ‖castSymmVecField N s σ (s - s₁) σ D₂‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = _ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine htri.trans ?_
  calc (1 / 2 : ℝ) * ‖castSymmVecField N s σ (s - s₁) σ T₁‖ +
        (1 / 2 : ℝ) * ‖castSymmVecField N s σ (s - s₁) σ T₂‖ +
        ‖castSymmVecField N s σ (s - s₁) σ D₂‖
      ≤ (1 / 2 : ℝ) * (2 * (cubicPBCHamConst s + cubicPBCHamConst (s - s₁)) * (Real.pi / 2) * |α| *
            ((cubicPBCHamConst s + 2 * cubicPBCHamConst (s - s₁)) * |α| * a) *
              (latticeSpacing N) ^ s₁) +
          (1 / 2 : ℝ) * (2 * (cubicPBCHamConst (s - s₁) + cubicPBCHamConst s) * |α| *
            (chi1rPBCConst s s₁ a * |α|) * (latticeSpacing N) ^ s₁) +
          (9 / 2 : ℝ) * (quarticHamConst s + (27 / 2 : ℝ) * quarticHamConst (s - s₁)) *
            |β| * a * (latticeSpacing N) ^ s₁ := by gcongr
    _ = quarticRemPBCConst s s₁ a α β * (latticeSpacing N) ^ s₁ := by
        dsimp [quarticRemPBCConst]; ring

/-- Pointwise **Corollary 3.4 (`\label{C.l.11}`, PBC)**:
`‖X_{H₂₁^{PBC}}(z)‖_{s - s₁, σ} ≤ C₉ μ^{s₁} ‖z‖_{s,σ}³`. -/
theorem norm_phaseCast_hamiltonianVectorField_hamH21PBC_le (N : ℕ) {s σ a s₁ : ℝ}
    (hs' : 1 / 2 < s - s₁) (hσ : 0 ≤ σ) (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (hs0 : 0 ≤ s₁)
    (hs2 : s₁ ≤ 2) (α β : ℝ) (z : PhaseSpace N s σ) :
    ‖phaseCast N s σ (s - s₁) σ
        ((phaseSymplecticForm N s σ).hamiltonianVectorField (hamH21PBC ha0 ha1 α β) z)‖ ≤
      quarticRemPBCConst s s₁ a α β * (latticeSpacing N) ^ s₁ * ‖z‖ ^ 3 := by
  let f : HomogHamSpace N s σ 2 := ⟨hamH21PBC ha0 ha1 α β, isHomogHamClass_hamH21PBC ha0 ha1 α β⟩
  exact (norm_phaseCast_hamiltonianVectorField_le f z).trans
    (mul_le_mul_of_nonneg_right
      (norm_castSymmVecField_hamH21PBC_le N hs' hσ ha0 ha1 hs0 hs2 α β) (by positivity))

/-- **Corollary 3.4 (`\label{C.l.11}`, DBC)**:
`‖castSymmVecField H₂₁^{skew}‖ ≤ C₉^{DBC} μ^{s₁}` for `1/2 < s < 5/2`, `0 ≤ s₁ < s - 1/2`,
`0 ≤ a < 1/3`. -/
theorem norm_castSymmVecField_hamH21Skew_le (N : ℕ) {s a s₁ : ℝ} (hs' : 1 / 2 < s - s₁)
    (hs2' : s < 5 / 2) (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (hs0 : 0 ≤ s₁) (α β : ℝ) :
    ‖castSymmVecField N s 0 (s - s₁) 0
        ⟨hamH21Skew ha0 ha1 α β, isHomogHamClass_hamH21Skew ha0 ha1 α β⟩‖ ≤
      quarticRemDBCConst s s₁ a α β * (latticeSpacing N) ^ s₁ := by
  have hs : 1 / 2 < s := by linarith
  have hs_le2 : s₁ ≤ 2 := by linarith
  have hs'' : s - s₁ < 5 / 2 := by linarith
  let symp := phaseSymplecticForm N s 0
  let L := (fromRescaledFourier N s 0 a ha0).toLinearMap.toContinuousLinearMap
  let L' := (fromRescaledFourier N (s - s₁) 0 a ha0).toLinearMap.toContinuousLinearMap
  let H₁res : HomogHamSpace N s 0 1 :=
    ⟨fun w ↦ hamH1Skew α (L w), (isHomogHamClass_hamH1Skew N s 0 α).comp_clm L⟩
  let H₁res' : HomogHamSpace N (s - s₁) 0 1 :=
    ⟨fun w ↦ hamH1Skew α (L' w), (isHomogHamClass_hamH1Skew N (s - s₁) 0 α).comp_clm L'⟩
  let H₁ : HomogHamSpace N s 0 1 := ⟨hamH1Skew α, isHomogHamClass_hamH1Skew N s 0 α⟩
  let χ₁₀ : HomogHamSpace N s 0 1 := ⟨chi10Skew α, isHomogHamClass_chi10Skew N s 0 α⟩
  let χ₁₀' : HomogHamSpace N (s - s₁) 0 1 := ⟨chi10Skew α, isHomogHamClass_chi10Skew N (s - s₁) 0 α⟩
  let χ₁ᵣ : HomogHamSpace N s 0 1 := ⟨chi1rSkew ha0 ha1 α, isHomogHamClass_chi1rSkew ha0 ha1 α⟩
  let D₁ : HomogHamSpace N s 0 1 := ⟨fun w ↦ H₁res w - H₁ w, H₁res.isHomog.sub H₁.isHomog⟩
  let D₂ : HomogHamSpace N s 0 2 :=
    ⟨fun w ↦ hamH2 β (fromRescaledFourier N s 0 a ha0 w) - hamH2 β w,
      ((isHomogHamClass_hamH2 N s 0 β).comp_clm L).sub (isHomogHamClass_hamH2 N s 0 β)⟩
  let T₁ : HomogHamSpace N s 0 2 :=
    ⟨symp.poissonBracket D₁ χ₁₀, D₁.isHomog.poissonBracket χ₁₀.isHomog⟩
  let T₂ : HomogHamSpace N s 0 2 :=
    ⟨symp.poissonBracket H₁res χ₁ᵣ, H₁res.isHomog.poissonBracket χ₁ᵣ.isHomog⟩
  have hsplit : (⟨hamH21Skew ha0 ha1 α β, isHomogHamClass_hamH21Skew ha0 ha1 α β⟩ :
      HomogHamSpace N s 0 2) = (1 / 2 : ℝ) • T₁ + (1 / 2 : ℝ) • T₂ + D₂ := by
    ext z
    have hχ : birkhoffGen1 ha0 ha1 H₁res.isHomog = fun y ↦ χ₁₀ y + χ₁ᵣ y := funext fun y ↦ by
      change birkhoffGen1 ha0 ha1 H₁res.isHomog y = chi10Skew α y + chi1rSkew ha0 ha1 α y
      rw [chi1rSkew_def, Pi.sub_apply]; ring
    have hpb1 := symp.poissonBracket_sub_right H₁res.toFun
      (χ₁₀.isHomog.differentiable z) (χ₁ᵣ.isHomog.neg.differentiable z)
    have hχ_fun : (χ₁₀.toFun - -χ₁ᵣ.toFun) = birkhoffGen1 ha0 ha1 H₁res.isHomog :=
      funext fun w ↦ by rw [hχ, Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add]
    rw [hχ_fun, symp.poissonBracket_neg_right, sub_neg_eq_add] at hpb1
    have hpb2 := symp.poissonBracket_sub_left χ₁₀.toFun
      (H₁res.isHomog.differentiable z) (H₁.isHomog.differentiable z)
    change hamH21Skew ha0 ha1 α β z =
      (1 / 2 : ℝ) * symp.poissonBracket D₁ χ₁₀ z +
        (1 / 2 : ℝ) * symp.poissonBracket H₁res χ₁ᵣ z + D₂ z
    rw [hamH21Skew_def, hamH20Skew_def]
    change (1 / 2 : ℝ) * symp.poissonBracket H₁res (birkhoffGen1 ha0 ha1 H₁res.isHomog) z +
        hamH2 β (fromRescaledFourier N s 0 a ha0 z) -
        ((1 / 2 : ℝ) * symp.poissonBracket H₁ χ₁₀ z + hamH2 β z) = _
    rw [hpb1]
    have hD1 : symp.poissonBracket D₁ χ₁₀ z =
        symp.poissonBracket H₁res χ₁₀ z - symp.poissonBracket H₁ χ₁₀ z := hpb2
    change (1 / 2 : ℝ) * (symp.poissonBracket H₁res χ₁₀ z + symp.poissonBracket H₁res χ₁ᵣ z) +
        hamH2 β (fromRescaledFourier N s 0 a ha0 z) -
        ((1 / 2 : ℝ) * symp.poissonBracket H₁ χ₁₀ z + hamH2 β z) =
      (1 / 2 : ℝ) * symp.poissonBracket D₁ χ₁₀ z +
        (1 / 2 : ℝ) * symp.poissonBracket H₁res χ₁ᵣ z +
        (hamH2 β (fromRescaledFourier N s 0 a ha0 z) - hamH2 β z)
    rw [hD1]; ring
  have hχ10_eq : ∀ z, χ₁₀' (phaseCast N s 0 (s - s₁) 0 z) = χ₁₀ z := fun z ↦ by
    change chi10Skew α (phaseCast N s 0 (s - s₁) 0 z) = chi10Skew α z
    simp only [chi10Skew_def, chi10_def, ← phaseCast_skewProj, phaseCast_fst, phaseCast_snd,
      toSiteSeq_weightedCast]
  have hH1_eq : ∀ z, H₁res' (phaseCast N s 0 (s - s₁) 0 z) = H₁res z := fun z ↦ by
    change hamH1Skew α (L' (phaseCast N s 0 (s - s₁) 0 z)) = hamH1Skew α (L z)
    simp only [L', L, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe, hamH1Skew_def,
      hamH1_def, ← phaseCast_fromRescaledFourier, ← phaseCast_skewProj, phaseCast_snd,
      toSiteSeq_weightedCast]
  have hT1 : ‖castSymmVecField N s 0 (s - s₁) 0 T₁‖ ≤
      2 * (cubicDBCHamConst s + cubicDBCHamConst (s - s₁)) * (Real.pi / 2) * |α| *
        ((cubicDBCHamConst s + 2 * cubicDBCHamConst (s - s₁)) * |α| * a) *
          (latticeSpacing N) ^ s₁ := by
    have hpb := norm_castSymmVecField_poissonBracket_left (by linarith : s - s₁ ≤ s) le_rfl
      D₁ χ₁₀ χ₁₀' hχ10_eq
    have hD1 : ‖castSymmVecField N s 0 (s - s₁) 0 D₁‖ ≤
        (cubicDBCHamConst s + 2 * cubicDBCHamConst (s - s₁)) * |α| * a *
          (latticeSpacing N) ^ s₁ := by
      convert norm_castSymmVecField_hamH1Skew_rescaled_sub_le N hs' hs2' ha0 hs0 α using 3
      ext w; simp [D₁, H₁res, H₁, L]
    have hc1 := hamVecNorm_chi10Skew_le N hs hs2' α
    have hc2 := hamVecNorm_chi10Skew_le N hs' hs'' α
    have hcoeff : (((1 : ℕ) : ℝ) + 1) * hamVecNorm N (s - s₁) 0 χ₁₀' +
        (((1 : ℕ) : ℝ) + 1) * hamVecNorm N s 0 χ₁₀ ≤
        2 * (cubicDBCHamConst s + cubicDBCHamConst (s - s₁)) * (Real.pi / 2) * |α| := by
      push_cast; linarith
    exact hpb.trans ((mul_le_mul hcoeff hD1 (norm_nonneg _)
      (by have := (cubicDBCHamConst_pos hs).le; have := (cubicDBCHamConst_pos hs').le
          positivity)).trans_eq (by ring))
  have hT2 : ‖castSymmVecField N s 0 (s - s₁) 0 T₂‖ ≤
      2 * (cubicDBCHamConst (s - s₁) + cubicDBCHamConst s) * |α| *
        (chi1rDBCConst s s₁ a * |α|) * (latticeSpacing N) ^ s₁ := by
    have hpb := norm_castSymmVecField_poissonBracket_right (by linarith : s - s₁ ≤ s) le_rfl
      H₁res H₁res' hH1_eq χ₁ᵣ
    have hχr := norm_castSymmVecField_chi1rSkew_le N hs' hs2' ha0 ha1 hs0 α
    have hh1 : hamVecNorm N s 0 H₁res ≤ cubicDBCHamConst s * |α| := by
      rw [H₁res.isHomog.hamVecNorm_le_iff]; intro z
      convert norm_hamiltonianVectorField_hamH1Skew_fromRescaledFourier_le N hs hs2' ha0 α z
      simp [L]
    have hh2 : hamVecNorm N (s - s₁) 0 H₁res' ≤ cubicDBCHamConst (s - s₁) * |α| := by
      rw [H₁res'.isHomog.hamVecNorm_le_iff]; intro z
      convert norm_hamiltonianVectorField_hamH1Skew_fromRescaledFourier_le N hs' hs'' ha0 α z
      simp [L']
    have hcoeff : (((1 : ℕ) : ℝ) + 1) * hamVecNorm N (s - s₁) 0 H₁res' +
        (((1 : ℕ) : ℝ) + 1) * hamVecNorm N s 0 H₁res ≤
        2 * (cubicDBCHamConst (s - s₁) + cubicDBCHamConst s) * |α| := by
      push_cast; linarith
    exact hpb.trans ((mul_le_mul hcoeff hχr (norm_nonneg _)
      (by have := (cubicDBCHamConst_pos hs).le; have := (cubicDBCHamConst_pos hs').le
          positivity)).trans_eq (by ring))
  have hD2 : ‖castSymmVecField N s 0 (s - s₁) 0 D₂‖ ≤
      (9 / 2 : ℝ) * (quarticHamConst s + (27 / 2 : ℝ) * quarticHamConst (s - s₁)) *
        |β| * a * (latticeSpacing N) ^ s₁ := by
    convert norm_castSymmVecField_hamH2_rescaled_sub_le N hs' le_rfl ha0 hs0 hs_le2 β using 3
  rw [hsplit, castSymmVecField_add, castSymmVecField_add, castSymmVecField_smul,
    castSymmVecField_smul]
  have htri : ‖(1 / 2 : ℝ) • castSymmVecField N s 0 (s - s₁) 0 T₁ +
        (1 / 2 : ℝ) • castSymmVecField N s 0 (s - s₁) 0 T₂ +
        castSymmVecField N s 0 (s - s₁) 0 D₂‖ ≤
      (1 / 2 : ℝ) * ‖castSymmVecField N s 0 (s - s₁) 0 T₁‖ +
        (1 / 2 : ℝ) * ‖castSymmVecField N s 0 (s - s₁) 0 T₂‖ +
        ‖castSymmVecField N s 0 (s - s₁) 0 D₂‖ := by
    calc _ ≤ ‖(1 / 2 : ℝ) • castSymmVecField N s 0 (s - s₁) 0 T₁ +
              (1 / 2 : ℝ) • castSymmVecField N s 0 (s - s₁) 0 T₂‖ +
            ‖castSymmVecField N s 0 (s - s₁) 0 D₂‖ := norm_add_le _ _
      _ ≤ (‖(1 / 2 : ℝ) • castSymmVecField N s 0 (s - s₁) 0 T₁‖ +
            ‖(1 / 2 : ℝ) • castSymmVecField N s 0 (s - s₁) 0 T₂‖) +
            ‖castSymmVecField N s 0 (s - s₁) 0 D₂‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = _ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine htri.trans ?_
  calc (1 / 2 : ℝ) * ‖castSymmVecField N s 0 (s - s₁) 0 T₁‖ +
        (1 / 2 : ℝ) * ‖castSymmVecField N s 0 (s - s₁) 0 T₂‖ +
        ‖castSymmVecField N s 0 (s - s₁) 0 D₂‖
      ≤ (1 / 2 : ℝ) * (2 * (cubicDBCHamConst s + cubicDBCHamConst (s - s₁)) * (Real.pi / 2) * |α| *
            ((cubicDBCHamConst s + 2 * cubicDBCHamConst (s - s₁)) * |α| * a) *
              (latticeSpacing N) ^ s₁) +
          (1 / 2 : ℝ) * (2 * (cubicDBCHamConst (s - s₁) + cubicDBCHamConst s) * |α| *
            (chi1rDBCConst s s₁ a * |α|) * (latticeSpacing N) ^ s₁) +
          (9 / 2 : ℝ) * (quarticHamConst s + (27 / 2 : ℝ) * quarticHamConst (s - s₁)) *
            |β| * a * (latticeSpacing N) ^ s₁ := by gcongr
    _ = quarticRemDBCConst s s₁ a α β * (latticeSpacing N) ^ s₁ := by
        dsimp [quarticRemDBCConst]; ring

/-- Pointwise **Corollary 3.4 (`\label{C.l.11}`, DBC)**:
`‖X_{H₂₁^{skew}}(z)‖_{s - s₁, 0} ≤ C₉^{DBC} μ^{s₁} ‖z‖_{s,0}³`. -/
theorem norm_phaseCast_hamiltonianVectorField_hamH21Skew_le (N : ℕ) {s a s₁ : ℝ}
    (hs' : 1 / 2 < s - s₁) (hs2' : s < 5 / 2) (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (hs0 : 0 ≤ s₁)
    (α β : ℝ) (z : PhaseSpace N s 0) :
    ‖phaseCast N s 0 (s - s₁) 0
        ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamH21Skew ha0 ha1 α β) z)‖ ≤
      quarticRemDBCConst s s₁ a α β * (latticeSpacing N) ^ s₁ * ‖z‖ ^ 3 := by
  let f : HomogHamSpace N s 0 2 := ⟨hamH21Skew ha0 ha1 α β, isHomogHamClass_hamH21Skew ha0 ha1 α β⟩
  exact (norm_phaseCast_hamiltonianVectorField_le f z).trans
    (mul_le_mul_of_nonneg_right
      (norm_castSymmVecField_hamH21Skew_le N hs' hs2' ha0 ha1 hs0 α β) (by positivity))

end Corollary310

end Papers.arxiv_0802_2211
