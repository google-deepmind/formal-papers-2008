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

public import Mathlib.Analysis.ODE.Gronwall
public import Papers.arxiv_0802_2211.SobolevInterpolation
public import TauCeti.Analysis.ODE.Gronwall.TwoSided

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc

/-!
# Integral Grönwall Inequality and Duhamel–Grönwall Nonlinear Comparison

This module formalizes the integral Grönwall inequality (Lemma A.2) and the two-sided
Duhamel–Grönwall nonlinear comparison theorem on `[-T, T]` around an approximate trajectory in a
Banach space equipped with an isometric group (Lemma A.3), together with unitary group constructors
for skew-symmetric bounded operators on real Hilbert spaces and diagonal Fourier rotations on
`PhaseSpace N s σ`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0802.2211».norm_le_gronwallBound_of_integral_le`,
  `norm_le_exp_of_integral_le`: integral Grönwall inequality on `[0, T]` and its explicit
  exponential bound `(A.47)` for `0 < a`.
* `Papers.«arxiv-0802.2211».IsUnitaryGroupGenerator`,
  `isUnitaryGroupGenerator_exp_of_inner_self_eq_zero`, `isUnitaryGroupGenerator_exp_of_skew`:
  strongly differentiable one-parameter isometric groups and automatic generation via
  `NormedSpace.exp (t • A)` for skew-symmetric operators on complete real inner product spaces.
* `Papers.«arxiv-0802.2211».phaseGenerator`, `phaseRotation`,
  `isUnitaryGroupGenerator_phaseRotation`, `phaseRotation_eq_exp`: diagonal harmonic generator and
  explicit trigonometric rotation group on `PhaseSpace N s σ`.
* `Papers.«arxiv-0802.2211».duhamel_linear_sub`, `duhamel_gronwall_approx`,
  `duhamel_gronwall_approx_of_hasFDerivAt`, `duhamel_gronwall_approx_exp`: linear Duhamel formula
  and two-sided nonlinear Duhamel–Grönwall comparison on `[-T, T]`.

## Source correspondence

* Integral Grönwall Lemma A.2 (`(A.6)`–`(A.7)`) and Duhamel–Grönwall comparison Lemma A.3
  (`(A.8)`) from Appendix A.
* Harmonic phase-space rotation group `e^{A t}` used in Section 4 (`(4.1)`, `(4.10)`).

## Implementation notes

* In Lemma A.3 (`(A.8)`), the bound `‖dP(w)‖ ≤ 3 ρ₁ ‖w‖²` on the ball `‖w‖ ≤ 2 C` gives the
  local Lipschitz constant `3 ρ₁ (2 C)² = 12 ρ₁ C²` with elapsed-time modulus `|t|` on `[-T, T]`
  and bootstrap condition `gronwallBound ‖z 0 - z_a 0‖ (12 * ρ₁ * C ^ 2) ρ₂ T < C`. See
  `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_0802_2211

/-! ### Integral Grönwall inequality (Lemma A.2, `\label{B.Gronw}`) -/

/-- **Integral Grönwall inequality (Lemma A.2)**: if a continuous Banach-space curve `x` on
`[0, T]` satisfies `‖x t‖ ≤ K + ∫ s in 0..t, (a * ‖x s‖ + b)` with `0 ≤ T` and `0 ≤ a`, then
`‖x t‖ ≤ gronwallBound K a b t` for all `t ∈ [0, T]`. -/
theorem norm_le_gronwallBound_of_integral_le {E : Type*} [NormedAddCommGroup E]
    {x : ℝ → E} {T K a b : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a)
    (hx : ContinuousOn x (Set.Icc 0 T))
    (hbound : ∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ K + ∫ s in (0 : ℝ)..t, (a * ‖x s‖ + b)) :
    ∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ gronwallBound K a b t := by
  let xExt : ℝ → E := fun s ↦ x (Set.projIcc 0 T hT s)
  have hxExt : Continuous xExt :=
    hx.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s ↦
      (Set.projIcc 0 T hT s).2
  let φ : ℝ → ℝ := fun s ↦ a * ‖xExt s‖ + b
  have hφ : Continuous φ := (continuous_const.mul hxExt.norm).add continuous_const
  let g : ℝ → ℝ := fun t ↦ K + ∫ s in (0 : ℝ)..t, φ s
  have hg_der (t : ℝ) : HasDerivAt g (φ t) t := by
    simpa [g] using (hasDerivAt_const t K).fun_add (hφ.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hg_cont : Continuous g := continuous_iff_continuousAt.2 fun t ↦ (hg_der t).continuousAt
  have hg_eq : ∀ t ∈ Set.Icc 0 T, g t = K + ∫ s in (0 : ℝ)..t, (a * ‖x s‖ + b) := by
    intro t ht
    dsimp only [g, φ, xExt]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    rw [Set.projIcc_of_mem hT hsT]
  have hx_le_g : ∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ g t := fun t ht ↦ by
    rw [hg_eq t ht]; exact hbound t ht
  have hg_gronwall : ∀ t ∈ Set.Icc 0 T, g t ≤ gronwallBound K a b (t - 0) := by
    refine le_gronwallBound_of_liminf_deriv_right_le (f' := φ) hg_cont.continuousOn
      (fun t _ r hr ↦ ?_) (by simp [g]) (fun t ht ↦ ?_)
    · have hslope : Tendsto (slope g t) (𝓝[>] t) (𝓝 (φ t)) :=
        (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 (hg_der t).hasDerivWithinAt
      have hev : ∀ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (g z - g t) < r := by
        filter_upwards [hslope.eventually (gt_mem_nhds hr)] with z hz
        simpa [slope_def_module, smul_eq_mul] using hz
      exact hev.frequently
    · have htIcc : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.le⟩
      have hxt : xExt t = x t := by simp [xExt, Set.projIcc_of_mem hT htIcc]
      dsimp only [φ]
      rw [hxt]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (hx_le_g t htIcc) ha) b
  intro t ht
  exact (hx_le_g t ht).trans (by simpa only [sub_zero] using hg_gronwall t ht)

/-- **Explicit integral Grönwall inequality `(A.47)`**: when `0 < a`, the integral inequality
`‖x t‖ ≤ K + ∫ s in 0..t, (a * ‖x s‖ + b)` on `[0, T]` implies
`‖x t‖ ≤ exp (a * t) * K + (b / a) * (exp (a * t) - 1)`. -/
theorem norm_le_exp_of_integral_le {E : Type*} [NormedAddCommGroup E]
    {x : ℝ → E} {T K a b : ℝ} (hT : 0 ≤ T) (ha : 0 < a)
    (hx : ContinuousOn x (Set.Icc 0 T))
    (hbound : ∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ K + ∫ s in (0 : ℝ)..t, (a * ‖x s‖ + b))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖x t‖ ≤ Real.exp (a * t) * K + (b / a) * (Real.exp (a * t) - 1) := by
  have h := norm_le_gronwallBound_of_integral_le hT ha.le hx hbound t ht
  rw [gronwallBound_of_K_ne_0 ha.ne'] at h
  linarith

/-! ### Strongly differentiable isometric one-parameter groups and generators -/

/-- `U : ℝ → (E →L[ℝ] E)` is a strongly differentiable one-parameter isometric group with bounded
generator `A : E →L[ℝ] E`. -/
structure IsUnitaryGroupGenerator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (U : ℝ → E →L[ℝ] E) : Prop where
  /-- Identity at `t = 0`. -/
  map_zero : U 0 = ContinuousLinearMap.id ℝ E
  /-- One-parameter group law `U (t + s) = U t ∘ U s`. -/
  map_add : ∀ t s : ℝ, U (t + s) = (U t).comp (U s)
  /-- Spatial norm preservation at every time `t`. -/
  norm_map : ∀ (t : ℝ) (v : E), ‖U t v‖ = ‖v‖
  /-- Left strong generator identity `(d/ds) (U s v)|_{s=t} = A (U t v)`. -/
  hasDerivAt_left : ∀ (t : ℝ) (v : E), HasDerivAt (fun s ↦ U s v) (A (U t v)) t
  /-- Right strong generator identity `(d/ds) (U s v)|_{s=t} = U t (A v)`. -/
  hasDerivAt_right : ∀ (t : ℝ) (v : E), HasDerivAt (fun s ↦ U s v) (U t (A v)) t

namespace IsUnitaryGroupGenerator

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : E →L[ℝ] E} {U : ℝ → E →L[ℝ] E}

theorem apply_zero (hU : IsUnitaryGroupGenerator A U) (v : E) : U 0 v = v := by
  rw [hU.map_zero, ContinuousLinearMap.id_apply]

theorem apply_add (hU : IsUnitaryGroupGenerator A U) (t s : ℝ) (v : E) :
    U (t + s) v = U t (U s v) := by
  rw [hU.map_add, ContinuousLinearMap.comp_apply]

theorem apply_neg_self (hU : IsUnitaryGroupGenerator A U) (t : ℝ) (v : E) :
    U (-t) (U t v) = v := by
  rw [← hU.apply_add, neg_add_cancel, hU.apply_zero]

theorem apply_self_neg (hU : IsUnitaryGroupGenerator A U) (t : ℝ) (v : E) :
    U t (U (-t) v) = v := by
  rw [← hU.apply_add, add_neg_cancel, hU.apply_zero]

theorem continuous_apply (hU : IsUnitaryGroupGenerator A U) (v : E) :
    Continuous fun t : ℝ ↦ U t v :=
  continuous_iff_continuousAt.2 fun t ↦ (hU.hasDerivAt_left t v).continuousAt

/-- Time-reversing an isometric group negates its generator. -/
theorem neg (hU : IsUnitaryGroupGenerator A U) :
    IsUnitaryGroupGenerator (-A) (fun t ↦ U (-t)) where
  map_zero := by rw [neg_zero, hU.map_zero]
  map_add t s := by rw [neg_add_rev, add_comm, hU.map_add]
  norm_map t v := hU.norm_map (-t) v
  hasDerivAt_left t v := by
    have h := (hU.hasDerivAt_left (-t) v).scomp t (hasDerivAt_neg t)
    simpa only [Function.comp_def, smul_neg, one_smul, neg_smul, neg_apply] using h
  hasDerivAt_right t v := by
    have h := (hU.hasDerivAt_right (-t) v).scomp t (hasDerivAt_neg t)
    simpa only [Function.comp_def, map_neg, smul_neg, one_smul, neg_smul, neg_apply] using h

end NormedSpace

end IsUnitaryGroupGenerator

/-- On any complete real inner product space, a bounded operator `A : E →L[ℝ] E` satisfying
`⟪A u, u⟫ = 0` generates the isometric one-parameter group `t ↦ NormedSpace.exp (t • A)`. -/
theorem isUnitaryGroupGenerator_exp_of_inner_self_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E} (hA : ∀ u : E, ⟪A u, u⟫ = 0) :
    IsUnitaryGroupGenerator A (fun t : ℝ ↦ NormedSpace.exp (t • A)) := by
  have hleft (t : ℝ) (v : E) :
      HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A) : E →L[ℝ] E) v)
        (A ((NormedSpace.exp (t • A) : E →L[ℝ] E) v)) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
      mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using
      (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_exp_smul_const' A t)
  have hright (t : ℝ) (v : E) :
      HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A) : E →L[ℝ] E) v)
        ((NormedSpace.exp (t • A) : E →L[ℝ] E) (A v)) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
      mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using
      (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_exp_smul_const A t)
  refine
    { map_zero := by rw [zero_smul, NormedSpace.exp_zero]; rfl
      map_add := fun t s ↦ by
        let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
        rw [add_smul, NormedSpace.exp_add_of_commute ((Commute.refl A).smul_left t |>.smul_right s)]
        rfl
      norm_map := fun t v ↦ ?_
      hasDerivAt_left := hleft
      hasDerivAt_right := hright }
  let f : ℝ → ℝ := fun s ↦ ‖(NormedSpace.exp (s • A) : E →L[ℝ] E) v‖ ^ 2
  have hf_der (s : ℝ) : HasDerivAt f 0 s := by
    have h := (hleft s v).norm_sq
    rw [real_inner_comm, hA, mul_zero] at h
    exact h
  have hconst : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hf_der s).differentiableAt) (fun s ↦ (hf_der s).deriv) t 0
  have hf0 : f 0 = ‖v‖ ^ 2 := by
    dsimp [f]; rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
  rw [hf0] at hconst
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hconst

/-- On any complete real inner product space, a skew-symmetric bounded operator `A : E →L[ℝ] E`
(`⟪A u, v⟫ + ⟪u, A v⟫ = 0`) generates the isometric group `t ↦ NormedSpace.exp (t • A)`. -/
theorem isUnitaryGroupGenerator_exp_of_skew {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E}
    (hA : ∀ u v : E, ⟪A u, v⟫ + ⟪u, A v⟫ = 0) :
    IsUnitaryGroupGenerator A (fun t : ℝ ↦ NormedSpace.exp (t • A)) :=
  isUnitaryGroupGenerator_exp_of_inner_self_eq_zero fun u ↦ by
    have h := hA u u
    rw [real_inner_comm (A u) u] at h
    linarith

/-! ### Diagonal harmonic generator and rotation group on `PhaseSpace N s σ` -/

/-- Diagonal harmonic Hamiltonian generator on `PhaseSpace N s σ` with mode frequencies
`ω : LatticeIdx N → ℝ`, sending `(p, q)` modewise to `(-ω_k q_k, ω_k p_k)`. -/
def phaseGenerator (N : ℕ) (s σ : ℝ) (ω : LatticeIdx N → ℝ) :
    PhaseSpace N s σ →L[ℝ] PhaseSpace N s σ :=
  LinearMap.toContinuousLinearMap
    { toFun z := ⟨⟨fun k ↦ -ω k * z.2.coeff k⟩, ⟨fun k ↦ ω k * z.1.coeff k⟩⟩
      map_add' z w := by ext k <;> simp [mul_add]
      map_smul' c z := by ext k <;> simp [mul_left_comm] }

@[simp]
theorem phaseGenerator_fst_coeff (N : ℕ) (s σ : ℝ) (ω : LatticeIdx N → ℝ)
    (z : PhaseSpace N s σ) (k : LatticeIdx N) :
    (phaseGenerator N s σ ω z).1.coeff k = -ω k * z.2.coeff k := by
  rfl

@[simp]
theorem phaseGenerator_snd_coeff (N : ℕ) (s σ : ℝ) (ω : LatticeIdx N → ℝ)
    (z : PhaseSpace N s σ) (k : LatticeIdx N) :
    (phaseGenerator N s σ ω z).2.coeff k = ω k * z.1.coeff k := by
  rfl

theorem inner_phaseGenerator_add_inner_eq_zero (N : ℕ) (s σ : ℝ) (ω : LatticeIdx N → ℝ)
    (z w : PhaseSpace N s σ) :
    ⟪phaseGenerator N s σ ω z, w⟫ + ⟪z, phaseGenerator N s σ ω w⟫ = 0 := by
  rw [PhaseSpace.inner_eq, PhaseSpace.inner_eq, WeightedSeq.inner_eq, WeightedSeq.inner_eq,
    WeightedSeq.inner_eq, WeightedSeq.inner_eq]
  have hsum :
      (∑ k : LatticeIdx N, sobolevWeight (2 * s) (2 * σ) k.1 *
          ((phaseGenerator N s σ ω z).1.coeff k * w.1.coeff k)) +
        (∑ k : LatticeIdx N, sobolevWeight (2 * s) (2 * σ) k.1 *
          ((phaseGenerator N s σ ω z).2.coeff k * w.2.coeff k)) +
        ((∑ k : LatticeIdx N, sobolevWeight (2 * s) (2 * σ) k.1 *
          (z.1.coeff k * (phaseGenerator N s σ ω w).1.coeff k)) +
        (∑ k : LatticeIdx N, sobolevWeight (2 * s) (2 * σ) k.1 *
          (z.2.coeff k * (phaseGenerator N s σ ω w).2.coeff k))) = 0 := by
    simp only [← Finset.sum_add_distrib, phaseGenerator_fst_coeff, phaseGenerator_snd_coeff]
    convert Finset.sum_const_zero with k
    ring
  linear_combination latticeSpacing N * hsum

/-- Explicit diagonal trigonometric rotation group on `PhaseSpace N s σ` generated by
`phaseGenerator N s σ ω`. -/
def phaseRotation (N : ℕ) (s σ : ℝ) (ω : LatticeIdx N → ℝ) (t : ℝ) :
    PhaseSpace N s σ →L[ℝ] PhaseSpace N s σ :=
  LinearMap.toContinuousLinearMap
    { toFun z :=
        ⟨⟨fun k ↦ Real.cos (ω k * t) * z.1.coeff k - Real.sin (ω k * t) * z.2.coeff k⟩,
         ⟨fun k ↦ Real.sin (ω k * t) * z.1.coeff k + Real.cos (ω k * t) * z.2.coeff k⟩⟩
      map_add' z w := by ext k <;> simp <;> ring
      map_smul' c z := by ext k <;> simp <;> ring }

@[simp]
theorem phaseRotation_fst_coeff (N : ℕ) (s σ : ℝ) (ω : LatticeIdx N → ℝ) (t : ℝ)
    (z : PhaseSpace N s σ) (k : LatticeIdx N) :
    (phaseRotation N s σ ω t z).1.coeff k =
      Real.cos (ω k * t) * z.1.coeff k - Real.sin (ω k * t) * z.2.coeff k := by
  rfl

@[simp]
theorem phaseRotation_snd_coeff (N : ℕ) (s σ : ℝ) (ω : LatticeIdx N → ℝ) (t : ℝ)
    (z : PhaseSpace N s σ) (k : LatticeIdx N) :
    (phaseRotation N s σ ω t z).2.coeff k =
      Real.sin (ω k * t) * z.1.coeff k + Real.cos (ω k * t) * z.2.coeff k := by
  rfl

private theorem hasDerivAt_weightedSeq_of_coeff {N : ℕ} {s σ : ℝ} {f : ℝ → WeightedSeq N s σ}
    {f' : WeightedSeq N s σ} {t : ℝ}
    (h : ∀ k : LatticeIdx N, HasDerivAt (fun r ↦ (f r).coeff k) (f'.coeff k) t) :
    HasDerivAt f f' t := by
  let e : (LatticeIdx N → ℝ) →L[ℝ] WeightedSeq N s σ :=
    LinearMap.toContinuousLinearMap
      { toFun := WeightedSeq.mk
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
  have hpi : HasDerivAt (fun r ↦ fun k : LatticeIdx N ↦ (f r).coeff k)
      (fun k : LatticeIdx N ↦ f'.coeff k) t := hasDerivAt_pi.2 h
  simpa only [Function.comp_def, e, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk] using e.hasFDerivAt.comp_hasDerivAt t hpi

private theorem hasDerivAt_phaseSpace_of_coeff {N : ℕ} {s σ : ℝ} {f : ℝ → PhaseSpace N s σ}
    {f' : PhaseSpace N s σ} {t : ℝ}
    (h1 : ∀ k : LatticeIdx N, HasDerivAt (fun r ↦ (f r).1.coeff k) (f'.1.coeff k) t)
    (h2 : ∀ k : LatticeIdx N, HasDerivAt (fun r ↦ (f r).2.coeff k) (f'.2.coeff k) t) :
    HasDerivAt f f' t := by
  let e : WeightedSeq N s σ × WeightedSeq N s σ →L[ℝ] PhaseSpace N s σ :=
    LinearMap.toContinuousLinearMap
      { toFun pq := ⟨pq.1, pq.2⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
  have hprod := (hasDerivAt_weightedSeq_of_coeff h1).prodMk (hasDerivAt_weightedSeq_of_coeff h2)
  simpa only [Function.comp_def, e, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk] using e.hasFDerivAt.comp_hasDerivAt t hprod

/-- `phaseRotation N s σ ω` is a strongly differentiable one-parameter isometric group on
`PhaseSpace N s σ` with generator `phaseGenerator N s σ ω`. -/
theorem isUnitaryGroupGenerator_phaseRotation (N : ℕ) (s σ : ℝ) (ω : LatticeIdx N → ℝ) :
    IsUnitaryGroupGenerator (phaseGenerator N s σ ω) (phaseRotation N s σ ω) where
  map_zero := by ext z k <;> simp
  map_add t r := by
    ext z k
    · simp only [ContinuousLinearMap.comp_apply, phaseRotation_fst_coeff, phaseRotation_snd_coeff]
      rw [show ω k * (t + r) = ω k * t + ω k * r by ring, Real.cos_add, Real.sin_add]
      ring
    · simp only [ContinuousLinearMap.comp_apply, phaseRotation_fst_coeff, phaseRotation_snd_coeff]
      rw [show ω k * (t + r) = ω k * t + ω k * r by ring, Real.cos_add, Real.sin_add]
      ring
  norm_map t z := by
    have hsq : ‖phaseRotation N s σ ω t z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [PhaseSpace.norm_sq_eq, PhaseSpace.norm_sq_eq, WeightedSeq.norm_sq_eq,
        WeightedSeq.norm_sq_eq, WeightedSeq.norm_sq_eq, WeightedSeq.norm_sq_eq, ← mul_add,
        ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [phaseRotation_fst_coeff, phaseRotation_snd_coeff, ← mul_add]
      congr 1
      linear_combination (z.1.coeff k ^ 2 + z.2.coeff k ^ 2) * Real.cos_sq_add_sin_sq (ω k * t)
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
  hasDerivAt_left t z := by
    refine hasDerivAt_phaseSpace_of_coeff (fun k ↦ ?_) (fun k ↦ ?_)
    · have hlin : HasDerivAt (fun r : ℝ ↦ ω k * r) (ω k) t := by
        simpa using (hasDerivAt_id t).const_mul (ω k)
      have hc := (Real.hasDerivAt_cos (ω k * t)).comp t hlin
      have hs := (Real.hasDerivAt_sin (ω k * t)).comp t hlin
      convert (hc.mul_const (z.1.coeff k)).fun_sub (hs.mul_const (z.2.coeff k)) using 1
      · ext r; exact phaseRotation_fst_coeff N s σ ω r z k
      · rw [phaseGenerator_fst_coeff, phaseRotation_snd_coeff]; ring
    · have hlin : HasDerivAt (fun r : ℝ ↦ ω k * r) (ω k) t := by
        simpa using (hasDerivAt_id t).const_mul (ω k)
      have hc := (Real.hasDerivAt_cos (ω k * t)).comp t hlin
      have hs := (Real.hasDerivAt_sin (ω k * t)).comp t hlin
      convert (hs.mul_const (z.1.coeff k)).fun_add (hc.mul_const (z.2.coeff k)) using 1
      · ext r; exact phaseRotation_snd_coeff N s σ ω r z k
      · rw [phaseGenerator_snd_coeff, phaseRotation_fst_coeff]; ring
  hasDerivAt_right t z := by
    refine hasDerivAt_phaseSpace_of_coeff (fun k ↦ ?_) (fun k ↦ ?_)
    · have hlin : HasDerivAt (fun r : ℝ ↦ ω k * r) (ω k) t := by
        simpa using (hasDerivAt_id t).const_mul (ω k)
      have hc := (Real.hasDerivAt_cos (ω k * t)).comp t hlin
      have hs := (Real.hasDerivAt_sin (ω k * t)).comp t hlin
      convert (hc.mul_const (z.1.coeff k)).fun_sub (hs.mul_const (z.2.coeff k)) using 1
      · ext r; exact phaseRotation_fst_coeff N s σ ω r z k
      · rw [phaseRotation_fst_coeff, phaseGenerator_fst_coeff, phaseGenerator_snd_coeff]; ring
    · have hlin : HasDerivAt (fun r : ℝ ↦ ω k * r) (ω k) t := by
        simpa using (hasDerivAt_id t).const_mul (ω k)
      have hc := (Real.hasDerivAt_cos (ω k * t)).comp t hlin
      have hs := (Real.hasDerivAt_sin (ω k * t)).comp t hlin
      convert (hs.mul_const (z.1.coeff k)).fun_add (hc.mul_const (z.2.coeff k)) using 1
      · ext r; exact phaseRotation_snd_coeff N s σ ω r z k
      · rw [phaseRotation_snd_coeff, phaseGenerator_fst_coeff, phaseGenerator_snd_coeff]; ring

/-! ### Linear Duhamel formula and nonlinear Duhamel–Grönwall comparison (Lemma A.3) -/

private theorem continuousOn_unitary_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] E} {U : ℝ → E →L[ℝ] E} (hU : IsUnitaryGroupGenerator A U)
    {S : Set ℝ} {F : ℝ → E} (hF : ContinuousOn F S) :
    ContinuousOn (fun s ↦ U (-s) (F s)) S := by
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  obtain ⟨η₁, hη₁, hF_cont⟩ := Metric.continuousWithinAt_iff.1 (hF s₀ hs₀) (ε / 2) (half_pos hε)
  have hU_cont : Continuous fun s : ℝ ↦ U (-s) (F s₀) :=
    (hU.continuous_apply (F s₀)).comp continuous_neg
  obtain ⟨η₂, hη₂, hU_ball⟩ := Metric.continuousAt_iff.1 hU_cont.continuousAt (ε / 2) (half_pos hε)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun s hs hdist ↦ ?_⟩
  have hd1 := hF_cont hs (hdist.trans_le (min_le_left _ _))
  have hd2 := hU_ball (hdist.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at hd1 hd2 ⊢
  calc ‖U (-s) (F s) - U (-s₀) (F s₀)‖
      = ‖U (-s) (F s - F s₀) + (U (-s) (F s₀) - U (-s₀) (F s₀))‖ := by
        rw [map_sub]; congr 1; abel
    _ ≤ ‖U (-s) (F s - F s₀)‖ + ‖U (-s) (F s₀) - U (-s₀) (F s₀)‖ := norm_add_le _ _
    _ = ‖F s - F s₀‖ + ‖U (-s) (F s₀) - U (-s₀) (F s₀)‖ := by rw [hU.norm_map]
    _ < ε := by linarith

private theorem hasDerivWithinAt_unitary_neg_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : E →L[ℝ] E} {U : ℝ → E →L[ℝ] E} (hU : IsUnitaryGroupGenerator A U)
    {S : Set ℝ} {δ : ℝ → E} {δ' : E} {t : ℝ}
    (hδ : HasDerivWithinAt δ δ' S t) :
    HasDerivWithinAt (fun s ↦ U (-s) (δ s)) (U (-t) (δ' - A (δ t))) S t := by
  have h1 : HasDerivWithinAt (fun s ↦ U (-s) (δ t)) (-U (-t) (A (δ t))) S t := by
    simpa only [neg_apply, map_neg] using (hU.neg.hasDerivAt_right t (δ t)).hasDerivWithinAt
  suffices hdiff : HasDerivWithinAt (fun s ↦ U (-s) (δ s) - U (-s) (δ t)) (U (-t) δ') S t by
    convert hdiff.fun_add h1 using 1
    · ext s; abel
    · rw [map_sub]; abel
  rw [hasDerivWithinAt_iff_tendsto] at hδ ⊢
  have hcont_d : Tendsto (fun s ↦ U (-s) δ' - U (-t) δ') (𝓝[S] t) (𝓝 0) := by
    have hc : Continuous fun s : ℝ ↦ U (-s) δ' :=
      (hU.continuous_apply δ').comp continuous_neg
    simpa [sub_self] using (hc.tendsto t).mono_left nhdsWithin_le_nhds |>.sub_const (U (-t) δ')
  have hsum : Tendsto
      (fun s ↦ ‖s - t‖⁻¹ * ‖δ s - δ t - (s - t) • δ'‖ + ‖U (-s) δ' - U (-t) δ'‖)
      (𝓝[S] t) (𝓝 0) := by
    simpa using hδ.add hcont_d.norm
  refine squeeze_zero_norm' (Eventually.of_forall fun s ↦ ?_) hsum
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _))]
  by_cases hst : s = t
  · subst hst; simp
  · have hpos : 0 < ‖s - t‖ := norm_pos_iff.2 (sub_ne_zero.2 hst)
    have hsplit : (U (-s) (δ s) - U (-s) (δ t)) - (U (-t) (δ t) - U (-t) (δ t)) -
          (s - t) • U (-t) δ' =
        U (-s) (δ s - δ t - (s - t) • δ') + (s - t) • (U (-s) δ' - U (-t) δ') := by
      simp only [sub_self, sub_zero, map_sub, map_smul, smul_sub]
      abel
    rw [hsplit]
    calc ‖s - t‖⁻¹ * ‖U (-s) (δ s - δ t - (s - t) • δ') +
            (s - t) • (U (-s) δ' - U (-t) δ')‖
        ≤ ‖s - t‖⁻¹ * (‖U (-s) (δ s - δ t - (s - t) • δ')‖ +
            ‖(s - t) • (U (-s) δ' - U (-t) δ')‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.2 hpos.le)
      _ = ‖s - t‖⁻¹ * ‖δ s - δ t - (s - t) • δ'‖ + ‖U (-s) δ' - U (-t) δ'‖ := by
          rw [hU.norm_map, norm_smul, Real.norm_eq_abs, ← Real.norm_eq_abs, mul_add,
            inv_mul_cancel_left₀ hpos.ne']

/-- **Two-sided linear Duhamel representation**: if `δ` satisfies
`HasDerivWithinAt δ (A (δ t) + F t) (Set.Icc a b) t` with `0 ∈ Set.Icc a b` and `F` continuous on
`Set.Icc a b`, then `δ t = U t (δ 0) + U t (∫ s in 0..t, U (-s) (F s))` for all `t ∈ [a, b]`. -/
theorem duhamel_linear_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : E →L[ℝ] E} {U : ℝ → E →L[ℝ] E} (hU : IsUnitaryGroupGenerator A U)
    {a b : ℝ} (h0 : (0 : ℝ) ∈ Set.Icc a b) {δ F : ℝ → E}
    (hF : ContinuousOn F (Set.Icc a b))
    (hδ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt δ (A (δ t) + F t) (Set.Icc a b) t)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    δ t = U t (δ 0) + U t (∫ s in (0 : ℝ)..t, U (-s) (F s)) := by
  let g : ℝ → E := fun s ↦ U (-s) (δ s)
  let g' : ℝ → E := fun s ↦ U (-s) (F s)
  have hsub : Set.uIcc 0 t ⊆ Set.Icc a b := Set.uIcc_subset_Icc h0 ht
  have hδ_cont : ContinuousOn δ (Set.Icc a b) := fun s hs ↦ (hδ s hs).continuousWithinAt
  have hg_cont : ContinuousOn g (Set.uIcc 0 t) :=
    (continuousOn_unitary_comp hU hδ_cont).mono hsub
  have hg'_cont : ContinuousOn g' (Set.uIcc 0 t) :=
    (continuousOn_unitary_comp hU hF).mono hsub
  have hg_der : ∀ s ∈ Set.Ioo (min 0 t) (max 0 t), HasDerivWithinAt g (g' s) (Set.Ioi s) s := by
    intro s hs
    have hs_lt : a < s ∧ s < b :=
      ⟨lt_of_le_of_lt (le_min h0.1 ht.1) hs.1, lt_of_lt_of_le hs.2 (max_le h0.2 ht.2)⟩
    have hs_mem : s ∈ Set.Icc a b := ⟨hs_lt.1.le, hs_lt.2.le⟩
    have hd := hasDerivWithinAt_unitary_neg_apply hU (hδ s hs_mem)
    rw [add_sub_cancel_left] at hd
    exact (hd.hasDerivAt (Icc_mem_nhds hs_lt.1 hs_lt.2)).hasDerivWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hg_cont hg_der
    hg'_cont.intervalIntegrable
  have happ := congrArg (U t) hftc
  dsimp only [g, g'] at happ
  rw [map_sub, hU.apply_self_neg, neg_zero, hU.apply_zero] at happ
  rw [sub_eq_iff_eq_add.1 happ.symm, add_comm]

/-- `phaseRotation N s σ ω t` coincides with the operator exponential
`NormedSpace.exp (t • phaseGenerator N s σ ω)`. -/
theorem phaseRotation_eq_exp (N : ℕ) (s σ : ℝ) (ω : LatticeIdx N → ℝ) (t : ℝ) :
    phaseRotation N s σ ω t = NormedSpace.exp (t • phaseGenerator N s σ ω) := by
  have hgen_exp : IsUnitaryGroupGenerator (phaseGenerator N s σ ω)
      (fun r : ℝ ↦ NormedSpace.exp (r • phaseGenerator N s σ ω)) :=
    isUnitaryGroupGenerator_exp_of_skew (inner_phaseGenerator_add_inner_eq_zero N s σ ω)
  have hrot := isUnitaryGroupGenerator_phaseRotation N s σ ω
  have heq (z : PhaseSpace N s σ) :
      phaseRotation N s σ ω t z = NormedSpace.exp (t • phaseGenerator N s σ ω) z := by
    let δ : ℝ → PhaseSpace N s σ :=
      fun r ↦ phaseRotation N s σ ω r z - NormedSpace.exp (r • phaseGenerator N s σ ω) z
    have hδ_der : ∀ r ∈ Set.Icc (-|t|) |t|,
        HasDerivWithinAt δ (phaseGenerator N s σ ω (δ r) + 0) (Set.Icc (-|t|) |t|) r := by
      intro r _
      have hd := (hrot.hasDerivAt_left r z).fun_sub (hgen_exp.hasDerivAt_left r z)
      rw [← map_sub, ← add_zero (phaseGenerator N s σ ω _)] at hd
      exact hd.hasDerivWithinAt
    have hduh := duhamel_linear_sub hrot ⟨neg_nonpos.2 (abs_nonneg t), abs_nonneg t⟩
      continuousOn_const hδ_der ⟨neg_abs_le t, le_abs_self t⟩
    have hδ0 : δ 0 = 0 := by
      simp only [δ, hrot.apply_zero, hgen_exp.apply_zero, sub_self]
    rw [hδ0, map_zero, zero_add] at hduh
    have hzero : δ t = 0 := by simpa using hduh
    exact sub_eq_zero.1 hzero
  exact ContinuousLinearMap.ext heq

private theorem duhamel_gronwall_approx_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E} {U : ℝ → E →L[ℝ] E}
    (hU : IsUnitaryGroupGenerator A U) {P : E → E} {P' : E → E →L[ℝ] E}
    {z z_a R : ℝ → E} {T C ρ₁ ρ₂ : ℝ}
    (hT : 0 ≤ T) (hC : 0 < C) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hz : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt z (A (z t) + P (z t)) (Set.Icc 0 T) t)
    (hza : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt z_a (A (z_a t) + P (z_a t) - R t) (Set.Icc 0 T) t)
    (hza_norm : ∀ t ∈ Set.Icc 0 T, ‖z_a t‖ ≤ C)
    (hR_cont : ContinuousOn R (Set.Icc 0 T))
    (hR_norm : ∀ t ∈ Set.Icc 0 T, ‖R t‖ ≤ ρ₂)
    (hP : ∀ w ∈ Metric.closedBall (0 : E) (2 * C),
      HasFDerivWithinAt P (P' w) (Metric.closedBall (0 : E) (2 * C)) w ∧
        ‖P' w‖ ≤ 3 * ρ₁ * ‖w‖ ^ 2)
    (hboot : gronwallBound ‖z 0 - z_a 0‖ (12 * ρ₁ * C ^ 2) ρ₂ T < C) :
    ∀ t ∈ Set.Icc 0 T,
      ‖z t - z_a t‖ ≤ gronwallBound ‖z 0 - z_a 0‖ (12 * ρ₁ * C ^ 2) ρ₂ t ∧
        ‖z t - z_a t‖ < C ∧ ‖z t‖ ≤ 2 * C := by
  let B : Set E := Metric.closedBall (0 : E) (2 * C)
  let L : ℝ := 12 * ρ₁ * C ^ 2
  have hL : 0 ≤ L := by positivity
  have hP_cont : ContinuousOn P B := fun w hw ↦ (hP w hw).1.continuousWithinAt
  have hP_lip : ∀ u ∈ B, ∀ v ∈ B, ‖P u - P v‖ ≤ L * ‖u - v‖ := by
    intro u hu v hv
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw ↦ (hP w hw).1) (fun w hw ↦ ?_) (convex_closedBall 0 (2 * C)) hv hu
    have hw_norm : ‖w‖ ≤ 2 * C := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hw
    calc ‖P' w‖ ≤ 3 * ρ₁ * ‖w‖ ^ 2 := (hP w hw).2
      _ ≤ 3 * ρ₁ * (2 * C) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_norm 2) (by positivity)
      _ = L := by dsimp [L]; ring
  have hmono := gronwallBound_mono (norm_nonneg (z 0 - z_a 0)) hρ₂ hL
  have h0_le : ‖z 0 - z_a 0‖ ≤ gronwallBound ‖z 0 - z_a 0‖ L ρ₂ T := by
    simpa only [gronwallBound_x0] using hmono hT
  have h0_lt : ‖z 0 - z_a 0‖ < C := h0_le.trans_lt hboot
  have hz_cont : ContinuousOn z (Set.Icc 0 T) := fun s hs ↦ (hz s hs).continuousWithinAt
  have hza_cont : ContinuousOn z_a (Set.Icc 0 T) := fun s hs ↦ (hza s hs).continuousWithinAt
  let δ : ℝ → E := fun s ↦ z s - z_a s
  have hδ_cont : ContinuousOn δ (Set.Icc 0 T) := hz_cont.sub hza_cont
  -- Subinterval estimate whenever `‖δ s‖ ≤ C` on `[0, t₁]`.
  have h_est_on : ∀ {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T),
      (∀ s ∈ Set.Icc 0 t₁, ‖δ s‖ ≤ C) →
      ∀ t ∈ Set.Icc 0 t₁, ‖δ t‖ ≤ gronwallBound ‖δ 0‖ L ρ₂ t := by
    intro t₁ ht₁ hle_C
    have hsub₁ : Set.Icc 0 t₁ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht₁.2
    have hz_in_B : ∀ s ∈ Set.Icc 0 t₁, z s ∈ B := fun s hs ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖z s‖ = ‖δ s + z_a s‖ := by simp [δ]
        _ ≤ ‖δ s‖ + ‖z_a s‖ := norm_add_le _ _
        _ ≤ C + C := add_le_add (hle_C s hs) (hza_norm s (hsub₁ hs))
        _ = 2 * C := by ring
    have hza_in_B : ∀ s ∈ Set.Icc 0 t₁, z_a s ∈ B := fun s hs ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [hza_norm s (hsub₁ hs)]
    let F : ℝ → E := fun s ↦ P (z s) - P (z_a s) + R s
    have hPz_cont : ContinuousOn (fun s ↦ P (z s)) (Set.Icc 0 t₁) :=
      hP_cont.comp (hz_cont.mono hsub₁) hz_in_B
    have hPza_cont : ContinuousOn (fun s ↦ P (z_a s)) (Set.Icc 0 t₁) :=
      hP_cont.comp (hza_cont.mono hsub₁) hza_in_B
    have hF_cont : ContinuousOn F (Set.Icc 0 t₁) :=
      (hPz_cont.sub hPza_cont).add (hR_cont.mono hsub₁)
    have hδ_der : ∀ s ∈ Set.Icc 0 t₁, HasDerivWithinAt δ (A (δ s) + F s) (Set.Icc 0 t₁) s := by
      intro s hs
      have hd := ((hz s (hsub₁ hs)).sub (hza s (hsub₁ hs))).mono hsub₁
      convert hd using 1
      simp only [δ, F, map_sub]
      abel
    refine norm_le_gronwallBound_of_integral_le ht₁.1 hL (hδ_cont.mono hsub₁) (fun t ht ↦ ?_)
    have ht_sub : Set.Icc 0 t ⊆ Set.Icc 0 t₁ := Set.Icc_subset_Icc_right ht.2
    have hduh := duhamel_linear_sub hU ⟨le_rfl, ht₁.1⟩ hF_cont hδ_der ht
    rw [hduh]
    have hg_cont : ContinuousOn (fun s ↦ U (-s) (F s)) (Set.Icc 0 t) :=
      (continuousOn_unitary_comp hU hF_cont).mono ht_sub
    have hrhs_cont : ContinuousOn (fun s ↦ L * ‖δ s‖ + ρ₂) (Set.Icc 0 t) :=
      ((continuousOn_const.mul ((hδ_cont.mono hsub₁).mono ht_sub).norm).add continuousOn_const)
    calc ‖U t (δ 0) + U t (∫ s in (0 : ℝ)..t, U (-s) (F s))‖
        ≤ ‖U t (δ 0)‖ + ‖U t (∫ s in (0 : ℝ)..t, U (-s) (F s))‖ := norm_add_le _ _
      _ = ‖δ 0‖ + ‖∫ s in (0 : ℝ)..t, U (-s) (F s)‖ := by rw [hU.norm_map, hU.norm_map]
      _ ≤ ‖δ 0‖ + ∫ s in (0 : ℝ)..t, ‖U (-s) (F s)‖ :=
        add_le_add_right (intervalIntegral.norm_integral_le_integral_norm ht.1) _
      _ ≤ ‖δ 0‖ + ∫ s in (0 : ℝ)..t, (L * ‖δ s‖ + ρ₂) := by
        refine add_le_add_right (intervalIntegral.integral_mono_on ht.1
          (hg_cont.norm.intervalIntegrable_of_Icc ht.1)
          (hrhs_cont.intervalIntegrable_of_Icc ht.1) fun s hs ↦ ?_) _
        have hs₁ : s ∈ Set.Icc 0 t₁ := ht_sub hs
        rw [hU.norm_map]
        calc ‖P (z s) - P (z_a s) + R s‖
            ≤ ‖P (z s) - P (z_a s)‖ + ‖R s‖ := norm_add_le _ _
          _ ≤ L * ‖δ s‖ + ρ₂ :=
            add_le_add (hP_lip (z s) (hz_in_B s hs₁) (z_a s) (hza_in_B s hs₁))
              (hR_norm s (hsub₁ hs₁))
  -- Bootstrap via the first hitting time of `‖δ s‖ = C`.
  have h_all_le_C : ∀ t ∈ Set.Icc 0 T, ‖δ t‖ ≤ C := by
    intro t₁ ht₁
    have ht₁0 : 0 ≤ t₁ := ht₁.1
    by_contra hgt_not
    have hgt : C < ‖δ t₁‖ := lt_of_not_ge hgt_not
    let dExt : ℝ → ℝ := fun s ↦ ‖δ (Set.projIcc 0 t₁ ht₁0 s)‖
    have hdExt : Continuous dExt :=
      (hδ_cont.mono (Set.Icc_subset_Icc_right ht₁.2)).comp_continuous
        (continuous_subtype_val.comp continuous_projIcc)
        (fun s ↦ (Set.projIcc 0 t₁ ht₁0 s).2) |>.norm
    have hdExt_eq : ∀ s ∈ Set.Icc 0 t₁, dExt s = ‖δ s‖ := fun s hs ↦ by
      dsimp [dExt]
      rw [congrArg Subtype.val (Set.projIcc_of_mem ht₁0 hs)]
    let E_eq : Set ℝ := Set.Icc 0 t₁ ∩ dExt ⁻¹' {C}
    have hclosed : IsClosed E_eq := isClosed_Icc.inter (isClosed_singleton.preimage hdExt)
    obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Icc ht₁0
      ((hδ_cont.mono (Set.Icc_subset_Icc_right ht₁.2)).norm)
      ⟨h0_lt.le, hgt.le⟩
    have hne : E_eq.Nonempty := ⟨r₀, hr₀_mem, by
      rw [Set.mem_preimage, Set.mem_singleton_iff, hdExt_eq r₀ hr₀_mem]
      exact hr₀_eq⟩
    have hbdd : BddBelow E_eq := ⟨0, fun s hs ↦ hs.1.1⟩
    let t_star : ℝ := sInf E_eq
    have ht_star_mem : t_star ∈ E_eq := hclosed.csInf_mem hne hbdd
    have ht_star_Icc : t_star ∈ Set.Icc 0 T :=
      ⟨ht_star_mem.1.1, ht_star_mem.1.2.trans ht₁.2⟩
    have ht_star_val : ‖δ t_star‖ = C := by
      have h := ht_star_mem.2
      rwa [Set.mem_preimage, Set.mem_singleton_iff, hdExt_eq t_star ht_star_mem.1] at h
    have hbefore : ∀ s ∈ Set.Icc 0 t_star, ‖δ s‖ ≤ C := by
      intro s hs
      by_contra hs_gt_not
      have hs_gt : C < ‖δ s‖ := lt_of_not_ge hs_gt_not
      have hs_sub : Set.Icc 0 s ⊆ Set.Icc 0 t₁ :=
        Set.Icc_subset_Icc_right (hs.2.trans ht_star_mem.1.2)
      obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc hs.1
        ((hδ_cont.mono (Set.Icc_subset_Icc_right ht₁.2)).mono hs_sub).norm
        ⟨h0_lt.le, hs_gt.le⟩
      have hr₁_E : r₁ ∈ E_eq := ⟨hs_sub hr₁_mem, by
        rw [Set.mem_preimage, Set.mem_singleton_iff, hdExt_eq r₁ (hs_sub hr₁_mem)]
        exact hr₁_eq⟩
      have hr₁_lt_s : r₁ < s := lt_of_le_of_ne hr₁_mem.2 fun heq ↦ by
        rw [heq] at hr₁_eq; linarith
      linarith [csInf_le hbdd hr₁_E, hs.2]
    have hbound_star := h_est_on ht_star_Icc hbefore t_star ⟨ht_star_Icc.1, le_rfl⟩
    have hlt_C : gronwallBound ‖δ 0‖ L ρ₂ t_star < C :=
      (hmono ht_star_Icc.2).trans_lt hboot
    linarith
  have h_final := h_est_on ⟨hT, le_rfl⟩ h_all_le_C
  intro t ht
  have hb_t := h_final t ht
  have hlt_t : ‖δ t‖ < C := hb_t.trans_lt ((hmono ht.2).trans_lt hboot)
  have hz_t : ‖z t‖ ≤ 2 * C := by
    calc ‖z t‖ = ‖δ t + z_a t‖ := by simp [δ]
      _ ≤ ‖δ t‖ + ‖z_a t‖ := norm_add_le _ _
      _ ≤ C + C := add_le_add hlt_t.le (hza_norm t ht)
      _ = 2 * C := by ring
  exact ⟨hb_t, hlt_t, hz_t⟩

/-- **Duhamel–Grönwall nonlinear comparison on `[-T, T]` (Lemma A.3, `\label{B.approx}`)**:
let `A` generate an isometric one-parameter group `U`, let `z` solve `z' = A z + P(z)` and `z_a`
solve `z_a' = A z_a + P(z_a) - R(t)` on `[-T, T]` with `‖z_a t‖ ≤ C` and `‖R t‖ ≤ ρ₂`. If
`‖dP(w)‖ ≤ 3 ρ₁ ‖w‖²` on `Metric.closedBall 0 (2 * C)` and
`gronwallBound ‖z 0 - z_a 0‖ (12 * ρ₁ * C ^ 2) ρ₂ T < C`, then for every `t ∈ [-T, T]`,
`‖z t - z_a t‖ ≤ gronwallBound ‖z 0 - z_a 0‖ (12 * ρ₁ * C ^ 2) ρ₂ |t| < C`, `‖z t‖ ≤ 2 * C`, and
the Duhamel formula holds on `[-T, T]`. -/
theorem duhamel_gronwall_approx {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E} {U : ℝ → E →L[ℝ] E}
    (hU : IsUnitaryGroupGenerator A U) {P : E → E} {P' : E → E →L[ℝ] E}
    {z z_a R : ℝ → E} {T C ρ₁ ρ₂ : ℝ}
    (hT : 0 ≤ T) (hC : 0 < C) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hz : ∀ t ∈ Set.Icc (-T) T, HasDerivWithinAt z (A (z t) + P (z t)) (Set.Icc (-T) T) t)
    (hza : ∀ t ∈ Set.Icc (-T) T,
      HasDerivWithinAt z_a (A (z_a t) + P (z_a t) - R t) (Set.Icc (-T) T) t)
    (hza_norm : ∀ t ∈ Set.Icc (-T) T, ‖z_a t‖ ≤ C)
    (hR_cont : ContinuousOn R (Set.Icc (-T) T))
    (hR_norm : ∀ t ∈ Set.Icc (-T) T, ‖R t‖ ≤ ρ₂)
    (hP : ∀ w ∈ Metric.closedBall (0 : E) (2 * C),
      HasFDerivWithinAt P (P' w) (Metric.closedBall (0 : E) (2 * C)) w ∧
        ‖P' w‖ ≤ 3 * ρ₁ * ‖w‖ ^ 2)
    (hboot : gronwallBound ‖z 0 - z_a 0‖ (12 * ρ₁ * C ^ 2) ρ₂ T < C) :
    ∀ t ∈ Set.Icc (-T) T,
      ‖z t - z_a t‖ ≤ gronwallBound ‖z 0 - z_a 0‖ (12 * ρ₁ * C ^ 2) ρ₂ |t| ∧
        ‖z t - z_a t‖ < C ∧
        ‖z t‖ ≤ 2 * C ∧
        z t - z_a t =
          U t (z 0 - z_a 0) + U t (∫ s in (0 : ℝ)..t, U (-s) (P (z s) - P (z_a s) + R s)) := by
  have hsub_pos : Set.Icc 0 T ⊆ Set.Icc (-T) T :=
    Set.Icc_subset_Icc (neg_nonpos.2 hT) le_rfl
  have hpos := duhamel_gronwall_approx_nonneg hU hT hC hρ₁ hρ₂
    (fun t ht ↦ (hz t (hsub_pos ht)).mono hsub_pos)
    (fun t ht ↦ (hza t (hsub_pos ht)).mono hsub_pos)
    (fun t ht ↦ hza_norm t (hsub_pos ht))
    (hR_cont.mono hsub_pos)
    (fun t ht ↦ hR_norm t (hsub_pos ht))
    hP hboot
  have hmaps_neg : Set.MapsTo Neg.neg (Set.Icc 0 T) (Set.Icc (-T) T) := fun s hs ↦
    ⟨neg_le_neg hs.2, by linarith [hs.1]⟩
  have hneg := duhamel_gronwall_approx_nonneg hU.neg hT hC hρ₁ hρ₂
    (z := fun s ↦ z (-s)) (z_a := fun s ↦ z_a (-s)) (R := fun s ↦ -R (-s))
    (P := fun w ↦ -P w) (P' := fun w ↦ -P' w)
    (fun s hs ↦ by
      have hd := (hz (-s) (hmaps_neg hs)).scomp s (hasDerivAt_neg s).hasDerivWithinAt hmaps_neg
      convert hd using 1
      · rfl
      · rw [neg_apply, neg_one_smul]; abel)
    (fun s hs ↦ by
      have hd := (hza (-s) (hmaps_neg hs)).scomp s (hasDerivAt_neg s).hasDerivWithinAt hmaps_neg
      convert hd using 1
      · rfl
      · rw [neg_apply, neg_one_smul]; abel)
    (fun s hs ↦ hza_norm (-s) (hmaps_neg hs))
    ((hR_cont.comp continuous_neg.continuousOn hmaps_neg).neg)
    (fun s hs ↦ by rw [norm_neg]; exact hR_norm (-s) (hmaps_neg hs))
    (fun w hw ↦ ⟨(hP w hw).1.neg, by rw [norm_neg]; exact (hP w hw).2⟩)
    (by simpa only [neg_zero] using hboot)
  have hbounds : ∀ t ∈ Set.Icc (-T) T,
      ‖z t - z_a t‖ ≤ gronwallBound ‖z 0 - z_a 0‖ (12 * ρ₁ * C ^ 2) ρ₂ |t| ∧
        ‖z t - z_a t‖ < C ∧ ‖z t‖ ≤ 2 * C := by
    intro t ht
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0]
      exact hpos t ⟨ht0, ht.2⟩
    · have hmt : -t ∈ Set.Icc 0 T := ⟨neg_nonneg.2 ht0, by linarith [ht.1]⟩
      have hn := hneg (-t) hmt
      rw [neg_neg, neg_zero, ← abs_of_nonpos ht0] at hn
      exact hn
  have hz_cont_full : ContinuousOn z (Set.Icc (-T) T) := fun s hs ↦ (hz s hs).continuousWithinAt
  have hza_cont_full : ContinuousOn z_a (Set.Icc (-T) T) :=
    fun s hs ↦ (hza s hs).continuousWithinAt
  have hP_cont : ContinuousOn P (Metric.closedBall (0 : E) (2 * C)) :=
    fun w hw ↦ (hP w hw).1.continuousWithinAt
  have hz_mem : ∀ s ∈ Set.Icc (-T) T, z s ∈ Metric.closedBall (0 : E) (2 * C) := fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hbounds s hs).2.2
  have hza_mem : ∀ s ∈ Set.Icc (-T) T, z_a s ∈ Metric.closedBall (0 : E) (2 * C) := fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [hza_norm s hs]
  let F : ℝ → E := fun s ↦ P (z s) - P (z_a s) + R s
  have hF_cont : ContinuousOn F (Set.Icc (-T) T) :=
    ((hP_cont.comp hz_cont_full hz_mem).sub (hP_cont.comp hza_cont_full hza_mem)).add hR_cont
  have hδ_der : ∀ s ∈ Set.Icc (-T) T,
      HasDerivWithinAt (fun r ↦ z r - z_a r) (A (z s - z_a s) + F s) (Set.Icc (-T) T) s := by
    intro s hs
    convert (hz s hs).sub (hza s hs) using 1
    simp only [F, map_sub]
    abel
  intro t ht
  obtain ⟨hb1, hb2, hb3⟩ := hbounds t ht
  refine ⟨hb1, hb2, hb3, ?_⟩
  exact duhamel_linear_sub hU ⟨neg_nonpos.2 hT, hT⟩ hF_cont hδ_der ht

/-- Specialization of `duhamel_gronwall_approx` when `P` has a full Fréchet derivative
`HasFDerivAt P (P' w) w` at every point of `Metric.closedBall 0 (2 * C)`. -/
theorem duhamel_gronwall_approx_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E} {U : ℝ → E →L[ℝ] E}
    (hU : IsUnitaryGroupGenerator A U) {P : E → E} {P' : E → E →L[ℝ] E}
    {z z_a R : ℝ → E} {T C ρ₁ ρ₂ : ℝ}
    (hT : 0 ≤ T) (hC : 0 < C) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hz : ∀ t ∈ Set.Icc (-T) T, HasDerivWithinAt z (A (z t) + P (z t)) (Set.Icc (-T) T) t)
    (hza : ∀ t ∈ Set.Icc (-T) T,
      HasDerivWithinAt z_a (A (z_a t) + P (z_a t) - R t) (Set.Icc (-T) T) t)
    (hza_norm : ∀ t ∈ Set.Icc (-T) T, ‖z_a t‖ ≤ C)
    (hR_cont : ContinuousOn R (Set.Icc (-T) T))
    (hR_norm : ∀ t ∈ Set.Icc (-T) T, ‖R t‖ ≤ ρ₂)
    (hP : ∀ w ∈ Metric.closedBall (0 : E) (2 * C),
      HasFDerivAt P (P' w) w ∧ ‖P' w‖ ≤ 3 * ρ₁ * ‖w‖ ^ 2)
    (hboot : gronwallBound ‖z 0 - z_a 0‖ (12 * ρ₁ * C ^ 2) ρ₂ T < C) :
    ∀ t ∈ Set.Icc (-T) T,
      ‖z t - z_a t‖ ≤ gronwallBound ‖z 0 - z_a 0‖ (12 * ρ₁ * C ^ 2) ρ₂ |t| ∧
        ‖z t - z_a t‖ < C ∧
        ‖z t‖ ≤ 2 * C ∧
        z t - z_a t =
          U t (z 0 - z_a 0) + U t (∫ s in (0 : ℝ)..t, U (-s) (P (z s) - P (z_a s) + R s)) :=
  duhamel_gronwall_approx hU hT hC hρ₁ hρ₂ hz hza hza_norm hR_cont hR_norm
    (fun w hw ↦ ⟨(hP w hw).1.hasFDerivWithinAt, (hP w hw).2⟩) hboot

/-- Explicit exponential bound `(A.8)` for `duhamel_gronwall_approx` when `0 < ρ₁`. -/
theorem duhamel_gronwall_approx_exp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E} {U : ℝ → E →L[ℝ] E}
    (hU : IsUnitaryGroupGenerator A U) {P : E → E} {P' : E → E →L[ℝ] E}
    {z z_a R : ℝ → E} {T C ρ₁ ρ₂ : ℝ}
    (hT : 0 ≤ T) (hC : 0 < C) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hz : ∀ t ∈ Set.Icc (-T) T, HasDerivWithinAt z (A (z t) + P (z t)) (Set.Icc (-T) T) t)
    (hza : ∀ t ∈ Set.Icc (-T) T,
      HasDerivWithinAt z_a (A (z_a t) + P (z_a t) - R t) (Set.Icc (-T) T) t)
    (hza_norm : ∀ t ∈ Set.Icc (-T) T, ‖z_a t‖ ≤ C)
    (hR_cont : ContinuousOn R (Set.Icc (-T) T))
    (hR_norm : ∀ t ∈ Set.Icc (-T) T, ‖R t‖ ≤ ρ₂)
    (hP : ∀ w ∈ Metric.closedBall (0 : E) (2 * C),
      HasFDerivWithinAt P (P' w) (Metric.closedBall (0 : E) (2 * C)) w ∧
        ‖P' w‖ ≤ 3 * ρ₁ * ‖w‖ ^ 2)
    (hboot : Real.exp (12 * ρ₁ * C ^ 2 * T) * ‖z 0 - z_a 0‖ +
      (ρ₂ / (12 * ρ₁ * C ^ 2)) * (Real.exp (12 * ρ₁ * C ^ 2 * T) - 1) < C)
    {t : ℝ} (ht : t ∈ Set.Icc (-T) T) :
    ‖z t - z_a t‖ ≤ Real.exp (12 * ρ₁ * C ^ 2 * |t|) * ‖z 0 - z_a 0‖ +
      (ρ₂ / (12 * ρ₁ * C ^ 2)) * (Real.exp (12 * ρ₁ * C ^ 2 * |t|) - 1) := by
  have hK : 12 * ρ₁ * C ^ 2 ≠ 0 := (by positivity : 0 < 12 * ρ₁ * C ^ 2).ne'
  have hboot' : gronwallBound ‖z 0 - z_a 0‖ (12 * ρ₁ * C ^ 2) ρ₂ T < C := by
    rw [gronwallBound_of_K_ne_0 hK]
    linarith
  have h := (duhamel_gronwall_approx hU hT hC hρ₁.le hρ₂ hz hza hza_norm hR_cont hR_norm
    hP hboot' t ht).1
  rw [gronwallBound_of_K_ne_0 hK] at h
  linarith

end Papers.arxiv_0802_2211
