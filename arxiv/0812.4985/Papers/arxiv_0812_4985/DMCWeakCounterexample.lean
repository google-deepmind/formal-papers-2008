module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Chung, S. Sridharan, S. Vishwanath, C.
   S. Hwang, "On the Capacity of Partially Cognitive Radios", arXiv:0812.4985 (v1),
   https://arxiv.org/abs/0812.4985. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0812_4985.DMCMarkov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexample to Theorem 1 under the Literal Eq. (2) Markov Direction

In `ISIT_ver.tex:100-104`, Eq. (2) (cited as "(3)" at `ISIT_ver.tex:151`, whereas compiled Eq. (3)
is Lemma 1) defines discrete memoryless weak interference as
$X_2 \mid X_1 \Rightarrow Y_1 \mid X_1 \Rightarrow Y_2 \mid X_1$ (and lines 151 and 190 similarly
swap $Y_1$ and $Y_2$), the reversed Markov direction compared to the Gaussian weak-interference
condition $|b| < 1$. This module formalizes the literal Eq. (2) condition
`IsWeakInterferenceChannelLiteral` and constructs a concrete binary XOR + $\mathrm{BEC}(1/4)$
channel `xorBecChannel` refuting `dmcCapacityRegion W μ ⊆ dmcOuterBoundRegion W μ` under the
literal direction.

All proofs use standard Lean axioms only.

## Main declarations

- `IsWeakInterferenceChannelLiteral`, `isWeakInterferenceChannelLiteral_def`,
  `isWeakInterferenceChannelLiteral_iff`,
  `IsWeakInterferenceChannelLiteral.isWeakInterferenceDMC`;
- `boolToFin3`, `xorBecChannel`, `xorBecChannel_def`, `xorBecChannel_toReal`,
  `isWeakInterferenceChannelLiteral_xorBecChannel`;
- `dmcSumRateInfo_xorBecChannel_le`, `dmcR2Info_xorBecChannel_eq`,
  `xorBecChannel_outerBound_ineq`, `rate_not_mem_dmcOuterBoundRegion_xorBecChannel`;
- `isAchievableDMCRate_xorBecChannel`, `theorem1_literal_weak_interference_counterexample`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_0812_4985

universe u

private lemma aem {Ω α : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [MeasurableSpace α] {f : Ω → α} {P : Measure Ω} : AEMeasurable f P :=
  Measurable.of_discrete.aemeasurable

/-! ### 1. Literal Eq. (2) Weak-Interference Condition (`ISIT_ver.tex:100-104`) -/

section LiteralCondition

/-- Literal Eq. (2) single-letter factorization
$p(y_1, y_2 \mid x_1, x_2) = w_1(x_1, x_2, y_1)\, d_2(x_1, y_1, y_2)$, inducing the reversed
Markov chain $X_2 \mid X_1 \Rightarrow Y_1 \mid X_1 \Rightarrow Y_2 \mid X_1$. -/
def IsWeakInterferenceChannelLiteral {X₁ X₂ Y₁ Y₂ : Type*}
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) : Prop :=
  ∃ (w₁ : X₁ → X₂ → Y₁ → ℝ) (d₂ : X₁ → Y₁ → Y₂ → ℝ),
    ∀ x₁ x₂ y₁ y₂, (W (x₁, x₂) (y₁, y₂)).toReal = w₁ x₁ x₂ y₁ * d₂ x₁ y₁ y₂

theorem isWeakInterferenceChannelLiteral_def {X₁ X₂ Y₁ Y₂ : Type*}
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) :
    IsWeakInterferenceChannelLiteral W =
      (∃ (w₁ : X₁ → X₂ → Y₁ → ℝ) (d₂ : X₁ → Y₁ → Y₂ → ℝ),
        ∀ x₁ x₂ y₁ y₂, (W (x₁, x₂) (y₁, y₂)).toReal = w₁ x₁ x₂ y₁ * d₂ x₁ y₁ y₂) := by rfl

@[simp, grind =]
theorem isWeakInterferenceChannelLiteral_iff {X₁ X₂ Y₁ Y₂ : Type*}
    {W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)} :
    IsWeakInterferenceChannelLiteral W ↔
      ∃ (w₁ : X₁ → X₂ → Y₁ → ℝ) (d₂ : X₁ → Y₁ → Y₂ → ℝ),
        ∀ x₁ x₂ y₁ y₂, (W (x₁, x₂) (y₁, y₂)).toReal = w₁ x₁ x₂ y₁ * d₂ x₁ y₁ y₂ := by rfl

private abbrev equivSingleLetterLiteralSplit {Y₁ Y₂ : Type*} {M₀ M₁ M₂ n : ℕ} (i : Fin n) :
    ((Fin M₀ × Fin M₁ × Fin M₂) × ({j : Fin n // j ≠ i} → Y₁ × Y₂) × Y₁) × Y₂ × Unit ≃
      (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂) where
  toFun z :=
    (z.1.1, (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂)).symm ((z.1.2.2, z.2.1), z.1.2.1))
  invFun ω :=
    ((ω.1, (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂) ω.2).2,
      (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂) ω.2).1.1),
      (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂) ω.2).1.2, ())
  left_inv z := by ext1 <;> [ext1 <;> [rfl; (ext1 <;> simp)]; ext1 <;> [simp; rfl]]
  right_inv ω := by
    ext1 <;> [rfl; exact (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂)).symm_apply_apply ω.2]

private lemma prod_piSplitAt_toReal {X₁ X₂ Y₁ Y₂ : Type*} {n : ℕ}
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) (i : Fin n)
    (yi : Y₁ × Y₂) (yrest : {j : Fin n // j ≠ i} → Y₁ × Y₂) :
    (∏ k : Fin n, (W (x₁ k, x₂ k)
        ((Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂)).symm (yi, yrest) k)).toReal) =
      (W (x₁ i, x₂ i) yi).toReal *
        ∏ j : {j : Fin n // j ≠ i}, (W (x₁ j.1, x₂ j.1) (yrest j)).toReal := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    show (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂)).symm (yi, yrest) i = yi by simp]
  congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {j : Fin n // j ≠ i} :=
    ⟨fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩,
      fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  simpa [esub] using congrArg (fun z ↦ (W (x₁ j.1, x₂ j.1) z).toReal)
    (show (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂)).symm (yi, yrest) j.1 = yrest j by
      simp [j.2])

/-- Any channel satisfying `IsWeakInterferenceChannelLiteral` induces the literal conditional
Markov chain $X_2 \mid X_1 \Rightarrow Y_1 \mid X_1 \Rightarrow Y_2 \mid X_1$
(`IsWeakInterferenceDMC`) at every symbol $i \in \mathrm{Fin}\,n$ under every code $C$. -/
theorem IsWeakInterferenceChannelLiteral.isWeakInterferenceDMC
    {X₁ X₂ Y₁ Y₂ : Type u} [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {M₀ M₁ M₂ n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂]
    {W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)} (hW : IsWeakInterferenceChannelLiteral W)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n) :
    IsWeakInterferenceDMC (txX₁ C i) (txX₂ C i) (rxY₁ i) (rxY₂ i) (codeMeasure W C) := by
  obtain ⟨w₁, d₂, hfac⟩ := hW; rw [isWeakInterferenceDMC_iff]
  refine condMutualInfoRVReal_eq_zero_of_equiv_factor (equivSingleLetterLiteralSplit i)
    (fun w a ↦ a.2.2 = w.1 ∧ C.enc₁ (a.1.1, a.1.2.1) i = w.2) (fun _ _ ↦ True)
    (fun _ a ↦ C.enc₂ (a.1.1, a.1.2.2) i) (fun _ b ↦ b)
    (fun w a ↦ ((M₀ : ℝ) * (M₁ : ℝ) * (M₂ : ℝ))⁻¹ * w₁ w.2 (C.enc₂ (a.1.1, a.1.2.2) i) w.1 *
      ∏ j : {j : Fin n // j ≠ i},
        (W (C.enc₁ (a.1.1, a.1.2.1) j.1, C.enc₂ (a.1.1, a.1.2.2) j.1) (a.2.1 j)).toReal)
    (fun w b ↦ d₂ w.2 w.1 b) (fun w a b c ↦ by simp [rxY₁_def, txX₁_def, Prod.ext_iff])
    (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ by simp [rxY₂_def])
    (fun w a b ⟨hy₁, hx₁⟩ _ ↦ ?_)
  rw [Fintype.sum_unique, codeMeasure_real_singleton]; simp only [Equiv.coe_fn_mk]
  rw [prod_piSplitAt_toReal, hx₁, hy₁, hfac]; ring

end LiteralCondition

/-! ### 2. Concrete Binary XOR + $\mathrm{BEC}(1/4)$ Interference Channel -/

section XorBecChannel

/-- Embedding of `Bool` into `Fin 3` (`false ↦ 0`, `true ↦ 1`, with `2` denoting erasure). -/
def boolToFin3 (b : Bool) : Fin 3 := if b then 1 else 0

theorem boolToFin3_def (b : Bool) : boolToFin3 b = if b then 1 else 0 := by rfl
@[simp, grind =] theorem boolToFin3_false : boolToFin3 false = 0 := by rfl
@[simp, grind =] theorem boolToFin3_true : boolToFin3 true = 1 := by rfl

/-- Concrete binary XOR + $\mathrm{BEC}(1/4)$ discrete memoryless interference channel:
Receiver 1 observes $Y_1 = X_1 \oplus X_2$ deterministically, while Receiver 2 observes
$Y_2 = \mathrm{boolToFin3}(X_2) \in \{0, 1\}$ with probability $3/4$ and an erasure $2$ with
probability $1/4$. -/
def xorBecChannel : DiscreteChannel (Bool × Bool) (Bool × Fin 3) :=
  fun x ↦ (PMF.pure (xor x.1 x.2, boolToFin3 x.2)).mix
    (show (3 / 4 : ℝ≥0) + (1 / 4 : ℝ≥0) = 1 by norm_num)
    (PMF.pure (xor x.1 x.2, (2 : Fin 3)))

theorem xorBecChannel_def :
    xorBecChannel = fun x ↦ (PMF.pure (xor x.1 x.2, boolToFin3 x.2)).mix
      (show (3 / 4 : ℝ≥0) + (1 / 4 : ℝ≥0) = 1 by norm_num)
      (PMF.pure (xor x.1 x.2, (2 : Fin 3))) := by rfl

@[simp, grind =]
theorem xorBecChannel_toReal (x₁ x₂ y₁ : Bool) (y₂ : Fin 3) :
    (xorBecChannel (x₁, x₂) (y₁, y₂)).toReal =
      if y₁ = xor x₁ x₂ then
        (if y₂ = boolToFin3 x₂ then (3 / 4 : ℝ) else if y₂ = 2 then 1 / 4 else 0)
      else 0 := by
  have hmix : xorBecChannel (x₁, x₂) (y₁, y₂) =
      ((3 / 4 : ℝ≥0) : ℝ≥0∞) * PMF.pure (xor x₁ x₂, boolToFin3 x₂) (y₁, y₂) +
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) * PMF.pure (xor x₁ x₂, (2 : Fin 3)) (y₁, y₂) := by
    rw [xorBecChannel_def]; exact PMF.mix_apply _ _ _ _
  rw [hmix, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    PMF.pure_apply, PMF.pure_apply]
  cases x₁ <;> cases x₂ <;> cases y₁ <;> fin_cases y₂ <;> simp

/-- `xorBecChannel` satisfies the literal Eq. (2) weak-interference factorization. -/
theorem isWeakInterferenceChannelLiteral_xorBecChannel :
    IsWeakInterferenceChannelLiteral xorBecChannel := by
  refine ⟨fun x₁ x₂ y₁ ↦ if y₁ = xor x₁ x₂ then 1 else 0,
    fun x₁ y₁ y₂ ↦
      if y₂ = boolToFin3 (xor x₁ y₁) then (3 / 4 : ℝ) else if y₂ = 2 then 1 / 4 else 0,
    fun x₁ x₂ y₁ y₂ ↦ ?_⟩
  rw [xorBecChannel_toReal]; cases x₁ <;> cases x₂ <;> cases y₁ <;> fin_cases y₂ <;> simp

end XorBecChannel

/-! ### 3. Single-Letter Outer Bound Inequality for `xorBecChannel` -/

section OuterBoundInequality

private lemma sum_measureReal_fiber {Ω α : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype α] {P : Measure Ω} [IsFiniteMeasure P]
    (g : Ω → α) (p : Ω → Prop) :
    (∑ a : α, P.real {ω | g ω = a ∧ p ω}) = P.real {ω | p ω} := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  simp_rw [measureReal_eq_sum_if]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Finset.sum_eq_single (g ω)] <;> [simp; (intro a _ ha; simp [ha.symm]); simp]

private lemma map_pair_real_singleton {Ω α β : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] {P : Measure Ω}
    (f : Ω → α) (g : Ω → β) (a : α) (b : β) :
    (P.map fun ω ↦ (f ω, g ω)).real {(a, b)} = P.real {ω | f ω = a ∧ g ω = b} := by
  rw [Measure.real, Measure.real,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  congr 2; ext ω; simp [Prod.ext_iff]

private lemma map_pair_snd_real_singleton {Ω α β : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] {P : Measure Ω}
    (f : Ω → α) (g : Ω → β) (b : β) :
    (P.map fun ω ↦ (f ω, g ω)).snd.real {b} = P.real {ω | g ω = b} := by
  rw [Measure.real, Measure.real, Measure.snd_apply (measurableSet_singleton _),
    Measure.map_apply Measurable.of_discrete (measurable_snd (measurableSet_singleton _))]
  congr 2

private lemma aux_joint_law {Ω αU αV : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype αU] [MeasurableSpace αU] [MeasurableSingletonClass αU]
    [Fintype αV] [MeasurableSpace αV] [MeasurableSingletonClass αV]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → αU} {V : Ω → αV} {x₁ x₂ y₁ : Ω → Bool} {y₂ : Ω → Fin 3}
    (haux : IsDMCOuterAuxiliary xorBecChannel P U V x₁ x₂ y₁ y₂)
    (u : αU) (a₁ a₂ b₁ : Bool) (b₂ : Fin 3) :
    P.real {ω | U ω = u ∧ x₁ ω = a₁ ∧ x₂ ω = a₂ ∧ y₁ ω = b₁ ∧ y₂ ω = b₂} =
      P.real {ω | U ω = u ∧ x₁ ω = a₁ ∧ x₂ ω = a₂} *
        (xorBecChannel (a₁, a₂) (b₁, b₂)).toReal := by
  have hmk := (condMutualInfoRVReal_eq_zero_iff (P := P) aem aem aem).1 haux.2.2.1
  have h1 : (∑ v : αV, P.real {ω | V ω = v ∧ U ω = u ∧ x₁ ω = a₁ ∧ x₂ ω = a₂ ∧
      y₁ ω = b₁ ∧ y₂ ω = b₂} * P.real {ω | x₁ ω = a₁ ∧ x₂ ω = a₂}) =
    (∑ v : αV, P.real {ω | V ω = v ∧ U ω = u ∧ x₁ ω = a₁ ∧ x₂ ω = a₂} *
      P.real {ω | x₁ ω = a₁ ∧ x₂ ω = a₂ ∧ y₁ ω = b₁ ∧ y₂ ω = b₂}) :=
    Finset.sum_congr rfl fun v _ ↦ by
      convert hmk (u, v) (b₁, b₂) (a₁, a₂) using 2 <;> congr 1 <;> ext ω <;> simp <;> tauto
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_measureReal_fiber, sum_measureReal_fiber,
    haux.2.2.2.2 a₁ a₂ b₁ b₂] at h1
  by_cases h0 : P.real {ω | x₁ ω = a₁ ∧ x₂ ω = a₂} = 0
  · have hsub1 : {ω | U ω = u ∧ x₁ ω = a₁ ∧ x₂ ω = a₂ ∧ y₁ ω = b₁ ∧ y₂ ω = b₂} ⊆
        {ω | x₁ ω = a₁ ∧ x₂ ω = a₂} := fun _ h ↦ ⟨h.2.1, h.2.2.1⟩
    have hsub2 : {ω | U ω = u ∧ x₁ ω = a₁ ∧ x₂ ω = a₂} ⊆
        {ω | x₁ ω = a₁ ∧ x₂ ω = a₂} := fun _ h ↦ ⟨h.2.1, h.2.2⟩
    rw [le_antisymm ((measureReal_mono hsub1 (measure_ne_top P _)).trans_eq h0) measureReal_nonneg,
      le_antisymm ((measureReal_mono hsub2 (measure_ne_top P _)).trans_eq h0) measureReal_nonneg,
      zero_mul]
  · apply mul_right_cancel₀ h0; linarith

private lemma condEntropyRVReal_y₁_eq_x₂ {Ω αU αV : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype αU] [MeasurableSpace αU] [MeasurableSingletonClass αU]
    [Fintype αV] [MeasurableSpace αV] [MeasurableSingletonClass αV]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → αU} {V : Ω → αV} {x₁ x₂ y₁ : Ω → Bool} {y₂ : Ω → Fin 3}
    (haux : IsDMCOuterAuxiliary xorBecChannel P U V x₁ x₂ y₁ y₂) :
    condEntropyRVReal y₁ (fun ω ↦ (U ω, x₁ ω)) P =
      condEntropyRVReal x₂ (fun ω ↦ (U ω, x₁ ω)) P := by
  have hprob : ∀ (u : αU) (a₁ b₁ : Bool),
      P.real {ω | y₁ ω = b₁ ∧ (U ω, x₁ ω) = (u, a₁)} =
        P.real {ω | x₂ ω = xor a₁ b₁ ∧ (U ω, x₁ ω) = (u, a₁)} := fun u a₁ b₁ ↦ by
    rw [← sum_measureReal_fiber (P := P) x₂ (fun ω ↦ y₁ ω = b₁ ∧ (U ω, x₁ ω) = (u, a₁))]
    have h2 : ∀ a₂ : Bool, P.real {ω | x₂ ω = a₂ ∧ y₁ ω = b₁ ∧ (U ω, x₁ ω) = (u, a₁)} =
        P.real {ω | U ω = u ∧ x₁ ω = a₁ ∧ x₂ ω = a₂} * (if b₁ = xor a₁ a₂ then 1 else 0) := by
      intro a₂
      rw [← sum_measureReal_fiber (P := P) y₂
        (fun ω ↦ x₂ ω = a₂ ∧ y₁ ω = b₁ ∧ (U ω, x₁ ω) = (u, a₁))]
      have hterm : ∀ b₂ : Fin 3,
          P.real {ω | y₂ ω = b₂ ∧ x₂ ω = a₂ ∧ y₁ ω = b₁ ∧ (U ω, x₁ ω) = (u, a₁)} =
            P.real {ω | U ω = u ∧ x₁ ω = a₁ ∧ x₂ ω = a₂} *
              (xorBecChannel (a₁, a₂) (b₁, b₂)).toReal := fun b₂ ↦ by
        rw [← aux_joint_law haux u a₁ a₂ b₁ b₂]; congr 1; ext ω; simp; tauto
      simp_rw [hterm, ← Finset.mul_sum]; congr 1
      rw [Fin.sum_univ_three]; cases a₁ <;> cases a₂ <;> cases b₁ <;> simp <;> norm_num
    simp_rw [h2, Fintype.sum_bool]
    cases a₁ <;> cases b₁ <;>
      · simp only [Bool.bne_true, Bool.bne_false, Bool.not_false, Bool.false_eq_true,
          Bool.true_eq_false, bne_self_eq_false, ↓reduceIte, mul_one, mul_zero, zero_add, add_zero]
        congr 1; ext ω; simp only [Set.mem_ofPred_eq, Prod.mk.injEq]; tauto
  rw [condEntropyRVReal_def, condEntropyRVReal_def, condEntropyReal_def, condEntropyReal_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp_rw [map_pair_real_singleton, map_pair_snd_real_singleton, hprob w.1 w.2]
  let e : Bool ≃ Bool :=
    ⟨xor w.2, xor w.2, fun b ↦ by cases w.2 <;> cases b <;> rfl,
      fun b ↦ by cases w.2 <;> cases b <;> rfl⟩
  exact e.sum_comp fun a₂ ↦ P.real {ω | x₂ ω = a₂ ∧ (U ω, x₁ ω) = w} *
    Real.log (P.real {ω | (U ω, x₁ ω) = w} / P.real {ω | x₂ ω = a₂ ∧ (U ω, x₁ ω) = w})

/-- Single-letter sum-rate upper bound on `xorBecChannel`:
$I(U, X_1; Y_1) \le \log 2 - H(X_2 \mid U, X_1)$. -/
theorem dmcSumRateInfo_xorBecChannel_le {Ω αU αV : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype αU] [MeasurableSpace αU] [MeasurableSingletonClass αU]
    [Fintype αV] [MeasurableSpace αV] [MeasurableSingletonClass αV]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → αU} {V : Ω → αV} {x₁ x₂ y₁ : Ω → Bool} {y₂ : Ω → Fin 3}
    (haux : IsDMCOuterAuxiliary xorBecChannel P U V x₁ x₂ y₁ y₂) :
    dmcSumRateInfo U x₁ y₁ P ≤ Real.log 2 - condEntropyRVReal x₂ (fun ω ↦ (U ω, x₁ ω)) P := by
  rw [dmcSumRateInfo_eq_sub aem aem aem, condEntropyRVReal_y₁_eq_x₂ haux]
  have hle : shannonEntropyRVReal y₁ P ≤ Real.log 2 := by
    simpa [shannonEntropyRVReal_def, Fintype.card_bool] using
      shannonEntropyReal_le_log_card (P.map y₁)
  linarith

/-- Exact single-letter $R_2$ mutual-information identity on `xorBecChannel`:
$I(X_2; Y_2 \mid U, X_1) = \frac{3}{4} H(X_2 \mid U, X_1)$. -/
theorem dmcR2Info_xorBecChannel_eq {Ω αU αV : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype αU] [MeasurableSpace αU] [MeasurableSingletonClass αU]
    [Fintype αV] [MeasurableSpace αV] [MeasurableSingletonClass αV]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → αU} {V : Ω → αV} {x₁ x₂ y₁ : Ω → Bool} {y₂ : Ω → Fin 3}
    (haux : IsDMCOuterAuxiliary xorBecChannel P U V x₁ x₂ y₁ y₂) :
    dmcR2Info U x₁ x₂ y₂ P = (3 / 4 : ℝ) * condEntropyRVReal x₂ (fun ω ↦ (U ω, x₁ ω)) P := by
  have hy2 : ∀ (u : αU) (a₁ a₂ : Bool) (b₂ : Fin 3),
      P.real {ω | x₂ ω = a₂ ∧ (y₂ ω, (U ω, x₁ ω)) = (b₂, (u, a₁))} =
        P.real {ω | x₂ ω = a₂ ∧ (U ω, x₁ ω) = (u, a₁)} *
          (if b₂ = boolToFin3 a₂ then (3 / 4 : ℝ) else if b₂ = 2 then 1 / 4 else 0) := by
    intro u a₁ a₂ b₂
    rw [← sum_measureReal_fiber (P := P) y₁
      (fun ω ↦ x₂ ω = a₂ ∧ (y₂ ω, (U ω, x₁ ω)) = (b₂, (u, a₁)))]
    have hterm : ∀ b₁ : Bool,
        P.real {ω | y₁ ω = b₁ ∧ x₂ ω = a₂ ∧ (y₂ ω, (U ω, x₁ ω)) = (b₂, (u, a₁))} =
          P.real {ω | x₂ ω = a₂ ∧ (U ω, x₁ ω) = (u, a₁)} *
            (xorBecChannel (a₁, a₂) (b₁, b₂)).toReal := fun b₁ ↦ by
      have h1 : {ω | y₁ ω = b₁ ∧ x₂ ω = a₂ ∧ (y₂ ω, (U ω, x₁ ω)) = (b₂, (u, a₁))} =
          {ω | U ω = u ∧ x₁ ω = a₁ ∧ x₂ ω = a₂ ∧ y₁ ω = b₁ ∧ y₂ ω = b₂} := by
        ext ω; simp; tauto
      have h2 : {ω | x₂ ω = a₂ ∧ (U ω, x₁ ω) = (u, a₁)} =
          {ω | U ω = u ∧ x₁ ω = a₁ ∧ x₂ ω = a₂} := by ext ω; simp; tauto
      rw [h1, h2, aux_joint_law haux u a₁ a₂ b₁ b₂]
    simp_rw [hterm, ← Finset.mul_sum]; congr 1
    rw [Fintype.sum_bool]; cases a₁ <;> cases a₂ <;> fin_cases b₂ <;> simp
  have hmarg_b : ∀ (u : αU) (a₁ b : Bool),
      P.real {ω | (y₂ ω, (U ω, x₁ ω)) = (boolToFin3 b, (u, a₁))} =
        (3 / 4 : ℝ) * P.real {ω | x₂ ω = b ∧ (U ω, x₁ ω) = (u, a₁)} := fun u a₁ b ↦ by
    rw [← sum_measureReal_fiber (P := P) x₂
      (fun ω ↦ (y₂ ω, (U ω, x₁ ω)) = (boolToFin3 b, (u, a₁)))]
    simp_rw [hy2 u a₁ _ (boolToFin3 b), Fintype.sum_bool]; cases b <;> simp [mul_comm]
  have hmarg_2 : ∀ (u : αU) (a₁ : Bool),
      P.real {ω | (y₂ ω, (U ω, x₁ ω)) = ((2 : Fin 3), (u, a₁))} =
        (1 / 4 : ℝ) * P.real {ω | (U ω, x₁ ω) = (u, a₁)} := fun u a₁ ↦ by
    rw [← sum_measureReal_fiber (P := P) x₂
      (fun ω ↦ (y₂ ω, (U ω, x₁ ω)) = ((2 : Fin 3), (u, a₁)))]
    simp_rw [hy2 u a₁ _ (2 : Fin 3), show ∀ a₂ : Bool, ((2 : Fin 3) = boolToFin3 a₂) = False by
      intro a₂; cases a₂ <;> simp, ite_false, ite_true, ← Finset.sum_mul, sum_measureReal_fiber]
    ring
  have hterm_b : ∀ (b : Bool), (∑ w : αU × Bool, ∑ a₂ : Bool,
      (P.map fun ω ↦ (x₂ ω, (y₂ ω, (U ω, x₁ ω)))).real {(a₂, (boolToFin3 b, w))} *
      Real.log ((P.map fun ω ↦ (x₂ ω, (y₂ ω, (U ω, x₁ ω)))).snd.real {(boolToFin3 b, w)} /
        (P.map fun ω ↦ (x₂ ω, (y₂ ω, (U ω, x₁ ω)))).real {(a₂, (boolToFin3 b, w))})) = 0 := by
    intro b; refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun a₂ _ ↦ ?_
    rw [map_pair_real_singleton, map_pair_snd_real_singleton, hy2 w.1 w.2 a₂ (boolToFin3 b),
      hmarg_b w.1 w.2 b]
    by_cases hab : b = a₂
    · subst hab; simp only [ite_true, mul_comm (P.real _) (3 / 4 : ℝ)]
      by_cases hp : P.real {ω | x₂ ω = b ∧ (U ω, x₁ ω) = (w.1, w.2)} = 0
      · simp [hp]
      · rw [div_self (mul_ne_zero (by norm_num) hp), Real.log_one, mul_zero]
    · simp [show boolToFin3 b ≠ boolToFin3 a₂ by cases b <;> cases a₂ <;> simp at hab ⊢,
        show boolToFin3 b ≠ (2 : Fin 3) by cases b <;> decide]
  have hce : condEntropyRVReal x₂ (fun ω ↦ (y₂ ω, (U ω, x₁ ω))) P =
      (1 / 4 : ℝ) * condEntropyRVReal x₂ (fun ω ↦ (U ω, x₁ ω)) P := by
    rw [condEntropyRVReal_def, condEntropyRVReal_def, condEntropyReal_def, condEntropyReal_def,
      Fintype.sum_prod_type, Fin.sum_univ_three]
    have h0 := hterm_b false; have h1 := hterm_b true
    simp only [boolToFin3_false, boolToFin3_true] at h0 h1
    rw [h0, h1, zero_add, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [map_pair_real_singleton, map_pair_snd_real_singleton, map_pair_real_singleton,
      map_pair_snd_real_singleton, hy2 w.1 w.2 a₂ 2, hmarg_2 w.1 w.2]
    simp only [show (2 : Fin 3) ≠ boolToFin3 a₂ by cases a₂ <;> decide, ite_false, ite_true]
    rw [mul_comm (P.real _) (1 / 4 : ℝ), mul_div_mul_left _ _ (by norm_num)]; ring
  rw [dmcR2Info_def, condMutualInfoRVReal_eq_cond_sub aem aem aem, hce]; ring

/-- Every rate triple in `dmcOuterBoundRegion xorBecChannel μ` satisfies
$(R_0 + R_1) + \frac{4}{3} R_2 \le \log 2$. -/
theorem xorBecChannel_outerBound_ineq (μ : ℝ) {R : ℝ × ℝ × ℝ}
    (hR : R ∈ dmcOuterBoundRegion xorBecChannel μ) :
    (R.1 + R.2.1) + (4 / 3 : ℝ) * R.2.2 ≤ Real.log 2 := by
  let H : Set (ℝ × ℝ × ℝ) := {r | (r.1 + r.2.1) + (4 / 3 : ℝ) * r.2.2 ≤ Real.log 2}
  have hsub : dmcOuterBoundBaseUnion xorBecChannel ⊆ H := by
    rintro r ⟨Ω, αU, αV, _, _, _, _, _, _, _, _, _, P, _, U, V, x₁, x₂, y₁, y₂, haux, hr⟩
    have hsum := dmcSumRateInfo_xorBecChannel_le haux
    have hr2 := dmcR2Info_xorBecChannel_eq haux
    simp only [mem_dmcOuterBoundRateSlice_iff] at hr
    dsimp [H]; linarith [hr.2.1, hr.2.2]
  have hconv : Convex ℝ H := by
    rintro ⟨r₀, r₁, r₂⟩ hr ⟨s₀, s₁, s₂⟩ hs a b ha hb hab
    simp only [H, Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hr hs ⊢
    calc (a * r₀ + b * s₀) + (a * r₁ + b * s₁) + (4 / 3 : ℝ) * (a * r₂ + b * s₂)
        = a * (r₀ + r₁ + (4 / 3 : ℝ) * r₂) + b * (s₀ + s₁ + (4 / 3 : ℝ) * s₂) := by ring
      _ ≤ a * Real.log 2 + b * Real.log 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hr ha) (mul_le_mul_of_nonneg_left hs hb)
      _ = (a + b) * Real.log 2 := by ring
      _ = Real.log 2 := by rw [hab, one_mul]
  have hclosed : IsClosed H :=
    isClosed_le (by fun_prop : Continuous fun r : ℝ × ℝ × ℝ ↦ (r.1 + r.2.1) + (4 / 3 : ℝ) * r.2.2)
      continuous_const
  exact closure_minimal (convexHull_min hsub hconv) hclosed hR.1

/-- The rate triple $(0, \frac{1}{2}\log 2, \frac{1}{2}\log 2)$ lies outside
`dmcOuterBoundRegion xorBecChannel μ` for every $\mu \in \mathbb{R}$. -/
theorem rate_not_mem_dmcOuterBoundRegion_xorBecChannel (μ : ℝ) :
    (0, 2⁻¹ * Real.log 2, 2⁻¹ * Real.log 2) ∉ dmcOuterBoundRegion xorBecChannel μ := by
  intro hmem
  have hineq := xorBecChannel_outerBound_ineq μ hmem
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  linarith

end OuterBoundInequality

/-! ### 4. Linear Coding Achievability on `xorBecChannel` and Main Counterexample -/

section AchievabilityAndCounterexample

private def zmod2EquivBool : ZMod 2 ≃ Bool where
  toFun x := decide (x = 1)
  invFun b := if b then 1 else 0
  left_inv x := by fin_cases x <;> rfl
  right_inv b := by cases b <;> rfl

private lemma zmod2EquivBool_add (a b : ZMod 2) :
    zmod2EquivBool (a + b) = xor (zmod2EquivBool a) (zmod2EquivBool b) := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma boolToFin3_injective : Function.Injective boolToFin3 := fun a b h ↦ by
  cases a <;> cases b <;> simp at h ⊢

private lemma sum_dotProduct_eq_zero {m : ℕ} {d : Fin m → ZMod 2} (hd : d ≠ 0) :
    (∑ r : Fin m → ZMod 2, if dotProduct r d = 0 then (1 : ℝ) else 0) = (2 ^ m : ℝ) / 2 := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, d j₀ ≠ 0 := by by_contra h; push Not at h; exact hd (funext h)
  have hd1 : d j₀ = 1 := by generalize d j₀ = v at hj₀ ⊢; fin_cases v <;> [contradiction; rfl]
  have hflip_inv : ∀ r : Fin m → ZMod 2,
      Function.update (Function.update r j₀ (r j₀ + 1)) j₀
        (Function.update r j₀ (r j₀ + 1) j₀ + 1) = r := fun r ↦ funext fun j ↦ by
    by_cases hj : j = j₀
    · subst hj; simp only [Function.update_self]; ring_nf; simp [show (2 : ZMod 2) = 0 from rfl]
    · simp [hj]
  let flip : (Fin m → ZMod 2) ≃ (Fin m → ZMod 2) :=
    ⟨fun r ↦ Function.update r j₀ (r j₀ + 1), fun r ↦ Function.update r j₀ (r j₀ + 1),
      hflip_inv, hflip_inv⟩
  have hdot : ∀ r : Fin m → ZMod 2, dotProduct (flip r) d = dotProduct r d + 1 := fun r ↦ by
    have hrest : ∑ j ∈ Finset.univ.erase j₀, flip r j * d j =
        ∑ j ∈ Finset.univ.erase j₀, r j * d j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [flip, (Finset.mem_erase.mp hj).1]
    rw [dotProduct, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hrest]
    simp only [flip, Equiv.coe_fn_mk, Function.update_self, hd1, mul_one]; ring
  have h2sum : 2 * (∑ r : Fin m → ZMod 2, if dotProduct r d = 0 then (1 : ℝ) else 0) =
      (2 ^ m : ℝ) := by
    rw [two_mul]
    conv_rhs => rw [show (2 ^ m : ℝ) = ∑ _r : Fin m → ZMod 2, (1 : ℝ) by
      simp [Fintype.card_pi, ZMod.card]]
    nth_rw 2 [← flip.sum_comp]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hdot r]; generalize dotProduct r d = v
    have hv : v = 0 ∨ v = 1 := by revert v; decide
    rcases hv with rfl | rfl
    · simp only [ite_true, zero_add, show (1 : ZMod 2) ≠ 0 by decide, ite_false]; norm_num
    · simp only [show (1 : ZMod 2) ≠ 0 by decide, show (1 : ZMod 2) + 1 = 0 by decide,
        ite_false, ite_true]; norm_num
  linarith

private abbrev badErasure {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin m) (ZMod 2))
    (e : Fin (2 * m) → Bool) : Prop :=
  ∃ d : Fin m → ZMod 2, d ≠ 0 ∧ ∀ i, e i = false → (A.mulVec d) i = 0

private def badProb {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin m) (ZMod 2)) : ℝ :=
  ∑ e : Fin (2 * m) → Bool,
    (∏ i : Fin (2 * m), if e i then (1 / 4 : ℝ) else 3 / 4) *
      (if badErasure A e then 1 else 0)

private lemma indicator_exists_le_sum {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] {q : Prop} [Decidable q] (hq : q → ∃ d ∈ s, P d) :
    (if q then (1 : ℝ) else 0) ≤ ∑ d ∈ s, if P d then (1 : ℝ) else 0 := by
  by_cases h : q
  · obtain ⟨d₀, hd₀, hp⟩ := hq h
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
    calc (1 : ℝ) = if P d₀ then 1 else 0 := (ite_eq_left_iff.mpr fun hc ↦ (hc hp).elim).symm
      _ ≤ _ := Finset.single_le_sum (f := fun d ↦ if P d then (1 : ℝ) else 0)
          (fun _ _ ↦ by split_ifs <;> norm_num) hd₀
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
    exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

private lemma exists_good_matrix {m : ℕ} (hm : (1 / 2 : ℝ) ^ m + (25 / 32 : ℝ) ^ m < 1) :
    ∃ A : Matrix (Fin (2 * m)) (Fin m) (ZMod 2),
      Function.Injective A.mulVec ∧ badProb A ≤ (1 / 2 : ℝ) ^ m + (25 / 32 : ℝ) ^ m := by
  classical
  let nz : Finset (Fin m → ZMod 2) := Finset.univ.filter (· ≠ 0)
  let nonInj : Matrix (Fin (2 * m)) (Fin m) (ZMod 2) → ℝ :=
    fun A ↦ if ∃ d ∈ nz, A.mulVec d = 0 then 1 else 0
  let N : ℝ := ((2 ^ m : ℝ)) ^ (2 * m)
  have hcardM : (Fintype.card (Matrix (Fin (2 * m)) (Fin m) (ZMod 2)) : ℝ) = N := by
    change (Fintype.card (Fin (2 * m) → Fin m → ZMod 2) : ℝ) = _
    simp [N, Fintype.card_pi, ZMod.card]
  have hcard_nz : (nz.card : ℝ) ≤ (2 ^ m : ℝ) := by
    exact_mod_cast (Finset.card_le_univ nz).trans_eq (by simp [Fintype.card_pi, ZMod.card])
  have hsum_bad_d : ∀ d ∈ nz,
      (∑ A : Matrix (Fin (2 * m)) (Fin m) (ZMod 2), ∑ e : Fin (2 * m) → Bool,
        (∏ i : Fin (2 * m), if e i then (1 / 4 : ℝ) else 3 / 4) *
          (if ∀ i, e i = false → (A.mulVec d) i = 0 then 1 else 0)) =
        (5 / 8 : ℝ) ^ (2 * m) * N := by
    intro d hd; have hdnz : d ≠ 0 := (Finset.mem_filter.mp hd).2
    have hinner : ∀ A : Matrix (Fin (2 * m)) (Fin m) (ZMod 2),
        (∑ e : Fin (2 * m) → Bool, (∏ i : Fin (2 * m), if e i then (1 / 4 : ℝ) else 3 / 4) *
          (if ∀ i, e i = false → (A.mulVec d) i = 0 then 1 else 0)) =
          ∏ i : Fin (2 * m), ((1 / 4 : ℝ) + if dotProduct (A i) d = 0 then 3 / 4 else 0) := by
      intro A
      have hprod : ∀ e : Fin (2 * m) → Bool,
          (∏ i : Fin (2 * m), if e i then (1 / 4 : ℝ) else 3 / 4) *
            (if ∀ i, e i = false → (A.mulVec d) i = 0 then 1 else 0) =
            ∏ i : Fin (2 * m),
              if e i then (1 / 4 : ℝ) else if dotProduct (A i) d = 0 then 3 / 4 else 0 := by
        intro e; by_cases hall : ∀ i, e i = false → (A.mulVec d) i = 0
        · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hall).elim, mul_one]
          exact Finset.prod_congr rfl fun i _ ↦ by
            cases hei : e i <;> [simp [show dotProduct (A i) d = 0 from hall i hei]; simp]
        · rw [ite_eq_right_iff.mpr fun hc ↦ (hall hc).elim, mul_zero]; push Not at hall
          obtain ⟨i₀, hi₀, hne₀⟩ := hall; symm
          exact Finset.prod_eq_zero (Finset.mem_univ i₀)
            (by simp [hi₀, show dotProduct (A i₀) d ≠ 0 from hne₀])
      simp_rw [hprod]
      rw [← Fintype.prod_sum
        (fun i b ↦ if b = true then (1 / 4 : ℝ) else if dotProduct (A i) d = 0 then 3 / 4 else 0)]
      exact Finset.prod_congr rfl fun _ _ ↦ by rw [Fintype.sum_bool]; simp
    simp_rw [hinner]
    change (∑ A : Fin (2 * m) → (Fin m → ZMod 2),
      ∏ i : Fin (2 * m), ((1 / 4 : ℝ) + if dotProduct (A i) d = 0 then 3 / 4 else 0)) = _
    rw [← Fintype.prod_sum
      (fun (_ : Fin (2 * m)) (r : Fin m → ZMod 2) ↦
        (1 / 4 : ℝ) + if dotProduct r d = 0 then 3 / 4 else 0)]
    have hrow : (∑ r : Fin m → ZMod 2,
        ((1 / 4 : ℝ) + if dotProduct r d = 0 then 3 / 4 else 0)) = (5 / 8 : ℝ) * (2 ^ m : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        show (Fintype.card (Fin m → ZMod 2) : ℝ) = 2 ^ m by simp [Fintype.card_pi, ZMod.card],
        show (∑ r : Fin m → ZMod 2, if dotProduct r d = 0 then (3 / 4 : ℝ) else 0) =
          (3 / 4 : ℝ) * ∑ r : Fin m → ZMod 2, if dotProduct r d = 0 then (1 : ℝ) else 0 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
        sum_dotProduct_eq_zero hdnz]; ring
    simp_rw [hrow, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, N]
  have hsum_noninj_d : ∀ d ∈ nz,
      (∑ A : Matrix (Fin (2 * m)) (Fin m) (ZMod 2),
        if A.mulVec d = 0 then (1 : ℝ) else 0) = (1 / 2 : ℝ) ^ (2 * m) * N := by
    intro d hd; have hdnz : d ≠ 0 := (Finset.mem_filter.mp hd).2
    have hprod : ∀ A : Matrix (Fin (2 * m)) (Fin m) (ZMod 2),
        (if A.mulVec d = 0 then (1 : ℝ) else 0) =
          ∏ i : Fin (2 * m), if dotProduct (A i) d = 0 then (1 : ℝ) else 0 := by
      intro A; by_cases h0 : A.mulVec d = 0
      · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h0).elim]; symm
        exact Finset.prod_eq_one fun i _ ↦ by simp [show dotProduct (A i) d = 0 from congrFun h0 i]
      · rw [ite_eq_right_iff.mpr fun hc ↦ (h0 hc).elim]
        obtain ⟨i₀, hi₀⟩ : ∃ i, dotProduct (A i) d ≠ 0 := by
          by_contra hall; push Not at hall; exact h0 (funext hall)
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
    simp_rw [hprod]
    change (∑ A : Fin (2 * m) → (Fin m → ZMod 2),
      ∏ i : Fin (2 * m), if dotProduct (A i) d = 0 then (1 : ℝ) else 0) = _
    rw [← Fintype.prod_sum
      (fun (_ : Fin (2 * m)) (r : Fin m → ZMod 2) ↦ if dotProduct r d = 0 then (1 : ℝ) else 0)]
    simp_rw [sum_dotProduct_eq_zero hdnz]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_eq_mul_inv, mul_pow, mul_comm]
    simp [N]
  have htot_bad : (∑ A : Matrix (Fin (2 * m)) (Fin m) (ZMod 2), badProb A) ≤
      (25 / 32 : ℝ) ^ m * N := by
    have hle : ∀ A, badProb A ≤ ∑ d ∈ nz, ∑ e : Fin (2 * m) → Bool,
        (∏ i : Fin (2 * m), if e i then (1 / 4 : ℝ) else 3 / 4) *
          (if ∀ i, e i = false → (A.mulVec d) i = 0 then 1 else 0) := fun A ↦ by
      rw [badProb, Finset.sum_comm]; refine Finset.sum_le_sum fun e _ ↦ ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
      exact indicator_exists_le_sum nz (fun d ↦ ∀ i, e i = false → (A.mulVec d) i = 0)
        fun ⟨d, hd, hde⟩ ↦ ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩, hde⟩
    refine (Finset.sum_le_sum fun A _ ↦ hle A).trans ?_
    rw [Finset.sum_comm, Finset.sum_congr rfl hsum_bad_d, Finset.sum_const, nsmul_eq_mul]
    calc (nz.card : ℝ) * ((5 / 8 : ℝ) ^ (2 * m) * N)
        ≤ (2 ^ m : ℝ) * ((5 / 8 : ℝ) ^ (2 * m) * N) :=
          mul_le_mul_of_nonneg_right hcard_nz (by positivity)
      _ = (25 / 32 : ℝ) ^ m * N := by rw [pow_mul, ← mul_assoc, ← mul_pow]; norm_num
  have htot_noninj : (∑ A : Matrix (Fin (2 * m)) (Fin m) (ZMod 2), nonInj A) ≤
      (1 / 2 : ℝ) ^ m * N := by
    refine (Finset.sum_le_sum fun A _ ↦
      indicator_exists_le_sum nz (fun d ↦ A.mulVec d = 0) (fun h ↦ h)).trans ?_
    rw [Finset.sum_comm, Finset.sum_congr rfl hsum_noninj_d, Finset.sum_const, nsmul_eq_mul]
    calc (nz.card : ℝ) * ((1 / 2 : ℝ) ^ (2 * m) * N)
        ≤ (2 ^ m : ℝ) * ((1 / 2 : ℝ) ^ (2 * m) * N) :=
          mul_le_mul_of_nonneg_right hcard_nz (by positivity)
      _ = (1 / 2 : ℝ) ^ m * N := by rw [pow_mul, ← mul_assoc, ← mul_pow]; norm_num
  have hsum_all : (∑ A : Matrix (Fin (2 * m)) (Fin m) (ZMod 2), (nonInj A + badProb A)) ≤
      ∑ _A : Matrix (Fin (2 * m)) (Fin m) (ZMod 2), ((1 / 2 : ℝ) ^ m + (25 / 32 : ℝ) ^ m) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardM]; linarith
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin (2 * m)) (Fin m) (ZMod 2),
      nonInj A + badProb A ≤ (1 / 2 : ℝ) ^ m + (25 / 32 : ℝ) ^ m := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun A _ ↦ hall A]
  have hbp_nn : 0 ≤ badProb A := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  have hni_nn : 0 ≤ nonInj A := by dsimp [nonInj]; split_ifs <;> norm_num
  have hno_ker : ¬ ∃ d ∈ nz, A.mulVec d = 0 := fun hker ↦ by
    have h1 : nonInj A = 1 := by simp [nonInj, hker]
    linarith
  refine ⟨A, fun u v huv ↦ ?_, by linarith⟩
  by_contra hne
  exact hno_ker ⟨u - v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_ne_zero.mpr hne⟩,
    by rw [Matrix.mulVec_sub, huv, sub_self]⟩

private lemma exists_linear_code_xorBec {m : ℕ} (hm : (1 / 2 : ℝ) ^ m + (25 / 32 : ℝ) ^ m < 1) :
    ∃ C : PartiallyCognitiveCode 1 (2 ^ m) (2 ^ m) (2 * m) Bool Bool Bool (Fin 3),
      errProb₀ xorBecChannel C = 0 ∧ errProb₁ xorBecChannel C = 0 ∧
        errProb₂ xorBecChannel C ≤ (1 / 2 : ℝ) ^ m + (25 / 32 : ℝ) ^ m := by
  classical
  obtain ⟨A, hAinj, hAbad⟩ := exists_good_matrix hm
  let T : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin (2 * m) → ZMod 2) := A.mulVecLin
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl (LinearMap.range T)
  have hfin_range : Module.finrank (ZMod 2) (LinearMap.range T) = m := by
    rw [← (LinearEquiv.ofInjective T hAinj).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hfin_C₁ : Module.finrank (ZMod 2) C₁ = m := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hC₁
    rw [hfin_range, Module.finrank_pi, Fintype.card_fin] at hadd; omega
  have hcard_C₁ : Fintype.card C₁ = 2 ^ m := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := C₁), ZMod.card, hfin_C₁]
  let e₁ : Fin (2 ^ m) ≃ C₁ := Fintype.equivOfCardEq (by simp [hcard_C₁])
  let e₂ : Fin (2 ^ m) ≃ (Fin m → ZMod 2) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_pi, ZMod.card])
  let π : (Fin (2 * m) → ZMod 2) →ₗ[ZMod 2] C₁ :=
    Submodule.projectionOnto C₁ (LinearMap.range T) hC₁.symm
  let matches₂ : Fin (2 ^ m) → (Fin (2 * m) → Fin 3) → Prop :=
    fun w₂ y₂ ↦ ∀ i b, y₂ i = boolToFin3 b → zmod2EquivBool ((A.mulVec (e₂ w₂)) i) = b
  let C : PartiallyCognitiveCode 1 (2 ^ m) (2 ^ m) (2 * m) Bool Bool Bool (Fin 3) :=
    { enc₁ := fun w i ↦ zmod2EquivBool ((e₁ w.2).1 i)
      enc₂ := fun w i ↦ zmod2EquivBool ((A.mulVec (e₂ w.2)) i)
      dec₁ := fun y₁ ↦ (0, e₁.symm (π fun i ↦ zmod2EquivBool.symm (y₁ i)))
      dec₂ := fun y₂ ↦ if h : ∃! w₂ : Fin (2 ^ m), matches₂ w₂ y₂ then Classical.choose h else 0 }
  refine ⟨C, ?_, ?_, ?_⟩
  · rw [errProb₀_def, measureReal_eq_sum_if]
    exact Finset.sum_eq_zero fun ω _ ↦ by simp [Subsingleton.elim (C.dec₁ (rxY₁Vec ω)).1 (msgW₀ ω)]
  · rw [errProb₁_def, measureReal_eq_sum_if]
    refine Finset.sum_eq_zero fun ω _ ↦ ?_
    split_ifs with herr
    · rw [codeMeasure_real_singleton]
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin (2 * m), (ω.2 i).1 ≠
          xor (C.enc₁ (ω.1.1, ω.1.2.1) i) (C.enc₂ (ω.1.1, ω.1.2.2) i) := by
        by_contra hall; push Not at hall; apply herr
        have hvec : (fun i ↦ zmod2EquivBool.symm (rxY₁Vec ω i)) =
            (e₁ ω.1.2.1).1 + T (e₂ ω.1.2.2) := funext fun i ↦ by
          rw [rxY₁Vec_def]; dsimp only; rw [hall i]
          change zmod2EquivBool.symm
            (xor (zmod2EquivBool ((e₁ ω.1.2.1).1 i)) (zmod2EquivBool ((A.mulVec (e₂ ω.1.2.2)) i))) =
            _
          rw [← zmod2EquivBool_add, zmod2EquivBool.symm_apply_apply]; rfl
        change e₁.symm (π fun i ↦ zmod2EquivBool.symm (rxY₁Vec ω i)) = ω.1.2.1
        rw [hvec, map_add, Submodule.projectionOnto_apply_left hC₁.symm (e₁ ω.1.2.1),
          Submodule.projectionOnto_apply_right hC₁.symm ⟨T (e₂ ω.1.2.2), ⟨e₂ ω.1.2.2, rfl⟩⟩,
          add_zero, e₁.symm_apply_apply]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀)
        (by rw [xorBecChannel_toReal, ite_eq_right_iff.mpr fun h ↦ (hi₀ h).elim]), mul_zero]
    · rfl
  · refine le_trans ?_ hAbad
    rw [errProb₂_def, measureReal_eq_sum_if, Fintype.sum_prod_type]
    have hcardW : (Fintype.card (Fin 1 × Fin (2 ^ m) × Fin (2 ^ m)) : ℝ) =
        (1 : ℝ) * (2 ^ m : ℝ) * (2 ^ m : ℝ) := by simp
    have hmsg : ∀ w : Fin 1 × Fin (2 ^ m) × Fin (2 ^ m),
        (∑ y : Fin (2 * m) → Bool × Fin 3,
          if C.dec₂ (rxY₂Vec (w, y)) ≠ msgW₂ (w, y) then
            (codeMeasure xorBecChannel C).real {(w, y)} else 0) ≤
          ((1 : ℝ) * (2 ^ m : ℝ) * (2 ^ m : ℝ))⁻¹ * badProb A := by
      intro w
      let x₁ : Fin (2 * m) → Bool := C.enc₁ (w.1, w.2.1)
      let x₂ : Fin (2 * m) → Bool := C.enc₂ (w.1, w.2.2)
      let yOf : (Fin (2 * m) → Bool) → (Fin (2 * m) → Bool × Fin 3) :=
        fun e i ↦ (xor (x₁ i) (x₂ i), if e i then (2 : Fin 3) else boolToFin3 (x₂ i))
      have hyOf_inj : Function.Injective yOf := fun e e' hee ↦ funext fun i ↦ by
        have hi := congrArg Prod.snd (congrFun hee i)
        cases hei : e i <;> cases hei' : e' i
        · rfl
        · simp only [yOf, hei, hei', ite_true] at hi; cases h : x₂ i <;> simp [h] at hi
        · simp only [yOf, hei, hei', ite_true] at hi; cases h : x₂ i <;> simp [h] at hi
        · rfl
      have hzero_out : ∀ y : Fin (2 * m) → Bool × Fin 3, y ∉ Finset.univ.image yOf →
          (∏ i : Fin (2 * m), (xorBecChannel (x₁ i, x₂ i) (y i)).toReal) = 0 := by
        intro y hy
        let e : Fin (2 * m) → Bool := fun i ↦ decide ((y i).2 = 2)
        obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ yOf e i := by
          by_contra hall; push Not at hall
          exact hy (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, (funext hall).symm⟩)
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [xorBecChannel_toReal]
        by_cases h1 : (y i₀).1 = xor (x₁ i₀) (x₂ i₀)
        · simp only [h1, ite_true]
          by_cases h2 : (y i₀).2 = boolToFin3 (x₂ i₀)
          · exfalso; apply hi₀; ext1
            · simp [yOf, h1]
            · simp [yOf, e, h2, show boolToFin3 (x₂ i₀) ≠ 2 by cases x₂ i₀ <;> decide]
          · by_cases h3 : (y i₀).2 = 2
            · exfalso; apply hi₀; ext1 <;> simp [yOf, e, h1, h3]
            · simp [h2, h3]
        · simp [h1]
      have hsum_img : (∑ y : Fin (2 * m) → Bool × Fin 3,
          if C.dec₂ (rxY₂Vec (w, y)) ≠ msgW₂ (w, y) then
            (codeMeasure xorBecChannel C).real {(w, y)} else 0) =
          ((1 : ℝ) * (2 ^ m : ℝ) * (2 ^ m : ℝ))⁻¹ *
            ∑ e : Fin (2 * m) → Bool,
              if C.dec₂ (rxY₂Vec (w, yOf e)) ≠ w.2.2 then
                ∏ i : Fin (2 * m), (if e i then (1 / 4 : ℝ) else 3 / 4) else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image yOf))]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ hyOf_inj h), Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [msgW₂_def]; split_ifs with herr
          · rw [codeMeasure_real_singleton]
            simp only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
            congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [xorBecChannel_toReal]
            cases hei : e i <;> [simp [x₁, x₂];
              (have hne : (2 : Fin 3) ≠ boolToFin3 (x₂ i) := by cases x₂ i <;> decide
               simp [x₁, x₂, hne])]
          · ring
        · intro y _ hy; split_ifs with herr
          · rw [codeMeasure_real_singleton, hzero_out y hy, mul_zero]
          · rfl
      rw [hsum_img]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [badProb]; refine Finset.sum_le_sum fun e _ ↦ ?_
      split_ifs with herr hbad
      · linarith
      · exfalso; apply herr
        have hself : matches₂ w.2.2 (rxY₂Vec (w, yOf e)) := fun i b hb ↦ by
          cases hei : e i
          · simp only [rxY₂Vec_def, yOf, hei] at hb; exact boolToFin3_injective hb
          · simp only [rxY₂Vec_def, yOf, hei, ite_true] at hb; exfalso; cases b <;> simp at hb
        have huniq : ∃! w₂' : Fin (2 ^ m), matches₂ w₂' (rxY₂Vec (w, yOf e)) := by
          refine ⟨w.2.2, hself, fun w₂' hw₂' ↦ ?_⟩
          by_contra hne; apply hbad
          refine ⟨e₂ w₂' - e₂ w.2.2, sub_ne_zero.mpr (e₂.injective.ne hne), fun i hei ↦ ?_⟩
          have heq : (A.mulVec (e₂ w₂')) i = (A.mulVec (e₂ w.2.2)) i :=
            zmod2EquivBool.injective (hw₂' i (x₂ i) (by simp [rxY₂Vec_def, yOf, hei]))
          rw [Matrix.mulVec_sub, Pi.sub_apply, heq, sub_self]
        have hch : C.dec₂ (rxY₂Vec (w, yOf e)) = Classical.choose huniq := by
          dsimp [C]; split_ifs; rfl
        rw [hch]; exact ((Classical.choose_spec huniq).2 w.2.2 hself).symm
      · exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num) zero_le_one
      · rw [mul_zero]
    exact (Finset.sum_le_sum fun w _ ↦ hmsg w).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardW,
        mul_inv_cancel_left₀ (by positivity)])

/-- Achievability of $(0, \frac{1}{2}\log 2, \frac{1}{2}\log 2)$ on `xorBecChannel` for every
rate-ratio parameter $\mu \in \mathbb{R}$. -/
theorem isAchievableDMCRate_xorBecChannel (μ : ℝ) :
    IsAchievableDMCRate xorBecChannel μ (0, 2⁻¹ * Real.log 2, 2⁻¹ * Real.log 2) := by
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨le_rfl, by positivity, by positivity, by rw [mul_zero]; positivity, fun ε hε ↦ ?_⟩
  have hts : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m + (25 / 32 : ℝ) ^ m) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (25 / 32 : ℝ)) (by norm_num) (by norm_num))
  obtain ⟨m, hm_lt, hm1⟩ :=
    ((hts.eventually (gt_mem_nhds (lt_min hε zero_lt_one))).and (eventually_ge_atTop 1)).exists
  obtain ⟨C, he0, he1, he2⟩ :=
    exists_linear_code_xorBec (lt_of_lt_of_le hm_lt (min_le_right _ _))
  have _ : NeZero (2 * m) := ⟨by omega⟩
  have _ : NeZero (2 ^ m) := ⟨by positivity⟩
  have hrate : blockRate (2 ^ m) (2 * m) = 2⁻¹ * Real.log 2 := by
    rw [blockRate_def, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  exact ⟨2 * m, 1, 2 ^ m, 2 ^ m, inferInstance, inferInstance, inferInstance, inferInstance, C,
    by rw [blockRate_one_left]; linarith, by rw [hrate]; linarith, by rw [hrate]; linarith,
    by linarith, by linarith, he2.trans (lt_of_lt_of_le hm_lt (min_le_left _ _)).le⟩

/-- **Counterexample to Theorem 1 under the literal Eq. (2) Markov direction**
(`ISIT_ver.tex:100-104, 151, 190`): `xorBecChannel` satisfies `IsWeakInterferenceChannelLiteral`,
the rate triple $(0, \frac{1}{2}\log 2, \frac{1}{2}\log 2)$ lies in
`dmcCapacityRegion xorBecChannel μ` but not in `dmcOuterBoundRegion xorBecChannel μ`, and
therefore `dmcCapacityRegion xorBecChannel μ ⊆ dmcOuterBoundRegion xorBecChannel μ` is false for
every $\mu \in \mathbb{R}$. -/
theorem theorem1_literal_weak_interference_counterexample (μ : ℝ) :
    IsWeakInterferenceChannelLiteral xorBecChannel ∧
      (0, 2⁻¹ * Real.log 2, 2⁻¹ * Real.log 2) ∈ dmcCapacityRegion xorBecChannel μ ∧
      (0, 2⁻¹ * Real.log 2, 2⁻¹ * Real.log 2) ∉ dmcOuterBoundRegion xorBecChannel μ ∧
      ¬ (dmcCapacityRegion xorBecChannel μ ⊆ dmcOuterBoundRegion xorBecChannel μ) := by
  have hmem : (0, 2⁻¹ * Real.log 2, 2⁻¹ * Real.log 2) ∈ dmcCapacityRegion xorBecChannel μ :=
    subset_closure (isAchievableDMCRate_xorBecChannel μ)
  have hnot : (0, 2⁻¹ * Real.log 2, 2⁻¹ * Real.log 2) ∉ dmcOuterBoundRegion xorBecChannel μ :=
    rate_not_mem_dmcOuterBoundRegion_xorBecChannel μ
  exact ⟨isWeakInterferenceChannelLiteral_xorBecChannel, hmem, hnot, fun hsub ↦ hnot (hsub hmem)⟩

end AchievabilityAndCounterexample

end Papers.arxiv_0812_4985

end
