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
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Outer Bound Converse for Weak-Interference Discrete Memoryless Channels (Section III.A)

Formalizes the proof of **Theorem 1** (`\label{main}`, `ISIT_ver.tex:116-193`) of G. Chung,
S. Sridharan, S. Vishwanath, and C. S. Hwang, *"On the Capacity of Partially Cognitive Radios"*,
`arXiv:0812.4985v1`:
- Auxiliary random variable identification $U_i = (Y_2^{i-1}, X_1^{n \setminus i}, W_0)$ and
  $V_i = W_1$ (`auxU`, `auxV`) and verification of Constraints 1–3
  (`isDMCOuterAuxiliary_auxU_auxV`);
- Weak-interference channel condition (`IsWeakInterferenceChannel`) and multi-letter conditional
  Markov chains (`markov_rxY₁_rxY₁Prefix_sum`, `markov_rxY₁_rxY₁Prefix_user1`);
- Chain-rule and Fano single-letter converse bounds for $R_0$, $R_2$, and $R_0 + R_1$
  (`condMutualInfoRVReal_msgW₀_rxY₁Vec_le_sum`, `condMutualInfoRVReal_msgW₂_rxY₂Vec_le_sum`,
  `toReal_mutualInfoRV_msgW₀_msgW₁_rxY₁Vec_le_sum`, `mul_blockRate_msgW₀_le_sum_dmcR0Info`,
  `mul_blockRate_msgW₂_le_sum_dmcR2Info`, `mul_add_blockRate_le_sum_dmcSumRateInfo`);
- **Theorem 1** (`theorem1_dmc_outer_bound`): `dmcCapacityRegion W μ ⊆ dmcOuterBoundRegion W μ`;
- Concrete non-vacuity witness on `Bool × Bool` (`concreteWeakBoolDMC_lemma1_and_theorem1`).
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_0812_4985

universe u

private lemma aem {Ω α : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [MeasurableSpace α] {f : Ω → α} {P : Measure Ω} : AEMeasurable f P :=
  Measurable.of_discrete.aemeasurable

/-! ### 1. Auxiliary Random Variable Identification (`ISIT_ver.tex:151, 162, 190-191`) -/

section Theorem1Converse

variable {X₁ X₂ Y₁ Y₂ : Type u} [MeasurableSpace X₁] [MeasurableSpace X₂]
  [MeasurableSpace Y₁] [MeasurableSpace Y₂] {M₀ M₁ M₂ n : ℕ}

/-- Inclusion cast `Fin i.val → Fin n` for prefix indices $j < i$. -/
abbrev castLt (i : Fin n) (j : Fin i.val) : Fin n := ⟨j.val, j.isLt.trans i.isLt⟩

/-- Inclusion cast `Fin i.val → {k : Fin n // k ≠ i}` for prefix indices $j < i$. -/
abbrev subLt (i : Fin n) (j : Fin i.val) : {k : Fin n // k ≠ i} :=
  ⟨castLt i j, Fin.ne_of_lt j.isLt⟩

/-- Prefix output vector $Y_1^{i-1} = (Y_{1,0}, \dots, Y_{1,i-1})$ at Receiver 1. -/
abbrev rxY₁Prefix (i : Fin n) (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) :
    Fin i.val → Y₁ := fun j ↦ rxY₁ (castLt i j) ω

/-- Prefix output vector $Y_2^{i-1} = (Y_{2,0}, \dots, Y_{2,i-1})$ at Receiver 2. -/
abbrev rxY₂Prefix (i : Fin n) (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) :
    Fin i.val → Y₂ := fun j ↦ rxY₂ (castLt i j) ω

/-- Punctured codeword vector $X_1^{n \setminus i} = (X_{1,j})_{j \neq i}$ of Transmitter 1. -/
abbrev txX₁Punctured (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) : {j : Fin n // j ≠ i} → X₁ :=
  fun j ↦ txX₁ C j.1 ω

omit [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂] in
theorem txX₁Punctured_apply (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) :
    txX₁Punctured C i ω = fun j ↦ C.enc₁ (ω.1.1, ω.1.2.1) j.1 := rfl

/-- Auxiliary random variable $U_i = (Y_2^{i-1}, X_1^{n \setminus i}, W_0)$ (`ISIT_ver.tex:151`). -/
abbrev auxU (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) :
    (Fin i.val → Y₂) × ({j : Fin n // j ≠ i} → X₁) × Fin M₀ :=
  (rxY₂Prefix i ω, txX₁Punctured C i ω, msgW₀ ω)

/-- Auxiliary random variable $V_i = W_1$ (`ISIT_ver.tex:151`). -/
abbrev auxV (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) : Fin M₁ := msgW₁ ω

omit [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂] in
/-- **Constraint 2 for $(U_i, V_i)$** (`ISIT_ver.tex:129, 191`): $X_{1,i}$ is a deterministic
function of $(U_i, V_i)$. -/
theorem txX₁_eq_fn_auxU_auxV (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n) :
    ∃ f : ((Fin i.val → Y₂) × ({j : Fin n // j ≠ i} → X₁) × Fin M₀) × Fin M₁ → X₁,
      ∀ ω, txX₁ C i ω = f (auxU C i ω, auxV ω) :=
  ⟨fun uv ↦ C.enc₁ (uv.1.2.2, uv.2) i, fun _ ↦ rfl⟩

private abbrev equivCoordOutputSplit (i : Fin n) :
    ((Fin M₀ × Fin M₁ × Fin M₂) × ({j : Fin n // j ≠ i} → Y₁ × Y₂)) × (Y₁ × Y₂) × Unit ≃
      (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂) where
  toFun z := (z.1.1, (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂)).symm (z.2.1, z.1.2))
  invFun ω := ((ω.1, (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂) ω.2).2),
    (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂) ω.2).1, ())
  left_inv z := by ext1 <;> [ext1 <;> [rfl; simp]; ext1 <;> [simp; rfl]]
  right_inv ω := by
    ext1 <;> [rfl; exact (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂)).symm_apply_apply ω.2]

omit [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂] in
private lemma prod_piSplitAt_toReal (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) (i : Fin n)
    (yi : Y₁ × Y₂) (yrest : {j : Fin n // j ≠ i} → Y₁ × Y₂) :
    (∏ k : Fin n, (W (x₁ k, x₂ k)
        ((Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂)).symm (yi, yrest) k)).toReal) =
      (W (x₁ i, x₂ i) yi).toReal *
        ∏ j : {j : Fin n // j ≠ i}, (W (x₁ j.1, x₂ j.1) (yrest j)).toReal := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂)).symm (yi, yrest) i = yi := by simp
  rw [hi]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {j : Fin n // j ≠ i} :=
    ⟨fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩,
      fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj : (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂)).symm (yi, yrest) j.1 = yrest j := by
    simp [j.2]
  simpa [esub] using congrArg (fun z ↦ (W (x₁ j.1, x₂ j.1) z).toReal) hj

omit [MeasurableSpace Y₁] [MeasurableSpace Y₂] in
private lemma rxY₂Prefix_piSplitAt_symm (i : Fin n) (w : Fin M₀ × Fin M₁ × Fin M₂)
    (yi : Y₁ × Y₂) (yrest : {j : Fin n // j ≠ i} → Y₁ × Y₂) :
    rxY₂Prefix i (w, (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂)).symm (yi, yrest)) =
      fun j : Fin i.val ↦ (yrest (subLt i j)).2 := by
  funext j; simp [rxY₂Prefix, rxY₂_def, (subLt i j).2]

variable [NeZero M₀] [NeZero M₁] [NeZero M₂]
  [MeasurableSingletonClass X₁] [MeasurableSingletonClass X₂]
  [MeasurableSingletonClass Y₁] [MeasurableSingletonClass Y₂]

omit [MeasurableSpace X₁] [MeasurableSingletonClass X₁] in
/-- **Constraint 1 for $(U_i, V_i)$** (`ISIT_ver.tex:127, 191`): $V_i$ and $X_{2,i}$ are
independent. -/
theorem indepFun_auxV_txX₂ [Finite X₂] [Finite Y₁] [Finite Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n) :
    auxV ⟂ᵢ[codeMeasure W C] txX₂ C i :=
  indepFun_msgW₁_txX₂ W C i

/-- **Constraint 3 for $(U_i, V_i)$** (`ISIT_ver.tex:131, 191`):
$(U_i, V_i) \Rightarrow (X_{1,i}, X_{2,i}) \Rightarrow (Y_{1,i}, Y_{2,i})$ holds by the memoryless
channel law. -/
theorem markov_auxU_auxV_tx_rx [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n) :
    IsDiscreteMarkovChain (fun ω ↦ (auxU C i ω, auxV ω)) (fun ω ↦ (txX₁ C i ω, txX₂ C i ω))
      (fun ω ↦ (rxY₁ i ω, rxY₂ i ω)) (codeMeasure W C) := by
  rw [isDiscreteMarkovChain_iff]
  refine condMutualInfoRVReal_eq_zero_of_equiv_factor (equivCoordOutputSplit i)
    (fun w a ↦ C.enc₁ (a.1.1, a.1.2.1) i = w.1 ∧ C.enc₂ (a.1.1, a.1.2.2) i = w.2)
    (fun _ _ ↦ True)
    (fun _ a ↦ ((fun j ↦ (a.2 (subLt i j)).2,
      fun j : {j : Fin n // j ≠ i} ↦ C.enc₁ (a.1.1, a.1.2.1) j.1, a.1.1), a.1.2.1))
    (fun _ b ↦ b)
    (fun _ a ↦ ((M₀ : ℝ) * (M₁ : ℝ) * (M₂ : ℝ))⁻¹ * ∏ j : {j : Fin n // j ≠ i},
      (W (C.enc₁ (a.1.1, a.1.2.1) j.1, C.enc₂ (a.1.1, a.1.2.2) j.1) (a.2 j)).toReal)
    (fun w b ↦ (W w b).toReal) (fun w a b c ↦ by simp [txX₁_def, txX₂_def, Prod.ext_iff])
    (fun w a b c _ _ ↦ by
      simp [auxU, auxV, rxY₂Prefix_piSplitAt_symm, txX₁Punctured_apply, msgW₀_def, msgW₁_def])
    (fun w a b c _ _ ↦ by simp [rxY₁_def, rxY₂_def]) (fun w a b ⟨hx₁, hx₂⟩ _ ↦ ?_)
  rw [Fintype.sum_unique, codeMeasure_real_singleton]; simp only [Equiv.coe_fn_mk]
  rw [prod_piSplitAt_toReal, hx₁, hx₂]; ring

/-- Memoryless conditional independence of $Y_{2,i}$ from $X_2^n$ given $(X_{2,i}, (U_i, X_{1,i}))$,
used at step (c) of the $R_2$ converse (`ISIT_ver.tex:159`). -/
theorem markov_txX₂Vec_auxU_tx_rxY₂ [Fintype X₁] [Fintype X₂] [Finite Y₁] [Fintype Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n) :
    IsDiscreteMarkovChain (txX₂Vec C) (fun ω ↦ (txX₂ C i ω, (auxU C i ω, txX₁ C i ω)))
      (rxY₂ i) (codeMeasure W C) := by
  rw [isDiscreteMarkovChain_iff]
  refine condMutualInfoRVReal_eq_zero_of_equiv_factor (equivCoordOutputSplit i)
    (fun w a ↦ C.enc₂ (a.1.1, a.1.2.2) i = w.1 ∧
      ((fun j ↦ (a.2 (subLt i j)).2,
        fun j : {j : Fin n // j ≠ i} ↦ C.enc₁ (a.1.1, a.1.2.1) j.1, a.1.1),
        C.enc₁ (a.1.1, a.1.2.1) i) = w.2)
    (fun _ _ ↦ True) (fun _ a ↦ C.enc₂ (a.1.1, a.1.2.2)) (fun _ b ↦ b.2)
    (fun _ a ↦ ((M₀ : ℝ) * (M₁ : ℝ) * (M₂ : ℝ))⁻¹ * ∏ j : {j : Fin n // j ≠ i},
      (W (C.enc₁ (a.1.1, a.1.2.1) j.1, C.enc₂ (a.1.1, a.1.2.2) j.1) (a.2 j)).toReal)
    (fun w b ↦ (W (w.2.2, w.1) b).toReal)
    (fun w a b c ↦ by simp [txX₂_def, auxU, rxY₂Prefix_piSplitAt_symm, txX₁Punctured_apply,
      txX₁_def, msgW₀_def, Prod.ext_iff])
    (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ by simp [rxY₂_def]) (fun w a b ⟨hx₂, hu⟩ _ ↦ ?_)
  have hx₁ : C.enc₁ (a.1.1, a.1.2.1) i = w.2.2 := congrArg Prod.snd hu
  rw [Fintype.sum_unique, codeMeasure_real_singleton]; simp only [Equiv.coe_fn_mk]
  rw [prod_piSplitAt_toReal, hx₁, hx₂]; ring

private abbrev equivAuxUVSplit (i : Fin n) :
    (Fin M₀ × Fin M₁) × (Fin M₂ × ({j : Fin n // j ≠ i} → Y₁ × Y₂)) × (Y₁ × Y₂) ≃
      (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂) where
  toFun z := ((z.1.1, z.1.2, z.2.1.1),
    (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂)).symm (z.2.2, z.2.1.2))
  invFun ω := ((ω.1.1, ω.1.2.1),
    (ω.1.2.2, (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂) ω.2).2),
    (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂) ω.2).1)
  left_inv z := by ext1 <;> [rfl; (ext1 <;> [ext1 <;> [rfl; simp]; simp])]
  right_inv ω := by
    ext1 <;> [rfl; exact (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂)).symm_apply_apply ω.2]

/-- **Joint law factorization for $(U_i, V_i)$** (`ISIT_ver.tex:125, 191`):
$V_i \Rightarrow U_i \Rightarrow X_{2,i}$ holds for every $i \in \mathrm{Fin}\,n$. -/
theorem markov_auxV_auxU_txX₂ [Fintype X₁] [Fintype X₂] [Finite Y₁] [Fintype Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n) :
    IsDiscreteMarkovChain auxV (auxU C i) (txX₂ C i) (codeMeasure W C) := by
  let _ : Fintype Y₁ := Fintype.ofFinite Y₁; rw [isDiscreteMarkovChain_iff]
  refine condMutualInfoRVReal_eq_zero_of_equiv_factor (equivAuxUVSplit i)
    (fun w a ↦ (fun j : {j : Fin n // j ≠ i} ↦ C.enc₁ a j.1) = w.2.1 ∧ a.1 = w.2.2)
    (fun w b ↦ (fun j ↦ (b.2 (subLt i j)).2) = w.1)
    (fun _ a ↦ a.2) (fun w b ↦ C.enc₂ (w.2.2, b.1) i) (fun _ _ ↦ ((M₀ : ℝ) * (M₁ : ℝ))⁻¹)
    (fun w b ↦ (M₂ : ℝ)⁻¹ * ∏ j : {j : Fin n // j ≠ i},
      (W (w.2.1 j, C.enc₂ (w.2.2, b.1) j.1) (b.2 j)).toReal)
    (fun w a b c ↦ by simp only [Equiv.coe_fn_mk, auxU, rxY₂Prefix_piSplitAt_symm,
      txX₁Punctured_apply, msgW₀_def, Prod.ext_iff]; tauto)
    (fun _ _ _ _ _ _ ↦ rfl) (fun w a b c ⟨_, hw₀⟩ _ ↦ by simp [txX₂_def, hw₀])
    (fun w a b ⟨hx₁, hw₀⟩ _ ↦ ?_)
  simp_rw [codeMeasure_real_singleton, Equiv.coe_fn_mk, prod_piSplitAt_toReal]
  have hrest : (∏ j : {j : Fin n // j ≠ i},
      (W (C.enc₁ a j.1, C.enc₂ (a.1, b.1) j.1) (b.2 j)).toReal) =
      ∏ j : {j : Fin n // j ≠ i}, (W (w.2.1 j, C.enc₂ (w.2.2, b.1) j.1) (b.2 j)).toReal :=
    Finset.prod_congr rfl fun j _ ↦ by rw [congrFun hx₁ j, hw₀]
  simp_rw [hrest, ← mul_assoc, ← Finset.sum_mul]
  rw [← Finset.mul_sum, PMF.sum_toReal_eq_one (W (C.enc₁ a i, C.enc₂ (a.1, b.1) i)), mul_one]
  ring

omit [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
  [MeasurableSpace X₂] [MeasurableSingletonClass X₂] in
/-- Channel transition consistency at coordinate $i \in \mathrm{Fin}\,n$ under `codeMeasure W C`. -/
theorem codeMeasure_channel_law_at [Finite Y₁] [Finite Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n)
    (a₁ : X₁) (a₂ : X₂) (b₁ : Y₁) (b₂ : Y₂) :
    (codeMeasure W C).real {ω | txX₁ C i ω = a₁ ∧ txX₂ C i ω = a₂ ∧
        rxY₁ i ω = b₁ ∧ rxY₂ i ω = b₂} =
      (codeMeasure W C).real {ω | txX₁ C i ω = a₁ ∧ txX₂ C i ω = a₂} *
        (W (a₁, a₂) (b₁, b₂)).toReal := by
  classical
  let _ : Fintype Y₁ := Fintype.ofFinite Y₁; let _ : Fintype Y₂ := Fintype.ofFinite Y₂
  let e : ((Fin M₀ × Fin M₁ × Fin M₂) × ({j : Fin n // j ≠ i} → Y₁ × Y₂)) × (Y₁ × Y₂) ≃
      (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂) :=
    (Equiv.prodCongrRight fun _ ↦ (Equiv.prodPUnit _).symm).trans (equivCoordOutputSplit i)
  rw [measureReal_eq_sum_if, measureReal_eq_sum_if, ← e.sum_comp, ← e.sum_comp]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hx : C.enc₁ (a.1.1, a.1.2.1) i = a₁ ∧ C.enc₂ (a.1.1, a.1.2.2) i = a₂
  · rw [Finset.sum_eq_single (b₁, b₂)]
    · have hi : (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂)).symm ((b₁, b₂), a.2) i = (b₁, b₂) :=
        by simp
      simp only [e, Equiv.trans_apply, Equiv.prodCongrRight_apply, Equiv.prodPUnit_symm_apply,
        Equiv.coe_fn_mk, txX₁_def, txX₂_def, rxY₁_def, rxY₂_def, hi, hx.1, hx.2, and_self,
        ↓reduceIte, codeMeasure_real_singleton, prod_piSplitAt_toReal]
      rw [← Finset.mul_sum, ← Finset.sum_mul, PMF.sum_toReal_eq_one (W (a₁, a₂)), one_mul]; ring
    · rintro ⟨y₁', y₂'⟩ _ hne
      have hnot : ¬ (y₁' = b₁ ∧ y₂' = b₂) := fun h ↦ hne (Prod.ext h.1 h.2)
      simp [e, txX₁_def, txX₂_def, rxY₁_def, rxY₂_def, hx.1, hx.2, hnot]
    · simp
  · have h1 : ∀ b : Y₁ × Y₂, ¬ (txX₁ C i (e (a, b)) = a₁ ∧ txX₂ C i (e (a, b)) = a₂ ∧
        rxY₁ i (e (a, b)) = b₁ ∧ rxY₂ i (e (a, b)) = b₂) := fun _ ⟨h1, h2, _⟩ ↦ hx ⟨h1, h2⟩
    have h2 : ∀ b : Y₁ × Y₂, ¬ (txX₁ C i (e (a, b)) = a₁ ∧ txX₂ C i (e (a, b)) = a₂) :=
      fun _ ⟨h1, h2⟩ ↦ hx ⟨h1, h2⟩
    simp [h1, h2]

/-- The identified auxiliaries $U_i = (Y_2^{i-1}, X_1^{n \setminus i}, W_0)$ and $V_i = W_1$
automatically satisfy all constraints of Theorem 1 (`ISIT_ver.tex:191`). -/
theorem isDMCOuterAuxiliary_auxU_auxV [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n) :
    IsDMCOuterAuxiliary W (codeMeasure W C)
      (auxU C i) auxV (txX₁ C i) (txX₂ C i) (rxY₁ i) (rxY₂ i) :=
  ⟨indepFun_auxV_txX₂ W C i, txX₁_eq_fn_auxU_auxV C i, markov_auxU_auxV_tx_rx W C i,
    markov_auxV_auxU_txX₂ W C i, codeMeasure_channel_law_at W C i⟩

/-! ### 2. Weak Interference Condition and Markov Chains (`ISIT_ver.tex:100-104, 151, 190`) -/

omit [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
  [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
  [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
  [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂] in
/-- A discrete memoryless interference channel $W$ satisfies the weak interference channel condition
if its single-letter transition probability factors as
$p(y_1, y_2 \mid x_1, x_2) = w_2(x_1, x_2, y_2)\, d_1(x_1, y_2, y_1)$. -/
def IsWeakInterferenceChannel (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) : Prop :=
  ∃ (w₂ : X₁ → X₂ → Y₂ → ℝ) (d₁ : X₁ → Y₂ → Y₁ → ℝ),
    ∀ x₁ x₂ y₁ y₂, (W (x₁, x₂) (y₁, y₂)).toReal = w₂ x₁ x₂ y₂ * d₁ x₁ y₂ y₁

omit [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
  [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
  [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
  [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂] in
theorem isWeakInterferenceChannel_def (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) :
    IsWeakInterferenceChannel W =
      (∃ (w₂ : X₁ → X₂ → Y₂ → ℝ) (d₁ : X₁ → Y₂ → Y₁ → ℝ),
        ∀ x₁ x₂ y₁ y₂, (W (x₁, x₂) (y₁, y₂)).toReal = w₂ x₁ x₂ y₂ * d₁ x₁ y₂ y₁) := rfl

omit [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
  [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
  [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
  [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂] in
@[simp, grind =]
theorem isWeakInterferenceChannel_iff {W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)} :
    IsWeakInterferenceChannel W ↔
      ∃ (w₂ : X₁ → X₂ → Y₂ → ℝ) (d₁ : X₁ → Y₂ → Y₁ → ℝ),
        ∀ x₁ x₂ y₁ y₂, (W (x₁, x₂) (y₁, y₂)).toReal = w₂ x₁ x₂ y₂ * d₁ x₁ y₂ y₁ := Iff.rfl

private abbrev equivSingleLetterWeakSplit (i : Fin n) :
    ((Fin M₀ × Fin M₁ × Fin M₂) × ({j : Fin n // j ≠ i} → Y₁ × Y₂) × Y₂) × Y₁ × Unit ≃
      (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂) where
  toFun z :=
    (z.1.1, (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂)).symm ((z.2.1, z.1.2.2), z.1.2.1))
  invFun ω :=
    ((ω.1, (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂) ω.2).2,
      (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂) ω.2).1.2),
      (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂) ω.2).1.1, ())
  left_inv z := by ext1 <;> [ext1 <;> [rfl; (ext1 <;> simp)]; ext1 <;> [simp; rfl]]
  right_inv ω := by
    ext1 <;> [rfl; exact (Equiv.piSplitAt i (fun _ : Fin n ↦ Y₁ × Y₂)).symm_apply_apply ω.2]

/-- A channel satisfying `IsWeakInterferenceChannel W` induces `IsWeakInterferenceDMC` at every
symbol $i \in \mathrm{Fin}\,n$. -/
theorem IsWeakInterferenceChannel.isWeakInterferenceDMC
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)} (hW : IsWeakInterferenceChannel W)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n) :
    IsWeakInterferenceDMC (txX₁ C i) (txX₂ C i) (rxY₂ i) (rxY₁ i) (codeMeasure W C) := by
  obtain ⟨w₂, d₁, hfac⟩ := hW; rw [isWeakInterferenceDMC_iff]
  refine condMutualInfoRVReal_eq_zero_of_equiv_factor (equivSingleLetterWeakSplit i)
    (fun w a ↦ a.2.2 = w.1 ∧ C.enc₁ (a.1.1, a.1.2.1) i = w.2) (fun _ _ ↦ True)
    (fun _ a ↦ C.enc₂ (a.1.1, a.1.2.2) i) (fun _ b ↦ b)
    (fun w a ↦ ((M₀ : ℝ) * (M₁ : ℝ) * (M₂ : ℝ))⁻¹ * w₂ w.2 (C.enc₂ (a.1.1, a.1.2.2) i) w.1 *
      ∏ j : {j : Fin n // j ≠ i},
        (W (C.enc₁ (a.1.1, a.1.2.1) j.1, C.enc₂ (a.1.1, a.1.2.2) j.1) (a.2.1 j)).toReal)
    (fun w b ↦ d₁ w.2 w.1 b) (fun w a b c ↦ by simp [rxY₂_def, txX₁_def, Prod.ext_iff])
    (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ by simp [rxY₁_def])
    (fun w a b ⟨hy₂, hx₁⟩ _ ↦ ?_)
  rw [Fintype.sum_unique, codeMeasure_real_singleton]; simp only [Equiv.coe_fn_mk]
  rw [prod_piSplitAt_toReal, hx₁, hy₂, hfac]; ring

private abbrev equivPrefixWeakSplit (i : Fin n) :
    ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin i.val → Y₂) ×
        ({k : Fin n // ¬ k < i} → Y₁ × Y₂)) × (Fin i.val → Y₁) × Unit ≃
      (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂) where
  toFun z := (z.1.1, fun k ↦
    if hk : k < i then (z.2.1 ⟨k.val, hk⟩, z.1.2.1 ⟨k.val, hk⟩) else z.1.2.2 ⟨k, hk⟩)
  invFun ω := ((ω.1, fun j ↦ (ω.2 (castLt i j)).2, fun k ↦ ω.2 k.1),
    fun j ↦ (ω.2 (castLt i j)).1, ())
  left_inv z := by
    ext1
    · ext1 <;> [rfl; (ext1 <;> [(funext j; simp [show castLt i j < i from j.isLt]);
        (funext k; simp [k.2])])]
    · ext1 <;> [(funext j; simp [show castLt i j < i from j.isLt]); rfl]
  right_inv ω := by ext1 <;> [rfl; (funext k; by_cases hk : k < i <;> simp [hk])]

omit [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
  [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
  [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
  [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
  [NeZero M₀] [NeZero M₁] [NeZero M₂] in
private lemma prod_prefixWeakSplit_toReal {W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)}
    {w₂ : X₁ → X₂ → Y₂ → ℝ} {d₁ : X₁ → Y₂ → Y₁ → ℝ}
    (hfac : ∀ x₁ x₂ y₁ y₂, (W (x₁, x₂) (y₁, y₂)).toReal = w₂ x₁ x₂ y₂ * d₁ x₁ y₂ y₁)
    (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) (i : Fin n)
    (y₂pre : Fin i.val → Y₂) (yge : {k : Fin n // ¬ k < i} → Y₁ × Y₂) (y₁pre : Fin i.val → Y₁) :
    (∏ k : Fin n, (W (x₁ k, x₂ k)
        (if hk : k < i then (y₁pre ⟨k.val, hk⟩, y₂pre ⟨k.val, hk⟩) else yge ⟨k, hk⟩)).toReal) =
      ((∏ j : Fin i.val, w₂ (x₁ (castLt i j)) (x₂ (castLt i j)) (y₂pre j)) *
        ∏ k : {k : Fin n // ¬ k < i}, (W (x₁ k.1, x₂ k.1) (yge k)).toReal) *
      ∏ j : Fin i.val, d₁ (x₁ (castLt i j)) (y₂pre j) (y₁pre j) := by
  classical
  let f : Fin n → ℝ := fun k ↦ (W (x₁ k, x₂ k)
    (if hk : k < i then (y₁pre ⟨k.val, hk⟩, y₂pre ⟨k.val, hk⟩) else yge ⟨k, hk⟩)).toReal
  rw [show (∏ k : Fin n, f k) =
      (∏ k ∈ Finset.univ.filter (· < i), f k) * ∏ k ∈ Finset.univ.filter (¬ · < i), f k from
    (Finset.prod_filter_mul_prod_filter_not Finset.univ (· < i) f).symm,
    ← Finset.prod_coe_sort (Finset.univ.filter (· < i)),
    ← Finset.prod_coe_sort (Finset.univ.filter (¬ · < i))]
  let eLt : ↥(Finset.univ.filter (fun k : Fin n ↦ k < i)) ≃ Fin i.val :=
    ⟨fun k ↦ ⟨k.1.val, (Finset.mem_filter.mp k.2).2⟩,
      fun j ↦ ⟨castLt i j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eGe : ↥(Finset.univ.filter (fun k : Fin n ↦ ¬ k < i)) ≃ {k : Fin n // ¬ k < i} :=
    ⟨fun k ↦ ⟨k.1, (Finset.mem_filter.mp k.2).2⟩,
      fun k ↦ ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← eLt.symm.prod_comp, ← eGe.symm.prod_comp]
  have hlt : (∏ j : Fin i.val, f (eLt.symm j).1) =
      (∏ j : Fin i.val, w₂ (x₁ (castLt i j)) (x₂ (castLt i j)) (y₂pre j)) *
      ∏ j : Fin i.val, d₁ (x₁ (castLt i j)) (y₂pre j) (y₁pre j) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : castLt i j < i := j.isLt; dsimp [f, eLt]; simp [hj, hfac]
  have hge : (∏ k : {k : Fin n // ¬ k < i}, f (eGe.symm k).1) =
      ∏ k : {k : Fin n // ¬ k < i}, (W (x₁ k.1, x₂ k.1) (yge k)).toReal :=
    Finset.prod_congr rfl fun k _ ↦ by dsimp [f, eGe]; simp [k.2]
  rw [hlt, hge]; ring

omit [MeasurableSpace X₂] [MeasurableSingletonClass X₂] in
private lemma markov_rxY₁_rxY₁Prefix_gen {γ : Type*} [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] [Fintype X₁] [Fintype Y₁] [Fintype Y₂]
    {W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)} (hW : IsWeakInterferenceChannel W)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n) (q : Fin M₀ × Fin M₁ → γ) :
    IsDiscreteMarkovChain (rxY₁ i)
      (fun ω ↦ (rxY₂Prefix i ω, txX₁Punctured C i ω, q (msgW₀ ω, msgW₁ ω)))
      (rxY₁Prefix i) (codeMeasure W C) := by
  obtain ⟨w₂, d₁, hfac⟩ := hW; rw [isDiscreteMarkovChain_iff]
  refine condMutualInfoRVReal_eq_zero_of_equiv_factor (equivPrefixWeakSplit i)
    (fun w a ↦ a.2.1 = w.1 ∧
      (fun j : {j : Fin n // j ≠ i} ↦ C.enc₁ (a.1.1, a.1.2.1) j.1) = w.2.1 ∧
      q (a.1.1, a.1.2.1) = w.2.2)
    (fun _ _ ↦ True) (fun _ a ↦ (a.2.2 ⟨i, lt_irrefl i⟩).1) (fun _ b ↦ b)
    (fun _ a ↦ ((M₀ : ℝ) * (M₁ : ℝ) * (M₂ : ℝ))⁻¹ *
      ((∏ j : Fin i.val, w₂ (C.enc₁ (a.1.1, a.1.2.1) (castLt i j))
          (C.enc₂ (a.1.1, a.1.2.2) (castLt i j)) (a.2.1 j)) *
        ∏ k : {k : Fin n // ¬ k < i},
          (W (C.enc₁ (a.1.1, a.1.2.1) k.1, C.enc₂ (a.1.1, a.1.2.2) k.1) (a.2.2 k)).toReal))
    (fun w b ↦ ∏ j : Fin i.val, d₁ (w.2.1 (subLt i j)) (w.1 j) (b j))
    (fun w a b c ↦ by
      have hy₂ : rxY₂Prefix i (equivPrefixWeakSplit i (a, b, c)) = a.2.1 := by
        funext j; simp [rxY₂Prefix, rxY₂_def, show castLt i j < i from j.isLt]
      rw [hy₂]; simp [txX₁Punctured_apply, msgW₀_def, msgW₁_def, Prod.ext_iff])
    (fun _ a b c _ _ ↦ by simp [rxY₁_def])
    (fun _ a b c _ _ ↦ by funext j; simp [rxY₁Prefix, rxY₁_def, show castLt i j < i from j.isLt])
    (fun w a b ⟨hy₂, hx₁, _⟩ _ ↦ ?_)
  rw [Fintype.sum_unique, codeMeasure_real_singleton]; simp only [Equiv.coe_fn_mk]
  rw [prod_prefixWeakSplit_toReal hfac, ← mul_assoc]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [congrFun hx₁ (subLt i j), congrFun hy₂ j]

omit [MeasurableSpace X₂] [MeasurableSingletonClass X₂] in
private lemma ce_rxY₁_le_of_weak_gen {γ : Type*} [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] [Fintype X₁] [Fintype Y₁] [Fintype Y₂]
    {W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)} (hW : IsWeakInterferenceChannel W)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n) (q : Fin M₀ × Fin M₁ → γ) :
    condEntropyRVReal (rxY₁ i)
      (fun ω ↦ (rxY₂Prefix i ω, txX₁Punctured C i ω, q (msgW₀ ω, msgW₁ ω))) (codeMeasure W C) ≤
    condEntropyRVReal (rxY₁ i)
      (fun ω ↦ (rxY₁Prefix i ω, txX₁Punctured C i ω, q (msgW₀ ω, msgW₁ ω)))
      (codeMeasure W C) := by
  rw [← ((isDiscreteMarkovChain_comm aem aem aem).mp
    (markov_rxY₁_rxY₁Prefix_gen hW C i q)).condEntropyRVReal_eq aem aem aem]
  exact ce_le_factor (rxY₁ i) _ _ (codeMeasure W C) (fun z ↦ (z.1, z.2.2)) (fun _ ↦ rfl)

omit [MeasurableSpace X₂] [MeasurableSingletonClass X₂] in
/-- Multi-letter conditional Markov chain under weak interference (`ISIT_ver.tex:190`):
$Y_{1,i} \Rightarrow (Y_2^{i-1}, X_1^n, W_0) \Rightarrow Y_1^{i-1}$. -/
theorem IsWeakInterferenceChannel.markov_rxY₁_rxY₁Prefix_sum
    [Fintype X₁] [Fintype Y₁] [Fintype Y₂]
    {W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)} (hW : IsWeakInterferenceChannel W)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n) :
    IsDiscreteMarkovChain (rxY₁ i)
      (fun ω ↦ (rxY₂Prefix i ω, txX₁Punctured C i ω, msgW₀ ω, txX₁ C i ω))
      (rxY₁Prefix i) (codeMeasure W C) :=
  markov_rxY₁_rxY₁Prefix_gen hW C i (fun w ↦ (w.1, C.enc₁ w i))

omit [MeasurableSpace X₂] [MeasurableSingletonClass X₂] in
/-- Multi-letter conditional Markov chain under weak interference (`ISIT_ver.tex:151`):
$Y_{1,i} \Rightarrow (Y_2^{i-1}, X_1^n, W_0, W_1) \Rightarrow Y_1^{i-1}$. -/
theorem IsWeakInterferenceChannel.markov_rxY₁_rxY₁Prefix_user1
    [Fintype X₁] [Fintype Y₁] [Fintype Y₂]
    {W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)} (hW : IsWeakInterferenceChannel W)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n) :
    IsDiscreteMarkovChain (rxY₁ i)
      (fun ω ↦ (rxY₂Prefix i ω, txX₁Punctured C i ω, msgW₀ ω, msgW₁ ω, txX₁ C i ω))
      (rxY₁Prefix i) (codeMeasure W C) :=
  markov_rxY₁_rxY₁Prefix_gen hW C i (fun w ↦ (w.1, w.2, C.enc₁ w i))

omit [MeasurableSpace X₂] [MeasurableSingletonClass X₂] in
/-- Step (a) conditional entropy inequality of the $R_0$ converse (`ISIT_ver.tex:143-146`). -/
theorem IsWeakInterferenceChannel.condEntropyRVReal_rxY₁_auxU_msgW₁_le
    [Fintype X₁] [Fintype Y₁] [Fintype Y₂]
    {W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)} (hW : IsWeakInterferenceChannel W)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n) :
    condEntropyRVReal (rxY₁ i)
      (fun ω ↦ (rxY₂Prefix i ω, txX₁Punctured C i ω, msgW₀ ω, msgW₁ ω, txX₁ C i ω))
      (codeMeasure W C) ≤
    condEntropyRVReal (rxY₁ i)
      (fun ω ↦ (rxY₁Prefix i ω, txX₁Punctured C i ω, msgW₀ ω, msgW₁ ω, txX₁ C i ω))
      (codeMeasure W C) :=
  ce_rxY₁_le_of_weak_gen hW C i (fun w ↦ (w.1, w.2, C.enc₁ w i))

omit [MeasurableSpace X₂] [MeasurableSingletonClass X₂] in
/-- Step (b) conditional entropy inequality of the $R_0 + R_1$ converse (`ISIT_ver.tex:178-185`). -/
theorem IsWeakInterferenceChannel.condEntropyRVReal_rxY₁_auxU_le
    [Fintype X₁] [Fintype Y₁] [Fintype Y₂]
    {W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)} (hW : IsWeakInterferenceChannel W)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n) :
    condEntropyRVReal (rxY₁ i)
      (fun ω ↦ (rxY₂Prefix i ω, txX₁Punctured C i ω, msgW₀ ω, txX₁ C i ω))
      (codeMeasure W C) ≤
    condEntropyRVReal (rxY₁ i)
      (fun ω ↦ (rxY₁Prefix i ω, txX₁Punctured C i ω, msgW₀ ω, txX₁ C i ω))
      (codeMeasure W C) :=
  ce_rxY₁_le_of_weak_gen hW C i (fun w ↦ (w.1, C.enc₁ w i))

/-! ### 3. Chain-Rule and Fano Single-Letter Converse Bounds (`ISIT_ver.tex:134-192`) -/

private def reconstructVec (i : Fin n) (xi : X₁) (xp : {j : Fin n // j ≠ i} → X₁) : Fin n → X₁ :=
  fun k ↦ if hk : k = i then xi else xp ⟨k, hk⟩

omit [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
  [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
  [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
  [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
  [NeZero M₀] [NeZero M₁] [NeZero M₂] in
private lemma reconstructVec_txX₁ (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) :
    reconstructVec i (txX₁ C i ω) (txX₁Punctured C i ω) = txX₁Vec C ω := by
  funext k; by_cases hk : k = i <;>
    simp [reconstructVec, txX₁_def, txX₁Punctured, txX₁Vec_def, hk]

/-- **$R_2$ chain-rule single-letterization** (`ISIT_ver.tex:154-160`). -/
theorem condMutualInfoRVReal_msgW₂_rxY₂Vec_le_sum [Fintype X₁] [Fintype X₂] [Finite Y₁] [Fintype Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    condMutualInfoRVReal msgW₂ rxY₂Vec msgW₀ (codeMeasure W C) ≤
      ∑ i : Fin n, dmcR2Info (auxU C i) (txX₁ C i) (txX₂ C i) (rxY₂ i) (codeMeasure W C) := by
  set P := codeMeasure W C
  have h155 : condMutualInfoRVReal msgW₂ rxY₂Vec msgW₀ P ≤
      condMutualInfoRVReal msgW₂ (fun ω ↦ (rxY₂Vec ω, txX₁Vec C ω)) msgW₀ P := by
    rw [condMutualInfoRVReal_eq_cond_sub aem aem aem, condMutualInfoRVReal_eq_cond_sub aem aem aem]
    linarith [ce_le_factor msgW₂ (fun ω ↦ ((rxY₂Vec ω, txX₁Vec C ω), msgW₀ ω))
      (fun ω ↦ (rxY₂Vec ω, msgW₀ ω)) P (fun z ↦ (z.1.1, z.2)) (fun _ ↦ rfl)]
  have h156 : condMutualInfoRVReal msgW₂ (fun ω ↦ (rxY₂Vec ω, txX₁Vec C ω)) msgW₀ P =
      condMutualInfoRVReal msgW₂ rxY₂Vec (fun ω ↦ (txX₁Vec C ω, msgW₀ ω)) P := by
    have h0 := condMutualInfoRVReal_msgW₂_txX₁Vec_msgW₀ W C
    rw [condMutualInfoRVReal_eq_cond_sub aem aem aem] at h0
    rw [condMutualInfoRVReal_eq_cond_sub aem aem aem, condMutualInfoRVReal_eq_cond_sub aem aem aem]
    linarith [ce_congr msgW₂ (fun ω ↦ ((rxY₂Vec ω, txX₁Vec C ω), msgW₀ ω))
      (fun ω ↦ (rxY₂Vec ω, (txX₁Vec C ω, msgW₀ ω))) P
      (fun z ↦ (z.1.1, (z.1.2, z.2))) (fun z ↦ ((z.1, z.2.1), z.2.2))
      (fun _ ↦ rfl) (fun _ ↦ rfl)]
  have h158 : condMutualInfoRVReal msgW₂ rxY₂Vec (fun ω ↦ (txX₁Vec C ω, msgW₀ ω)) P =
      condEntropyRVReal rxY₂Vec (fun ω ↦ (txX₁Vec C ω, msgW₀ ω)) P -
        condEntropyRVReal rxY₂Vec (fun ω ↦ (txX₁Vec C ω, msgW₀ ω, txX₂Vec C ω)) P := by
    rw [condMutualInfoRVReal_comm aem aem aem, condMutualInfoRVReal_eq_cond_sub aem aem aem,
      ce_congr rxY₂Vec (fun ω ↦ (msgW₂ ω, (txX₁Vec C ω, msgW₀ ω)))
        (fun ω ↦ (txX₁Vec C ω, msgW₀ ω, msgW₂ ω)) P
        (fun z ↦ (z.2.1, z.2.2, z.1)) (fun z ↦ (z.2.2, (z.1, z.2.1)))
        (fun _ ↦ rfl) (fun _ ↦ rfl),
      condEntropyRVReal_rxY₂Vec_txX₁Vec_msgW₀_msgW₂]
  have h159 : condEntropyRVReal rxY₂Vec (fun ω ↦ (txX₁Vec C ω, msgW₀ ω)) P -
      condEntropyRVReal rxY₂Vec (fun ω ↦ (txX₁Vec C ω, msgW₀ ω, txX₂Vec C ω)) P ≤
      ∑ i : Fin n, dmcR2Info (auxU C i) (txX₁ C i) (txX₂ C i) (rxY₂ i) P := by
    rw [show rxY₂Vec = fun ω (i : Fin n) ↦ rxY₂ i ω from rfl,
      condEntropyRVReal_pi_fin (fun _ ↦ aem) aem, condEntropyRVReal_pi_fin (fun _ ↦ aem) aem,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [dmcR2Info_eq_sub aem aem aem aem]
    have ht1 : condEntropyRVReal (rxY₂ i) (fun ω ↦ (rxY₂Prefix i ω, (txX₁Vec C ω, msgW₀ ω))) P =
        condEntropyRVReal (rxY₂ i) (fun ω ↦ (auxU C i ω, txX₁ C i ω)) P :=
      ce_congr (rxY₂ i) _ _ P (fun z ↦ ((z.1, fun j ↦ z.2.1 j.1, z.2.2), z.2.1 i))
        (fun z ↦ (z.1.1, (reconstructVec i z.2 z.1.2.1, z.1.2.2))) (fun _ ↦ rfl)
        (fun _ ↦ by simp [reconstructVec_txX₁])
    have ht2 : condEntropyRVReal (rxY₂ i) (fun ω ↦ (txX₂ C i ω, (auxU C i ω, txX₁ C i ω))) P ≤
        condEntropyRVReal (rxY₂ i)
          (fun ω ↦ (rxY₂Prefix i ω, (txX₁Vec C ω, msgW₀ ω, txX₂Vec C ω))) P := by
      rw [← (markov_txX₂Vec_auxU_tx_rxY₂ W C i).condEntropyRVReal_eq aem aem aem]
      exact ce_le_factor (rxY₂ i) _ _ P
        (fun z ↦ (z.2.2.1.1, (reconstructVec i z.2.2.2 z.2.2.1.2.1, z.2.2.1.2.2, z.1)))
        (fun _ ↦ by simp [reconstructVec_txX₁])
    change condEntropyRVReal (rxY₂ i) (fun ω ↦ (rxY₂Prefix i ω, (txX₁Vec C ω, msgW₀ ω))) P -
      condEntropyRVReal (rxY₂ i)
        (fun ω ↦ (rxY₂Prefix i ω, (txX₁Vec C ω, msgW₀ ω, txX₂Vec C ω))) P ≤ _
    linarith
  linarith

omit [MeasurableSpace X₂] [MeasurableSingletonClass X₂] in
/-- **$R_0$ chain-rule single-letterization under weak interference** (`ISIT_ver.tex:137-150`). -/
theorem IsWeakInterferenceChannel.condMutualInfoRVReal_msgW₀_rxY₁Vec_le_sum
    [Fintype X₁] [Fintype Y₁] [Fintype Y₂]
    {W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)} (hW : IsWeakInterferenceChannel W)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    condMutualInfoRVReal msgW₀ rxY₁Vec msgW₁ (codeMeasure W C) ≤
      ∑ i : Fin n, dmcR0Info (auxU C i) auxV (txX₁ C i) (rxY₁ i) (codeMeasure W C) := by
  set P := codeMeasure W C
  rw [condMutualInfoRVReal_comm aem aem aem, condMutualInfoRVReal_eq_cond_sub aem aem aem,
    show rxY₁Vec = fun ω (i : Fin n) ↦ rxY₁ i ω from rfl,
    condEntropyRVReal_pi_fin (fun _ ↦ aem) aem, condEntropyRVReal_pi_fin (fun _ ↦ aem) aem,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [dmcR0Info_eq_sub aem aem aem aem]
  have ht1 : condEntropyRVReal (rxY₁ i) (fun ω ↦ (rxY₁Prefix i ω, msgW₁ ω)) P ≤
      condEntropyRVReal (rxY₁ i) auxV P :=
    ce_le_factor (rxY₁ i) _ _ P Prod.snd (fun _ ↦ rfl)
  have ht2_eq1 : condEntropyRVReal (rxY₁ i) (fun ω ↦ (rxY₁Prefix i ω, (msgW₀ ω, msgW₁ ω))) P =
      condEntropyRVReal (rxY₁ i)
        (fun ω ↦ (rxY₁Prefix i ω, txX₁Punctured C i ω, msgW₀ ω, msgW₁ ω, txX₁ C i ω)) P :=
    ce_congr (rxY₁ i) _ _ P (fun z ↦ (z.1, fun j ↦ C.enc₁ z.2 j.1, z.2.1, z.2.2, C.enc₁ z.2 i))
      (fun z ↦ (z.1, (z.2.2.1, z.2.2.2.1))) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have ht2_eq2 : condEntropyRVReal (rxY₁ i)
      (fun ω ↦ (rxY₂Prefix i ω, txX₁Punctured C i ω, msgW₀ ω, msgW₁ ω, txX₁ C i ω)) P =
      condEntropyRVReal (rxY₁ i) (fun ω ↦ ((auxU C i ω, txX₁ C i ω), auxV ω)) P :=
    ce_congr (rxY₁ i) _ _ P (fun z ↦ (((z.1, z.2.1, z.2.2.1), z.2.2.2.2), z.2.2.2.1))
      (fun z ↦ (z.1.1.1, z.1.1.2.1, z.1.1.2.2, z.2, z.1.2)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hweak := hW.condEntropyRVReal_rxY₁_auxU_msgW₁_le C i
  change condEntropyRVReal (rxY₁ i) (fun ω ↦ (rxY₁Prefix i ω, msgW₁ ω)) P -
      condEntropyRVReal (rxY₁ i) (fun ω ↦ (rxY₁Prefix i ω, (msgW₀ ω, msgW₁ ω))) P ≤ _
  linarith

omit [MeasurableSpace X₂] [MeasurableSingletonClass X₂] in
/-- **$R_0 + R_1$ chain-rule single-letterization under weak interference**
(`ISIT_ver.tex:166-189`). -/
theorem IsWeakInterferenceChannel.toReal_mutualInfoRV_msgW₀_msgW₁_rxY₁Vec_le_sum
    [Finite X₁] [Fintype Y₁] [Finite Y₂]
    {W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)} (hW : IsWeakInterferenceChannel W)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    shannonEntropyRVReal rxY₁Vec (codeMeasure W C) -
      condEntropyRVReal rxY₁Vec (fun ω ↦ (msgW₀ ω, msgW₁ ω)) (codeMeasure W C) ≤
      ∑ i : Fin n, dmcSumRateInfo (auxU C i) (txX₁ C i) (rxY₁ i) (codeMeasure W C) := by
  let _ : Fintype X₁ := Fintype.ofFinite X₁; let _ : Fintype Y₂ := Fintype.ofFinite Y₂
  set P := codeMeasure W C
  rw [condEntropyRVReal_rxY₁Vec_msgW₀_msgW₁,
    show rxY₁Vec = fun ω (i : Fin n) ↦ rxY₁ i ω from rfl,
    shannonEntropyRVReal_pi_fin (fun _ ↦ aem), condEntropyRVReal_pi_fin (fun _ ↦ aem) aem,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [dmcSumRateInfo_eq_sub aem aem aem]
  have ht1 : condEntropyRVReal (rxY₁ i) (rxY₁Prefix i) P ≤ shannonEntropyRVReal (rxY₁ i) P :=
    condEntropyRVReal_le_shannonEntropyRVReal aem aem
  have ht2_eq1 : condEntropyRVReal (rxY₁ i) (fun ω ↦ (rxY₁Prefix i ω, (msgW₀ ω, txX₁Vec C ω))) P =
      condEntropyRVReal (rxY₁ i)
        (fun ω ↦ (rxY₁Prefix i ω, txX₁Punctured C i ω, msgW₀ ω, txX₁ C i ω)) P :=
    ce_congr (rxY₁ i) _ _ P (fun z ↦ (z.1, fun j ↦ z.2.2 j.1, z.2.1, z.2.2 i))
      (fun z ↦ (z.1, (z.2.2.1, reconstructVec i z.2.2.2 z.2.1)))
      (fun _ ↦ rfl) (fun _ ↦ by simp [reconstructVec_txX₁])
  have ht2_eq2 : condEntropyRVReal (rxY₁ i)
      (fun ω ↦ (rxY₂Prefix i ω, txX₁Punctured C i ω, msgW₀ ω, txX₁ C i ω)) P =
      condEntropyRVReal (rxY₁ i) (fun ω ↦ (auxU C i ω, txX₁ C i ω)) P :=
    ce_congr (rxY₁ i) _ _ P (fun z ↦ ((z.1, z.2.1, z.2.2.1), z.2.2.2))
      (fun z ↦ (z.1.1, z.1.2.1, z.1.2.2, z.2)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hweak := hW.condEntropyRVReal_rxY₁_auxU_le C i
  change condEntropyRVReal (rxY₁ i) (rxY₁Prefix i) P -
      condEntropyRVReal (rxY₁ i) (fun ω ↦ (rxY₁Prefix i ω, (msgW₀ ω, txX₁Vec C ω))) P ≤ _
  linarith

omit [MeasurableSpace X₂] [MeasurableSingletonClass X₂] in
/-- Non-asymptotic Fano + single-letter converse for $R_0$ (`ISIT_ver.tex:136-150`). -/
theorem IsWeakInterferenceChannel.mul_blockRate_msgW₀_le_sum_dmcR0Info [NeZero n]
    [Fintype X₁] [Fintype Y₁] [Fintype Y₂]
    {W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)} (hW : IsWeakInterferenceChannel W)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    (n : ℝ) * (1 - errProb₀ W C) * blockRate M₀ n ≤
      (∑ i : Fin n, dmcR0Info (auxU C i) auxV (txX₁ C i) (rxY₁ i) (codeMeasure W C)) +
        Real.binEntropy (errProb₀ W C) := by
  set P := codeMeasure W C
  have hf := (ce_le_factor msgW₀ (fun ω ↦ (rxY₁Vec ω, msgW₁ ω)) rxY₁Vec P Prod.fst
    (fun _ ↦ rfl)).trans (condEntropyRVReal_le_binEntropy_add_mul_log_card aem aem
      (Measurable.of_discrete (f := fun y ↦ (C.dec₁ y).1)))
  rw [← errProb₀_def, ← condEntropyRVReal_msgW₀_msgW₁ W C,
    condEntropyRVReal_msgW₀_msgW₁_eq_mul_blockRate W C] at hf
  have hmi := condMutualInfoRVReal_eq_cond_sub (P := P) (U := msgW₀) (V := rxY₁Vec) (W := msgW₁)
    aem aem aem
  rw [condEntropyRVReal_msgW₀_msgW₁_eq_mul_blockRate W C] at hmi
  linarith [hW.condMutualInfoRVReal_msgW₀_rxY₁Vec_le_sum C]

/-- Non-asymptotic Fano + single-letter converse for $R_2$ (`ISIT_ver.tex:153-161`). -/
theorem mul_blockRate_msgW₂_le_sum_dmcR2Info [NeZero n]
    [Fintype X₁] [Fintype X₂] [Finite Y₁] [Fintype Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    (n : ℝ) * (1 - errProb₂ W C) * blockRate M₂ n ≤
      (∑ i : Fin n, dmcR2Info (auxU C i) (txX₁ C i) (txX₂ C i) (rxY₂ i) (codeMeasure W C)) +
        Real.binEntropy (errProb₂ W C) := by
  set P := codeMeasure W C
  have hf := (ce_le_factor msgW₂ (fun ω ↦ (rxY₂Vec ω, msgW₀ ω)) rxY₂Vec P Prod.fst
    (fun _ ↦ rfl)).trans (condEntropyRVReal_le_binEntropy_add_mul_log_card aem aem
      (Measurable.of_discrete (f := C.dec₂)))
  rw [← errProb₂_def, ← condEntropyRVReal_msgW₂_msgW₀ W C,
    condEntropyRVReal_msgW₂_msgW₀_eq_mul_blockRate W C] at hf
  have hmi := condMutualInfoRVReal_eq_cond_sub (P := P) (U := msgW₂) (V := rxY₂Vec) (W := msgW₀)
    aem aem aem
  rw [condEntropyRVReal_msgW₂_msgW₀_eq_mul_blockRate W C] at hmi
  linarith [condMutualInfoRVReal_msgW₂_rxY₂Vec_le_sum W C]

omit [MeasurableSpace X₂] [MeasurableSingletonClass X₂] in
/-- Non-asymptotic Fano + single-letter converse for $R_0 + R_1$ (`ISIT_ver.tex:165-189`). -/
theorem IsWeakInterferenceChannel.mul_add_blockRate_le_sum_dmcSumRateInfo [NeZero n]
    [Finite X₁] [Finite Y₁] [Finite Y₂]
    {W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)} (hW : IsWeakInterferenceChannel W)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    (n : ℝ) * ((1 - errProb₀ W C) * blockRate M₀ n + (1 - errProb₁ W C) * blockRate M₁ n) ≤
      (∑ i : Fin n, dmcSumRateInfo (auxU C i) (txX₁ C i) (rxY₁ i) (codeMeasure W C)) +
        (Real.binEntropy (errProb₀ W C) + Real.binEntropy (errProb₁ W C)) := by
  let _ : Fintype X₁ := Fintype.ofFinite X₁; let _ : Fintype Y₁ := Fintype.ofFinite Y₁
  let _ : Fintype Y₂ := Fintype.ofFinite Y₂; set P := codeMeasure W C
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hf0 := condEntropyRVReal_le_binEntropy_add_mul_log_card (P := P) (U := msgW₀) (V := rxY₁Vec)
    aem aem (Measurable.of_discrete (f := fun y ↦ (C.dec₁ y).1))
  rw [← errProb₀_def, show Real.log (M₀ : ℝ) = (n : ℝ) * blockRate M₀ n by
    rw [blockRate_def, mul_div_cancel₀ _ hn]] at hf0
  have hf1 := condEntropyRVReal_le_binEntropy_add_mul_log_card (P := P) (U := msgW₁) (V := rxY₁Vec)
    aem aem (Measurable.of_discrete (f := fun y ↦ (C.dec₁ y).2))
  rw [← errProb₁_def, show Real.log (M₁ : ℝ) = (n : ℝ) * blockRate M₁ n by
    rw [blockRate_def, mul_div_cancel₀ _ hn]] at hf1
  have hprod := condEntropyRVReal_prod_left (P := P) (U := msgW₀) (V := msgW₁) (W := rxY₁Vec)
    aem aem aem
  have hdrop := condEntropyRVReal_prod_right_le (P := P) (U := msgW₀) (V := msgW₁) (W := rxY₁Vec)
    aem aem aem
  have hmi1 := toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P)
    (U := fun ω ↦ (msgW₀ ω, msgW₁ ω)) (V := rxY₁Vec) aem aem
  have hmi2 := toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P)
    (U := rxY₁Vec) (V := fun ω ↦ (msgW₀ ω, msgW₁ ω)) aem aem
  have hcomm := mutualInfoRV_comm (P := P) (X := fun ω ↦ (msgW₀ ω, msgW₁ ω)) (Y := rxY₁Vec) aem aem
  rw [hcomm, shannonEntropyRVReal_msgW₀_msgW₁_eq_mul_blockRate W C] at hmi1
  linarith [hW.toReal_mutualInfoRV_msgW₀_msgW₁_rxY₁Vec_le_sum C]

private lemma mem_convexHull_dmcOuterBoundBaseUnion_of_le_avg [NeZero n]
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂)
    (r₀ r₁ r₂ : ℝ)
    (hr₀ : r₀ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, dmcR0Info (auxU C i) auxV (txX₁ C i) (rxY₁ i)
      (codeMeasure W C))
    (hr₁ : r₀ + r₁ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, dmcSumRateInfo (auxU C i) (txX₁ C i) (rxY₁ i)
      (codeMeasure W C))
    (hr₂ : r₂ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, dmcR2Info (auxU C i) (txX₁ C i) (txX₂ C i) (rxY₂ i)
      (codeMeasure W C)) :
    (r₀, r₁, r₂) ∈ convexHull ℝ (dmcOuterBoundBaseUnion W) := by
  set P := codeMeasure W C
  let I₀ : Fin n → ℝ := fun i ↦ dmcR0Info (auxU C i) auxV (txX₁ C i) (rxY₁ i) P
  let I₁ : Fin n → ℝ := fun i ↦ dmcSumRateInfo (auxU C i) (txX₁ C i) (rxY₁ i) P
  let I₂ : Fin n → ℝ := fun i ↦ dmcR2Info (auxU C i) (txX₁ C i) (txX₂ C i) (rxY₂ i) P
  let avg₀ : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, I₀ i
  let avg₁ : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, I₁ i
  let avg₂ : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, I₂ i
  let pt : Fin n → ℝ × ℝ × ℝ := fun i ↦
    (r₀ + I₀ i - avg₀, r₁ + (I₁ i - avg₁) - (I₀ i - avg₀), r₂ + I₂ i - avg₂)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ (n : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr hn_pos.le
  have hw_sum : (∑ _i ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_ne]
  have hpt_mem : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      pt i ∈ convexHull ℝ (dmcOuterBoundBaseUnion W) := fun i _ ↦
    subset_convexHull ℝ _ ⟨_, _, _, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      P, inferInstance, auxU C i, auxV, txX₁ C i, txX₂ C i, rxY₁ i, rxY₂ i,
      isDMCOuterAuxiliary_auxU_auxV W C i,
      ⟨by dsimp [pt, I₀, avg₀]; linarith, by dsimp [pt, I₁, avg₁]; linarith,
       by dsimp [pt, I₂, avg₂]; linarith⟩⟩
  have hconv := (convex_convexHull ℝ (dmcOuterBoundBaseUnion W)).sum_mem hw_nn hw_sum hpt_mem
  have havg_eq : ∀ f : Fin n → ℝ,
      (∑ i : Fin n, (n : ℝ)⁻¹ * (f i - (n : ℝ)⁻¹ * ∑ j : Fin n, f j)) = 0 := fun f ↦ by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul, sub_self,
      mul_zero]
  have hsum_eq : (∑ i : Fin n, (n : ℝ)⁻¹ • pt i) = (r₀, r₁, r₂) := by
    ext1
    · simp only [Prod.fst_sum, Prod.smul_mk, smul_eq_mul, pt]
      rw [show (∑ i : Fin n, (n : ℝ)⁻¹ * (r₀ + I₀ i - avg₀)) =
          (∑ _i : Fin n, (n : ℝ)⁻¹ * r₀) + ∑ i : Fin n, (n : ℝ)⁻¹ * (I₀ i - avg₀) by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        havg_eq I₀, add_zero, ← Finset.sum_mul, hw_sum, one_mul]
    · ext1
      · simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, smul_eq_mul, pt]
        rw [show (∑ i : Fin n, (n : ℝ)⁻¹ * (r₁ + (I₁ i - avg₁) - (I₀ i - avg₀))) =
            (∑ _i : Fin n, (n : ℝ)⁻¹ * r₁) + (∑ i : Fin n, (n : ℝ)⁻¹ * (I₁ i - avg₁)) -
              ∑ i : Fin n, (n : ℝ)⁻¹ * (I₀ i - avg₀) by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          havg_eq I₁, havg_eq I₀, add_zero, sub_zero, ← Finset.sum_mul, hw_sum, one_mul]
      · simp only [Prod.snd_sum, Prod.smul_mk, smul_eq_mul, pt]
        rw [show (∑ i : Fin n, (n : ℝ)⁻¹ * (r₂ + I₂ i - avg₂)) =
            (∑ _i : Fin n, (n : ℝ)⁻¹ * r₂) + ∑ i : Fin n, (n : ℝ)⁻¹ * (I₂ i - avg₂) by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          havg_eq I₂, add_zero, ← Finset.sum_mul, hw_sum, one_mul]
  rwa [hsum_eq] at hconv

private def invSuccSeq (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

/-- Every achievable rate triple for a weak-interference discrete memoryless partially cognitive
radio channel lies in `dmcOuterBoundRegion W μ`. -/
theorem IsWeakInterferenceChannel.mem_dmcOuterBoundRegion_of_isAchievable
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)} (hW : IsWeakInterferenceChannel W)
    {μ : ℝ} {R : ℝ × ℝ × ℝ} (hR : IsAchievableDMCRate W μ R) :
    R ∈ dmcOuterBoundRegion W μ := by
  obtain ⟨hR0, hR1, hR2, hμ, hach⟩ := hR; refine ⟨?_, hμ⟩
  have hseq_pos : ∀ k, 0 < invSuccSeq k := fun k ↦ by dsimp [invSuccSeq]; positivity
  have hseq_lt_one : ∀ k, invSuccSeq k ≤ 1 := fun k ↦ by
    dsimp [invSuccSeq]; rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hseq_tendsto : Filter.Tendsto invSuccSeq Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hchoice : ∀ k : ℕ, ∃ (pt : ℝ × ℝ × ℝ) (e₀ e₁ e₂ : ℝ),
      pt ∈ convexHull ℝ (dmcOuterBoundBaseUnion W) ∧
      0 ≤ e₀ ∧ e₀ ≤ invSuccSeq k ∧ 0 ≤ e₁ ∧ e₁ ≤ invSuccSeq k ∧ 0 ≤ e₂ ∧ e₂ ≤ invSuccSeq k ∧
      |pt.1 - R.1| ≤ invSuccSeq k * (R.1 + 1) + Real.binEntropy e₀ ∧
      |pt.2.1 - R.2.1| ≤ invSuccSeq k * (R.2.1 + 1) + Real.binEntropy e₁ ∧
      |pt.2.2 - R.2.2| ≤ invSuccSeq k * (R.2.2 + 1) + Real.binEntropy e₂ := by
    intro k
    obtain ⟨n, M₀, M₁, M₂, hn, hM₀, hM₁, hM₂, C, hbr0, hbr1, hbr2, he0, he1, he2⟩ :=
      hach (invSuccSeq k) (hseq_pos k)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hinv_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_pos.le
    have hinv_le1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (NeZero.pos n))
    have he0_nn : 0 ≤ errProb₀ W C := measureReal_nonneg
    have he1_nn : 0 ≤ errProb₁ W C := measureReal_nonneg
    have he2_nn : 0 ≤ errProb₂ W C := measureReal_nonneg
    have hb0_nn := Real.binEntropy_nonneg he0_nn (he0.trans (hseq_lt_one k))
    have hb1_nn := Real.binEntropy_nonneg he1_nn (he1.trans (hseq_lt_one k))
    have hb2_nn := Real.binEntropy_nonneg he2_nn (he2.trans (hseq_lt_one k))
    let r₀ := (1 - invSuccSeq k) * (R.1 - invSuccSeq k) -
      (n : ℝ)⁻¹ * Real.binEntropy (errProb₀ W C)
    let r₁ := (1 - invSuccSeq k) * (R.2.1 - invSuccSeq k) -
      (n : ℝ)⁻¹ * Real.binEntropy (errProb₁ W C)
    let r₂ := (1 - invSuccSeq k) * (R.2.2 - invSuccSeq k) -
      (n : ℝ)⁻¹ * Real.binEntropy (errProb₂ W C)
    have h1_sub : 0 ≤ 1 - invSuccSeq k := sub_nonneg.mpr (hseq_lt_one k)
    have hbr_nn : ∀ (M : ℕ) [NeZero M], 0 ≤ blockRate M n := fun M _ ↦
      div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (NeZero.pos M))) hn_pos.le
    have hm0 := (mul_le_mul_of_nonneg_left hbr0 h1_sub).trans
      (mul_le_mul_of_nonneg_right (show 1 - invSuccSeq k ≤ 1 - errProb₀ W C by linarith)
        (hbr_nn M₀))
    have hm1 := (mul_le_mul_of_nonneg_left hbr1 h1_sub).trans
      (mul_le_mul_of_nonneg_right (show 1 - invSuccSeq k ≤ 1 - errProb₁ W C by linarith)
        (hbr_nn M₁))
    have hm2 := (mul_le_mul_of_nonneg_left hbr2 h1_sub).trans
      (mul_le_mul_of_nonneg_right (show 1 - invSuccSeq k ≤ 1 - errProb₂ W C by linarith)
        (hbr_nn M₂))
    have hc0 := mul_le_mul_of_nonneg_left (hW.mul_blockRate_msgW₀_le_sum_dmcR0Info C) hinv_nn
    rw [mul_assoc, inv_mul_cancel_left₀ hn_pos.ne', mul_add] at hc0
    have hc1 := mul_le_mul_of_nonneg_left (hW.mul_add_blockRate_le_sum_dmcSumRateInfo C) hinv_nn
    rw [inv_mul_cancel_left₀ hn_pos.ne', mul_add, mul_add] at hc1
    have hc2 := mul_le_mul_of_nonneg_left (mul_blockRate_msgW₂_le_sum_dmcR2Info W C) hinv_nn
    rw [mul_assoc, inv_mul_cancel_left₀ hn_pos.ne', mul_add] at hc2
    have hmem := mem_convexHull_dmcOuterBoundBaseUnion_of_le_avg W C r₀ r₁ r₂
      (by dsimp [r₀]; linarith) (by dsimp [r₀, r₁]; linarith) (by dsimp [r₂]; linarith)
    have h_abs : ∀ (Rt b B : ℝ), 0 ≤ Rt → 0 ≤ b → b ≤ B →
        |((1 - invSuccSeq k) * (Rt - invSuccSeq k) - b) - Rt| ≤ invSuccSeq k * (Rt + 1) + B := by
      intro Rt b B hRt hb hbs
      have hsq : 0 ≤ invSuccSeq k * invSuccSeq k := mul_nonneg (hseq_pos k).le (hseq_pos k).le
      have hle1 : invSuccSeq k * invSuccSeq k ≤ invSuccSeq k * 1 :=
        mul_le_mul_of_nonneg_left (hseq_lt_one k) (hseq_pos k).le
      have hmul : 0 ≤ invSuccSeq k * Rt := mul_nonneg (hseq_pos k).le hRt
      rw [abs_le]; constructor <;> linarith
    exact ⟨(r₀, r₁, r₂), errProb₀ W C, errProb₁ W C, errProb₂ W C, hmem,
      he0_nn, he0, he1_nn, he1, he2_nn, he2,
      h_abs R.1 _ _ hR0 (mul_nonneg hinv_nn hb0_nn) (by nlinarith),
      h_abs R.2.1 _ _ hR1 (mul_nonneg hinv_nn hb1_nn) (by nlinarith),
      h_abs R.2.2 _ _ hR2 (mul_nonneg hinv_nn hb2_nn) (by nlinarith)⟩
  choose pt e₀ e₁ e₂ hpt_mem he0_nn he0 he1_nn he1 he2_nn he2 hpt0 hpt1 hpt2 using hchoice
  have hcont_bin : Continuous Real.binEntropy := by fun_prop
  have htend : ∀ (f e : ℕ → ℝ) (c : ℝ), (∀ k, 0 ≤ e k) → (∀ k, e k ≤ invSuccSeq k) →
      (∀ k, |f k - c| ≤ invSuccSeq k * (c + 1) + Real.binEntropy (e k)) →
      Filter.Tendsto f Filter.atTop (nhds c) := fun f e c h0 h1 hle ↦ by
    have hb : Filter.Tendsto (fun k ↦ Real.binEntropy (e k)) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, Real.binEntropy_zero] using
        (hcont_bin.tendsto 0).comp (squeeze_zero h0 h1 hseq_tendsto)
    have hbd : Filter.Tendsto (fun k ↦ invSuccSeq k * (c + 1) + Real.binEntropy (e k))
        Filter.atTop (nhds 0) := by simpa using (hseq_tendsto.mul_const (c + 1)).add hb
    rw [← tendsto_sub_nhds_zero_iff]
    exact squeeze_zero_norm' (Eventually.of_forall fun k ↦ by simpa [Real.norm_eq_abs] using hle k)
      hbd
  have hpt_tendsto : Filter.Tendsto pt Filter.atTop (nhds R) := by
    rw [Prod.tendsto_iff, Prod.tendsto_iff]
    exact ⟨htend _ e₀ R.1 he0_nn he0 hpt0, htend _ e₁ R.2.1 he1_nn he1 hpt1,
      htend _ e₂ R.2.2 he2_nn he2 hpt2⟩
  exact mem_closure_of_tendsto hpt_tendsto (Eventually.of_forall hpt_mem)

/-- **Theorem 1** (`\label{main}`, `ISIT_ver.tex:116-192`):
For any discrete memoryless partially cognitive radio channel $W$ satisfying the weak interference
condition `IsWeakInterferenceChannel W`, the capacity region `dmcCapacityRegion W μ` is contained
in the single-letter outer bound region `dmcOuterBoundRegion W μ`. -/
theorem theorem1_dmc_outer_bound [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)} (hW : IsWeakInterferenceChannel W) (μ : ℝ) :
    dmcCapacityRegion W μ ⊆ dmcOuterBoundRegion W μ := by
  rw [dmcCapacityRegion_def]
  exact closure_minimal (fun _ hR ↦ hW.mem_dmcOuterBoundRegion_of_isAchievable hR)
    (isClosed_dmcOuterBoundRegion W μ)

end Theorem1Converse

/-! ### 4. Concrete Non-Vacuity Witness on `Bool × Bool` -/

section ConcreteWitness

/-- Concrete binary weak-interference discrete memoryless channel on `Bool × Bool`. -/
abbrev concreteWeakBoolDMC : DiscreteChannel (Bool × Bool) (Bool × Bool) :=
  fun x ↦ PMF.pure x

/-- `concreteWeakBoolDMC` satisfies `IsWeakInterferenceChannel`. -/
theorem isWeakInterferenceChannel_concreteWeakBoolDMC :
    IsWeakInterferenceChannel concreteWeakBoolDMC := by
  refine ⟨fun _ x₂ y₂ ↦ if y₂ = x₂ then 1 else 0,
    fun x₁ _ y₁ ↦ if y₁ = x₁ then 1 else 0, fun x₁ x₂ y₁ y₂ ↦ ?_⟩
  rw [concreteWeakBoolDMC, PMF.pure_apply]
  by_cases h1 : y₁ = x₁ <;> by_cases h2 : y₂ = x₂ <;> simp [h1, h2]

/-- Concrete length-$1$ binary partially cognitive code with $M_0 = M_1 = M_2 = 2$. -/
def concreteBoolCognitiveCode : PartiallyCognitiveCode 2 2 2 1 Bool Bool Bool Bool where
  enc₁ w _ := decide (w.1 = 1)
  enc₂ w _ := decide (w.2 = 1)
  dec₁ y := (if y 0 then 1 else 0, 0)
  dec₂ y := if y 0 then 1 else 0

/-- Non-vacuity verification that `concreteWeakBoolDMC` and `concreteBoolCognitiveCode` satisfy
Lemma 1, the auxiliary constraints of Theorem 1, and Theorem 1's capacity outer bound. -/
theorem concreteWeakBoolDMC_lemma1_and_theorem1 :
    IsWeakInterferenceChannel concreteWeakBoolDMC ∧
      IsDiscreteMarkovChain (fun ω ↦ (msgW₀ ω, msgW₁ ω))
        (fun ω ↦ (msgW₀ ω, txX₁Vec concreteBoolCognitiveCode ω))
        rxY₁Vec (codeMeasure concreteWeakBoolDMC concreteBoolCognitiveCode) ∧
      IsDiscreteMarkovChain (fun ω ↦ (msgW₀ ω, msgW₂ ω))
        (fun ω ↦ (msgW₀ ω, txX₂Vec concreteBoolCognitiveCode ω))
        rxY₂Vec (codeMeasure concreteWeakBoolDMC concreteBoolCognitiveCode) ∧
      IsDMCOuterAuxiliary concreteWeakBoolDMC
        (codeMeasure concreteWeakBoolDMC concreteBoolCognitiveCode)
        (auxU concreteBoolCognitiveCode 0) auxV
        (txX₁ concreteBoolCognitiveCode 0) (txX₂ concreteBoolCognitiveCode 0)
        (rxY₁ 0) (rxY₂ 0) ∧
      (0, 0, 0) ∈ dmcOuterBoundRegion concreteWeakBoolDMC 1 ∧
      dmcCapacityRegion concreteWeakBoolDMC 1 ⊆ dmcOuterBoundRegion concreteWeakBoolDMC 1 := by
  refine ⟨isWeakInterferenceChannel_concreteWeakBoolDMC,
    lemma1_markov_user1 concreteWeakBoolDMC concreteBoolCognitiveCode,
    lemma1_markov_user2 concreteWeakBoolDMC concreteBoolCognitiveCode,
    isDMCOuterAuxiliary_auxU_auxV concreteWeakBoolDMC concreteBoolCognitiveCode 0,
    ?_, theorem1_dmc_outer_bound isWeakInterferenceChannel_concreteWeakBoolDMC 1⟩
  refine dmcOuterBoundSlice_subset_dmcOuterBoundRegion
    (isDMCOuterAuxiliary_auxU_auxV concreteWeakBoolDMC concreteBoolCognitiveCode 0) 1
    ⟨⟨condMutualInfoRVReal_nonneg aem aem aem, by simp [dmcSumRateInfo_def, ENNReal.toReal_nonneg],
      condMutualInfoRVReal_nonneg aem aem aem⟩, by norm_num⟩

end ConcreteWitness

end Papers.arxiv_0812_4985

end
