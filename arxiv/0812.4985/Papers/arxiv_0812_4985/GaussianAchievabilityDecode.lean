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

public import Papers.arxiv_0812_4985.GaussianCodingTools

/-!
# Random Superposition + Costa Dirty-Paper Coding Ensemble and Typicality Bounds

Implements the random Gaussian superposition and Costa dirty-paper coding ensemble, per-codeword
power-truncated encoders, two-stage sequential decoders at both receivers, measurability lemmas,
and good-event typicality + Costa covering probability bounds for Theorem 3
(`ISIT_ver.tex:373-425`) of G. Chung, S. Sridharan, S. Vishwanath, and C. S. Hwang,
*"On the Capacity of Partially Cognitive Radios"*, `arXiv:0812.4985v1`, under standard Lean axioms.

## Main declarations

- **Algebraic and probability helpers**: `sq_norm_linComb4_dev_le`, `costa_mmse_identities`,
  `measurePreserving_eval_pair`, `probReal_preimage_eq`, `probReal_pair_le_of_fiber_le`,
  `measureReal_iUnion_fintype_le`, `integral_avg_fiber_le`, `probReal_wrongCodeword_ball_le`.
- **Random codebook ensemble**: `CodeParams`, `CodeParams.Codebook`, `CodeParams.codebookMeasure`,
  `CodeParams.codeOf`, `CodeParams.power₁_codeOf`, `CodeParams.power₂_codeOf`,
  `CodeParams.measurable_codeOf_dec₁`, `CodeParams.measurable_codeOf_dec₂`.
- **Good-event typicality and margins**: `CodeParams.GoodEvent`,
  `CodeParams.goodEvent_costaX₂₂_props`, `CodeParams.probReal_not_goodEvent_le`,
  `CodeParams.Margins`, `CodeParams.goodEvent_enc_eq`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_0812_4985

/-! ### 1. Algebraic and Measure-Theoretic Helpers -/

section Helpers

/-- Squared-norm deviation bound for a linear combination of four approximately orthogonal
vectors with known norm deviations. -/
theorem sq_norm_linComb4_dev_le {n : ℕ} {Q δ δ₀ : ℝ} (hδ : 0 ≤ δ)
    {c₀ c₁ x z : Fin n → ℝ}
    (hc₀ : |(∑ i : Fin n, (c₀ i) ^ 2) - (n : ℝ)| ≤ (n : ℝ) * δ₀)
    (hc₁ : |(∑ i : Fin n, (c₁ i) ^ 2) - (n : ℝ)| ≤ (n : ℝ) * δ₀)
    (hx : |(∑ i : Fin n, (x i) ^ 2) - (n : ℝ) * Q| ≤ (n : ℝ) * δ)
    (hz : |(∑ i : Fin n, (z i) ^ 2) - (n : ℝ)| ≤ (n : ℝ) * δ₀)
    (h01 : |∑ i : Fin n, c₁ i * c₀ i| ≤ (n : ℝ) * δ₀)
    (h0x : |∑ i : Fin n, x i * c₀ i| ≤ (n : ℝ) * δ)
    (h1x : |∑ i : Fin n, c₁ i * x i| ≤ (n : ℝ) * δ₀)
    (h0z : |∑ i : Fin n, z i * c₀ i| ≤ (n : ℝ) * δ₀)
    (h1z : |∑ i : Fin n, z i * c₁ i| ≤ (n : ℝ) * δ₀)
    (hxz : |∑ i : Fin n, z i * x i| ≤ (n : ℝ) * δ₀)
    (α₀ α₁ αx αz : ℝ) :
    |(∑ i : Fin n, (α₀ * c₀ i + α₁ * c₁ i + αx * x i + αz * z i) ^ 2) -
        (n : ℝ) * (α₀ ^ 2 + α₁ ^ 2 + αx ^ 2 * Q + αz ^ 2)| ≤
      (n : ℝ) * ((|α₀| + |α₁| + |αx| + |αz|) ^ 2 * max δ δ₀) := by
  set m := max δ δ₀
  have hδm : δ ≤ m := le_max_left _ _
  have hδ₀m : δ₀ ≤ m := le_max_right _ _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm : 0 ≤ m := le_trans hδ hδm
  have hexp : (∑ i : Fin n, (α₀ * c₀ i + α₁ * c₁ i + αx * x i + αz * z i) ^ 2) -
      (n : ℝ) * (α₀ ^ 2 + α₁ ^ 2 + αx ^ 2 * Q + αz ^ 2) =
      α₀ ^ 2 * ((∑ i, (c₀ i) ^ 2) - (n : ℝ)) +
      α₁ ^ 2 * ((∑ i, (c₁ i) ^ 2) - (n : ℝ)) +
      αx ^ 2 * ((∑ i, (x i) ^ 2) - (n : ℝ) * Q) +
      αz ^ 2 * ((∑ i, (z i) ^ 2) - (n : ℝ)) +
      2 * (α₀ * α₁) * (∑ i, c₁ i * c₀ i) +
      2 * (α₀ * αx) * (∑ i, x i * c₀ i) +
      2 * (α₁ * αx) * (∑ i, c₁ i * x i) +
      2 * (α₀ * αz) * (∑ i, z i * c₀ i) +
      2 * (α₁ * αz) * (∑ i, z i * c₁ i) +
      2 * (αx * αz) * (∑ i, z i * x i) := by
    have hpt : ∀ i : Fin n, (α₀ * c₀ i + α₁ * c₁ i + αx * x i + αz * z i) ^ 2 =
        α₀ ^ 2 * (c₀ i) ^ 2 + α₁ ^ 2 * (c₁ i) ^ 2 + αx ^ 2 * (x i) ^ 2 + αz ^ 2 * (z i) ^ 2 +
        2 * (α₀ * α₁) * (c₁ i * c₀ i) + 2 * (α₀ * αx) * (x i * c₀ i) +
        2 * (α₁ * αx) * (c₁ i * x i) + 2 * (α₀ * αz) * (z i * c₀ i) +
        2 * (α₁ * αz) * (z i * c₁ i) + 2 * (αx * αz) * (z i * x i) := fun i ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [hexp]
  have hb {a b : ℝ} (hb_le : |b| ≤ (n : ℝ) * m) : |a * b| ≤ |a| * ((n : ℝ) * m) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb_le (abs_nonneg a)
  have h1 := hb (a := α₀ ^ 2) (hc₀.trans (mul_le_mul_of_nonneg_left hδ₀m hn))
  have h2 := hb (a := α₁ ^ 2) (hc₁.trans (mul_le_mul_of_nonneg_left hδ₀m hn))
  have h3 := hb (a := αx ^ 2) (hx.trans (mul_le_mul_of_nonneg_left hδm hn))
  have h4 := hb (a := αz ^ 2) (hz.trans (mul_le_mul_of_nonneg_left hδ₀m hn))
  have h5 := hb (a := 2 * (α₀ * α₁)) (h01.trans (mul_le_mul_of_nonneg_left hδ₀m hn))
  have h6 := hb (a := 2 * (α₀ * αx)) (h0x.trans (mul_le_mul_of_nonneg_left hδm hn))
  have h7 := hb (a := 2 * (α₁ * αx)) (h1x.trans (mul_le_mul_of_nonneg_left hδ₀m hn))
  have h8 := hb (a := 2 * (α₀ * αz)) (h0z.trans (mul_le_mul_of_nonneg_left hδ₀m hn))
  have h9 := hb (a := 2 * (α₁ * αz)) (h1z.trans (mul_le_mul_of_nonneg_left hδ₀m hn))
  have h10 := hb (a := 2 * (αx * αz)) (hxz.trans (mul_le_mul_of_nonneg_left hδ₀m hn))
  simp only [abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1 h2 h3 h4 h5
  simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h6 h7 h8 h9 h10
  have htri10 : ∀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ,
      |t₁ + t₂ + t₃ + t₄ + t₅ + t₆ + t₇ + t₈ + t₉ + t₁₀| ≤
        |t₁| + |t₂| + |t₃| + |t₄| + |t₅| + |t₆| + |t₇| + |t₈| + |t₉| + |t₁₀| := by
    intro t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀
    linarith [abs_add_le (t₁ + t₂ + t₃ + t₄ + t₅ + t₆ + t₇ + t₈ + t₉) t₁₀,
      abs_add_le (t₁ + t₂ + t₃ + t₄ + t₅ + t₆ + t₇ + t₈) t₉,
      abs_add_le (t₁ + t₂ + t₃ + t₄ + t₅ + t₆ + t₇) t₈,
      abs_add_le (t₁ + t₂ + t₃ + t₄ + t₅ + t₆) t₇, abs_add_le (t₁ + t₂ + t₃ + t₄ + t₅) t₆,
      abs_add_le (t₁ + t₂ + t₃ + t₄) t₅, abs_add_le (t₁ + t₂ + t₃) t₄,
      abs_add_le (t₁ + t₂) t₃, abs_add_le t₁ t₂]
  refine (htri10 _ _ _ _ _ _ _ _ _ _).trans ?_
  simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsq : (|α₀| ^ 2 + |α₁| ^ 2 + |αx| ^ 2 + |αz| ^ 2 +
      2 * (|α₀| * |α₁|) + 2 * (|α₀| * |αx|) + 2 * (|α₁| * |αx|) +
      2 * (|α₀| * |αz|) + 2 * (|α₁| * |αz|) + 2 * (|αx| * |αz|)) * ((n : ℝ) * m) =
      (n : ℝ) * ((|α₀| + |α₁| + |αx| + |αz|) ^ 2 * m) := by ring
  linarith

/-- Exact Costa MMSE algebraic identities for the dirty-paper inflation factor
$\gamma = Q / (Q + 1)$ and decoding gain $g_u = \gamma V_y / v_u$. -/
theorem costa_mmse_identities {Q lam : ℝ} (hQ : 0 < Q) :
    let γ := Q / (Q + 1)
    let v_u := Q + γ ^ 2 * lam ^ 2
    let V_y := Q + 1 + lam ^ 2
    let g_u := γ * V_y / v_u
    0 < γ ∧ 0 < v_u ∧ 0 < V_y ∧ 0 < g_u ∧
      (1 - g_u) ^ 2 * Q + (1 - g_u * γ) ^ 2 * lam ^ 2 + 1 = g_u ∧
      V_y / g_u = (1 + Q) * (v_u / Q) := by
  intro γ v_u V_y g_u
  have hQ1 : 0 < Q + 1 := by linarith
  have hγ : 0 < γ := div_pos hQ hQ1
  have hv_u : 0 < v_u := by dsimp only [v_u]; positivity
  have hV_y : 0 < V_y := by dsimp only [V_y]; positivity
  have hg_u : 0 < g_u := div_pos (mul_pos hγ hV_y) hv_u
  refine ⟨hγ, hv_u, hV_y, hg_u, ?_, ?_⟩
  · dsimp only [g_u, v_u, V_y, γ]
    have hv_ne : Q + (Q / (Q + 1)) ^ 2 * lam ^ 2 ≠ 0 := hv_u.ne'
    field_simp [hQ1.ne', hv_ne]
    ring
  · dsimp only [g_u, v_u, V_y, γ]
    have hv_ne : Q + (Q / (Q + 1)) ^ 2 * lam ^ 2 ≠ 0 := hv_u.ne'
    field_simp [hQ.ne', hQ1.ne', hV_y.ne', hv_ne]
    ring

/-- Evaluating a product probability measure at two distinct coordinates `i ≠ j` preserves the
two-fold product measure `μ.prod μ`. -/
theorem measurePreserving_eval_pair {ι : Type*} [Fintype ι]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {i j : ι} (hij : i ≠ j) :
    MeasurePreserving (fun f : ι → α ↦ (f i, f j))
      (Measure.pi fun _ : ι ↦ μ) (μ.prod μ) := by
  classical
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hs.prod ht)]
  let r : ι → Set α := fun k ↦ if k = i then s else if k = j then t else Set.univ
  have hpre : (fun f : ι → α ↦ (f i, f j)) ⁻¹' (s ×ˢ t) = Set.univ.pi r := by
    ext f
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
    constructor
    · rintro ⟨hi, hj⟩ k
      by_cases hki : k = i
      · subst hki; simp [r, hi]
      · by_cases hkj : k = j
        · subst hkj; simp [r, hki, hj]
        · simp [r, hki, hkj]
    · intro h
      exact ⟨by simpa [r] using h i, by simpa [r, hij.symm] using h j⟩
  rw [hpre, Measure.pi_pi]
  have h1 : ∏ k : ι, μ (r k) = μ (r i) * ∏ k ∈ Finset.univ.erase i, μ (r k) :=
    (Finset.mul_prod_erase Finset.univ (fun k ↦ μ (r k)) (Finset.mem_univ i)).symm
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have h2 : ∏ k ∈ Finset.univ.erase i, μ (r k) =
      μ (r j) * ∏ k ∈ (Finset.univ.erase i).erase j, μ (r k) :=
    (Finset.mul_prod_erase _ (fun k ↦ μ (r k)) hj_mem).symm
  have h3 : ∏ k ∈ (Finset.univ.erase i).erase j, μ (r k) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [r, hki, hkj]
  rw [h1, h2, h3, mul_one]; simp [r, hij.symm]

/-- Real-valued measure of a preimage under a measure-preserving map. -/
theorem probReal_preimage_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {S : Set β} (hS : MeasurableSet S) :
    μ.real (f ⁻¹' S) = ν.real S := by
  rw [Measure.real, Measure.real, hf.measure_preimage hS.nullMeasurableSet]

/-- Product-fiber probability bound: if `(X, Y)` has product law `μX × μY` and every `x`-fiber
of a measurable set `S` has `μY`-measure at most `B`, then `P((X, Y) ∈ S) ≤ B`. -/
theorem probReal_pair_le_of_fiber_le {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {μX : Measure α} {μY : Measure β}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    {X : Ω → α} {Y : Ω → β}
    (hXY : MeasurePreserving (fun ω ↦ (X ω, Y ω)) P (μX.prod μY))
    {S : Set (α × β)} (hS : MeasurableSet S) {B : ℝ}
    (hfiber : ∀ x : α, μY.real {y | (x, y) ∈ S} ≤ B) :
    P.real {ω | (X ω, Y ω) ∈ S} ≤ B := by
  have h1 : P.real {ω | (X ω, Y ω) ∈ S} = (μX.prod μY).real S :=
    probReal_preimage_eq hXY hS
  rw [h1, ← integral_prod_measure_real_eq μX μY hS]
  have hint : Integrable (fun x : α ↦ μY.real {y | (x, y) ∈ S}) μX := by
    refine Integrable.of_bound
      (measurable_measure_real_prodMk_left μY hS).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  calc ∫ x, μY.real {y | (x, y) ∈ S} ∂μX
      ≤ ∫ _, B ∂μX := integral_mono hint (integrable_const B) hfiber
    _ = B := by rw [integral_const, probReal_univ, one_smul]

/-- Finite union bound in `Measure.real` over a `Fintype` index set. -/
theorem measureReal_iUnion_fintype_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] (S : ι → Set Ω) :
    μ.real (⋃ i : ι, S i) ≤ ∑ i : ι, μ.real (S i) := by
  have h1 : μ (⋃ i : ι, S i) ≤ ∑ i : ι, μ (S i) := measure_iUnion_fintype_le μ S
  have h2 := ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun i _ ↦ measure_lt_top μ _).ne h1
  rwa [ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ _] at h2

/-- Integrability and expectation bound for a message-averaged fiber probability under a product
probability measure. -/
theorem integral_avg_fiber_le {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype ι] [Nonempty ι] {μ : Measure Ω} {ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : ι → Set (Ω × α)} (hS : ∀ i, MeasurableSet (S i))
    {f : Ω → ℝ} (hf : ∀ ω, f ω = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ν.real {a | (ω, a) ∈ S i})
    {B : ℝ} (hB : ∀ i, (μ.prod ν).real (S i) ≤ B) :
    Integrable f μ ∧ ∫ ω, f ω ∂μ ≤ B := by
  classical
  have hterm : ∀ i : ι, Integrable (fun ω ↦ ν.real {a | (ω, a) ∈ S i}) μ := fun i ↦ by
    refine Integrable.of_bound
      (measurable_measure_real_prodMk_left ν (hS i)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hsum : ∀ s : Finset ι,
      Integrable (fun ω ↦ ∑ i ∈ s, ν.real {a | (ω, a) ∈ S i}) μ ∧
        ∫ ω, (∑ i ∈ s, ν.real {a | (ω, a) ∈ S i}) ∂μ =
          ∑ i ∈ s, ∫ ω, ν.real {a | (ω, a) ∈ S i} ∂μ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | insert a t hat ih =>
      simp_rw [Finset.sum_insert hat]
      exact ⟨(hterm a).add ih.1, by rw [integral_add (hterm a) ih.1, ih.2]⟩
  have hfeq : f = fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ν.real {a | (ω, a) ∈ S i} :=
    funext hf
  have hsum_univ := hsum Finset.univ
  have hf_int : Integrable f μ := by rw [hfeq]; exact hsum_univ.1.const_mul _
  refine ⟨hf_int, ?_⟩
  rw [hfeq, integral_const_mul, hsum_univ.2]
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_le : ∑ i : ι, ∫ ω, ν.real {a | (ω, a) ∈ S i} ∂μ ≤ (Fintype.card ι : ℝ) * B := by
    calc ∑ i : ι, ∫ ω, ν.real {a | (ω, a) ∈ S i} ∂μ
        = ∑ i : ι, (μ.prod ν).real (S i) :=
          Finset.sum_congr rfl fun i _ ↦ integral_prod_measure_real_eq μ ν (hS i)
      _ ≤ ∑ _ : ι, B := Finset.sum_le_sum fun i _ ↦ hB i
      _ = (Fintype.card ι : ℝ) * B := by simp
  calc (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ ω, ν.real {a | (ω, a) ∈ S i} ∂μ
      ≤ (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * B) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = B := inv_mul_cancel_left₀ hcard_pos.ne' B

/-- Wrong-codeword ball-probability bound: if `X` is i.i.d. Gaussian independent of `U` and
`Y = φ(U)`, then `P(‖Y‖² ≥ n B ∧ ‖Y - g X‖² ≤ n A) ≤ (A / B)^{n/2}`. -/
theorem probReal_wrongCodeword_ball_le {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μU : Measure α} [IsProbabilityMeasure μU]
    {n : ℕ} (hn : 1 ≤ n) {v g A B : ℝ} (hv : 0 < v) (hg : g ≠ 0) (hA : 0 < A) (hAB : A < B)
    {U : Ω → α} {X : Ω → Fin n → ℝ} {φ : α → Fin n → ℝ}
    (hUX : MeasurePreserving (fun ω ↦ (U ω, X ω)) P
      (μU.prod (iidGaussianMeasure n v.toNNReal)))
    (hφ : Measurable φ) :
    P.real {ω | (n : ℝ) * B ≤ ∑ i : Fin n, (φ (U ω) i) ^ 2 ∧
      ∑ i : Fin n, (φ (U ω) i - g * X ω i) ^ 2 ≤ (n : ℝ) * A} ≤
      (A / B) ^ ((n : ℝ) / 2) := by
  let S : Set (α × (Fin n → ℝ)) :=
    {q | (n : ℝ) * B ≤ ∑ i : Fin n, (φ q.1 i) ^ 2 ∧
      ∑ i : Fin n, (φ q.1 i - g * q.2 i) ^ 2 ≤ (n : ℝ) * A}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp (hφ.comp measurable_fst)).pow_const 2)).inter
    (measurableSet_le (Finset.measurable_sum _ fun i _ ↦
      (((measurable_pi_apply i).comp (hφ.comp measurable_fst)).sub
        (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))).pow_const 2)
      measurable_const)
  refine probReal_pair_le_of_fiber_le hUX hS fun u ↦ ?_
  by_cases hu : (n : ℝ) * B ≤ ∑ i : Fin n, (φ u i) ^ 2
  · have hset : {x : Fin n → ℝ | (u, x) ∈ S} =
        {x | ∑ i : Fin n, (φ u i - g * x i) ^ 2 ≤ (n : ℝ) * A} := by
      ext x; simp [S, hu]
    rw [hset]
    exact iidGaussian_ball_prob_le hn hv hg hA hAB hu
  · have hset : {x : Fin n → ℝ | (u, x) ∈ S} = ∅ := by ext x; simp [S, hu]
    rw [hset, measureReal_empty]
    have hB : 0 < B := hA.trans hAB
    positivity

end Helpers

/-! ### 2. Random Codebook Ensemble, Encoders, Decoders, and Error Analysis -/

section RandomCodebook

/-- Complete parameter bundle for a single-slice Gaussian superposition + Costa dirty-paper
coding construction (`P₁, P₂, a, b`, amplitudes `s₁₀, s₁₁, s₂₀`, Costa power `Q`, target rates
`r₀, r₁, r₂`, tolerances `δ, δ₀`, and two-stage decoder thresholds `A*, B*`). -/
structure CodeParams where
  /-- Transmitter 1 average power budget $P_1$. -/
  P₁ : ℝ
  /-- Transmitter 2 average power budget $P_2$. -/
  P₂ : ℝ
  /-- Cross-channel gain $a$ from Transmitter 1 to Receiver 2. -/
  a : ℝ
  /-- Cross-channel gain $b$ from Transmitter 2 to Receiver 1. -/
  b : ℝ
  /-- Transmitter 1 amplitude allocated to the common message $W_0$. -/
  s₁₀ : ℝ
  /-- Transmitter 1 amplitude allocated to the private message $W_1$. -/
  s₁₁ : ℝ
  /-- Transmitter 2 amplitude allocated to the common message $W_0$. -/
  s₂₀ : ℝ
  /-- Costa dirty-paper auxiliary power $Q$ for message $W_2$. -/
  Q : ℝ
  /-- Target common-message rate $R_0$. -/
  r₀ : ℝ
  /-- Target legitimate private-message rate $R_1$. -/
  r₁ : ℝ
  /-- Target cognitive private-message rate $R_2$. -/
  r₂ : ℝ
  /-- Costa covering tolerance $\delta$. -/
  δ : ℝ
  /-- Typicality / norm-deviation tolerance $\delta_0$. -/
  δ₀ : ℝ
  /-- Receiver 1 Stage-1 acceptance threshold $A_{11}$ for $W_1$. -/
  A₁₁ : ℝ
  /-- Receiver 1 Stage-1 wrong-codeword lower threshold $B_{11}$. -/
  B₁₁ : ℝ
  /-- Receiver 1 Stage-2 acceptance threshold $A_{10}$ for $W_0$. -/
  A₁₀ : ℝ
  /-- Receiver 1 Stage-2 wrong-codeword lower threshold $B_{10}$. -/
  B₁₀ : ℝ
  /-- Receiver 2 Stage-1 acceptance threshold $A_{21}$ for $W_1$. -/
  A₂₁ : ℝ
  /-- Receiver 2 Stage-1 wrong-codeword lower threshold $B_{21}$. -/
  B₂₁ : ℝ
  /-- Receiver 2 Stage-2 Costa acceptance threshold $A_u$ for $(W_2, \ell)$. -/
  A_u : ℝ
  /-- Receiver 2 Stage-2 Costa wrong-codeword lower threshold $B_u$. -/
  B_u : ℝ

namespace CodeParams

/-- Effective common-message gain $g_0 = s_{10} + b s_{20}$ at Receiver 1. -/
def g₀ (p : CodeParams) : ℝ := p.s₁₀ + p.b * p.s₂₀
theorem g₀_def (p : CodeParams) : p.g₀ = p.s₁₀ + p.b * p.s₂₀ := by rfl

/-- Effective common-message interference gain $\lambda = a s_{10} + s_{20}$ at Receiver 2. -/
def lam (p : CodeParams) : ℝ := p.a * p.s₁₀ + p.s₂₀
theorem lam_def (p : CodeParams) : p.lam = p.a * p.s₁₀ + p.s₂₀ := by rfl

/-- Costa MMSE inflation factor $\gamma = Q / (Q + 1)$. -/
def γ (p : CodeParams) : ℝ := p.Q / (p.Q + 1)
theorem γ_def (p : CodeParams) : p.γ = p.Q / (p.Q + 1) := by rfl

/-- Variance $v_u = Q + \gamma^2 \lambda^2$ of each auxiliary Costa codeword coordinate. -/
def v_u (p : CodeParams) : ℝ := p.Q + p.γ ^ 2 * p.lam ^ 2
theorem v_u_def (p : CodeParams) : p.v_u = p.Q + p.γ ^ 2 * p.lam ^ 2 := by rfl

/-- Residual output variance $V_y = Q + 1 + \lambda^2$ at Receiver 2 after canceling $W_1$. -/
def V_y (p : CodeParams) : ℝ := p.Q + 1 + p.lam ^ 2
theorem V_y_def (p : CodeParams) : p.V_y = p.Q + 1 + p.lam ^ 2 := by rfl

/-- Costa decoding gain $g_u = \gamma V_y / v_u$. -/
def g_u (p : CodeParams) : ℝ := p.γ * p.V_y / p.v_u
theorem g_u_def (p : CodeParams) : p.g_u = p.γ * p.V_y / p.v_u := by rfl

/-- Effective noise variance $\sigma_{10}^2 = 1 + b^2 Q$ at Receiver 1 Stage 2. -/
def σ₁₀sq (p : CodeParams) : ℝ := 1 + p.b ^ 2 * p.Q
theorem σ₁₀sq_def (p : CodeParams) : p.σ₁₀sq = 1 + p.b ^ 2 * p.Q := by rfl

/-- Effective interference-plus-noise variance $\sigma_{11}^2 = 1 + g_0^2 + b^2 Q$ at
Receiver 1 Stage 1. -/
def σ₁₁sq (p : CodeParams) : ℝ := 1 + p.g₀ ^ 2 + p.b ^ 2 * p.Q
theorem σ₁₁sq_def (p : CodeParams) : p.σ₁₁sq = 1 + p.g₀ ^ 2 + p.b ^ 2 * p.Q := by rfl

/-- Total output variance $V_1 = \sigma_{11}^2 + s_{11}^2$ at Receiver 1. -/
def V₁ (p : CodeParams) : ℝ := p.σ₁₁sq + p.s₁₁ ^ 2
theorem V₁_def (p : CodeParams) : p.V₁ = p.σ₁₁sq + p.s₁₁ ^ 2 := by rfl

/-- Total output variance $V_2 = V_y + (a s_{11})^2$ at Receiver 2. -/
def V₂ (p : CodeParams) : ℝ := p.V_y + (p.a * p.s₁₁) ^ 2
theorem V₂_def (p : CodeParams) : p.V₂ = p.V_y + (p.a * p.s₁₁) ^ 2 := by rfl

/-- Product space of random Gaussian codebooks `(C₀, C₁, U)` with `M₀`, `M₁`, and `M₂ × L`
codewords of blocklength `n`. -/
abbrev Codebook (M₀ M₁ M₂ L n : ℕ) :=
  (Fin M₀ → Fin n → ℝ) × (Fin M₁ → Fin n → ℝ) × (Fin M₂ → Fin L → Fin n → ℝ)

/-- I.i.d. Gaussian probability measure on `Codebook M₀ M₁ M₂ L n`. -/
def codebookMeasure (p : CodeParams) (M₀ M₁ M₂ L n : ℕ) :
    Measure (Codebook M₀ M₁ M₂ L n) :=
  (Measure.pi fun _ : Fin M₀ ↦ iidGaussianMeasure n 1).prod
    ((Measure.pi fun _ : Fin M₁ ↦ iidGaussianMeasure n 1).prod
      (Measure.pi fun _ : Fin M₂ ↦
        Measure.pi fun _ : Fin L ↦ iidGaussianMeasure n p.v_u.toNNReal))

theorem codebookMeasure_def (p : CodeParams) (M₀ M₁ M₂ L n : ℕ) :
    p.codebookMeasure M₀ M₁ M₂ L n =
      (Measure.pi fun _ : Fin M₀ ↦ iidGaussianMeasure n 1).prod
        ((Measure.pi fun _ : Fin M₁ ↦ iidGaussianMeasure n 1).prod
          (Measure.pi fun _ : Fin M₂ ↦
            Measure.pi fun _ : Fin L ↦ iidGaussianMeasure n p.v_u.toNNReal)) := by rfl

instance instIsProbCodebookMeasure (p : CodeParams) (M₀ M₁ M₂ L n : ℕ) :
    IsProbabilityMeasure (p.codebookMeasure M₀ M₁ M₂ L n) := by
  dsimp only [codebookMeasure]; infer_instance

/-- First auxiliary bin index `ℓ : Fin L` in `uBin` falling in `costaCoverSet`. -/
def costaPick {L n : ℕ} [NeZero L] (p : CodeParams)
    (c₀ : Fin n → ℝ) (uBin : Fin L → Fin n → ℝ) : Fin L := by
  classical
  exact selectFirst (List.finRange L)
    (fun ℓ (pair : (Fin n → ℝ) × (Fin L → Fin n → ℝ)) ↦
      pair.2 ℓ ∈ costaCoverSet n p.Q p.γ p.lam p.δ pair.1)
    0 (c₀, uBin)

/-- Costa dirty-paper signal `X₂₂ = U(w₂, ℓ*) - γ λ c₀` (or `0` when `r₂ = 0` or covering fails). -/
def costaX₂₂ {L n : ℕ} [NeZero L] (p : CodeParams)
    (c₀ : Fin n → ℝ) (uBin : Fin L → Fin n → ℝ) : Fin n → ℝ := by
  classical
  exact if p.r₂ = 0 then 0
  else
    let ℓ := p.costaPick c₀ uBin
    if uBin ℓ ∈ costaCoverSet n p.Q p.γ p.lam p.δ c₀ then
      fun i ↦ uBin ℓ i - p.γ * (p.lam * c₀ i)
    else 0

theorem costaX₂₂_eq_zero {L n : ℕ} [NeZero L] (p : CodeParams) (hr : p.r₂ = 0)
    (c₀ : Fin n → ℝ) (uBin : Fin L → Fin n → ℝ) : p.costaX₂₂ c₀ uBin = 0 := by
  classical
  dsimp only [costaX₂₂]; exact ite_eq_left_iff.mpr fun h ↦ absurd hr h

/-- Raw (untruncated) superposition codeword `s₁₀ c₀ + s₁₁ c₁` for Transmitter 1. -/
def enc₁Raw {n : ℕ} (p : CodeParams) (c₀ c₁ : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ p.s₁₀ * c₀ i + p.s₁₁ * c₁ i

@[simp, grind =]
theorem enc₁Raw_apply {n : ℕ} (p : CodeParams) (c₀ c₁ : Fin n → ℝ) (i : Fin n) :
    p.enc₁Raw c₀ c₁ i = p.s₁₀ * c₀ i + p.s₁₁ * c₁ i := by rfl

/-- Power-truncated codeword for Transmitter 1. -/
def enc₁Vec {n : ℕ} (p : CodeParams) (c₀ c₁ : Fin n → ℝ) : Fin n → ℝ := by
  classical
  exact if ∑ i : Fin n, (p.enc₁Raw c₀ c₁ i) ^ 2 ≤ (n : ℝ) * p.P₁ then p.enc₁Raw c₀ c₁ else 0

/-- Raw (untruncated) superposition + Costa codeword `s₂₀ c₀ + X₂₂` for Transmitter 2. -/
def enc₂Raw {L n : ℕ} [NeZero L] (p : CodeParams)
    (c₀ : Fin n → ℝ) (uBin : Fin L → Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ p.s₂₀ * c₀ i + p.costaX₂₂ c₀ uBin i

@[simp, grind =]
theorem enc₂Raw_apply {L n : ℕ} [NeZero L] (p : CodeParams)
    (c₀ : Fin n → ℝ) (uBin : Fin L → Fin n → ℝ) (i : Fin n) :
    p.enc₂Raw c₀ uBin i = p.s₂₀ * c₀ i + p.costaX₂₂ c₀ uBin i := by rfl

/-- Power-truncated codeword for Transmitter 2. -/
def enc₂Vec {L n : ℕ} [NeZero L] (p : CodeParams)
    (c₀ : Fin n → ℝ) (uBin : Fin L → Fin n → ℝ) : Fin n → ℝ := by
  classical
  exact if ∑ i : Fin n, (p.enc₂Raw c₀ uBin i) ^ 2 ≤ (n : ℝ) * p.P₂ then p.enc₂Raw c₀ uBin else 0

/-- Receiver 1 Stage-1 threshold decoder for $W_1$. -/
def dec₁Stage1 {M₁ n : ℕ} [NeZero M₁] (p : CodeParams)
    (c₁s : Fin M₁ → Fin n → ℝ) (y₁ : Fin n → ℝ) : Fin M₁ := by
  classical
  exact if p.r₁ = 0 then 0
  else selectFirst (List.finRange M₁)
    (fun w₁ y ↦ ∑ i : Fin n, (y i - p.s₁₁ * c₁s w₁ i) ^ 2 ≤ (n : ℝ) * p.A₁₁) 0 y₁

theorem dec₁Stage1_eq_zero {M₁ n : ℕ} [NeZero M₁] (p : CodeParams) (hr : p.r₁ = 0)
    (c₁s : Fin M₁ → Fin n → ℝ) (y₁ : Fin n → ℝ) : p.dec₁Stage1 c₁s y₁ = 0 := by
  classical
  dsimp only [dec₁Stage1]; exact ite_eq_left_iff.mpr fun h ↦ absurd hr h

theorem dec₁Stage1_eq_of_unique {M₁ n : ℕ} [NeZero M₁] (p : CodeParams) (hr : p.r₁ ≠ 0)
    (c₁s : Fin M₁ → Fin n → ℝ) (y₁ : Fin n → ℝ) {w₁ : Fin M₁}
    (htrue : ∑ i : Fin n, (y₁ i - p.s₁₁ * c₁s w₁ i) ^ 2 ≤ (n : ℝ) * p.A₁₁)
    (huniq : ∀ w₁' : Fin M₁, ∑ i : Fin n, (y₁ i - p.s₁₁ * c₁s w₁' i) ^ 2 ≤ (n : ℝ) * p.A₁₁ →
      w₁' = w₁) :
    p.dec₁Stage1 c₁s y₁ = w₁ := by
  classical
  dsimp only [dec₁Stage1]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
  exact selectFirst_map_eq (List.finRange M₁) _ 0 id (List.mem_finRange w₁) htrue fun b _ hb ↦
    huniq b hb

/-- Receiver 1 Stage-2 threshold decoder for $W_0$ after canceling $W_1$. -/
def dec₁Stage2 {M₀ n : ℕ} [NeZero M₀] (p : CodeParams)
    (c₀s : Fin M₀ → Fin n → ℝ) (y₁' : Fin n → ℝ) : Fin M₀ := by
  classical
  exact if p.r₀ = 0 then 0
  else selectFirst (List.finRange M₀)
    (fun w₀ y ↦ ∑ i : Fin n, (y i - p.g₀ * c₀s w₀ i) ^ 2 ≤ (n : ℝ) * p.A₁₀) 0 y₁'

theorem dec₁Stage2_eq_zero {M₀ n : ℕ} [NeZero M₀] (p : CodeParams) (hr : p.r₀ = 0)
    (c₀s : Fin M₀ → Fin n → ℝ) (y₁' : Fin n → ℝ) : p.dec₁Stage2 c₀s y₁' = 0 := by
  classical
  dsimp only [dec₁Stage2]; exact ite_eq_left_iff.mpr fun h ↦ absurd hr h

theorem dec₁Stage2_eq_of_unique {M₀ n : ℕ} [NeZero M₀] (p : CodeParams) (hr : p.r₀ ≠ 0)
    (c₀s : Fin M₀ → Fin n → ℝ) (y₁' : Fin n → ℝ) {w₀ : Fin M₀}
    (htrue : ∑ i : Fin n, (y₁' i - p.g₀ * c₀s w₀ i) ^ 2 ≤ (n : ℝ) * p.A₁₀)
    (huniq : ∀ w₀' : Fin M₀, ∑ i : Fin n, (y₁' i - p.g₀ * c₀s w₀' i) ^ 2 ≤ (n : ℝ) * p.A₁₀ →
      w₀' = w₀) :
    p.dec₁Stage2 c₀s y₁' = w₀ := by
  classical
  dsimp only [dec₁Stage2]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
  exact selectFirst_map_eq (List.finRange M₀) _ 0 id (List.mem_finRange w₀) htrue fun b _ hb ↦
    huniq b hb

/-- Receiver 2 Stage-1 threshold decoder for $W_1$. -/
def dec₂Stage1 {M₁ n : ℕ} [NeZero M₁] (p : CodeParams)
    (c₁s : Fin M₁ → Fin n → ℝ) (y₂ : Fin n → ℝ) : Fin M₁ := by
  classical
  exact if p.r₁ = 0 then 0
  else selectFirst (List.finRange M₁)
    (fun w₁ y ↦ ∑ i : Fin n, (y i - (p.a * p.s₁₁) * c₁s w₁ i) ^ 2 ≤ (n : ℝ) * p.A₂₁) 0 y₂

theorem dec₂Stage1_eq_zero {M₁ n : ℕ} [NeZero M₁] (p : CodeParams) (hr : p.r₁ = 0)
    (c₁s : Fin M₁ → Fin n → ℝ) (y₂ : Fin n → ℝ) : p.dec₂Stage1 c₁s y₂ = 0 := by
  classical
  dsimp only [dec₂Stage1]; exact ite_eq_left_iff.mpr fun h ↦ absurd hr h

theorem dec₂Stage1_eq_of_unique {M₁ n : ℕ} [NeZero M₁] (p : CodeParams) (hr : p.r₁ ≠ 0)
    (c₁s : Fin M₁ → Fin n → ℝ) (y₂ : Fin n → ℝ) {w₁ : Fin M₁}
    (htrue : ∑ i : Fin n, (y₂ i - (p.a * p.s₁₁) * c₁s w₁ i) ^ 2 ≤ (n : ℝ) * p.A₂₁)
    (huniq : ∀ w₁' : Fin M₁, ∑ i : Fin n, (y₂ i - (p.a * p.s₁₁) * c₁s w₁' i) ^ 2 ≤ (n : ℝ) * p.A₂₁ →
      w₁' = w₁) :
    p.dec₂Stage1 c₁s y₂ = w₁ := by
  classical
  dsimp only [dec₂Stage1]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
  exact selectFirst_map_eq (List.finRange M₁) _ 0 id (List.mem_finRange w₁) htrue fun b _ hb ↦
    huniq b hb

/-- Receiver 2 Stage-2 joint bin-and-index threshold decoder for $(W_2, \ell)$ after canceling
$W_1$. -/
def dec₂Stage2 {M₂ L n : ℕ} [NeZero M₂] [NeZero L] (p : CodeParams)
    (us : Fin M₂ → Fin L → Fin n → ℝ) (y₂' : Fin n → ℝ) : Fin M₂ × Fin L := by
  classical
  exact if p.r₂ = 0 then (0, 0)
  else selectFirst ((List.finRange M₂).product (List.finRange L))
    (fun idx y ↦ ∑ i : Fin n, (y i - p.g_u * us idx.1 idx.2 i) ^ 2 ≤ (n : ℝ) * p.A_u) (0, 0) y₂'

theorem dec₂Stage2_eq_zero {M₂ L n : ℕ} [NeZero M₂] [NeZero L] (p : CodeParams) (hr : p.r₂ = 0)
    (us : Fin M₂ → Fin L → Fin n → ℝ) (y₂' : Fin n → ℝ) : p.dec₂Stage2 us y₂' = (0, 0) := by
  classical
  dsimp only [dec₂Stage2]; exact ite_eq_left_iff.mpr fun h ↦ absurd hr h

theorem dec₂Stage2_fst_eq_of_unique {M₂ L n : ℕ} [NeZero M₂] [NeZero L] (p : CodeParams)
    (hr : p.r₂ ≠ 0) (us : Fin M₂ → Fin L → Fin n → ℝ) (y₂' : Fin n → ℝ)
    {w₂ : Fin M₂} {ℓ : Fin L}
    (htrue : ∑ i : Fin n, (y₂' i - p.g_u * us w₂ ℓ i) ^ 2 ≤ (n : ℝ) * p.A_u)
    (huniq : ∀ (w₂' : Fin M₂) (ℓ' : Fin L),
      ∑ i : Fin n, (y₂' i - p.g_u * us w₂' ℓ' i) ^ 2 ≤ (n : ℝ) * p.A_u → w₂' = w₂) :
    (p.dec₂Stage2 us y₂').1 = w₂ := by
  classical
  dsimp only [dec₂Stage2]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
  exact selectFirst_map_eq ((List.finRange M₂).product (List.finRange L)) _ (0, 0) Prod.fst
    (List.mem_product.mpr ⟨List.mem_finRange w₂, List.mem_finRange ℓ⟩) htrue fun b _ hb ↦
    huniq b.1 b.2 hb

/-- Partially cognitive Gaussian block code induced by a codebook realization `cb`. -/
def codeOf {M₀ M₁ M₂ L n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂] [NeZero L]
    (p : CodeParams) (cb : Codebook M₀ M₁ M₂ L n) :
    PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ where
  enc₁ w := p.enc₁Vec (cb.1 w.1) (cb.2.1 w.2)
  enc₂ w := p.enc₂Vec (cb.1 w.1) (cb.2.2 w.2)
  dec₁ y₁ :=
    let w₁ := p.dec₁Stage1 cb.2.1 y₁
    let y₁' := fun i ↦ y₁ i - p.s₁₁ * cb.2.1 w₁ i
    (p.dec₁Stage2 cb.1 y₁', w₁)
  dec₂ y₂ :=
    let w₁ := p.dec₂Stage1 cb.2.1 y₂
    let y₂' := fun i ↦ y₂ i - (p.a * p.s₁₁) * cb.2.1 w₁ i
    (p.dec₂Stage2 cb.2.2 y₂').1

@[simp, grind =]
theorem codeOf_enc₁ {M₀ M₁ M₂ L n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂] [NeZero L]
    (p : CodeParams) (cb : Codebook M₀ M₁ M₂ L n) (w : Fin M₀ × Fin M₁) :
    (p.codeOf cb).enc₁ w = p.enc₁Vec (cb.1 w.1) (cb.2.1 w.2) := by rfl

@[simp, grind =]
theorem codeOf_enc₂ {M₀ M₁ M₂ L n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂] [NeZero L]
    (p : CodeParams) (cb : Codebook M₀ M₁ M₂ L n) (w : Fin M₀ × Fin M₂) :
    (p.codeOf cb).enc₂ w = p.enc₂Vec (cb.1 w.1) (cb.2.2 w.2) := by rfl

@[simp, grind =]
theorem codeOf_dec₁ {M₀ M₁ M₂ L n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂] [NeZero L]
    (p : CodeParams) (cb : Codebook M₀ M₁ M₂ L n) (y₁ : Fin n → ℝ) :
    (p.codeOf cb).dec₁ y₁ =
      (p.dec₁Stage2 cb.1 (fun i ↦ y₁ i - p.s₁₁ * cb.2.1 (p.dec₁Stage1 cb.2.1 y₁) i),
        p.dec₁Stage1 cb.2.1 y₁) := by rfl

@[simp, grind =]
theorem codeOf_dec₂ {M₀ M₁ M₂ L n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂] [NeZero L]
    (p : CodeParams) (cb : Codebook M₀ M₁ M₂ L n) (y₂ : Fin n → ℝ) :
    (p.codeOf cb).dec₂ y₂ =
      (p.dec₂Stage2 cb.2.2
        (fun i ↦ y₂ i - (p.a * p.s₁₁) * cb.2.1 (p.dec₂Stage1 cb.2.1 y₂) i)).1 := by rfl

/-- Every realization `p.codeOf cb` deterministically satisfies Transmitter 1's power bound `P₁`. -/
theorem power₁_codeOf {M₀ M₁ M₂ L n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂] [NeZero L]
    (p : CodeParams) (hP₁ : 0 ≤ p.P₁) (hn : 1 ≤ n) (cb : Codebook M₀ M₁ M₂ L n) :
    HasBoundedBlockPower (gaussCodeMeasure M₀ M₁ M₂ n) n (gaussTxX₁ (p.codeOf cb)) p.P₁ := by
  classical
  rw [hasBoundedBlockPower_gaussTxX₁_iff]
  have hM : (0 : ℝ) < ((M₀ * M₁ : ℕ) : ℝ) * (n : ℝ) := by
    have hM0 : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
    have hM1 : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
    positivity
  rw [div_le_iff₀ hM]
  have hpt : ∀ w : Fin M₀ × Fin M₁,
      ∑ i : Fin n, ((p.codeOf cb).enc₁ w i) ^ 2 ≤ (n : ℝ) * p.P₁ := fun w ↦ by
    change ∑ i : Fin n, (p.enc₁Vec (cb.1 w.1) (cb.2.1 w.2) i) ^ 2 ≤ (n : ℝ) * p.P₁
    dsimp only [enc₁Vec]
    split_ifs with h
    · exact h
    · simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      positivity
  calc ∑ w : Fin M₀ × Fin M₁, ∑ i : Fin n, ((p.codeOf cb).enc₁ w i) ^ 2
      ≤ ∑ _ : Fin M₀ × Fin M₁, (n : ℝ) * p.P₁ := Finset.sum_le_sum fun w _ ↦ hpt w
    _ = p.P₁ * (((M₀ * M₁ : ℕ) : ℝ) * (n : ℝ)) := by
        simp [Fintype.card_prod, Nat.cast_mul]; ring

/-- Every realization `p.codeOf cb` deterministically satisfies Transmitter 2's power bound `P₂`. -/
theorem power₂_codeOf {M₀ M₁ M₂ L n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂] [NeZero L]
    (p : CodeParams) (hP₂ : 0 ≤ p.P₂) (hn : 1 ≤ n) (cb : Codebook M₀ M₁ M₂ L n) :
    HasBoundedBlockPower (gaussCodeMeasure M₀ M₁ M₂ n) n (gaussTxX₂ (p.codeOf cb)) p.P₂ := by
  classical
  rw [hasBoundedBlockPower_gaussTxX₂_iff]
  have hM : (0 : ℝ) < ((M₀ * M₂ : ℕ) : ℝ) * (n : ℝ) := by
    have hM0 : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
    have hM2 : 0 < M₂ := Nat.pos_of_ne_zero (NeZero.ne M₂)
    positivity
  rw [div_le_iff₀ hM]
  have hpt : ∀ w : Fin M₀ × Fin M₂,
      ∑ i : Fin n, ((p.codeOf cb).enc₂ w i) ^ 2 ≤ (n : ℝ) * p.P₂ := fun w ↦ by
    change ∑ i : Fin n, (p.enc₂Vec (cb.1 w.1) (cb.2.2 w.2) i) ^ 2 ≤ (n : ℝ) * p.P₂
    dsimp only [enc₂Vec]
    split_ifs with h
    · exact h
    · simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      positivity
  calc ∑ w : Fin M₀ × Fin M₂, ∑ i : Fin n, ((p.codeOf cb).enc₂ w i) ^ 2
      ≤ ∑ _ : Fin M₀ × Fin M₂, (n : ℝ) * p.P₂ := Finset.sum_le_sum fun w _ ↦ hpt w
    _ = p.P₂ * (((M₀ * M₂ : ℕ) : ℝ) * (n : ℝ)) := by
        simp [Fintype.card_prod, Nat.cast_mul]; ring

private theorem measurable_dec₁Stage1 {M₁ n : ℕ} [NeZero M₁] (p : CodeParams)
    (c₁s : Fin M₁ → Fin n → ℝ) : Measurable (p.dec₁Stage1 c₁s) := by
  classical
  by_cases hr : p.r₁ = 0
  · have : p.dec₁Stage1 c₁s = fun _ ↦ 0 := funext fun y₁ ↦ p.dec₁Stage1_eq_zero hr c₁s y₁
    rw [this]; exact measurable_const
  · have : p.dec₁Stage1 c₁s = selectFirst (List.finRange M₁)
        (fun w₁ y ↦ ∑ i : Fin n, (y i - p.s₁₁ * c₁s w₁ i) ^ 2 ≤ (n : ℝ) * p.A₁₁) 0 := by
      ext y₁; dsimp only [dec₁Stage1]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
    rw [this]
    refine measurable_selectFirst _ _ _ fun w₁ _ ↦ measurableSet_le ?_ measurable_const
    exact Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).sub measurable_const).pow_const 2

private theorem measurable_dec₁Stage2 {M₀ n : ℕ} [NeZero M₀] (p : CodeParams)
    (c₀s : Fin M₀ → Fin n → ℝ) : Measurable (p.dec₁Stage2 c₀s) := by
  classical
  by_cases hr : p.r₀ = 0
  · have : p.dec₁Stage2 c₀s = fun _ ↦ 0 := funext fun y₁ ↦ p.dec₁Stage2_eq_zero hr c₀s y₁
    rw [this]; exact measurable_const
  · have : p.dec₁Stage2 c₀s = selectFirst (List.finRange M₀)
        (fun w₀ y ↦ ∑ i : Fin n, (y i - p.g₀ * c₀s w₀ i) ^ 2 ≤ (n : ℝ) * p.A₁₀) 0 := by
      ext y₁; dsimp only [dec₁Stage2]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
    rw [this]
    refine measurable_selectFirst _ _ _ fun w₀ _ ↦ measurableSet_le ?_ measurable_const
    exact Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).sub measurable_const).pow_const 2

private theorem measurable_dec₂Stage1 {M₁ n : ℕ} [NeZero M₁] (p : CodeParams)
    (c₁s : Fin M₁ → Fin n → ℝ) : Measurable (p.dec₂Stage1 c₁s) := by
  classical
  by_cases hr : p.r₁ = 0
  · have : p.dec₂Stage1 c₁s = fun _ ↦ 0 := funext fun y₂ ↦ p.dec₂Stage1_eq_zero hr c₁s y₂
    rw [this]; exact measurable_const
  · have : p.dec₂Stage1 c₁s = selectFirst (List.finRange M₁)
        (fun w₁ y ↦ ∑ i : Fin n, (y i - (p.a * p.s₁₁) * c₁s w₁ i) ^ 2 ≤ (n : ℝ) * p.A₂₁) 0 := by
      ext y₂; dsimp only [dec₂Stage1]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
    rw [this]
    refine measurable_selectFirst _ _ _ fun w₁ _ ↦ measurableSet_le ?_ measurable_const
    exact Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).sub measurable_const).pow_const 2

private theorem measurable_dec₂Stage2 {M₂ L n : ℕ} [NeZero M₂] [NeZero L] (p : CodeParams)
    (us : Fin M₂ → Fin L → Fin n → ℝ) : Measurable (p.dec₂Stage2 us) := by
  classical
  by_cases hr : p.r₂ = 0
  · have : p.dec₂Stage2 us = fun _ ↦ (0, 0) := funext fun y₂ ↦ p.dec₂Stage2_eq_zero hr us y₂
    rw [this]; exact measurable_const
  · have : p.dec₂Stage2 us = selectFirst ((List.finRange M₂).product (List.finRange L))
        (fun idx y ↦ ∑ i : Fin n, (y i - p.g_u * us idx.1 idx.2 i) ^ 2 ≤ (n : ℝ) * p.A_u)
        (0, 0) := by
      ext y₂ <;> dsimp only [dec₂Stage2] <;> rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
    rw [this]
    refine measurable_selectFirst _ _ _ fun idx _ ↦ measurableSet_le ?_ measurable_const
    exact Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).sub measurable_const).pow_const 2

/-- Receiver 1's decoder `dec₁` is measurable for every codebook realization. -/
theorem measurable_codeOf_dec₁ {M₀ M₁ M₂ L n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂]
    [NeZero L] (p : CodeParams) (cb : Codebook M₀ M₁ M₂ L n) :
    Measurable (p.codeOf cb).dec₁ := by
  have hd1 := p.measurable_dec₁Stage1 cb.2.1
  have hsub : Measurable (fun y₁ : Fin n → ℝ ↦
      fun i : Fin n ↦ y₁ i - p.s₁₁ * cb.2.1 (p.dec₁Stage1 cb.2.1 y₁) i) := by
    refine Measurable.of_eval fun i ↦ (measurable_pi_apply i).sub (measurable_const.mul ?_)
    exact (measurable_of_finite fun w₁ : Fin M₁ ↦ cb.2.1 w₁ i).comp hd1
  exact ((p.measurable_dec₁Stage2 cb.1).comp hsub).prodMk hd1

/-- Receiver 2's decoder `dec₂` is measurable for every codebook realization. -/
theorem measurable_codeOf_dec₂ {M₀ M₁ M₂ L n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂]
    [NeZero L] (p : CodeParams) (cb : Codebook M₀ M₁ M₂ L n) :
    Measurable (p.codeOf cb).dec₂ := by
  have hd1 := p.measurable_dec₂Stage1 cb.2.1
  have hsub : Measurable (fun y₂ : Fin n → ℝ ↦
      fun i : Fin n ↦ y₂ i - (p.a * p.s₁₁) * cb.2.1 (p.dec₂Stage1 cb.2.1 y₂) i) := by
    refine Measurable.of_eval fun i ↦ (measurable_pi_apply i).sub (measurable_const.mul ?_)
    exact (measurable_of_finite fun w₁ : Fin M₁ ↦ cb.2.1 w₁ i).comp hd1
  exact measurable_fst.comp ((p.measurable_dec₂Stage2 cb.2.2).comp hsub)

-- Joint measurability of `costaX₂₂`, `enc₁Vec`, `enc₂Vec`, and decoder evaluations in `(cb, z)`
private theorem measurableSet_costaCoverPair {n : ℕ} (p : CodeParams) :
    MeasurableSet
      {q : (Fin n → ℝ) × (Fin n → ℝ) | q.2 ∈ costaCoverSet n p.Q p.γ p.lam p.δ q.1} := by
  have h1 : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
      (∑ i : Fin n, (q.2 i - p.γ * (p.lam * q.1 i)) ^ 2) - (n : ℝ) * p.Q) :=
    (Finset.measurable_sum _ fun i _ ↦
      (((measurable_pi_apply i).comp measurable_snd).sub
        (measurable_const.mul (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))))
        |>.pow_const 2).sub measurable_const
  have h2 : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ∑ i : Fin n, (q.2 i - p.γ * (p.lam * q.1 i)) * q.1 i) :=
    Finset.measurable_sum _ fun i _ ↦
      (((measurable_pi_apply i).comp measurable_snd).sub
        (measurable_const.mul (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))))
        |>.mul ((measurable_pi_apply i).comp measurable_fst)
  have heq : {q : (Fin n → ℝ) × (Fin n → ℝ) | q.2 ∈ costaCoverSet n p.Q p.γ p.lam p.δ q.1} =
      {q | |(∑ i : Fin n, (q.2 i - p.γ * (p.lam * q.1 i)) ^ 2) - (n : ℝ) * p.Q| ≤ (n : ℝ) * p.δ} ∩
      {q | |∑ i : Fin n, (q.2 i - p.γ * (p.lam * q.1 i)) * q.1 i| ≤ (n : ℝ) * p.δ} := by
    ext q; simp [mem_costaCoverSet_iff]
  rw [heq]
  exact (measurableSet_le (continuous_abs.measurable.comp h1) measurable_const).inter
    (measurableSet_le (continuous_abs.measurable.comp h2) measurable_const)

private theorem measurable_costaPick {L n : ℕ} [NeZero L] (p : CodeParams) :
    Measurable (fun pair : (Fin n → ℝ) × (Fin L → Fin n → ℝ) ↦ p.costaPick pair.1 pair.2) := by
  classical
  refine measurable_selectFirst _ _ _ fun ℓ _ ↦ ?_
  have hmap : Measurable (fun pair : (Fin n → ℝ) × (Fin L → Fin n → ℝ) ↦ (pair.1, pair.2 ℓ)) :=
    measurable_fst.prodMk ((measurable_pi_apply ℓ).comp measurable_snd)
  exact hmap p.measurableSet_costaCoverPair

private theorem measurable_costaX₂₂ {L n : ℕ} [NeZero L] (p : CodeParams) :
    Measurable (fun pair : (Fin n → ℝ) × (Fin L → Fin n → ℝ) ↦ p.costaX₂₂ pair.1 pair.2) := by
  classical
  by_cases hr : p.r₂ = 0
  · have : (fun pair : (Fin n → ℝ) × (Fin L → Fin n → ℝ) ↦ p.costaX₂₂ pair.1 pair.2) =
        fun _ ↦ 0 := funext fun pair ↦ p.costaX₂₂_eq_zero hr pair.1 pair.2
    rw [this]; exact measurable_const
  · have hpick := p.measurable_costaPick (L := L) (n := n)
    have hsel : Measurable (fun pair : (Fin n → ℝ) × (Fin L → Fin n → ℝ) ↦
        pair.2 (p.costaPick pair.1 pair.2)) := by
      refine Measurable.of_eval fun i ↦ ?_
      have heval : Measurable (fun x : Fin L × (Fin L → Fin n → ℝ) ↦ x.2 x.1 i) :=
        measurable_from_prod_countable_right fun ℓ ↦
          (measurable_pi_apply i).comp (measurable_pi_apply ℓ)
      exact heval.comp (hpick.prodMk measurable_snd)
    have hcond : MeasurableSet {pair : (Fin n → ℝ) × (Fin L → Fin n → ℝ) |
        pair.2 (p.costaPick pair.1 pair.2) ∈ costaCoverSet n p.Q p.γ p.lam p.δ pair.1} :=
      (measurable_fst.prodMk hsel) p.measurableSet_costaCoverPair
    have hval : Measurable (fun pair : (Fin n → ℝ) × (Fin L → Fin n → ℝ) ↦
        fun i : Fin n ↦ pair.2 (p.costaPick pair.1 pair.2) i - p.γ * (p.lam * pair.1 i)) :=
      Measurable.of_eval fun i ↦
        ((measurable_pi_apply i).comp hsel).sub
          (measurable_const.mul
            (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)))
    have heq : (fun pair : (Fin n → ℝ) × (Fin L → Fin n → ℝ) ↦ p.costaX₂₂ pair.1 pair.2) =
        fun pair ↦ if pair.2 (p.costaPick pair.1 pair.2) ∈
            costaCoverSet n p.Q p.γ p.lam p.δ pair.1
          then fun i ↦ pair.2 (p.costaPick pair.1 pair.2) i - p.γ * (p.lam * pair.1 i)
          else (0 : Fin n → ℝ) := by
      ext pair i; dsimp only [costaX₂₂]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
    rw [heq]
    exact Measurable.ite hcond hval measurable_const

/-- Joint measurability of `enc₁Vec` in `(c₀, c₁)`. -/
theorem measurable_enc₁Vec {n : ℕ} (p : CodeParams) :
    Measurable (fun pair : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.enc₁Vec pair.1 pair.2) := by
  classical
  have hraw : Measurable (fun pair : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.enc₁Raw pair.1 pair.2) :=
    Measurable.of_eval fun i ↦
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
        (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
  have hcond : MeasurableSet {pair : (Fin n → ℝ) × (Fin n → ℝ) |
      ∑ i : Fin n, (p.enc₁Raw pair.1 pair.2 i) ^ 2 ≤ (n : ℝ) * p.P₁} :=
    measurableSet_le (Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp hraw).pow_const 2) measurable_const
  exact Measurable.ite hcond hraw measurable_const

/-- Joint measurability of `enc₂Vec` in `(c₀, uBin)`. -/
theorem measurable_enc₂Vec {L n : ℕ} [NeZero L] (p : CodeParams) :
    Measurable (fun pair : (Fin n → ℝ) × (Fin L → Fin n → ℝ) ↦ p.enc₂Vec pair.1 pair.2) := by
  classical
  have hraw : Measurable (fun pair : (Fin n → ℝ) × (Fin L → Fin n → ℝ) ↦ p.enc₂Raw pair.1 pair.2) :=
    Measurable.of_eval fun i ↦
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
        ((measurable_pi_apply i).comp (p.measurable_costaX₂₂ (L := L) (n := n)))
  have hcond : MeasurableSet {pair : (Fin n → ℝ) × (Fin L → Fin n → ℝ) |
      ∑ i : Fin n, (p.enc₂Raw pair.1 pair.2 i) ^ 2 ≤ (n : ℝ) * p.P₂} :=
    measurableSet_le (Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp hraw).pow_const 2) measurable_const
  exact Measurable.ite hcond hraw measurable_const

private theorem measurable_dec₁Stage1_joint {M₁ n : ℕ} [NeZero M₁] (p : CodeParams) :
    Measurable (fun q : (Fin M₁ → Fin n → ℝ) × (Fin n → ℝ) ↦ p.dec₁Stage1 q.1 q.2) := by
  classical
  by_cases hr : p.r₁ = 0
  · have : (fun q : (Fin M₁ → Fin n → ℝ) × (Fin n → ℝ) ↦ p.dec₁Stage1 q.1 q.2) = fun _ ↦ 0 :=
      funext fun q ↦ p.dec₁Stage1_eq_zero hr q.1 q.2
    rw [this]; exact measurable_const
  · have heq : (fun q : (Fin M₁ → Fin n → ℝ) × (Fin n → ℝ) ↦ p.dec₁Stage1 q.1 q.2) =
        selectFirst (List.finRange M₁)
          (fun w₁ q ↦ ∑ i : Fin n, (q.2 i - p.s₁₁ * q.1 w₁ i) ^ 2 ≤ (n : ℝ) * p.A₁₁) 0 := by
      ext q; dsimp only [dec₁Stage1]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr, selectFirst_def, selectFirst_def]
    rw [heq]
    refine measurable_selectFirst _ _ _ fun w₁ _ ↦ measurableSet_le ?_ measurable_const
    exact Finset.measurable_sum _ fun i _ ↦
      (((measurable_pi_apply i).comp measurable_snd).sub
        (measurable_const.mul ((measurable_pi_apply i).comp
          ((measurable_pi_apply w₁).comp measurable_fst)))).pow_const 2

private theorem measurable_dec₁Stage2_joint {M₀ n : ℕ} [NeZero M₀] (p : CodeParams) :
    Measurable (fun q : (Fin M₀ → Fin n → ℝ) × (Fin n → ℝ) ↦ p.dec₁Stage2 q.1 q.2) := by
  classical
  by_cases hr : p.r₀ = 0
  · have : (fun q : (Fin M₀ → Fin n → ℝ) × (Fin n → ℝ) ↦ p.dec₁Stage2 q.1 q.2) = fun _ ↦ 0 :=
      funext fun q ↦ p.dec₁Stage2_eq_zero hr q.1 q.2
    rw [this]; exact measurable_const
  · have heq : (fun q : (Fin M₀ → Fin n → ℝ) × (Fin n → ℝ) ↦ p.dec₁Stage2 q.1 q.2) =
        selectFirst (List.finRange M₀)
          (fun w₀ q ↦ ∑ i : Fin n, (q.2 i - p.g₀ * q.1 w₀ i) ^ 2 ≤ (n : ℝ) * p.A₁₀) 0 := by
      ext q; dsimp only [dec₁Stage2]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr, selectFirst_def, selectFirst_def]
    rw [heq]
    refine measurable_selectFirst _ _ _ fun w₀ _ ↦ measurableSet_le ?_ measurable_const
    exact Finset.measurable_sum _ fun i _ ↦
      (((measurable_pi_apply i).comp measurable_snd).sub
        (measurable_const.mul ((measurable_pi_apply i).comp
          ((measurable_pi_apply w₀).comp measurable_fst)))).pow_const 2

private theorem measurable_dec₂Stage1_joint {M₁ n : ℕ} [NeZero M₁] (p : CodeParams) :
    Measurable (fun q : (Fin M₁ → Fin n → ℝ) × (Fin n → ℝ) ↦ p.dec₂Stage1 q.1 q.2) := by
  classical
  by_cases hr : p.r₁ = 0
  · have : (fun q : (Fin M₁ → Fin n → ℝ) × (Fin n → ℝ) ↦ p.dec₂Stage1 q.1 q.2) = fun _ ↦ 0 :=
      funext fun q ↦ p.dec₂Stage1_eq_zero hr q.1 q.2
    rw [this]; exact measurable_const
  · have heq : (fun q : (Fin M₁ → Fin n → ℝ) × (Fin n → ℝ) ↦ p.dec₂Stage1 q.1 q.2) =
        selectFirst (List.finRange M₁)
          (fun w₁ q ↦ ∑ i : Fin n, (q.2 i - (p.a * p.s₁₁) * q.1 w₁ i) ^ 2 ≤ (n : ℝ) * p.A₂₁) 0 := by
      ext q; dsimp only [dec₂Stage1]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr, selectFirst_def, selectFirst_def]
    rw [heq]
    refine measurable_selectFirst _ _ _ fun w₁ _ ↦ measurableSet_le ?_ measurable_const
    exact Finset.measurable_sum _ fun i _ ↦
      (((measurable_pi_apply i).comp measurable_snd).sub
        (measurable_const.mul ((measurable_pi_apply i).comp
          ((measurable_pi_apply w₁).comp measurable_fst)))).pow_const 2

private theorem measurable_dec₂Stage2_joint {M₂ L n : ℕ} [NeZero M₂] [NeZero L] (p : CodeParams) :
    Measurable (fun q : (Fin M₂ → Fin L → Fin n → ℝ) × (Fin n → ℝ) ↦ p.dec₂Stage2 q.1 q.2) := by
  classical
  by_cases hr : p.r₂ = 0
  · have : (fun q : (Fin M₂ → Fin L → Fin n → ℝ) × (Fin n → ℝ) ↦ p.dec₂Stage2 q.1 q.2) =
        fun _ ↦ (0, 0) := funext fun q ↦ p.dec₂Stage2_eq_zero hr q.1 q.2
    rw [this]; exact measurable_const
  · have heq : (fun q : (Fin M₂ → Fin L → Fin n → ℝ) × (Fin n → ℝ) ↦ p.dec₂Stage2 q.1 q.2) =
        selectFirst ((List.finRange M₂).product (List.finRange L))
          (fun idx q ↦ ∑ i : Fin n, (q.2 i - p.g_u * q.1 idx.1 idx.2 i) ^ 2 ≤ (n : ℝ) * p.A_u)
          (0, 0) := by
      ext q <;> dsimp only [dec₂Stage2] <;>
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr, selectFirst_def, selectFirst_def]
    rw [heq]
    refine measurable_selectFirst _ _ _ fun idx _ ↦ measurableSet_le ?_ measurable_const
    exact Finset.measurable_sum _ fun i _ ↦
      (((measurable_pi_apply i).comp measurable_snd).sub
        (measurable_const.mul ((measurable_pi_apply i).comp
          ((measurable_pi_apply idx.2).comp
            ((measurable_pi_apply idx.1).comp measurable_fst))))).pow_const 2

private theorem measurable_rxY₁_joint {M₀ M₁ M₂ L n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂]
    [NeZero L] (p : CodeParams) (w : Fin M₀ × Fin M₁ × Fin M₂) :
    Measurable (fun q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) ↦
      fun i : Fin n ↦ gaussianChannelY₁ p.b
        ((p.codeOf q.1).enc₁ (w.1, w.2.1) i) ((p.codeOf q.1).enc₂ (w.1, w.2.2) i) (q.2 i)) := by
  have hfun : (fun q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) ↦
      fun i : Fin n ↦ gaussianChannelY₁ p.b
        ((p.codeOf q.1).enc₁ (w.1, w.2.1) i) ((p.codeOf q.1).enc₂ (w.1, w.2.2) i) (q.2 i)) =
      fun q i ↦ p.enc₁Vec (q.1.1 w.1) (q.1.2.1 w.2.1) i +
        p.b * p.enc₂Vec (q.1.1 w.1) (q.1.2.2 w.2.2) i + q.2 i := by
    ext q i; simp only [gaussianChannelY₁_apply, codeOf_enc₁, codeOf_enc₂]
  rw [hfun]
  have hcb : Measurable (fun q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) ↦ q.1) := measurable_fst
  have hc0 : Measurable (fun q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) ↦ q.1.1 w.1) :=
    (measurable_pi_apply w.1).comp (measurable_fst.comp hcb)
  have hc1 : Measurable (fun q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) ↦ q.1.2.1 w.2.1) :=
    (measurable_pi_apply w.2.1).comp (measurable_fst.comp (measurable_snd.comp hcb))
  have hcu : Measurable (fun q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) ↦ q.1.2.2 w.2.2) :=
    (measurable_pi_apply w.2.2).comp (measurable_snd.comp (measurable_snd.comp hcb))
  have he1 := p.measurable_enc₁Vec.comp (hc0.prodMk hc1)
  have he2 := p.measurable_enc₂Vec.comp (hc0.prodMk hcu)
  exact Measurable.of_eval fun i ↦
    (((measurable_pi_apply i).comp he1).add
      (measurable_const.mul ((measurable_pi_apply i).comp he2))).add
      ((measurable_pi_apply i).comp measurable_snd)

private theorem measurable_rxY₂_joint {M₀ M₁ M₂ L n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂]
    [NeZero L] (p : CodeParams) (w : Fin M₀ × Fin M₁ × Fin M₂) :
    Measurable (fun q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) ↦
      fun i : Fin n ↦ gaussianChannelY₂ p.a
        ((p.codeOf q.1).enc₁ (w.1, w.2.1) i) ((p.codeOf q.1).enc₂ (w.1, w.2.2) i) (q.2 i)) := by
  have hfun : (fun q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) ↦
      fun i : Fin n ↦ gaussianChannelY₂ p.a
        ((p.codeOf q.1).enc₁ (w.1, w.2.1) i) ((p.codeOf q.1).enc₂ (w.1, w.2.2) i) (q.2 i)) =
      fun q i ↦ p.a * p.enc₁Vec (q.1.1 w.1) (q.1.2.1 w.2.1) i +
        p.enc₂Vec (q.1.1 w.1) (q.1.2.2 w.2.2) i + q.2 i := by
    ext q i; simp only [gaussianChannelY₂_apply, codeOf_enc₁, codeOf_enc₂]
  rw [hfun]
  have hcb : Measurable (fun q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) ↦ q.1) := measurable_fst
  have hc0 : Measurable (fun q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) ↦ q.1.1 w.1) :=
    (measurable_pi_apply w.1).comp (measurable_fst.comp hcb)
  have hc1 : Measurable (fun q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) ↦ q.1.2.1 w.2.1) :=
    (measurable_pi_apply w.2.1).comp (measurable_fst.comp (measurable_snd.comp hcb))
  have hcu : Measurable (fun q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) ↦ q.1.2.2 w.2.2) :=
    (measurable_pi_apply w.2.2).comp (measurable_snd.comp (measurable_snd.comp hcb))
  have he1 := p.measurable_enc₁Vec.comp (hc0.prodMk hc1)
  have he2 := p.measurable_enc₂Vec.comp (hc0.prodMk hcu)
  exact Measurable.of_eval fun i ↦
    ((measurable_const.mul ((measurable_pi_apply i).comp he1)).add
      ((measurable_pi_apply i).comp he2)).add
      ((measurable_pi_apply i).comp measurable_snd)

/-- Joint measurability of the Receiver 1 common-message error event in `(cb, z₁)`. -/
theorem measurableSet_err₀_joint {M₀ M₁ M₂ L n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂]
    [NeZero L] (p : CodeParams) (w : Fin M₀ × Fin M₁ × Fin M₂) :
    MeasurableSet {q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) |
      ((p.codeOf q.1).dec₁ fun i ↦ gaussianChannelY₁ p.b
        ((p.codeOf q.1).enc₁ (w.1, w.2.1) i) ((p.codeOf q.1).enc₂ (w.1, w.2.2) i) (q.2 i)).1 ≠
        w.1} := by
  have hy := p.measurable_rxY₁_joint (L := L) (n := n) w
  have hc1 := measurable_fst.comp (measurable_snd.comp (measurable_fst :
    Measurable (Prod.fst : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) → Codebook M₀ M₁ M₂ L n)))
  have hc0 := measurable_fst.comp (measurable_fst :
    Measurable (Prod.fst : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) → Codebook M₀ M₁ M₂ L n))
  have hw1 := p.measurable_dec₁Stage1_joint.comp (hc1.prodMk hy)
  have hsub : Measurable (fun q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) ↦
      fun i : Fin n ↦ gaussianChannelY₁ p.b
        ((p.codeOf q.1).enc₁ (w.1, w.2.1) i) ((p.codeOf q.1).enc₂ (w.1, w.2.2) i) (q.2 i) -
        p.s₁₁ * q.1.2.1 (p.dec₁Stage1 q.1.2.1 (fun i ↦ gaussianChannelY₁ p.b
          ((p.codeOf q.1).enc₁ (w.1, w.2.1) i) ((p.codeOf q.1).enc₂ (w.1, w.2.2) i)
          (q.2 i))) i) := by
    refine Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp hy).sub (measurable_const.mul ?_)
    have hev : Measurable (fun x : Fin M₁ × (Fin M₁ → Fin n → ℝ) ↦ x.2 x.1 i) :=
      measurable_from_prod_countable_right fun w₁ ↦
        (measurable_pi_apply i).comp (measurable_pi_apply w₁)
    exact hev.comp (hw1.prodMk hc1)
  have hw0 := p.measurable_dec₁Stage2_joint.comp (hc0.prodMk hsub)
  exact hw0 (measurableSet_singleton w.1).compl

/-- Joint measurability of the Receiver 1 private-message error event in `(cb, z₁)`. -/
theorem measurableSet_err₁_joint {M₀ M₁ M₂ L n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂]
    [NeZero L] (p : CodeParams) (w : Fin M₀ × Fin M₁ × Fin M₂) :
    MeasurableSet {q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) |
      ((p.codeOf q.1).dec₁ fun i ↦ gaussianChannelY₁ p.b
        ((p.codeOf q.1).enc₁ (w.1, w.2.1) i) ((p.codeOf q.1).enc₂ (w.1, w.2.2) i) (q.2 i)).2 ≠
        w.2.1} := by
  have hy := p.measurable_rxY₁_joint (L := L) (n := n) w
  have hc1 := measurable_fst.comp (measurable_snd.comp (measurable_fst :
    Measurable (Prod.fst : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) → Codebook M₀ M₁ M₂ L n)))
  exact (p.measurable_dec₁Stage1_joint.comp (hc1.prodMk hy)) (measurableSet_singleton w.2.1).compl

/-- Joint measurability of the Receiver 2 private-message error event in `(cb, z₂)`. -/
theorem measurableSet_err₂_joint {M₀ M₁ M₂ L n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂]
    [NeZero L] (p : CodeParams) (w : Fin M₀ × Fin M₁ × Fin M₂) :
    MeasurableSet {q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) |
      (p.codeOf q.1).dec₂ (fun i ↦ gaussianChannelY₂ p.a
        ((p.codeOf q.1).enc₁ (w.1, w.2.1) i) ((p.codeOf q.1).enc₂ (w.1, w.2.2) i) (q.2 i)) ≠
        w.2.2} := by
  have hy := p.measurable_rxY₂_joint (L := L) (n := n) w
  have hc1 := measurable_fst.comp (measurable_snd.comp (measurable_fst :
    Measurable (Prod.fst : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) → Codebook M₀ M₁ M₂ L n)))
  have hcu := measurable_snd.comp (measurable_snd.comp (measurable_fst :
    Measurable (Prod.fst : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) → Codebook M₀ M₁ M₂ L n)))
  have hw1 := p.measurable_dec₂Stage1_joint.comp (hc1.prodMk hy)
  have hsub : Measurable (fun q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) ↦
      fun i : Fin n ↦ gaussianChannelY₂ p.a
        ((p.codeOf q.1).enc₁ (w.1, w.2.1) i) ((p.codeOf q.1).enc₂ (w.1, w.2.2) i) (q.2 i) -
        (p.a * p.s₁₁) * q.1.2.1 (p.dec₂Stage1 q.1.2.1 (fun i ↦ gaussianChannelY₂ p.a
          ((p.codeOf q.1).enc₁ (w.1, w.2.1) i) ((p.codeOf q.1).enc₂ (w.1, w.2.2) i)
          (q.2 i))) i) := by
    refine Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp hy).sub (measurable_const.mul ?_)
    have hev : Measurable (fun x : Fin M₁ × (Fin M₁ → Fin n → ℝ) ↦ x.2 x.1 i) :=
      measurable_from_prod_countable_right fun w₁ ↦
        (measurable_pi_apply i).comp (measurable_pi_apply w₁)
    exact hev.comp (hw1.prodMk hc1)
  have hw2 := measurable_fst.comp (p.measurable_dec₂Stage2_joint.comp (hcu.prodMk hsub))
  exact hw2 (measurableSet_singleton w.2.2).compl

/-- Good typicality + Costa covering event for a fixed message triple `(w₀, w₁, w₂)` and one
receiver noise vector `z`. -/
def GoodEvent {L n : ℕ} [NeZero L] (p : CodeParams)
    (c₀ c₁ : Fin n → ℝ) (uBin : Fin L → Fin n → ℝ) (z : Fin n → ℝ) : Prop :=
  |(∑ i : Fin n, (c₀ i) ^ 2) - (n : ℝ)| ≤ (n : ℝ) * p.δ₀ ∧
  |(∑ i : Fin n, (c₁ i) ^ 2) - (n : ℝ)| ≤ (n : ℝ) * p.δ₀ ∧
  |∑ i : Fin n, c₁ i * c₀ i| ≤ (n : ℝ) * p.δ₀ ∧
  (p.r₂ ≠ 0 → ∃ ℓ : Fin L, uBin ℓ ∈ costaCoverSet n p.Q p.γ p.lam p.δ c₀) ∧
  |∑ i : Fin n, c₁ i * p.costaX₂₂ c₀ uBin i| ≤ (n : ℝ) * p.δ₀ ∧
  |(∑ i : Fin n, (z i) ^ 2) - (n : ℝ)| ≤ (n : ℝ) * p.δ₀ ∧
  |∑ i : Fin n, z i * c₀ i| ≤ (n : ℝ) * p.δ₀ ∧
  |∑ i : Fin n, z i * c₁ i| ≤ (n : ℝ) * p.δ₀ ∧
  |∑ i : Fin n, z i * p.costaX₂₂ c₀ uBin i| ≤ (n : ℝ) * p.δ₀

theorem goodEvent_iff {L n : ℕ} [NeZero L] {p : CodeParams}
    {c₀ c₁ : Fin n → ℝ} {uBin : Fin L → Fin n → ℝ} {z : Fin n → ℝ} :
    p.GoodEvent c₀ c₁ uBin z ↔
      |(∑ i : Fin n, (c₀ i) ^ 2) - (n : ℝ)| ≤ (n : ℝ) * p.δ₀ ∧
      |(∑ i : Fin n, (c₁ i) ^ 2) - (n : ℝ)| ≤ (n : ℝ) * p.δ₀ ∧
      |∑ i : Fin n, c₁ i * c₀ i| ≤ (n : ℝ) * p.δ₀ ∧
      (p.r₂ ≠ 0 → ∃ ℓ : Fin L, uBin ℓ ∈ costaCoverSet n p.Q p.γ p.lam p.δ c₀) ∧
      |∑ i : Fin n, c₁ i * p.costaX₂₂ c₀ uBin i| ≤ (n : ℝ) * p.δ₀ ∧
      |(∑ i : Fin n, (z i) ^ 2) - (n : ℝ)| ≤ (n : ℝ) * p.δ₀ ∧
      |∑ i : Fin n, z i * c₀ i| ≤ (n : ℝ) * p.δ₀ ∧
      |∑ i : Fin n, z i * c₁ i| ≤ (n : ℝ) * p.δ₀ ∧
      |∑ i : Fin n, z i * p.costaX₂₂ c₀ uBin i| ≤ (n : ℝ) * p.δ₀ := by rfl

/-- Norm, orthogonality, and explicit formula consequences of `GoodEvent` for `costaX₂₂`. -/
theorem goodEvent_costaX₂₂_props {L n : ℕ} [NeZero L] (p : CodeParams)
    (hQ0 : p.r₂ = 0 → p.Q = 0) (hδ : 0 ≤ p.δ)
    {c₀ c₁ : Fin n → ℝ} {uBin : Fin L → Fin n → ℝ} {z : Fin n → ℝ}
    (hG : p.GoodEvent c₀ c₁ uBin z) :
    |(∑ i : Fin n, (p.costaX₂₂ c₀ uBin i) ^ 2) - (n : ℝ) * p.Q| ≤ (n : ℝ) * p.δ ∧
      |∑ i : Fin n, p.costaX₂₂ c₀ uBin i * c₀ i| ≤ (n : ℝ) * p.δ ∧
      (p.r₂ ≠ 0 → uBin (p.costaPick c₀ uBin) ∈ costaCoverSet n p.Q p.γ p.lam p.δ c₀ ∧
        ∀ i : Fin n, p.costaX₂₂ c₀ uBin i =
          uBin (p.costaPick c₀ uBin) i - p.γ * (p.lam * c₀ i)) := by
  classical
  by_cases hr₂ : p.r₂ = 0
  · have hQ := hQ0 hr₂
    have hx : p.costaX₂₂ c₀ uBin = 0 := p.costaX₂₂_eq_zero hr₂ c₀ uBin
    rw [hx, hQ]
    refine ⟨?_, ?_, fun h ↦ absurd hr₂ h⟩
    · simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, mul_zero, sub_self, abs_zero]
      positivity
    · simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, abs_zero]
      positivity
  · rcases hG.2.2.2.1 hr₂ with ⟨ℓ₀, hℓ₀⟩
    have hspec := selectFirst_spec (List.finRange L)
      (fun ℓ (pair : (Fin n → ℝ) × (Fin L → Fin n → ℝ)) ↦
        pair.2 ℓ ∈ costaCoverSet n p.Q p.γ p.lam p.δ pair.1)
      0 (x := (c₀, uBin)) ⟨ℓ₀, List.mem_finRange ℓ₀, hℓ₀⟩
    have hmem : uBin (p.costaPick c₀ uBin) ∈ costaCoverSet n p.Q p.γ p.lam p.δ c₀ := hspec.2
    have hx : ∀ i : Fin n, p.costaX₂₂ c₀ uBin i =
        uBin (p.costaPick c₀ uBin) i - p.γ * (p.lam * c₀ i) := fun i ↦ by
      dsimp only [costaX₂₂]; simp only [hr₂, hmem, ↓reduceIte]
    have hmem' := mem_costaCoverSet_iff.mp hmem
    exact ⟨by simpa only [hx] using hmem'.1, by simpa only [hx] using hmem'.2,
      fun _ ↦ ⟨hmem, hx⟩⟩

private theorem probReal_inner_dev_pair_le {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μX : Measure α} [IsProbabilityMeasure μX] {n : ℕ} (hn : 1 ≤ n)
    {δ₀ R : ℝ} (hδ₀ : 0 < δ₀) (hR : 0 ≤ R) {X : Ω → α} {Y : Ω → Fin n → ℝ}
    (hXY : MeasurePreserving (fun ω ↦ (X ω, Y ω)) P (μX.prod (iidGaussianMeasure n 1)))
    (φ : α → Fin n → ℝ) (hφ : Measurable φ) :
    P.real {ω | ∑ i : Fin n, (φ (X ω) i) ^ 2 ≤ (n : ℝ) * R ∧
      |∑ i : Fin n, Y ω i * φ (X ω) i| > (n : ℝ) * δ₀} ≤ R / ((n : ℝ) * δ₀ ^ 2) := by
  let S : Set (α × (Fin n → ℝ)) :=
    {r | ∑ i : Fin n, (φ r.1 i) ^ 2 ≤ (n : ℝ) * R ∧ |∑ i : Fin n, r.2 i * φ r.1 i| > (n : ℝ) * δ₀}
  have hS : MeasurableSet S :=
    (measurableSet_le (Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp (hφ.comp measurable_fst)).pow_const 2) measurable_const).inter
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp measurable_snd).mul
        ((measurable_pi_apply i).comp (hφ.comp measurable_fst)))))
  refine probReal_pair_le_of_fiber_le hXY hS fun x ↦ ?_
  by_cases hx : ∑ i : Fin n, (φ x i) ^ 2 ≤ (n : ℝ) * R
  · rw [show {y | (x, y) ∈ S} = {y | |∑ i : Fin n, y i * φ x i| > (n : ℝ) * δ₀} by
      ext y; simp [S, hx]]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have h0 := iidGaussian_inner_dev_prob_le (n := n) hn (v := 1) zero_le_one hδ₀ (φ x)
    simp only [Real.toNNReal_one, one_mul] at h0
    calc (iidGaussianMeasure n 1).real {y | |∑ i : Fin n, y i * φ x i| > (n : ℝ) * δ₀}
        ≤ (∑ i : Fin n, (φ x i) ^ 2) / ((n : ℝ) ^ 2 * δ₀ ^ 2) := h0
      _ ≤ ((n : ℝ) * R) / ((n : ℝ) ^ 2 * δ₀ ^ 2) :=
          div_le_div_of_nonneg_right hx (by positivity)
      _ = R / ((n : ℝ) * δ₀ ^ 2) := by field_simp [hn_pos.ne', hδ₀.ne']
  · rw [show {y | (x, y) ∈ S} = ∅ by ext y; simp [S, hx], measureReal_empty]; positivity

private theorem probReal_costaCover_fail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L n : ℕ} (p : CodeParams) (hn : 1 ≤ n) (hQpos : p.r₂ ≠ 0 → 0 < p.Q)
    (hδ : 0 < p.δ) (hδ₀ : 0 < p.δ₀)
    (hn_large : p.r₂ ≠ 0 → (2 * p.Q ^ 2 + p.Q * (1 + p.δ₀)) / ((n : ℝ) * p.δ ^ 2) ≤ 2⁻¹)
    {C0 : Ω → Fin n → ℝ} {UBin : Ω → Fin L → Fin n → ℝ}
    (hmp : MeasurePreserving (fun ω ↦ (C0 ω, UBin ω)) P
      ((iidGaussianMeasure n 1).prod
        (Measure.pi fun _ : Fin L ↦ iidGaussianMeasure n p.v_u.toNNReal))) :
    P.real {ω | |(∑ i : Fin n, (C0 ω i) ^ 2) - (n : ℝ)| ≤ (n : ℝ) * p.δ₀ ∧
      p.r₂ ≠ 0 ∧ ∀ ℓ : Fin L, UBin ω ℓ ∉ costaCoverSet n p.Q p.γ p.lam p.δ (C0 ω)} ≤
      (if p.r₂ = 0 then 0
        else Real.exp (-(L : ℝ) * ((1 / 2 : ℝ) * (p.Q / p.v_u) ^ ((n : ℝ) / 2) *
          Real.exp (-costaCoverConst p.Q p.γ p.lam * (n : ℝ) * (p.δ + p.δ₀))))) := by
  by_cases hr2 : p.r₂ = 0
  · simp [hr2]
  · simp only [hr2, ↓reduceIte]
    let S : Set ((Fin n → ℝ) × (Fin L → Fin n → ℝ)) :=
      {q | |(∑ i, (q.1 i) ^ 2) - (n : ℝ)| ≤ (n : ℝ) * p.δ₀ ∧
        ∀ ℓ : Fin L, q.2 ℓ ∉ costaCoverSet n p.Q p.γ p.lam p.δ q.1}
    have hS : MeasurableSet S := by
      have h1 : MeasurableSet {q : (Fin n → ℝ) × (Fin L → Fin n → ℝ) |
          |(∑ i, (q.1 i) ^ 2) - (n : ℝ)| ≤ (n : ℝ) * p.δ₀} :=
        measurableSet_le (continuous_abs.measurable.comp
          ((Finset.measurable_sum _ fun i _ ↦
            ((measurable_pi_apply i).comp measurable_fst).pow_const 2).sub measurable_const))
          measurable_const
      have h2 : MeasurableSet {q : (Fin n → ℝ) × (Fin L → Fin n → ℝ) |
          ∀ ℓ : Fin L, q.2 ℓ ∉ costaCoverSet n p.Q p.γ p.lam p.δ q.1} := by
        have : {q : (Fin n → ℝ) × (Fin L → Fin n → ℝ) |
            ∀ ℓ : Fin L, q.2 ℓ ∉ costaCoverSet n p.Q p.γ p.lam p.δ q.1} =
            ⋂ ℓ : Fin L, (fun q : (Fin n → ℝ) × (Fin L → Fin n → ℝ) ↦ (q.1, q.2 ℓ)) ⁻¹'
              {r | r.2 ∈ costaCoverSet n p.Q p.γ p.lam p.δ r.1}ᶜ := by ext q; simp
        rw [this]
        exact MeasurableSet.iInter fun ℓ ↦
          (measurable_fst.prodMk ((measurable_pi_apply ℓ).comp measurable_snd))
            p.measurableSet_costaCoverPair.compl
      exact h1.inter h2
    rw [show {ω | |(∑ i : Fin n, (C0 ω i) ^ 2) - (n : ℝ)| ≤ (n : ℝ) * p.δ₀ ∧ p.r₂ ≠ 0 ∧
        ∀ ℓ : Fin L, UBin ω ℓ ∉ costaCoverSet n p.Q p.γ p.lam p.δ (C0 ω)} =
        {ω | (C0 ω, UBin ω) ∈ S} by ext ω; simp [S, hr2]]
    refine probReal_pair_le_of_fiber_le hmp hS fun c₀ ↦ ?_
    by_cases hc₀ : |(∑ i, (c₀ i) ^ 2) - (n : ℝ)| ≤ (n : ℝ) * p.δ₀
    · rw [show {uBin : Fin L → Fin n → ℝ | (c₀, uBin) ∈ S} =
          {uBin | ∀ ℓ : Fin L, uBin ℓ ∉ costaCoverSet n p.Q p.γ p.lam p.δ c₀} by
        ext uBin; simp [S, hc₀]]
      have hbin := costa_bin_covering_fail_le (n := n) (L := L) (v := p.v_u.toNNReal)
        (measurableSet_costaCoverSet n p.Q p.γ p.lam p.δ c₀)
      have hcov := costa_covering_prob_ge (γ := p.γ) (lam := p.lam) hn (hQpos hr2) hδ hδ₀.le hc₀
        (hn_large hr2)
      rw [← p.v_u_def] at hcov
      refine hbin.trans (Real.exp_le_exp.mpr ?_)
      have hLnn : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      nlinarith
    · rw [show {uBin : Fin L → Fin n → ℝ | (c₀, uBin) ∈ S} = ∅ by ext uBin; simp [S, hc₀],
        measureReal_empty]
      exact (Real.exp_pos _).le

/-- Probability that `GoodEvent` fails for a fixed message triple `(w₀, w₁, w₂)` under the
codebook-plus-noise probability measure. -/
theorem probReal_not_goodEvent_le {M₀ M₁ M₂ L n : ℕ}
    [NeZero L] (p : CodeParams) (hn : 1 ≤ n) (hQnn : 0 ≤ p.Q) (hQ0 : p.r₂ = 0 → p.Q = 0)
    (hQpos : p.r₂ ≠ 0 → 0 < p.Q) (hδ : 0 < p.δ) (hδ₀ : 0 < p.δ₀)
    (hn_large : p.r₂ ≠ 0 → (2 * p.Q ^ 2 + p.Q * (1 + p.δ₀)) / ((n : ℝ) * p.δ ^ 2) ≤ 2⁻¹)
    (w : Fin M₀ × Fin M₁ × Fin M₂) :
    ((p.codebookMeasure M₀ M₁ M₂ L n).prod (gaussNoiseMeasure n)).real
      {q | ¬ p.GoodEvent (q.1.1 w.1) (q.1.2.1 w.2.1) (q.1.2.2 w.2.2) q.2} ≤
      (6 + 3 * (1 + p.δ₀) + 2 * (p.Q + p.δ)) / ((n : ℝ) * p.δ₀ ^ 2) +
        (if p.r₂ = 0 then 0
          else Real.exp (-(L : ℝ) * ((1 / 2 : ℝ) * (p.Q / p.v_u) ^ ((n : ℝ) / 2) *
            Real.exp (-costaCoverConst p.Q p.γ p.lam * (n : ℝ) * (p.δ + p.δ₀))))) := by
  classical
  let P := (p.codebookMeasure M₀ M₁ M₂ L n).prod (gaussNoiseMeasure n)
  let μ0 := iidGaussianMeasure n 1
  let μBin := Measure.pi fun _ : Fin L ↦ iidGaussianMeasure n p.v_u.toNNReal
  let μC0 := Measure.pi fun _ : Fin M₀ ↦ μ0
  let μC1 := Measure.pi fun _ : Fin M₁ ↦ μ0
  let μCU := Measure.pi fun _ : Fin M₂ ↦ μBin
  have hcb_eq : p.codebookMeasure M₀ M₁ M₂ L n = μC0.prod (μC1.prod μCU) := p.codebookMeasure_def ..
  have hmp_cb : MeasurePreserving Prod.fst P (p.codebookMeasure M₀ M₁ M₂ L n) :=
    measurePreserving_fst
  have hmp_z : MeasurePreserving Prod.snd P μ0 := by
    rw [show μ0 = gaussNoiseMeasure n from iidGaussianMeasure_one n]
    exact measurePreserving_snd
  have hmp_c0 : MeasurePreserving
      (fun q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) ↦ q.1.1 w.1) P μ0 := by
    have h1 : MeasurePreserving (fun cb : Codebook M₀ M₁ M₂ L n ↦ cb.1 w.1)
        (p.codebookMeasure M₀ M₁ M₂ L n) μ0 := by
      rw [hcb_eq]; exact (measurePreserving_eval _ w.1).comp measurePreserving_fst
    exact h1.comp hmp_cb
  have hmp_c1 : MeasurePreserving
      (fun q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) ↦ q.1.2.1 w.2.1) P μ0 := by
    have h1 : MeasurePreserving (fun cb : Codebook M₀ M₁ M₂ L n ↦ cb.2.1 w.2.1)
        (p.codebookMeasure M₀ M₁ M₂ L n) μ0 := by
      rw [hcb_eq]
      exact (measurePreserving_eval _ w.2.1).comp (measurePreserving_fst.comp measurePreserving_snd)
    exact h1.comp hmp_cb
  have hmp_c0_uBin : MeasurePreserving
      (fun q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) ↦ (q.1.1 w.1, q.1.2.2 w.2.2))
      P (μ0.prod μBin) := by
    have h1 : MeasurePreserving (fun cb : Codebook M₀ M₁ M₂ L n ↦ (cb.1 w.1, cb.2.2 w.2.2))
        (p.codebookMeasure M₀ M₁ M₂ L n) (μ0.prod μBin) := by
      rw [hcb_eq]
      exact (measurePreserving_eval _ w.1).prod
        ((measurePreserving_eval _ w.2.2).comp measurePreserving_snd)
    exact h1.comp hmp_cb
  have hmp_c0u_c1 : MeasurePreserving
      (fun q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) ↦ ((q.1.1 w.1, q.1.2.2 w.2.2), q.1.2.1 w.2.1))
      P ((μ0.prod μBin).prod μ0) := by
    have hswap : MeasurePreserving
        (fun cb : Codebook M₀ M₁ M₂ L n ↦ ((cb.1, cb.2.2), cb.2.1))
        (p.codebookMeasure M₀ M₁ M₂ L n) ((μC0.prod μCU).prod μC1) := by
      rw [hcb_eq]
      have h2 := (MeasurePreserving.id μC0).prod
        (Measure.measurePreserving_swap (μ := μC1) (ν := μCU))
      have h3 : MeasurePreserving (fun x : (Fin M₀ → Fin n → ℝ) ×
          ((Fin M₂ → Fin L → Fin n → ℝ) × (Fin M₁ → Fin n → ℝ)) ↦ ((x.1, x.2.1), x.2.2))
          (μC0.prod (μCU.prod μC1)) ((μC0.prod μCU).prod μC1) :=
        (measurePreserving_prodAssoc μC0 μCU μC1).symm
      exact h3.comp h2
    have hproj : MeasurePreserving
        (fun x : ((Fin M₀ → Fin n → ℝ) × (Fin M₂ → Fin L → Fin n → ℝ)) × (Fin M₁ → Fin n → ℝ) ↦
          ((x.1.1 w.1, x.1.2 w.2.2), x.2 w.2.1))
        ((μC0.prod μCU).prod μC1) ((μ0.prod μBin).prod μ0) :=
      ((measurePreserving_eval _ w.1).prod (measurePreserving_eval _ w.2.2)).prod
        (measurePreserving_eval _ w.2.1)
    exact (hproj.comp hswap).comp hmp_cb
  have hmp_cb_z : MeasurePreserving
      (fun q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) ↦ (q.1, q.2)) P
      ((p.codebookMeasure M₀ M₁ M₂ L n).prod μ0) := by
    rw [show μ0 = gaussNoiseMeasure n from iidGaussianMeasure_one n]
    exact MeasurePreserving.id P
  let E : Fin 9 → Set (Codebook M₀ M₁ M₂ L n × (Fin n → ℝ)) := fun k ↦ match k with
    | ⟨0, _⟩ => {q | |(∑ i, (q.1.1 w.1 i) ^ 2) - (n : ℝ)| > (n : ℝ) * p.δ₀}
    | ⟨1, _⟩ => {q | |(∑ i, (q.1.2.1 w.2.1 i) ^ 2) - (n : ℝ)| > (n : ℝ) * p.δ₀}
    | ⟨2, _⟩ => {q | ∑ i, (q.1.1 w.1 i) ^ 2 ≤ (n : ℝ) * (1 + p.δ₀) ∧
        |∑ i, q.1.2.1 w.2.1 i * q.1.1 w.1 i| > (n : ℝ) * p.δ₀}
    | ⟨3, _⟩ => {q | |(∑ i, (q.1.1 w.1 i) ^ 2) - (n : ℝ)| ≤ (n : ℝ) * p.δ₀ ∧ p.r₂ ≠ 0 ∧
        ∀ ℓ : Fin L, q.1.2.2 w.2.2 ℓ ∉ costaCoverSet n p.Q p.γ p.lam p.δ (q.1.1 w.1)}
    | ⟨4, _⟩ => {q | ∑ i, (p.costaX₂₂ (q.1.1 w.1) (q.1.2.2 w.2.2) i) ^ 2 ≤ (n : ℝ) * (p.Q + p.δ) ∧
        |∑ i, q.1.2.1 w.2.1 i * p.costaX₂₂ (q.1.1 w.1) (q.1.2.2 w.2.2) i| > (n : ℝ) * p.δ₀}
    | ⟨5, _⟩ => {q | |(∑ i, (q.2 i) ^ 2) - (n : ℝ)| > (n : ℝ) * p.δ₀}
    | ⟨6, _⟩ => {q | ∑ i, (q.1.1 w.1 i) ^ 2 ≤ (n : ℝ) * (1 + p.δ₀) ∧
        |∑ i, q.2 i * q.1.1 w.1 i| > (n : ℝ) * p.δ₀}
    | ⟨7, _⟩ => {q | ∑ i, (q.1.2.1 w.2.1 i) ^ 2 ≤ (n : ℝ) * (1 + p.δ₀) ∧
        |∑ i, q.2 i * q.1.2.1 w.2.1 i| > (n : ℝ) * p.δ₀}
    | ⟨8, _⟩ => {q | ∑ i, (p.costaX₂₂ (q.1.1 w.1) (q.1.2.2 w.2.2) i) ^ 2 ≤ (n : ℝ) * (p.Q + p.δ) ∧
        |∑ i, q.2 i * p.costaX₂₂ (q.1.1 w.1) (q.1.2.2 w.2.2) i| > (n : ℝ) * p.δ₀}
  have hsub : {q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) |
      ¬ p.GoodEvent (q.1.1 w.1) (q.1.2.1 w.2.1) (q.1.2.2 w.2.2) q.2} ⊆ ⋃ k : Fin 9, E k := by
    intro q hq
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    have hc0 : |(∑ i, (q.1.1 w.1 i) ^ 2) - (n : ℝ)| ≤ (n : ℝ) * p.δ₀ := not_lt.mp (hnot 0)
    have hc1 : |(∑ i, (q.1.2.1 w.2.1 i) ^ 2) - (n : ℝ)| ≤ (n : ℝ) * p.δ₀ := not_lt.mp (hnot 1)
    have hc0_le : ∑ i, (q.1.1 w.1 i) ^ 2 ≤ (n : ℝ) * (1 + p.δ₀) := by linarith [(abs_le.mp hc0).2]
    have hc1_le : ∑ i, (q.1.2.1 w.2.1 i) ^ 2 ≤ (n : ℝ) * (1 + p.δ₀) := by
      linarith [(abs_le.mp hc1).2]
    have h01 : |∑ i, q.1.2.1 w.2.1 i * q.1.1 w.1 i| ≤ (n : ℝ) * p.δ₀ :=
      not_lt.mp fun h ↦ hnot 2 ⟨hc0_le, h⟩
    have h4 : p.r₂ ≠ 0 → ∃ ℓ : Fin L,
        q.1.2.2 w.2.2 ℓ ∈ costaCoverSet n p.Q p.γ p.lam p.δ (q.1.1 w.1) := fun hr2 ↦ by
      by_contra hno; push Not at hno; exact hnot 3 ⟨hc0, hr2, hno⟩
    have hx_norm :
        ∑ i, (p.costaX₂₂ (q.1.1 w.1) (q.1.2.2 w.2.2) i) ^ 2 ≤ (n : ℝ) * (p.Q + p.δ) := by
      by_cases hr2 : p.r₂ = 0
      · rw [p.costaX₂₂_eq_zero hr2, hQ0 hr2]
        simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, zero_add]
        positivity
      · rcases h4 hr2 with ⟨ℓ₀, hℓ₀⟩
        have hspec := selectFirst_spec (List.finRange L)
          (fun ℓ (pair : (Fin n → ℝ) × (Fin L → Fin n → ℝ)) ↦
            pair.2 ℓ ∈ costaCoverSet n p.Q p.γ p.lam p.δ pair.1)
          0 (x := (q.1.1 w.1, q.1.2.2 w.2.2)) ⟨ℓ₀, List.mem_finRange ℓ₀, hℓ₀⟩
        have hmem : q.1.2.2 w.2.2 (p.costaPick (q.1.1 w.1) (q.1.2.2 w.2.2)) ∈
            costaCoverSet n p.Q p.γ p.lam p.δ (q.1.1 w.1) := hspec.2
        have hx : ∀ i, p.costaX₂₂ (q.1.1 w.1) (q.1.2.2 w.2.2) i =
            q.1.2.2 w.2.2 (p.costaPick (q.1.1 w.1) (q.1.2.2 w.2.2)) i -
              p.γ * (p.lam * q.1.1 w.1 i) := fun i ↦ by
          dsimp only [costaX₂₂]; simp only [hr2, hmem, ↓reduceIte]
        simp_rw [hx]
        linarith [(abs_le.mp (mem_costaCoverSet_iff.mp hmem).1).2]
    exact hq ⟨hc0, hc1, h01, h4, not_lt.mp fun h ↦ hnot 4 ⟨hx_norm, h⟩, not_lt.mp (hnot 5),
      not_lt.mp fun h ↦ hnot 6 ⟨hc0_le, h⟩, not_lt.mp fun h ↦ hnot 7 ⟨hc1_le, h⟩,
      not_lt.mp fun h ↦ hnot 8 ⟨hx_norm, h⟩⟩
  let Bnorm : Set (Fin n → ℝ) := {x | |(∑ i, (x i) ^ 2) - (n : ℝ)| > (n : ℝ) * p.δ₀}
  have h1_meas : MeasurableSet Bnorm :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2).sub
        measurable_const))
  have hnorm_b : μ0.real Bnorm ≤ 2 / ((n : ℝ) * p.δ₀ ^ 2) := by
    simpa [μ0, Bnorm] using iidGaussian_sq_norm_dev_prob_le (n := n) hn (v := 1) zero_le_one hδ₀
  have hE0 : P.real (E 0) ≤ 2 / ((n : ℝ) * p.δ₀ ^ 2) := by
    rw [show E 0 = (fun q ↦ q.1.1 w.1) ⁻¹' Bnorm from rfl, probReal_preimage_eq hmp_c0 h1_meas]
    exact hnorm_b
  have hE1 : P.real (E 1) ≤ 2 / ((n : ℝ) * p.δ₀ ^ 2) := by
    rw [show E 1 = (fun q ↦ q.1.2.1 w.2.1) ⁻¹' Bnorm from rfl, probReal_preimage_eq hmp_c1 h1_meas]
    exact hnorm_b
  have hE5 : P.real (E 5) ≤ 2 / ((n : ℝ) * p.δ₀ ^ 2) := by
    rw [show E 5 = Prod.snd ⁻¹' Bnorm from rfl, probReal_preimage_eq hmp_z h1_meas]
    exact hnorm_b
  have hE2 : P.real (E 2) ≤ (1 + p.δ₀) / ((n : ℝ) * p.δ₀ ^ 2) :=
    probReal_inner_dev_pair_le hn hδ₀ (by positivity) hmp_c0u_c1 Prod.fst measurable_fst
  have hE3 : P.real (E 3) ≤ (if p.r₂ = 0 then 0
      else Real.exp (-(L : ℝ) * ((1 / 2 : ℝ) * (p.Q / p.v_u) ^ ((n : ℝ) / 2) *
        Real.exp (-costaCoverConst p.Q p.γ p.lam * (n : ℝ) * (p.δ + p.δ₀))))) :=
    p.probReal_costaCover_fail_le hn hQpos hδ hδ₀ hn_large hmp_c0_uBin
  have hE4 : P.real (E 4) ≤ (p.Q + p.δ) / ((n : ℝ) * p.δ₀ ^ 2) :=
    probReal_inner_dev_pair_le hn hδ₀ (by positivity) hmp_c0u_c1
      (fun x ↦ p.costaX₂₂ x.1 x.2) p.measurable_costaX₂₂
  have hE6 : P.real (E 6) ≤ (1 + p.δ₀) / ((n : ℝ) * p.δ₀ ^ 2) :=
    probReal_inner_dev_pair_le hn hδ₀ (by positivity) hmp_cb_z
      (fun cb ↦ cb.1 w.1) ((measurable_pi_apply w.1).comp measurable_fst)
  have hE7 : P.real (E 7) ≤ (1 + p.δ₀) / ((n : ℝ) * p.δ₀ ^ 2) :=
    probReal_inner_dev_pair_le hn hδ₀ (by positivity) hmp_cb_z (fun cb ↦ cb.2.1 w.2.1)
      ((measurable_pi_apply w.2.1).comp (measurable_fst.comp measurable_snd))
  have hE8 : P.real (E 8) ≤ (p.Q + p.δ) / ((n : ℝ) * p.δ₀ ^ 2) := by
    have hc0 : Measurable (fun cb : Codebook M₀ M₁ M₂ L n ↦ cb.1 w.1) :=
      (measurable_pi_apply w.1).comp measurable_fst
    have hcu : Measurable (fun cb : Codebook M₀ M₁ M₂ L n ↦ cb.2.2 w.2.2) :=
      (measurable_pi_apply w.2.2).comp (measurable_snd.comp measurable_snd)
    exact probReal_inner_dev_pair_le hn hδ₀ (by positivity) hmp_cb_z
      (fun cb ↦ p.costaX₂₂ (cb.1 w.1) (cb.2.2 w.2.2)) (p.measurable_costaX₂₂.comp (hc0.prodMk hcu))
  have hunion : P.real {q | ¬ p.GoodEvent (q.1.1 w.1) (q.1.2.1 w.2.1) (q.1.2.2 w.2.2) q.2} ≤
      ∑ k : Fin 9, P.real (E k) :=
    (measureReal_mono (μ := P) hsub).trans (measureReal_iUnion_fintype_le E)
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight] at hunion
  change P.real {q | ¬ p.GoodEvent (q.1.1 w.1) (q.1.2.1 w.2.1) (q.1.2.2 w.2.2) q.2} ≤
      P.real (E 0) + (P.real (E 1) + P.real (E 2) + P.real (E 3) + P.real (E 4) +
        P.real (E 5) + P.real (E 6) + P.real (E 7) + P.real (E 8)) at hunion
  have hsum_eq : 2 / ((n : ℝ) * p.δ₀ ^ 2) + 2 / ((n : ℝ) * p.δ₀ ^ 2) +
      (1 + p.δ₀) / ((n : ℝ) * p.δ₀ ^ 2) + (p.Q + p.δ) / ((n : ℝ) * p.δ₀ ^ 2) +
      2 / ((n : ℝ) * p.δ₀ ^ 2) + (1 + p.δ₀) / ((n : ℝ) * p.δ₀ ^ 2) +
      (1 + p.δ₀) / ((n : ℝ) * p.δ₀ ^ 2) + (p.Q + p.δ) / ((n : ℝ) * p.δ₀ ^ 2) =
      (6 + 3 * (1 + p.δ₀) + 2 * (p.Q + p.δ)) / ((n : ℝ) * p.δ₀ ^ 2) := by ring
  change P.real _ ≤ _
  linarith

/-- Margin conditions ensuring that `GoodEvent` implies deterministic power-check passage and
all four receivers' true-codeword acceptance and output-norm lower bounds. -/
structure Margins (p : CodeParams) : Prop where
  hP₁ : 0 ≤ p.P₁
  hP₂ : 0 ≤ p.P₂
  hs₁₀ : 0 ≤ p.s₁₀
  hs₁₁ : 0 ≤ p.s₁₁
  hs₂₀ : 0 ≤ p.s₂₀
  hQ : 0 ≤ p.Q
  hr₀ : 0 ≤ p.r₀
  hr₁ : 0 ≤ p.r₁
  hr₂ : 0 ≤ p.r₂
  hδ : 0 < p.δ
  hδ₀ : 0 < p.δ₀
  hQ0 : p.r₂ = 0 → p.Q = 0
  hQpos : p.r₂ ≠ 0 → 0 < p.Q
  hs₁₁_pos : p.r₁ ≠ 0 → p.s₁₁ ≠ 0
  ha_s₁₁_pos : p.r₁ ≠ 0 → p.a * p.s₁₁ ≠ 0
  hg₀_ne : p.r₀ ≠ 0 → p.g₀ ≠ 0
  hpow1 : p.s₁₀ ^ 2 + p.s₁₁ ^ 2 + (|p.s₁₀| + |p.s₁₁|) ^ 2 * max p.δ p.δ₀ ≤ p.P₁
  hpow2 : (p.r₂ = 0 ∧ p.s₂₀ = 0) ∨
    p.s₂₀ ^ 2 + p.Q + (|p.s₂₀| + 1) ^ 2 * max p.δ p.δ₀ ≤ p.P₂
  hA₁₁ : 0 < p.A₁₁
  hAB₁₁ : p.r₁ ≠ 0 → p.A₁₁ < p.B₁₁
  hA₁₁_hi : p.σ₁₁sq + (|p.g₀| + |p.b| + 1) ^ 2 * max p.δ p.δ₀ ≤ p.A₁₁
  hB₁₁_lo : p.B₁₁ ≤ p.V₁ - (|p.g₀| + |p.s₁₁| + |p.b| + 1) ^ 2 * max p.δ p.δ₀
  hA₁₀ : 0 < p.A₁₀
  hAB₁₀ : p.r₀ ≠ 0 → p.A₁₀ < p.B₁₀
  hA₁₀_hi : p.σ₁₀sq + (|p.b| + 1) ^ 2 * max p.δ p.δ₀ ≤ p.A₁₀
  hB₁₀_lo : p.B₁₀ ≤ p.σ₁₁sq - (|p.g₀| + |p.b| + 1) ^ 2 * max p.δ p.δ₀
  hA₂₁ : 0 < p.A₂₁
  hAB₂₁ : p.r₁ ≠ 0 → p.A₂₁ < p.B₂₁
  hA₂₁_hi : p.V_y + (|p.lam| + 2) ^ 2 * max p.δ p.δ₀ ≤ p.A₂₁
  hB₂₁_lo : p.B₂₁ ≤ p.V₂ - (|p.lam| + |p.a * p.s₁₁| + 2) ^ 2 * max p.δ p.δ₀
  hA_u : p.r₂ ≠ 0 → 0 < p.A_u
  hAB_u : p.r₂ ≠ 0 → p.A_u < p.B_u
  hA_u_hi : p.r₂ ≠ 0 → p.g_u + (|(1 - p.g_u * p.γ) * p.lam| + |1 - p.g_u| + 1) ^ 2 *
      max p.δ p.δ₀ ≤ p.A_u
  hB_u_lo : p.r₂ ≠ 0 → p.B_u ≤ p.V_y - (|p.lam| + 2) ^ 2 * max p.δ p.δ₀

/-- Under `Margins` and `GoodEvent`, both power checks pass so the truncated encoders agree with
the raw encoders `enc₁Raw` and `enc₂Raw`. -/
theorem goodEvent_enc_eq {L n : ℕ} [NeZero L] {p : CodeParams} (hM : p.Margins)
    {c₀ c₁ : Fin n → ℝ} {uBin : Fin L → Fin n → ℝ} {z : Fin n → ℝ}
    (hG : p.GoodEvent c₀ c₁ uBin z) :
    p.enc₁Vec c₀ c₁ = p.enc₁Raw c₀ c₁ ∧ p.enc₂Vec c₀ uBin = p.enc₂Raw c₀ uBin := by
  classical
  have hx := p.goodEvent_costaX₂₂_props hM.hQ0 hM.hδ.le hG
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : ∑ i : Fin n, (p.enc₁Raw c₀ c₁ i) ^ 2 ≤ (n : ℝ) * p.P₁ := by
    have hdev := sq_norm_linComb4_dev_le hM.hδ.le hG.1 hG.2.1 hx.1 hG.2.2.2.2.2.1
      hG.2.2.1 hx.2.1 hG.2.2.2.2.1 hG.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.2
      p.s₁₀ p.s₁₁ 0 0
    simp only [zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0), abs_zero] at hdev
    have hhi := (abs_le.mp hdev).2
    have hpow := mul_le_mul_of_nonneg_left hM.hpow1 hn
    change ∑ i : Fin n, (p.s₁₀ * c₀ i + p.s₁₁ * c₁ i) ^ 2 ≤ (n : ℝ) * p.P₁
    linarith
  have h2 : ∑ i : Fin n, (p.enc₂Raw c₀ uBin i) ^ 2 ≤ (n : ℝ) * p.P₂ := by
    rcases hM.hpow2 with ⟨hr₂, hs₂₀⟩ | hpow2
    · have hzero : ∀ i : Fin n, p.enc₂Raw c₀ uBin i = 0 := fun i ↦ by
        simp [enc₂Raw_apply, p.costaX₂₂_eq_zero hr₂, hs₂₀]
      simp_rw [hzero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
      exact mul_nonneg hn hM.hP₂
    · have hdev := sq_norm_linComb4_dev_le hM.hδ.le hG.1 hG.2.1 hx.1 hG.2.2.2.2.2.1
        hG.2.2.1 hx.2.1 hG.2.2.2.2.1 hG.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.2
        p.s₂₀ 0 1 0
      simp only [zero_mul, add_zero, one_mul, zero_pow (by norm_num : 2 ≠ 0), one_pow, abs_zero,
        abs_one] at hdev
      have hhi := (abs_le.mp hdev).2
      have hpow := mul_le_mul_of_nonneg_left hpow2 hn
      change ∑ i : Fin n, (p.s₂₀ * c₀ i + p.costaX₂₂ c₀ uBin i) ^ 2 ≤ (n : ℝ) * p.P₂
      linarith
  refine ⟨?_, ?_⟩
  · dsimp only [enc₁Vec]; exact ite_eq_left_iff.mpr fun h ↦ absurd h1 h
  · dsimp only [enc₂Vec]; exact ite_eq_left_iff.mpr fun h ↦ absurd h2 h

end CodeParams

end RandomCodebook

end Papers.arxiv_0812_4985

end
