module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel A. Spielman, Nikhil Srivastava,
   "Graph Sparsification by Effective Resistances", arXiv:0803.0929 (v4),
   https://arxiv.org/abs/0803.0929. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0803_0929.MinDegree
public import Papers.arxiv_0803_0929.Resistances

/-!
# Non-Vacuity Witnesses

The joint hypotheses of the headline theorems are satisfiable. For every connected network:

- `resistanceDist` satisfies the sampling hypothesis of `theorem1` (`theorem1_hyps_of_connected`);
- `Z = R`, `α = 1` and `p = resistanceDist` satisfy those of `corollary6`
  (`corollary6_hyps_of_connected`);
- `theorem12Dist` with exact resistances (`η = 0`) satisfies those of `theorem12`, and hence of
  `lemma11` with `β = 1/2` (`theorem12_hyps_of_connected`);
- for `n ≥ 2` and `0 < ε < 1`, `Q = I`, `0 < wmin ≤ wmax`, `0 < δ`, and `Z̃ = (1 - δ) • Z ≠ Z`
  satisfy `lemma9`, `theorem2_correctness`, `theorem2_explicit`, and `theorem2`
  (`theorem2_hyps_of_connected`, `theorem2_prob_hyps_of_connected`).

Concrete connected networks exist on `Fin 2` (`exists_connected_network`) and on `Fin 3` with
multiple edges (`exists_connected_three_vertex_network`), where `sampleScale` and `degRatio` are
non-constant (`path3Network_sampleScale_degRatio_nonconstant`) and the joint hypotheses of
`theorem1`, `corollary6` (`1 < α`), `lemma11`, and `theorem12` (`0 < η ≤ 1/3`) hold
(`path3Network_joint_hyps`).
-/

public section

noncomputable section

open Matrix ElectricalNetwork ElectricalNetwork.ResistorNetwork Finset

namespace Papers.arxiv_0803_0929

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ResistorNetwork V}

/-- A connected network on two vertices. -/
theorem exists_connected_network :
    ∃ N : ResistorNetwork (Fin 2), N.Connected ∧ 2 ≤ Fintype.card (Fin 2) := by
  obtain ⟨N, hN, -⟩ := exists_connected_two_vertex_witness
  exact ⟨N, hN, by simp⟩

/-- A concrete connected network on three vertices (`path3Network`) with at least two edges. -/
theorem exists_connected_three_vertex_network :
    path3Network.Connected ∧ 2 ≤ Fintype.card (Fin 3) ∧
      2 ≤ Fintype.card (Edge path3Network) := by
  refine ⟨path3Network_connected, by simp, ?_⟩
  let e₁ : Edge path3Network := ⟨s(0, 1), by simp [path3Network]⟩
  let e₂ : Edge path3Network := ⟨s(1, 2), by simp [path3Network]⟩
  have he_ne : e₁ ≠ e₂ := by
    intro h
    have hv := congrArg Subtype.val h
    simp [e₁, e₂] at hv
  have hsub : ({e₁, e₂} : Finset (Edge path3Network)) ⊆ Finset.univ := Finset.subset_univ _
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair he_ne, Finset.card_univ] at hcard
  exact hcard

/-- On `path3Network`, `sampleScale` and `degRatio` are non-constant and attain both positive and
zero values. -/
theorem path3Network_sampleScale_degRatio_nonconstant :
    let p := resistanceDist path3Network path3Network_connected (by simp)
    let e₁ : Edge path3Network := ⟨s(0, 1), by simp [path3Network]⟩
    let e₂ : Edge path3Network := ⟨s(1, 2), by simp [path3Network]⟩
    let ω : Fin 2 → Edge path3Network := fun _ ↦ e₁
    0 < sampleScale p ω e₁ ∧ sampleScale p ω e₂ = 0 ∧
      0 < degRatio p ω 0 ∧ degRatio p ω 2 = 0 := by
  intro p e₁ e₂ ω
  have he_ne : e₁ ≠ e₂ := by
    intro h
    have hv := congrArg Subtype.val h
    simp [e₁, e₂] at hv
  have hp1 : 0 < p.prob e₁ := by
    rw [resistanceDist_prob]
    exact div_pos (mul_pos e₁.weight_pos e₁.resistance_pos) (by simp)
  have hcnt1 : sampleCount ω e₁ = 2 := by
    simp [sampleCount_def, ω]
  have hcnt2 : sampleCount ω e₂ = 0 := by
    simp [sampleCount_def, ω, he_ne]
  have hsc1 : 0 < sampleScale p ω e₁ := by
    rw [sampleScale_def, hcnt1]
    positivity
  have hsc2 : sampleScale p ω e₂ = 0 := by
    simp [sampleScale_def, hcnt2]
  have hinc0 : (0 : Fin 3) ∈ e₁.val := by simp [e₁]
  have hnot2 : (2 : Fin 3) ∉ e₁.val := by simp [e₁]
  have hdr0 : 0 < degRatio p ω 0 := by
    rw [degRatio_def]
    have hmem : e₁ ∈ Finset.univ.filter fun e : Edge path3Network ↦ (0 : Fin 3) ∈ e.val :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc0⟩
    exact lt_of_lt_of_le hsc1 (Finset.single_le_sum (fun e _ ↦ by
      rw [sampleScale_def]
      exact div_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (p.prob_nonneg e))) hmem)
  have hdr2 : degRatio p ω 2 = 0 := by
    rw [degRatio_def]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have he2 : (2 : Fin 3) ∈ e.val := (Finset.mem_filter.mp he).2
    have hne : e ≠ e₁ := fun h ↦ hnot2 (h ▸ he2)
    have hcnt : sampleCount ω e = 0 := by simp [sampleCount_def, ω, hne.symm]
    simp [sampleScale_def, hcnt]
  exact ⟨hsc1, hsc2, hdr0, hdr2⟩

/-- The joint hypotheses of `theorem1`, `corollary6` (with `1 < α`), `lemma11` (with `β = 1/2`),
and `theorem12` (with `0 < η ≤ 1/3`) are satisfiable on `path3Network`. -/
theorem path3Network_joint_hyps :
    ∃ (p₁ : EdgeDist path3Network) (α : ℝ) (Z : Edge path3Network → ℝ)
      (η : ℝ) (r : Edge path3Network → ℝ) (p₂ : EdgeDist path3Network),
      (∀ e, p₁.prob e = e.weight * e.resistance / ((Fintype.card (Fin 3) : ℝ) - 1)) ∧
      1 < α ∧ (∀ e, e.resistance / α ≤ Z e) ∧
      ∑ e : Edge path3Network, e.weight * Z e ≤
        α * ∑ e : Edge path3Network, e.weight * e.resistance ∧
      (∀ e, p₁.prob e = e.weight * Z e / ∑ f, f.weight * Z f) ∧
      0 < η ∧ η ≤ 1 / 3 ∧
      (∀ e, (1 - η) * e.resistance ≤ r e ∧ r e ≤ (1 + η) * e.resistance) ∧
      (∀ e, p₂.prob e = (e.weight * r e / ∑ f, f.weight * r f +
        degWeight e / ∑ f : Edge path3Network, degWeight f) / 2) ∧
      (∀ e, e.weight * e.resistance / ((Fintype.card (Fin 3) : ℝ) - 1) ≤ 2 ^ 2 * p₂.prob e) ∧
      (∀ e, (1 / 2) / ((Fintype.card (Fin 3) : ℝ) * minDeg e) ≤ p₂.prob e) := by
  let p₁ := resistanceDist path3Network path3Network_connected (by simp)
  let e₁ : Edge path3Network := ⟨s(0, 1), by simp [path3Network]⟩
  let p₂ := theorem12Dist (fun e : Edge path3Network ↦ e.resistance) (fun e ↦ e.resistance_pos) ⟨e₁⟩
  have hp₂ : ∀ e, p₂.prob e = (e.weight * e.resistance /
      ∑ f : Edge path3Network, f.weight * f.resistance +
      degWeight e / ∑ f : Edge path3Network, degWeight f) / 2 := theorem12Dist_prob _ _ ⟨e₁⟩
  have hr : ∀ e : Edge path3Network, (1 - (1 / 3 : ℝ)) * e.resistance ≤ e.resistance ∧
      e.resistance ≤ (1 + (1 / 3 : ℝ)) * e.resistance := fun e ↦ by
    have hr0 := e.resistance_pos.le
    constructor <;> linarith
  have hreq := theorem12_requirements path3Network_connected
    (fun e : Edge path3Network ↦ e.resistance) (by norm_num) hr p₂ hp₂
  refine ⟨p₁, 2, fun e ↦ e.resistance, 1 / 3, fun e ↦ e.resistance, p₂,
    resistanceDist_prob path3Network_connected (by simp), by norm_num,
    fun e ↦ by have := e.resistance_pos.le; linarith,
    by have : 0 ≤ ∑ e : Edge path3Network, e.weight * e.resistance :=
        Finset.sum_nonneg fun e _ ↦ mul_nonneg e.weight_pos.le e.resistance_pos.le
       linarith,
    fun e ↦ by
      rw [resistanceDist_prob, sum_weight_mul_resistance path3Network_connected],
    by norm_num, le_rfl, hr, hp₂, hreq.1, hreq.2⟩

/-- The sampling hypothesis of Theorem 1 is satisfiable for every connected network. -/
theorem theorem1_hyps_of_connected (hconn : N.Connected) (hn : 2 ≤ Fintype.card V) :
    ∃ p : EdgeDist N,
      ∀ e, p.prob e = e.weight * e.resistance / ((Fintype.card V : ℝ) - 1) :=
  ⟨resistanceDist N hconn hn, resistanceDist_prob hconn hn⟩

/-- The hypotheses of Corollary 6 are jointly satisfiable for every connected network. -/
theorem corollary6_hyps_of_connected (hconn : N.Connected) (hn : 2 ≤ Fintype.card V) :
    ∃ (α : ℝ) (Z : Edge N → ℝ) (p : EdgeDist N), 1 ≤ α ∧
      (∀ e, e.resistance / α ≤ Z e) ∧
      ∑ e : Edge N, e.weight * Z e ≤ α * ∑ e : Edge N, e.weight * e.resistance ∧
      ∀ e, p.prob e = e.weight * Z e / ∑ f, f.weight * Z f := by
  refine ⟨1, fun e ↦ e.resistance, resistanceDist N hconn hn, le_rfl, fun e ↦ by rw [div_one],
    by rw [one_mul], fun e ↦ ?_⟩
  rw [resistanceDist_prob, sum_weight_mul_resistance hconn]

/-- The hypotheses of Theorem 12 (and so of Lemma 11 with `β = 1/2` and of Corollary 6 with
`α = 2`) are jointly satisfiable for every connected network with `n ≥ 2`. -/
theorem theorem12_hyps_of_connected (hconn : N.Connected) (hn : 2 ≤ Fintype.card V) :
    ∃ (r : Edge N → ℝ) (p : EdgeDist N),
      (∀ e, (1 - 0) * e.resistance ≤ r e ∧ r e ≤ (1 + 0) * e.resistance) ∧
      (∀ e, p.prob e = (e.weight * r e / ∑ f, f.weight * r f +
        degWeight e / ∑ f : Edge N, degWeight f) / 2) ∧
      (∀ e, (1 / 2) / ((Fintype.card V : ℝ) * minDeg e) ≤ p.prob e) := by
  obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card hn
  have hne := exists_edge_of_ne hconn huv
  set p := theorem12Dist (fun e : Edge N ↦ e.resistance) (fun e ↦ e.resistance_pos) hne
  have hp : ∀ e, p.prob e = (e.weight * e.resistance /
      ∑ f : Edge N, f.weight * f.resistance +
      degWeight e / ∑ f : Edge N, degWeight f) / 2 := theorem12Dist_prob _ _ hne
  have hr : ∀ e : Edge N, (1 - 0) * e.resistance ≤ e.resistance ∧
      e.resistance ≤ (1 + 0) * e.resistance := fun e ↦ by simp
  exact ⟨fun e ↦ e.resistance, p, hr, hp,
    (theorem12_requirements hconn _ (by norm_num) hr p hp).right⟩

/-- The hypotheses of Lemma 9 and Theorem 2 (correctness) are jointly and non-degenerately
satisfiable for every connected network with `n ≥ 2` and every `0 < ε < 1`:
`0 < wmin ≤ wmax`, `0 < δ`, and `Zt = (1 - δ) • jlMatrix N 1 ≠ jlMatrix N 1`. -/
theorem theorem2_hyps_of_connected (hconn : N.Connected) (hn : 2 ≤ Fintype.card V)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (Q : Matrix (Edge N) (Edge N) ℝ) (Zt : Matrix (Edge N) V ℝ) (δ wmin wmax : ℝ),
      0 < wmin ∧ 0 < wmax ∧ wmin ≤ wmax ∧
      (∀ e : Edge N, wmin ≤ e.weight) ∧ (∀ e : Edge N, e.weight ≤ wmax) ∧
      (∀ u v, (1 - ε) * distSq (resistanceEmbedding N u) (resistanceEmbedding N v) ≤
          distSq (Q *ᵥ resistanceEmbedding N u) (Q *ᵥ resistanceEmbedding N v) ∧
        distSq (Q *ᵥ resistanceEmbedding N u) (Q *ᵥ resistanceEmbedding N v) ≤
          (1 + ε) * distSq (resistanceEmbedding N u) (resistanceEmbedding N v)) ∧
      (∀ i, Real.sqrt ((jlMatrix N Q i - Zt i) ⬝ᵥ N.laplacianMatrix *ᵥ
          (jlMatrix N Q i - Zt i)) ≤
        δ * Real.sqrt (jlMatrix N Q i ⬝ᵥ N.laplacianMatrix *ᵥ jlMatrix N Q i)) ∧
      0 < δ ∧
      δ ≤ ε / 3 * Real.sqrt (2 * (1 - ε) * wmin /
        ((1 + ε) * (Fintype.card V : ℝ) ^ 3 * wmax)) ∧
      Zt ≠ jlMatrix N Q := by
  obtain ⟨u₀, v₀, huv₀⟩ := Fintype.exists_pair_of_one_lt_card hn
  obtain ⟨e₀⟩ := exists_edge_of_ne hconn huv₀
  have hne : (Finset.univ : Finset (Edge N)).Nonempty := ⟨e₀, Finset.mem_univ e₀⟩
  let wmin : ℝ := Finset.univ.inf' hne fun e : Edge N ↦ e.weight
  let wmax : ℝ := Finset.univ.sup' hne fun e : Edge N ↦ e.weight
  have hwmin_pos : 0 < wmin := by
    rw [Finset.lt_inf'_iff]
    exact fun e _ ↦ e.weight_pos
  have hwmin_le : ∀ e : Edge N, wmin ≤ e.weight := fun e ↦ Finset.inf'_le _ (Finset.mem_univ e)
  have hwmax_le : ∀ e : Edge N, e.weight ≤ wmax := fun e ↦ Finset.le_sup' _ (Finset.mem_univ e)
  have hw_le : wmin ≤ wmax := (hwmin_le e₀).trans (hwmax_le e₀)
  have hwmax_pos : 0 < wmax := hwmin_pos.trans_le hw_le
  let bound := ε / 100 * Real.sqrt (2 * (1 - ε) * wmin /
    ((1 + ε) * (Fintype.card V : ℝ) ^ 3 * wmax))
  have hrad_pos : 0 < 2 * (1 - ε) * wmin / ((1 + ε) * (Fintype.card V : ℝ) ^ 3 * wmax) := by
    have hn_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
    positivity
  have hbound_pos : 0 < bound := mul_pos (by positivity) (Real.sqrt_pos.mpr hrad_pos)
  let δ : ℝ := min (1 / 2) bound
  have hδ_pos : 0 < δ := lt_min (by norm_num) hbound_pos
  have hδ_le_bound : δ ≤ bound := min_le_right _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  let Q : Matrix (Edge N) (Edge N) ℝ := 1
  let Zt : Matrix (Edge N) V ℝ := (1 - δ) • jlMatrix N Q
  refine ⟨Q, Zt, δ, wmin, wmax, hwmin_pos, hwmax_pos, hw_le, hwmin_le, hwmax_le,
    fun u v ↦ ?_, fun i ↦ ?_, hδ_pos, ?_, ?_⟩
  · have h0 := distSq_nonneg (resistanceEmbedding N u) (resistanceEmbedding N v)
    simp only [Q, one_mulVec]
    constructor <;> nlinarith
  · have hdiff : jlMatrix N Q i - Zt i = δ • jlMatrix N Q i := by
      ext v
      simp only [Zt, Pi.sub_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hdiff, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ_pos.le]
  · refine hδ_le_bound.trans ?_
    refine mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · intro heq
    have hjl_ne : jlMatrix N Q ≠ 0 := by
      intro h0
      have hres := (theorem2_jl hconn Q (fun u v ↦ by
        have h0d := distSq_nonneg (resistanceEmbedding N u) (resistanceEmbedding N v)
        simp only [Q, one_mulVec]
        constructor <;> nlinarith) e₀.head e₀.tail).1
      rw [h0] at hres
      simp only [colDistSq_def, Matrix.zero_apply, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero] at hres
      have hR_pos : 0 < N.mpEffectiveResistance e₀.head e₀.tail := by
        rw [← Edge.resistance_eq_mpEffectiveResistance]
        exact e₀.resistance_pos
      have : (0 : ℝ) < (1 - ε) * N.mpEffectiveResistance e₀.head e₀.tail :=
        mul_pos (sub_pos.mpr hε1) hR_pos
      linarith
    have hsmul : δ • jlMatrix N Q = 0 := by
      ext i v
      have := congr_fun (congr_fun heq i) v
      simp only [Zt, Matrix.smul_apply, smul_eq_mul] at this
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      linarith
    have h0' : jlMatrix N Q = 0 := by
      ext i v
      have := congr_fun (congr_fun hsmul i) v
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
      exact (mul_eq_zero.mp this).resolve_left hδ_pos.ne'
    exact hjl_ne h0'

omit [DecidableEq V] in
/-- Non-degenerate joint witness for the probabilistic `theorem2` and `theorem2_explicit`:
for any connected network with `n ≥ 2` and `0 < ε < 1`, there exist `0 < wmin ≤ wmax`, `0 < δ`,
and `k = ⌈24 log n / ε²⌉` satisfying all hypotheses of `theorem2` and `theorem2_explicit`. -/
theorem theorem2_prob_hyps_of_connected (hconn : N.Connected) (hn : 2 ≤ Fintype.card V)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (δ wmin wmax : ℝ) (k : ℕ),
      0 < wmin ∧ wmin ≤ wmax ∧
      (∀ e : Edge N, wmin ≤ e.weight) ∧ (∀ e : Edge N, e.weight ≤ wmax) ∧
      0 < δ ∧
      δ ≤ ε / 100 * Real.sqrt (2 * (1 - ε) * wmin /
        ((1 + ε) * (Fintype.card V : ℝ) ^ 3 * wmax)) ∧
      k = ⌈24 * Real.log (Fintype.card V) / ε ^ 2⌉₊ ∧
      24 * Real.log (Fintype.card V) / ε ^ 2 ≤ k := by
  obtain ⟨u₀, v₀, huv₀⟩ := Fintype.exists_pair_of_one_lt_card hn
  obtain ⟨e₀⟩ := exists_edge_of_ne hconn huv₀
  have hne : (Finset.univ : Finset (Edge N)).Nonempty := ⟨e₀, Finset.mem_univ e₀⟩
  let wmin : ℝ := Finset.univ.inf' hne fun e : Edge N ↦ e.weight
  let wmax : ℝ := Finset.univ.sup' hne fun e : Edge N ↦ e.weight
  have hwmin_pos : 0 < wmin := by
    rw [Finset.lt_inf'_iff]
    exact fun e _ ↦ e.weight_pos
  have hwmin_le : ∀ e : Edge N, wmin ≤ e.weight := fun e ↦ Finset.inf'_le _ (Finset.mem_univ e)
  have hwmax_le : ∀ e : Edge N, e.weight ≤ wmax := fun e ↦ Finset.le_sup' _ (Finset.mem_univ e)
  have hw_le : wmin ≤ wmax := (hwmin_le e₀).trans (hwmax_le e₀)
  have hwmax_pos : 0 < wmax := hwmin_pos.trans_le hw_le
  let δ : ℝ := ε / 100 * Real.sqrt (2 * (1 - ε) * wmin /
    ((1 + ε) * (Fintype.card V : ℝ) ^ 3 * wmax))
  have hrad_pos : 0 < 2 * (1 - ε) * wmin / ((1 + ε) * (Fintype.card V : ℝ) ^ 3 * wmax) := by
    have hn_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
    positivity
  have hδ_pos : 0 < δ := mul_pos (by positivity) (Real.sqrt_pos.mpr hrad_pos)
  exact ⟨δ, wmin, wmax, ⌈24 * Real.log (Fintype.card V) / ε ^ 2⌉₊,
    hwmin_pos, hw_le, hwmin_le, hwmax_le, hδ_pos, le_rfl, rfl, Nat.le_ceil _⟩

end Papers.arxiv_0803_0929
