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

public import Papers.arxiv_0803_0929.MainTheorem

import PaperLib.Probability.Concentration.Bennett

/-!
# Section 5: The Degree Property (Lemma 11 and Theorem 12)

Lemma 11 (`mindeg`, `main.tex:723–766`) and the correctness part of Theorem 12
(`main.tex:768–777`) of Spielman–Srivastava (`arXiv:0803.0929v4`).

For a vertex `v` let `deg(v)` be its (unweighted) degree and
`D_v = ∑_{e ∋ v} w̃_e / w_e = ∑_{e ∋ v} S(e, e)` (`degRatio`). Lemma 11 shows that if
`p_{(u,v)} ≥ β / (n min(deg u, deg v))`, then `D_v ≤ 2 deg(v)` for all `v` with probability at least
`1 - 1/n`. The paper's form of Bennett's inequality (`main.tex:755–759`) is not valid as stated
(see `README.md`); we use the correct Bennett inequality
(`ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_exp_bennettRate`) in Bernstein form, which
gives the per-vertex exponent `3 β q / (8 n)` and requires `q ≥ 6 n log n / β` in place of the
paper's `q > 4 n log n / β`.

## Main declarations

- `edgeDeg`, `minDeg`, `degRatio`.
- `measureReal_degRatio_gt_le`: `P(D_v > 2 deg v) ≤ exp(-3 β q / (8 n))`.
- `lemma11_explicit`, `lemma11` (**Lemma 11**, constant repaired).
- `theorem12_correctness`: sampling from any `p` meeting the requirements of Corollary 6 with
  `α = 2` and of Lemma 11 with `β = 1/2` gives both properties simultaneously with probability at
  least `1/2`, for `q ≥ 36 n log n / ε²`.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory ElectricalNetwork ElectricalNetwork.ResistorNetwork
  Finset

namespace Papers.arxiv_0803_0929

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ResistorNetwork V}

/-! ### 1. Degrees -/

/-- The (unweighted) degree `deg(v) = #{e ∈ E : v ∈ e}`. -/
def edgeDeg (N : ResistorNetwork V) (v : V) : ℕ :=
  (Finset.univ.filter fun e : Edge N ↦ v ∈ e.val).card

/-- `min(deg(u), deg(v))` for the edge `e = (u, v)`. -/
def minDeg (e : Edge N) : ℕ := min (edgeDeg N e.tail) (edgeDeg N e.head)

/-- `D_v = ∑_{e ∋ v} w̃_e / w_e = ∑_{e ∋ v} S(e, e)` (`main.tex:739–741`). -/
def degRatio (p : EdgeDist N) {q : ℕ} (ω : Fin q → Edge N) (v : V) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e : Edge N ↦ v ∈ e.val), sampleScale p ω e

theorem minDeg_def (e : Edge N) : minDeg e = min (edgeDeg N e.tail) (edgeDeg N e.head) := by
  rw [minDeg]

omit [Fintype V] [DecidableEq V] in
theorem mem_iff_eq_tail_or_eq_head (e : Edge N) (v : V) : v ∈ e.val ↔ v = e.tail ∨ v = e.head := by
  rw [← e.mk_tail_head, Sym2.mem_iff]

theorem one_le_edgeDeg {e : Edge N} {v : V} (hv : v ∈ e.val) : 1 ≤ edgeDeg N v :=
  Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩

theorem one_le_minDeg (e : Edge N) : 1 ≤ minDeg e := by
  rw [minDeg_def]
  exact le_min (one_le_edgeDeg (by rw [mem_iff_eq_tail_or_eq_head]; exact Or.inl rfl))
    (one_le_edgeDeg (by rw [mem_iff_eq_tail_or_eq_head]; exact Or.inr rfl))

theorem minDeg_le_edgeDeg {e : Edge N} {v : V} (hv : v ∈ e.val) : minDeg e ≤ edgeDeg N v := by
  rw [minDeg_def]
  rcases (mem_iff_eq_tail_or_eq_head e v).mp hv with rfl | rfl
  · exact min_le_left _ _
  · exact min_le_right _ _

/-! ### 2. The per-vertex tail bound -/

/-- `q D_v = ∑_i X_i`, where `X_i = 1 / p_e` if the `i`-th sampled edge `e` contains `v` and
`X_i = 0` otherwise (`main.tex:731–741`). -/
theorem mul_degRatio_eq_sum (p : EdgeDist N) {q : ℕ} (hq : 0 < q) (ω : Fin q → Edge N) (v : V) :
    (q : ℝ) * degRatio p ω v =
      ∑ i, (fun e : Edge N ↦ if v ∈ e.val then (p.prob e)⁻¹ else 0) (ω i) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [sum_comp_eq_sum_sampleCount ω (fun e : Edge N ↦ if v ∈ e.val then (p.prob e)⁻¹ else 0),
    degRatio, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs
  · rw [sampleScale_def, nsmul_eq_mul]
    field_simp
  · simp

private lemma measureReal_degRatio_gt_le_of_edgeDeg_eq_zero (p : EdgeDist N) {β : ℝ} {q : ℕ}
    {v : V} (h0 : edgeDeg N v = 0) :
    (sampleMeasure p q).real {ω | 2 * (edgeDeg N v : ℝ) < degRatio p ω v} ≤
      Real.exp (-(3 * β * q / (8 * Fintype.card V))) := by
  have hF : (Finset.univ.filter fun e : Edge N ↦ v ∈ e.val) = ∅ := Finset.card_eq_zero.mp h0
  have hset : {ω : Fin q → Edge N | 2 * (edgeDeg N v : ℝ) < degRatio p ω v} = ∅ := by
    ext ω
    simp only [degRatio, h0, hF, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
      Finset.sum_empty, Nat.cast_zero, mul_zero, le_refl]
  rw [hset, measureReal_empty]
  positivity

private lemma degIndicator_prob_bounds (p : EdgeDist N) {β : ℝ} (hβ : 0 < β)
    (hp : ∀ e, β / ((Fintype.card V : ℝ) * minDeg e) ≤ p.prob e) {v : V} {e : Edge N}
    (he : v ∈ e.val) :
    0 < p.prob e ∧ (p.prob e)⁻¹ ≤ (Fintype.card V : ℝ) * (edgeDeg N v : ℝ) / β := by
  have hn1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
  have hm1 : (1 : ℝ) ≤ minDeg e := by exact_mod_cast one_le_minDeg e
  have hd1 : (1 : ℝ) ≤ edgeDeg N v := by exact_mod_cast one_le_edgeDeg he
  have hmd : (minDeg e : ℝ) ≤ edgeDeg N v := by exact_mod_cast minDeg_le_edgeDeg he
  have h0 : 0 < β / ((Fintype.card V : ℝ) * minDeg e) := by positivity
  have hpp := hp e
  refine ⟨h0.trans_le hpp, ?_⟩
  rw [inv_le_comm₀ (h0.trans_le hpp) (by positivity)]
  calc ((Fintype.card V : ℝ) * (edgeDeg N v : ℝ) / β)⁻¹
      = β / ((Fintype.card V : ℝ) * (edgeDeg N v : ℝ)) := inv_div _ _
    _ ≤ β / ((Fintype.card V : ℝ) * minDeg e) := by gcongr
    _ ≤ p.prob e := hpp

private lemma degIndicator_moments (p : EdgeDist N) {β : ℝ} (hβ : 0 < β)
    (hp : ∀ e, β / ((Fintype.card V : ℝ) * minDeg e) ≤ p.prob e) (v : V) :
    let g : Edge N → ℝ := fun e ↦ if v ∈ e.val then (p.prob e)⁻¹ else 0
    let d : ℝ := (edgeDeg N v : ℝ)
    let b : ℝ := (Fintype.card V : ℝ) * d / β
    (∀ e, g e ≤ b) ∧
    ∑ e, p.prob e * g e = d ∧
    ∑ e, p.prob e * (g e - d) ^ 2 ≤ d * b := by
  intro g d b
  have hn1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
  have hb0 : 0 ≤ b := by positivity
  have hgb : ∀ e, g e ≤ b := by
    intro e
    simp only [g]
    split_ifs with he
    · exact (degIndicator_prob_bounds p hβ hp he).right
    · exact hb0
  have hmean_g : ∑ e, p.prob e * g e = d := by
    simp only [g, d, mul_ite, mul_zero]
    rw [← Finset.sum_filter, edgeDeg, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact Finset.sum_congr rfl fun e he ↦
      mul_inv_cancel₀ (degIndicator_prob_bounds p hβ hp (Finset.mem_filter.mp he).right).left.ne'
  have hsq_g : ∑ e, p.prob e * g e ^ 2 ≤ d * b := by
    have hterm : ∀ e, p.prob e * g e ^ 2 = if v ∈ e.val then (p.prob e)⁻¹ else 0 := by
      intro e
      simp only [g]
      split_ifs with he
      · have hpos := (degIndicator_prob_bounds p hβ hp he).left
        field_simp
      · simp
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    calc ∑ e ∈ Finset.univ.filter (fun e : Edge N ↦ v ∈ e.val), (p.prob e)⁻¹
        ≤ ∑ _e ∈ Finset.univ.filter (fun e : Edge N ↦ v ∈ e.val), b :=
          Finset.sum_le_sum fun e he ↦
            (degIndicator_prob_bounds p hβ hp (Finset.mem_filter.mp he).right).right
      _ = d * b := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
  refine ⟨hgb, hmean_g, ?_⟩
  have hexp : ∑ e, p.prob e * (g e - d) ^ 2 = ∑ e, p.prob e * g e ^ 2 - d ^ 2 := by
    have hterm : ∀ e, p.prob e * (g e - d) ^ 2 =
        p.prob e * g e ^ 2 - 2 * d * (p.prob e * g e) + d ^ 2 * p.prob e := fun e ↦ by ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hmean_g, p.sum_prob]
    ring
  rw [hexp]
  nlinarith

private lemma exp_neg_bernstein_degRatio_eq {n d β : ℝ} {q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hβ : 0 < β) (hq : 0 < q) :
    let b := n * d / β
    Real.exp (-((q : ℝ) * d) ^ 2 / (2 * ((q : ℝ) * (d * b) + b * ((q : ℝ) * d) / 3))) =
      Real.exp (-(3 * β * q / (8 * n))) := by
  intro b
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  congr 1
  simp only [b]
  field_simp
  ring

/-- **Per-vertex tail bound.** If `p_e ≥ β / (n min(deg u, deg v))` for every edge, then
`P(D_v > 2 deg(v)) ≤ exp(-3 β q / (8 n))`. -/
theorem measureReal_degRatio_gt_le (p : EdgeDist N) {β : ℝ} (hβ : 0 < β)
    (hp : ∀ e, β / ((Fintype.card V : ℝ) * minDeg e) ≤ p.prob e) {q : ℕ} (hq : 0 < q) (v : V) :
    (sampleMeasure p q).real {ω | 2 * (edgeDeg N v : ℝ) < degRatio p ω v} ≤
      Real.exp (-(3 * β * q / (8 * Fintype.card V))) := by
  rcases Nat.eq_zero_or_pos (edgeDeg N v) with h0 | hpos
  · exact measureReal_degRatio_gt_le_of_edgeDeg_eq_zero p h0
  set μ := sampleMeasure p q
  set d : ℝ := (edgeDeg N v : ℝ) with hd_def
  have hn1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hd1 : (1 : ℝ) ≤ d := by rw [hd_def]; exact_mod_cast hpos
  set g : Edge N → ℝ := fun e ↦ if v ∈ e.val then (p.prob e)⁻¹ else 0
  set b : ℝ := (Fintype.card V : ℝ) * d / β
  have hb : 0 < b := by positivity
  obtain ⟨hgb, hmean_g, hvar_g⟩ := degIndicator_moments p hβ hp v
  change ∀ e, g e ≤ b at hgb
  change ∑ e, p.prob e * g e = d at hmean_g
  change ∑ e, p.prob e * (g e - d) ^ 2 ≤ d * b at hvar_g
  set Y : Fin q → (Fin q → Edge N) → ℝ := fun i ω ↦ (fun e ↦ g e - d) (ω i)
  have hind : iIndepFun Y μ := iIndepFun_comp_eval p q (fun e ↦ g e - d)
  have hL2 : ∀ i ∈ (Finset.univ : Finset (Fin q)), MemLp (Y i) 2 μ :=
    fun i _ ↦ memLp_comp_eval p i (fun e ↦ g e - d) 2
  have hmean : ∀ i ∈ (Finset.univ : Finset (Fin q)), μ[Y i] = 0 := fun i _ ↦ by
    simp only [Y, μ]
    rw [integral_comp_eval p i (fun e ↦ g e - d)]
    simp only [mul_sub, Finset.sum_sub_distrib, hmean_g, ← Finset.sum_mul, p.sum_prob, one_mul,
      sub_self]
  have hbd : ∀ i ∈ (Finset.univ : Finset (Fin q)), ∀ᵐ ω ∂μ, Y i ω ≤ b :=
    fun i _ ↦ Filter.Eventually.of_forall fun ω ↦ by simp only [Y]; linarith [hgb (ω i)]
  have hvar : ∑ i : Fin q, ∫ ω, Y i ω ^ 2 ∂μ ≤ q * (d * b) := by
    calc ∑ i : Fin q, ∫ ω, Y i ω ^ 2 ∂μ
        ≤ ∑ _i : Fin q, d * b := Finset.sum_le_sum fun i _ ↦ by
          simp only [Y, μ]
          rw [integral_comp_eval (f := fun e ↦ (g e - d) ^ 2)]
          exact hvar_g
      _ = q * (d * b) := by simp
  have hsub : {ω : Fin q → Edge N | 2 * (edgeDeg N v : ℝ) < degRatio p ω v} ⊆
      {ω | q * d ≤ ∑ i ∈ Finset.univ, Y i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h2 : ∑ i ∈ Finset.univ, Y i ω = (q : ℝ) * degRatio p ω v - q * d := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [mul_degRatio_eq_sum p hq ω v]
    rw [h2]
    nlinarith
  have hε : (0 : ℝ) ≤ q * d := by positivity
  refine (measureReal_mono hsub).trans ?_
  rcases (Finset.sum_nonneg (fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (Y i ω)) :
      (0 : ℝ) ≤ ∑ i ∈ (Finset.univ : Finset (Fin q)), ∫ ω, Y i ω ^ 2 ∂μ).eq_or_lt with hv0 | hv0
  · rw [hind.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hL2 hv0.symm (by positivity)]
    positivity
  refine (hind.measureReal_sum_ge_le_exp_bennettRate hL2 hmean hbd hb hv0 hε).trans ?_
  refine (exp_neg_bennettRate_le_exp_neg_bernstein hb hv0 hε).trans ?_
  rw [← exp_neg_bernstein_degRatio_eq (n := Fintype.card V) (d := d) (by linarith) (by linarith)
    hβ hq]
  refine Real.exp_le_exp.mpr ?_
  rw [neg_div, neg_div, neg_le_neg_iff]
  refine div_le_div_of_nonneg_left (sq_nonneg ((q : ℝ) * d)) (by positivity) ?_
  gcongr

/-! ### 3. Lemma 11 -/

/-- **Lemma 11 (explicit form).** If `p_e ≥ β / (n min(deg u, deg v))` for every edge `e = (u, v)`
and `β > 0`, then with probability at least `1 - n exp(-3 β q / (8 n))`,
`∑_{e ∋ v} w̃_e / w_e ≤ 2 deg(v)` for all `v`. -/
theorem lemma11_explicit (p : EdgeDist N) {β : ℝ} (hβ : 0 < β)
    (hp : ∀ e, β / ((Fintype.card V : ℝ) * minDeg e) ≤ p.prob e) {q : ℕ} (hq : 0 < q) :
    1 - Fintype.card V * Real.exp (-(3 * β * q / (8 * Fintype.card V))) ≤
      (sampleMeasure p q).real {ω | ∀ v, degRatio p ω v ≤ 2 * (edgeDeg N v : ℝ)} := by
  have hcompl : {ω : Fin q → Edge N | ∀ v, degRatio p ω v ≤ 2 * (edgeDeg N v : ℝ)}ᶜ =
      ⋃ v, {ω | 2 * (edgeDeg N v : ℝ) < degRatio p ω v} := by
    ext ω
    simp [not_le]
  have hmeas : MeasurableSet
      {ω : Fin q → Edge N | ∀ v, degRatio p ω v ≤ 2 * (edgeDeg N v : ℝ)} :=
    (Set.to_countable _).measurableSet
  have hbad : (sampleMeasure p q).real
      {ω : Fin q → Edge N | ∀ v, degRatio p ω v ≤ 2 * (edgeDeg N v : ℝ)}ᶜ ≤
      Fintype.card V * Real.exp (-(3 * β * q / (8 * Fintype.card V))) := by
    rw [hcompl]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc ∑ v, (sampleMeasure p q).real {ω | 2 * (edgeDeg N v : ℝ) < degRatio p ω v}
        ≤ ∑ _v : V, Real.exp (-(3 * β * q / (8 * Fintype.card V))) :=
          Finset.sum_le_sum fun v _ ↦ measureReal_degRatio_gt_le p hβ hp hq v
      _ = _ := by simp
  rw [measureReal_compl hmeas, probReal_univ] at hbad
  linarith

/-- **Lemma 11** (`main.tex:723–729`), with the sampling constant repaired from `4` to `6`. If
`β > 0`, `p_{(u,v)} ≥ β / (n min(deg u, deg v))` for every edge, and `q ≥ 6 n log n / β`, then
with probability at least `1 - 1/n`, `∑_{e ∋ v} w̃_e / w_e ≤ 2 deg(v)` for all `v ∈ V`. -/
theorem lemma11 (p : EdgeDist N) {β : ℝ} (hβ : 0 < β)
    (hp : ∀ e, β / ((Fintype.card V : ℝ) * minDeg e) ≤ p.prob e) {q : ℕ}
    (hq : 6 * Fintype.card V * Real.log (Fintype.card V) / β ≤ q) :
    1 - 1 / (Fintype.card V : ℝ) ≤
      (sampleMeasure p q).real {ω | ∀ v, degRatio p ω v ≤ 2 * (edgeDeg N v : ℝ)} := by
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hn2 : (2 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast p.two_le_card
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hqpos : 0 < q := by
    have : 0 < 6 * n * Real.log n / β := by positivity
    exact_mod_cast this.trans_le hq
  refine le_trans ?_ (lemma11_explicit p hβ hp hqpos)
  have hexp : Real.exp (-(3 * β * q / (8 * n))) ≤ (n ^ 2)⁻¹ := by
    rw [show (n ^ 2)⁻¹ = Real.exp (-(2 * Real.log n)) by
      rw [Real.exp_neg, show 2 * Real.log n = Real.log (n ^ 2) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    rw [le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ hβ] at hq
    nlinarith
  have : n * Real.exp (-(3 * β * q / (8 * n))) ≤ 1 / n := by
    calc n * Real.exp (-(3 * β * q / (8 * n))) ≤ n * (n ^ 2)⁻¹ := by gcongr
      _ = 1 / n := by field_simp
  linarith

/-! ### 4. Theorem 12 (correctness) -/

/-- **Theorem 12 (correctness).** Let `G` be connected and `0 < ε ≤ 1`. Suppose `p` meets the
requirement of Corollary 6 with `α = 2` (`4 p_e ≥ w_e R_e / (n - 1)`) and of Lemma 11 with
`β = 1/2`. Then for `q ≥ 36 n log n / ε²`, with probability at least `1/2` the sampled graph `H`
has at most `q` edges of nonzero weight and satisfies both
`(1 - ε) xᵀ L x ≤ xᵀ L̃ x ≤ (1 + ε) xᵀ L x` for all `x` (Eq. (2)) and
`∑_{e ∋ v} w̃_e / w_e ≤ 2 deg(v)` for all `v` (Eq. (7)) (`main.tex:773–777`). -/
theorem theorem12_correctness (p : EdgeDist N)
    (hp1 : ∀ e, e.weight * e.resistance / ((Fintype.card V : ℝ) - 1) ≤ 2 ^ 2 * p.prob e)
    (hp2 : ∀ e, (1 / 2) / ((Fintype.card V : ℝ) * minDeg e) ≤ p.prob e)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {q : ℕ}
    (hq : 36 * Fintype.card V * Real.log (Fintype.card V) / ε ^ 2 ≤ q) :
    1 / 2 ≤ (sampleMeasure p q).real {ω |
      (Finset.univ.filter fun e : Edge N ↦ sampleScale p ω e ≠ 0).card ≤ q ∧
      SpectralApprox N ε (sampleLaplacian p ω) ∧
      ∀ v, degRatio p ω v ≤ 2 * (edgeDeg N v : ℝ)} := by
  have hn := p.two_le_card
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hn2 : (2 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hq36 : 36 * n * Real.log n ≤ q := by
    refine le_trans ?_ hq
    rw [le_div_iff₀ (by positivity)]
    have : 0 ≤ 36 * n * Real.log n := by positivity
    nlinarith [pow_le_one₀ hε0.le hε1 (n := 2)]
  have hqpos : 0 < q := by
    have : 0 < 36 * n * Real.log n := by positivity
    exact_mod_cast this.trans_le hq36
  -- the spectral event
  have hA := sparsify_approx_prob_sharp hn p (α := 2) (by norm_num) hp1 (half_pos hε0)
    (by linarith) le_rfl (C := 1) (le_of_eq_of_le (by field_simp; ring) hq)
  rw [show (2 : ℝ) * (ε / 2) = ε by ring] at hA
  -- the degree event
  have hB := lemma11_explicit p (by norm_num : (0 : ℝ) < 1 / 2) hp2 hqpos
  have hexp : Real.exp (-(3 * (1 / 2) * q / (8 * n))) ≤ (n ^ 3)⁻¹ := by
    rw [← exp_neg_three_mul_log (by linarith : (0 : ℝ) < n)]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hB' : 1 - 1 / n ^ 2 ≤ (sampleMeasure p q).real
      {ω | ∀ v, degRatio p ω v ≤ 2 * (edgeDeg N v : ℝ)} := by
    refine le_trans ?_ hB
    have : n * Real.exp (-(3 * (1 / 2) * q / (8 * n))) ≤ 1 / n ^ 2 := by
      calc n * Real.exp (-(3 * (1 / 2) * q / (8 * n))) ≤ n * (n ^ 3)⁻¹ := by gcongr
        _ = 1 / n ^ 2 := by field_simp
    linarith
  -- combine
  have hmeasB : MeasurableSet
      {ω : Fin q → Edge N | ∀ v, degRatio p ω v ≤ 2 * (edgeDeg N v : ℝ)} :=
    (Set.to_countable _).measurableSet
  have hunion := measureReal_union_add_inter (μ := sampleMeasure p q)
    (s := {ω | SpectralApprox N ε (sampleLaplacian p ω)}) hmeasB
  have hle : (sampleMeasure p q).real ({ω | SpectralApprox N ε (sampleLaplacian p ω)} ∪
      {ω | ∀ v, degRatio p ω v ≤ 2 * (edgeDeg N v : ℝ)}) ≤ 1 := measureReal_le_one
  have hfin : ((n - 1) / n ^ 2) + 1 / n ^ 2 ≤ 1 / 2 := by
    rw [← add_div, sub_add_cancel, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hinter : {ω | SpectralApprox N ε (sampleLaplacian p ω)} ∩
      {ω : Fin q → Edge N | ∀ v, degRatio p ω v ≤ 2 * (edgeDeg N v : ℝ)} =
      {ω | (Finset.univ.filter fun e : Edge N ↦ sampleScale p ω e ≠ 0).card ≤ q ∧
        SpectralApprox N ε (sampleLaplacian p ω) ∧
        ∀ v, degRatio p ω v ≤ 2 * (edgeDeg N v : ℝ)} := by
    ext ω
    simp [card_sampleScale_ne_zero_le p ω]
  rw [← hinter]
  linarith

/-! ### 5. The sampling distribution of Theorem 12 -/

/-- `μ_e = 1 / (n min(deg u, deg v))` for `e = (u, v)` (`main.tex:768–771`). -/
def degWeight (e : Edge N) : ℝ := 1 / ((Fintype.card V : ℝ) * minDeg e)

theorem degWeight_pos (e : Edge N) : 0 < degWeight e := by
  have : (1 : ℝ) ≤ minDeg e := by exact_mod_cast one_le_minDeg e
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e.tail⟩
  rw [degWeight]
  positivity

/-- Double counting: `∑_{(u,v) ∈ E} (f(u) + f(v)) = ∑_v deg(v) f(v)`. -/
theorem sum_edge_tail_add_head (f : V → ℝ) :
    ∑ e : Edge N, (f e.tail + f e.head) = ∑ v, (edgeDeg N v : ℝ) * f v := by
  have h1 : ∀ e : Edge N, f e.tail + f e.head = ∑ v, if v ∈ e.val then f v else 0 := by
    intro e
    rw [← Finset.sum_filter]
    have : (Finset.univ.filter fun v ↦ v ∈ e.val) = {e.tail, e.head} := by
      ext v
      simp [mem_iff_eq_tail_or_eq_head]
    rw [this, Finset.sum_pair e.tail_ne_head]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, edgeDeg]

/-- **Normalization of `μ`**: `∑_e 1 / (n min(deg u, deg v)) ≤ 1`. (The paper treats `μ` as a
probability distribution; equality fails in general, e.g. on a path with three vertices.) -/
theorem sum_degWeight_le_one : ∑ e : Edge N, degWeight e ≤ 1 := by
  rcases isEmpty_or_nonempty (Edge N) with h | h
  · simp
  obtain ⟨e₀⟩ := h
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e₀.tail⟩
  set f : V → ℝ := fun v ↦ 1 / ((Fintype.card V : ℝ) * edgeDeg N v)
  have hle : ∀ e : Edge N, degWeight e ≤ f e.tail + f e.head := by
    intro e
    have ht : (1 : ℝ) ≤ edgeDeg N e.tail := by
      exact_mod_cast one_le_edgeDeg (by rw [mem_iff_eq_tail_or_eq_head]; exact Or.inl rfl)
    have hh : (1 : ℝ) ≤ edgeDeg N e.head := by
      exact_mod_cast one_le_edgeDeg (by rw [mem_iff_eq_tail_or_eq_head]; exact Or.inr rfl)
    simp only [degWeight, minDeg_def, f, Nat.cast_min]
    rcases min_choice (edgeDeg N e.tail : ℝ) (edgeDeg N e.head) with h | h <;> rw [h]
    · have : 0 < 1 / ((Fintype.card V : ℝ) * edgeDeg N e.head) := by positivity
      linarith
    · have : 0 < 1 / ((Fintype.card V : ℝ) * edgeDeg N e.tail) := by positivity
      linarith
  calc ∑ e : Edge N, degWeight e ≤ ∑ e : Edge N, (f e.tail + f e.head) :=
        Finset.sum_le_sum fun e _ ↦ hle e
    _ = ∑ v, (edgeDeg N v : ℝ) * f v := sum_edge_tail_add_head f
    _ ≤ ∑ _v : V, 1 / (Fintype.card V : ℝ) := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        rcases Nat.eq_zero_or_pos (edgeDeg N v) with h0 | hpos
        · rw [h0, Nat.cast_zero, zero_mul]; positivity
        · have : (0 : ℝ) < edgeDeg N v := by exact_mod_cast hpos
          simp only [f]
          rw [mul_one_div, div_le_div_iff₀ (by positivity) hn]
          nlinarith
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self hn.ne']

/-- The sampling distribution `p'` of Theorem 12 meets the requirements of Corollary 6 with
`α = 2` and of Lemma 11 with `β = 1/2`, provided the resistance estimates satisfy
`(1 - η) R_e ≤ r_e ≤ (1 + η) R_e` with `η ≤ 1/3` (`main.tex:768–772`). -/
theorem theorem12_requirements (hconn : N.Connected) (r : Edge N → ℝ) {η : ℝ}
    (hη : η ≤ 1 / 3)
    (hr : ∀ e, (1 - η) * e.resistance ≤ r e ∧ r e ≤ (1 + η) * e.resistance)
    (p : EdgeDist N)
    (hp : ∀ e, p.prob e = (e.weight * r e / ∑ f, f.weight * r f +
      degWeight e / ∑ f : Edge N, degWeight f) / 2) :
    (∀ e, e.weight * e.resistance / ((Fintype.card V : ℝ) - 1) ≤ 2 ^ 2 * p.prob e) ∧
      ∀ e, (1 / 2) / ((Fintype.card V : ℝ) * minDeg e) ≤ p.prob e := by
  have hn := p.two_le_card
  have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  obtain ⟨e₀⟩ : Nonempty (Edge N) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := p.sum_prob
    simp at this
  have hrpos : ∀ e, 0 < r e := fun e ↦
    lt_of_lt_of_le (mul_pos (by linarith) e.resistance_pos) (hr e).left
  have hS : 0 < ∑ f : Edge N, f.weight * r f :=
    Finset.sum_pos (fun f _ ↦ mul_pos f.weight_pos (hrpos f)) ⟨e₀, Finset.mem_univ _⟩
  have hSle : ∑ f : Edge N, f.weight * r f ≤ (1 + η) * ((Fintype.card V : ℝ) - 1) := by
    rw [← sum_weight_mul_resistance hconn, Finset.mul_sum]
    exact Finset.sum_le_sum fun f _ ↦ by nlinarith [(hr f).right, f.weight_pos]
  have hM : 0 < ∑ f : Edge N, degWeight f :=
    Finset.sum_pos (fun f _ ↦ degWeight_pos f) ⟨e₀, Finset.mem_univ _⟩
  have hMle := sum_degWeight_le_one (N := N)
  refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
  · -- `4 p'_e ≥ 2 w_e r_e / ∑ w r ≥ w_e R_e / (n - 1)`
    have hμ : 0 ≤ degWeight e / ∑ f : Edge N, degWeight f := (div_pos (degWeight_pos e) hM).le
    have hmain : e.weight * e.resistance / ((Fintype.card V : ℝ) - 1) ≤
        2 * (e.weight * r e / ∑ f, f.weight * r f) := by
      rw [div_le_iff₀ hn1, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hS]
      have hwR : 0 ≤ e.weight * e.resistance := (mul_pos e.weight_pos e.resistance_pos).le
      have h1 := mul_le_mul_of_nonneg_left hSle hwR
      have h2 : (1 + η) * (e.weight * e.resistance) ≤ 2 * (e.weight * r e) := by
        nlinarith [(hr e).left, e.weight_pos, e.resistance_pos]
      nlinarith
    rw [hp]
    linarith
  · -- `p'_e ≥ ½ μ_e / ∑ μ ≥ ½ μ_e`
    rw [hp]
    have h1 : degWeight e ≤ degWeight e / ∑ f : Edge N, degWeight f := by
      rw [le_div_iff₀ hM]
      nlinarith [degWeight_pos e]
    have h2 : 0 ≤ e.weight * r e / ∑ f, f.weight * r f :=
      (div_pos (mul_pos e.weight_pos (hrpos e)) hS).le
    have h3 : (1 / 2) / ((Fintype.card V : ℝ) * minDeg e) = degWeight e / 2 := by
      rw [degWeight]; ring
    rw [h3]
    linarith


/-- **Theorem 12** (`main.tex:768–777`), correctness for the paper's sampling distribution, with
the normalization repaired. Let `G` be connected and let `r_e` be resistance estimates with
`(1 - η) R_e ≤ r_e ≤ (1 + η) R_e` and `η ≤ 1/3`. Sample `q ≥ 36 n log n / ε²` edges
(`0 < ε ≤ 1`) from
`p'_e = ½ (w_e r_e / ∑_f w_f r_f + μ_e / ∑_f μ_f)` with `μ_e = 1 / (n min(deg u, deg v))`.
Then with probability at least `1/2`, `H` has at most `q` edges of nonzero weight and satisfies
both Eq. (2) and Eq. (7). -/
theorem theorem12 (hconn : N.Connected) (r : Edge N → ℝ) {η : ℝ} (hη : η ≤ 1 / 3)
    (hr : ∀ e, (1 - η) * e.resistance ≤ r e ∧ r e ≤ (1 + η) * e.resistance)
    (p : EdgeDist N)
    (hp : ∀ e, p.prob e = (e.weight * r e / ∑ f, f.weight * r f +
      degWeight e / ∑ f : Edge N, degWeight f) / 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {q : ℕ}
    (hq : 36 * Fintype.card V * Real.log (Fintype.card V) / ε ^ 2 ≤ q) :
    1 / 2 ≤ (sampleMeasure p q).real {ω |
      (Finset.univ.filter fun e : Edge N ↦ sampleScale p ω e ≠ 0).card ≤ q ∧
      SpectralApprox N ε (sampleLaplacian p ω) ∧
      ∀ v, degRatio p ω v ≤ 2 * (edgeDeg N v : ℝ)} :=
  have h := theorem12_requirements hconn r hη hr p hp
  theorem12_correctness p h.left h.right hε0 hε1 hq

/-- The distribution `p'` of Theorem 12 (normalized), for positive estimates `r`. -/
def theorem12Dist (r : Edge N → ℝ) (hr : ∀ e, 0 < r e) (hne : Nonempty (Edge N)) : EdgeDist N where
  prob e := (e.weight * r e / ∑ f, f.weight * r f + degWeight e / ∑ f : Edge N, degWeight f) / 2
  prob_nonneg e := by
    have hS : 0 < ∑ f : Edge N, f.weight * r f :=
      Finset.sum_pos (fun f _ ↦ mul_pos f.weight_pos (hr f)) Finset.univ_nonempty
    have hM : 0 < ∑ f : Edge N, degWeight f :=
      Finset.sum_pos (fun f _ ↦ degWeight_pos f) Finset.univ_nonempty
    have := mul_pos e.weight_pos (hr e)
    have := degWeight_pos e
    positivity
  sum_prob := by
    have hS : 0 < ∑ f : Edge N, f.weight * r f :=
      Finset.sum_pos (fun f _ ↦ mul_pos f.weight_pos (hr f)) Finset.univ_nonempty
    have hM : 0 < ∑ f : Edge N, degWeight f :=
      Finset.sum_pos (fun f _ ↦ degWeight_pos f) Finset.univ_nonempty
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
      div_self hS.ne', div_self hM.ne']
    norm_num

theorem theorem12Dist_prob (r : Edge N → ℝ) (hr : ∀ e, 0 < r e) (hne : Nonempty (Edge N))
    (e : Edge N) :
    (theorem12Dist r hr hne).prob e =
      (e.weight * r e / ∑ f, f.weight * r f + degWeight e / ∑ f : Edge N, degWeight f) / 2 := by
  rw [theorem12Dist]

end Papers.arxiv_0803_0929
