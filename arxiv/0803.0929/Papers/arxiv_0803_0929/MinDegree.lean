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
gives the per-vertex exponent `3 β q / (8 n)` and requires `q ≥ (16 / 3) n log n / β` in place of
the paper's `q > 4 n log n / β` (which fails on `K_{1, n-1}` for large `n`, see
`lemma11_four_counterexample`).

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

/-- Definitional unfolding of `degRatio`. -/
theorem degRatio_def (p : EdgeDist N) {q : ℕ} (ω : Fin q → Edge N) (v : V) :
    degRatio p ω v =
      ∑ e ∈ Finset.univ.filter (fun e : Edge N ↦ v ∈ e.val), sampleScale p ω e := by
  rw [degRatio]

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

/-- **Lemma 11** (`main.tex:723–729`), with the sampling constant repaired from `4` to `16 / 3`.
If `β > 0`, `p_{(u,v)} ≥ β / (n min(deg u, deg v))` for every edge, and `q ≥ (16 / 3) n log n / β`,
then with probability at least `1 - 1/n`, `∑_{e ∋ v} w̃_e / w_e ≤ 2 deg(v)` for all `v ∈ V`. -/
theorem lemma11 (p : EdgeDist N) {β : ℝ} (hβ : 0 < β)
    (hp : ∀ e, β / ((Fintype.card V : ℝ) * minDeg e) ≤ p.prob e) {q : ℕ}
    (hq : (16 / 3 : ℝ) * Fintype.card V * Real.log (Fintype.card V) / β ≤ q) :
    1 - 1 / (Fintype.card V : ℝ) ≤
      (sampleMeasure p q).real {ω | ∀ v, degRatio p ω v ≤ 2 * (edgeDeg N v : ℝ)} := by
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hn2 : (2 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast p.two_le_card
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hqpos : 0 < q := by
    have : 0 < (16 / 3 : ℝ) * n * Real.log n / β := by positivity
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

/-! ### 5. Counterexample to Lemma 11 with constant `4` -/

/-- The star resistor network `K_{1, n-1}` on `Fin n` with center `0` and unit conductances. -/
def starNetwork (n : ℕ) : ResistorNetwork (Fin n) where
  conductance i j := if (i.val = 0 ∧ j.val ≠ 0) ∨ (j.val = 0 ∧ i.val ≠ 0) then 1 else 0
  conductance_nonneg i j := by split_ifs <;> norm_num
  conductance_symm i j := by
    by_cases h : (i.val = 0 ∧ j.val ≠ 0) ∨ (j.val = 0 ∧ i.val ≠ 0)
    · have h' : (j.val = 0 ∧ i.val ≠ 0) ∨ (i.val = 0 ∧ j.val ≠ 0) := h.symm
      simp [h, h']
    · have h' : ¬((j.val = 0 ∧ i.val ≠ 0) ∨ (i.val = 0 ∧ j.val ≠ 0)) := fun x ↦ h x.symm
      simp [h, h']
  conductance_self i := by simp

private lemma starNetwork_connected {n : ℕ} (hn : 2 ≤ n) : (starNetwork n).Connected := by
  rw [ResistorNetwork.connected_iff]
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have hreach0 : ∀ x : Fin n, (starNetwork n).supportGraph.Reachable ⟨0, by omega⟩ x := by
    intro x
    by_cases hx : x.val = 0
    · have : x = ⟨0, by omega⟩ := Fin.ext hx
      rw [this]
    · exact SimpleGraph.Adj.reachable (by simp [starNetwork, hx])
  exact (hreach0 u).symm.trans (hreach0 v)

private lemma factorial_le_exp_mul_pow :
    ∀ k : ℕ, 1 ≤ k → (Nat.factorial k : ℝ) ≤ Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k
  | 0, hk => by omega
  | 1, _ => by simp [Real.exp_ne_zero]
  | k + 2, _ => by
    have ih := factorial_le_exp_mul_pow (k + 1) (by omega)
    set m : ℕ := k + 1
    have hm_pos : (0 : ℝ) < m := by positivity
    have hlog : 1 / ((m : ℝ) + 1) ≤ Real.log (((m : ℝ) + 1) / m) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos (by positivity : (0 : ℝ) < m + 1) hm_pos)
      have h2 : 1 - (((m : ℝ) + 1) / m)⁻¹ = 1 / ((m : ℝ) + 1) := by
        field_simp; ring
      linarith
    have hexp_le : Real.exp 1 ≤ (((m : ℝ) + 1) / m) ^ (m + 1) := by
      have hmul : 1 ≤ ((m : ℝ) + 1) * Real.log (((m : ℝ) + 1) / m) := by
        have h := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ m + 1)
        rwa [mul_one_div, div_self (by positivity)] at h
      have hpow : 1 ≤ Real.log ((((m : ℝ) + 1) / m) ^ (m + 1)) := by
        rw [Real.log_pow]; push_cast; exact hmul
      rw [← Real.exp_le_exp, Real.exp_log (pow_pos (div_pos (by positivity) hm_pos) _)] at hpow
      exact hpow
    have hstep : (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m ≤
        (((m : ℝ) + 1) / Real.exp 1) ^ (m + 1) := by
      have h1 : (m : ℝ) ^ (m + 1) * Real.exp 1 ≤ ((m : ℝ) + 1) ^ (m + 1) := by
        have := mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hm_pos.le (m + 1))
        rwa [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hm_pos.ne')] at this
      have h2 : (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m * (Real.exp 1) ^ (m + 1) =
          (m : ℝ) ^ (m + 1) * Real.exp 1 := by
        rw [div_pow, pow_succ (Real.exp 1) m]
        field_simp [Real.exp_ne_zero]
        rw [← pow_succ']
      have h3 : (((m : ℝ) + 1) / Real.exp 1) ^ (m + 1) * (Real.exp 1) ^ (m + 1) =
          ((m : ℝ) + 1) ^ (m + 1) := by
        rw [div_pow]
        field_simp [Real.exp_ne_zero]
      rw [← h2, ← h3] at h1
      exact le_of_mul_le_mul_right h1 (pow_pos (Real.exp_pos 1) _)
    calc (Nat.factorial (k + 2) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
          rw [show k + 2 = m + 1 from rfl, Nat.factorial_succ]; push_cast; ring
      _ ≤ ((m : ℝ) + 1) * (Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) := by
          gcongr
      _ = Real.exp 1 * ((m : ℝ) + 1) * ((m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) := by ring
      _ ≤ Real.exp 1 * ((m : ℝ) + 1) * (((m : ℝ) + 1) / Real.exp 1) ^ (m + 1) := by
          gcongr
      _ = Real.exp 1 * ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) / Real.exp 1) ^ (k + 2) := by
          push_cast [m]; ring

private lemma exp_neg_sub_sq_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-x - x ^ 2) ≤ 1 - x := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2
  have hderiv : ∀ t, t ≤ 1 / 2 → HasDerivAt g (t * (1 - 2 * t) / (1 - t)) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := by linarith
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - t)) t := by
      have hl := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).log h1t
      convert hl using 1
      simp only [Pi.sub_apply]
      ring
    have hpoly : HasDerivAt (fun y : ℝ ↦ y + y ^ 2) (1 + 2 * t) t := by
      have hp := (hasDerivAt_id' t).add (hasDerivAt_pow 2 t)
      convert hp using 1
      ring
    have hadd := hlog.add hpoly
    convert hadd using 1
    · ext y; dsimp only [g, Pi.add_apply]; ring
    · field_simp; ring
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht ↦ (hderiv t ht.2).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have hmem : t ∈ Set.Ioo (0 : ℝ) (1 / 2) := by simpa [interior_Icc] using ht
        exact (hderiv t hmem.2.le).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have hmem : t ∈ Set.Ioo (0 : ℝ) (1 / 2) := by simpa [interior_Icc] using ht
        rw [(hderiv t hmem.2.le).deriv]
        have hnum : 0 ≤ t * (1 - 2 * t) := mul_nonneg hmem.1.le (by linarith [hmem.2])
        have hden : 0 ≤ 1 - t := by linarith [hmem.2]
        exact div_nonneg hnum hden)
  have h0 : g 0 = 0 := by simp [g]
  have hge := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  rw [h0] at hge
  have hlog_ge : -x - x ^ 2 ≤ Real.log (1 - x) := by dsimp only [g] at hge; linarith
  rw [← Real.exp_le_exp, Real.exp_log (by linarith)] at hlog_ge
  exact hlog_ge

private lemma bonferroni_union_ge {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι) (E : ι → Set Ω)
    (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    ∑ i ∈ s, μ.real (E i) - ∑ i ∈ s, ∑ j ∈ s.filter (· ≠ i), μ.real (E i ∩ E j) ≤
      μ.real (⋃ i ∈ s, E i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hE_s : ∀ i ∈ s, MeasurableSet (E i) := fun i hi ↦ hE i (Finset.mem_insert_of_mem hi)
    have hEa : MeasurableSet (E a) := hE a (Finset.mem_insert_self a s)
    have hUs : MeasurableSet (⋃ i ∈ s, E i) :=
      Finset.measurableSet_biUnion s hE_s
    have ih' := ih hE_s
    have hunion : (⋃ i ∈ insert a s, E i) = E a ∪ ⋃ i ∈ s, E i := by
      ext ω; simp [Finset.mem_insert]
    rw [hunion]
    have hadd := congrArg ENNReal.toReal (measure_union_add_inter (μ := μ) (E a) hUs)
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
      ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hadd
    have hinter : μ.real (E a ∩ ⋃ i ∈ s, E i) ≤ ∑ i ∈ s, μ.real (E a ∩ E i) := by
      have heq : E a ∩ ⋃ i ∈ s, E i = ⋃ i ∈ s, (E a ∩ E i) := Set.inter_iUnion₂ _ _
      rw [heq]
      exact measureReal_biUnion_finset_le s (fun i ↦ E a ∩ E i)
    have hsum1 : ∑ i ∈ insert a s, μ.real (E i) = μ.real (E a) + ∑ i ∈ s, μ.real (E i) :=
      Finset.sum_insert ha
    have hsum2 : ∑ i ∈ insert a s, ∑ j ∈ (insert a s).filter (· ≠ i), μ.real (E i ∩ E j) ≥
        ∑ i ∈ s, μ.real (E a ∩ E i) +
          ∑ i ∈ s, ∑ j ∈ s.filter (· ≠ i), μ.real (E i ∩ E j) := by
      rw [Finset.sum_insert ha]
      have ha_filt : (insert a s).filter (· ≠ a) = s := by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert, ne_eq]
        constructor
        · rintro ⟨rfl | hj, hne⟩
          · exact (hne rfl).elim
          · exact hj
        · intro hj; exact ⟨Or.inr hj, fun h ↦ ha (h ▸ hj)⟩
      rw [ha_filt]
      have hsub_sum : ∑ i ∈ s, ∑ j ∈ s.filter (· ≠ i), μ.real (E i ∩ E j) ≤
          ∑ i ∈ s, ∑ j ∈ (insert a s).filter (· ≠ i), μ.real (E i ∩ E j) :=
        Finset.sum_le_sum fun i hi ↦
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset_filter _ (Finset.subset_insert a s)) fun _ _ _ ↦
              measureReal_nonneg
      simp only [Measure.real] at hsub_sum ⊢
      linarith
    simp only [Measure.real] at ih' hinter hsum1 hsum2 ⊢
    linarith

private lemma sampleCount_eq_measureReal {V : Type*} [Fintype V] [DecidableEq V]
    {N : ResistorNetwork V} (p : EdgeDist N) (q k : ℕ) (hk : k ≤ q) (e : Edge N) :
    (sampleMeasure p q).real {ω | sampleCount ω e = k} =
      (Nat.choose q k : ℝ) * (p.prob e) ^ k * (1 - p.prob e) ^ (q - k) := by
  let S : Finset (Finset (Fin q)) := (Finset.univ : Finset (Fin q)).powersetCard k
  let F (I : Finset (Fin q)) : Set (Fin q → Edge N) :=
    Set.pi Set.univ fun t ↦ if t ∈ I then ({e} : Set (Edge N)) else {e}ᶜ
  have hdecomp : {ω : Fin q → Edge N | sampleCount ω e = k} = ⋃ I ∈ S, F I := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, F, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hcnt
      refine ⟨Finset.univ.filter fun t ↦ ω t = e, ?_, fun t ↦ ?_⟩
      · simpa [← sampleCount_def] using hcnt
      · split_ifs with ht
        · simpa using ht
        · simpa using ht
    · rintro ⟨I, rfl, hI⟩
      rw [sampleCount_def]
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have ht := hI t
      split_ifs at ht with hmem
      · simp only [Set.mem_singleton_iff] at ht
        simp [ht, hmem]
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
        simp [ht, hmem]
  have hdisj : (S : Set (Finset (Fin q))).PairwiseDisjoint F := by
    intro I _ J _ hIJ
    rw [Function.onFun, Set.disjoint_left]
    intro ω hI hJ
    apply hIJ
    ext t
    have hi := hI t (Set.mem_univ t)
    have hj := hJ t (Set.mem_univ t)
    by_cases htI : t ∈ I <;> by_cases htJ : t ∈ J <;> simp only [htI, htJ]
    · simp only [htI, htJ, ↓reduceIte, Set.mem_singleton_iff, Set.mem_compl_iff] at hi hj
      exact absurd hi hj
    · simp only [htI, htJ, ↓reduceIte, Set.mem_singleton_iff, Set.mem_compl_iff] at hi hj
      exact absurd hj hi
  have hmeasF : ∀ I ∈ S, MeasurableSet (F I) := fun I _ ↦
    MeasurableSet.univ_pi fun t ↦ by split_ifs <;> simp
  rw [hdecomp, measureReal_biUnion_finset hdisj (fun I hI ↦ hmeasF I hI)]
  have hF_meas : ∀ I ∈ S, (sampleMeasure p q).real (F I) =
      (p.prob e) ^ k * (1 - p.prob e) ^ (q - k) := by
    intro I hI
    have hcardI : I.card = k := (Finset.mem_powersetCard.mp hI).2
    have hcardIc : Iᶜ.card = q - k := by
      rw [Finset.card_compl, Fintype.card_fin, hcardI]
    rw [Measure.real, sampleMeasure_def, Measure.pi_pi]
    have hsing : p.toPMF.toMeasure ({e} : Set (Edge N)) = ENNReal.ofReal (p.prob e) := by
      have h1 : (p.toPMF.toMeasure ({e} : Set (Edge N))).toReal = p.prob e :=
        p.toMeasure_real_singleton e
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), h1]
    have hcompl : p.toPMF.toMeasure ({e}ᶜ : Set (Edge N)) = ENNReal.ofReal (1 - p.prob e) := by
      rw [measure_compl (measurableSet_singleton e) (measure_ne_top _ _), measure_univ, hsing,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (p.prob_nonneg e)]
    have hprob_le1 : p.prob e ≤ 1 := by
      rw [← p.sum_prob]
      exact Finset.single_le_sum (fun f _ ↦ p.prob_nonneg f) (Finset.mem_univ e)
    have hprod : ∏ t : Fin q, p.toPMF.toMeasure (if t ∈ I then {e} else {e}ᶜ) =
        ENNReal.ofReal ((p.prob e) ^ k * (1 - p.prob e) ^ (q - k)) := by
      have h1 : ∏ t : Fin q, p.toPMF.toMeasure (if t ∈ I then {e} else {e}ᶜ) =
          (∏ t ∈ I, p.toPMF.toMeasure {e}) * ∏ t ∈ Iᶜ, p.toPMF.toMeasure {e}ᶜ := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t ↦ t ∈ I)]
        congr 1
        · refine Finset.prod_congr (by ext t; simp) fun t ht ↦ ?_
          have ht' : t ∈ I := by simpa using ht
          simp [ht']
        · refine Finset.prod_congr (by ext t; simp) fun t ht ↦ ?_
          have ht' : t ∉ I := by simpa using ht
          simp [ht']
      rw [h1, Finset.prod_const, Finset.prod_const, hcardI, hcardIc, hsing, hcompl,
        ← ENNReal.ofReal_pow (p.prob_nonneg e),
        ← ENNReal.ofReal_pow (sub_nonneg.mpr hprob_le1),
        ← ENNReal.ofReal_mul (pow_nonneg (p.prob_nonneg e) k)]
    rw [hprod, ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (p.prob_nonneg e) k)
      (pow_nonneg (sub_nonneg.mpr hprob_le1) (q - k)))]
  rw [Finset.sum_congr rfl hF_meas, Finset.sum_const, nsmul_eq_mul]
  simp [S, Finset.card_powersetCard, Fintype.card_fin, mul_assoc]

private lemma sampleCount_pair_ge_le {V : Type*} [Fintype V] [DecidableEq V]
    {N : ResistorNetwork V} (p : EdgeDist N) (q k₀ : ℕ) {e₁ e₂ : Edge N} (hne : e₁ ≠ e₂) :
    (sampleMeasure p q).real {ω | k₀ ≤ sampleCount ω e₁ ∧ k₀ ≤ sampleCount ω e₂} ≤
      Real.exp (-(2 * Real.log 2) * k₀ + q * (p.prob e₁ + p.prob e₂)) := by
  let μ := sampleMeasure p q
  let X : Fin q → (Fin q → Edge N) → ℝ :=
    fun t ω ↦ if ω t = e₁ ∨ ω t = e₂ then 1 else 0
  have hsub : {ω : Fin q → Edge N | k₀ ≤ sampleCount ω e₁ ∧ k₀ ≤ sampleCount ω e₂} ⊆
      {ω | (2 * (k₀ : ℝ)) ≤ ∑ t : Fin q, X t ω} := by
    intro ω ⟨h1, h2⟩
    have hsum_eq : ∑ t : Fin q, X t ω = (sampleCount ω e₁ : ℝ) + (sampleCount ω e₂ : ℝ) := by
      simp only [X, sampleCount_def]
      have hcard : (Finset.univ.filter fun t : Fin q ↦ ω t = e₁ ∨ ω t = e₂).card =
          (Finset.univ.filter fun t : Fin q ↦ ω t = e₁).card +
            (Finset.univ.filter fun t : Fin q ↦ ω t = e₂).card := by
        have hdisj : Disjoint (Finset.univ.filter fun t : Fin q ↦ ω t = e₁)
            (Finset.univ.filter fun t : Fin q ↦ ω t = e₂) := by
          rw [Finset.disjoint_filter]
          intro t _ ht1 ht2
          exact hne (ht1.symm.trans ht2)
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1
        ext t; simp [Finset.mem_filter]
      rw [← Nat.cast_add, ← hcard]
      simp [Finset.sum_boole]
    change 2 * (k₀ : ℝ) ≤ ∑ t : Fin q, X t ω
    rw [hsum_eq]
    have h1' : (k₀ : ℝ) ≤ sampleCount ω e₁ := by exact_mod_cast h1
    have h2' : (k₀ : ℝ) ≤ sampleCount ω e₂ := by exact_mod_cast h2
    linarith
  have hX_meas : ∀ t : Fin q, Measurable (X t) := fun t ↦
    (Measurable.of_discrete (f := fun e : Edge N ↦
      if e = e₁ ∨ e = e₂ then (1 : ℝ) else 0)).comp (measurable_pi_apply t)
  have hind : iIndepFun X μ := by
    rw [show μ = Measure.pi fun _ : Fin q ↦ p.toPMF.toMeasure from sampleMeasure_def p q]
    exact iIndepFun_pi (μ := fun _ ↦ p.toPMF.toMeasure)
      (X := fun _ e ↦ if e = e₁ ∨ e = e₂ then (1 : ℝ) else 0)
      fun _ ↦ Measurable.of_discrete.aemeasurable
  have hint_t : ∀ t ∈ (Finset.univ : Finset (Fin q)),
      Integrable (fun ω ↦ Real.exp (Real.log 2 * X t ω)) μ := fun t _ ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin q ↦ p.toPMF.toMeasure) t
    have hf : Integrable (fun e : Edge N ↦ Real.exp (Real.log 2 *
        (if e = e₁ ∨ e = e₂ then 1 else 0))) (Measure.map (Function.eval t) μ) := by
      rw [show μ = Measure.pi fun _ : Fin q ↦ p.toPMF.toMeasure from sampleMeasure_def p q,
        hmp.map_eq]
      exact Integrable.of_finite
    exact (integrable_map_measure hf.aestronglyMeasurable
      (measurable_pi_apply t).aemeasurable).mp hf
  have hint_sum : Integrable (fun ω ↦ Real.exp (Real.log 2 * ∑ t : Fin q, X t ω)) μ := by
    have h := hind.integrable_exp_mul_sum hX_meas hint_t
    simpa only [Finset.sum_apply] using h
  have hmgf_sum : mgf (fun ω ↦ ∑ t : Fin q, X t ω) μ (Real.log 2) =
      ∏ t : Fin q, mgf (X t) μ (Real.log 2) := by
    have hfun : (fun ω ↦ ∑ t : Fin q, X t ω) = ∑ t : Fin q, X t := by ext ω; simp
    rw [hfun]
    exact hind.mgf_sum hX_meas Finset.univ
  have hmgf_t : ∀ t : Fin q, mgf (X t) μ (Real.log 2) = 1 + (p.prob e₁ + p.prob e₂) := by
    intro t
    have hmp := measurePreserving_eval (fun _ : Fin q ↦ p.toPMF.toMeasure) t
    have hcomp : mgf (X t) μ (Real.log 2) =
        ∫ e, Real.exp (Real.log 2 * (if e = e₁ ∨ e = e₂ then 1 else 0)) ∂p.toPMF.toMeasure := by
      rw [mgf, show μ = Measure.pi fun _ : Fin q ↦ p.toPMF.toMeasure from sampleMeasure_def p q]
      conv_rhs => rw [← hmp.map_eq]
      rw [integral_map (measurable_pi_apply t).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
    rw [hcomp, integral_fintype Integrable.of_finite]
    have hterm : ∀ e : Edge N, (p.toPMF.toMeasure).real {e} •
        Real.exp (Real.log 2 * (if e = e₁ ∨ e = e₂ then 1 else 0)) =
        p.prob e + (if e = e₁ ∨ e = e₂ then p.prob e else 0) := by
      intro e
      rw [smul_eq_mul, p.toMeasure_real_singleton e]
      split_ifs
      · rw [mul_one, Real.exp_log (by norm_num)]; ring
      · rw [mul_zero, Real.exp_zero, mul_one, add_zero]
    simp_rw [hterm, Finset.sum_add_distrib, p.sum_prob]
    have hsum2 : ∑ e : Edge N, (if e = e₁ ∨ e = e₂ then p.prob e else 0) =
        p.prob e₁ + p.prob e₂ := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun e : Edge N ↦ e = e₁ ∨ e = e₂) = {e₁, e₂} := by
        ext e; simp
      rw [hfilt, Finset.sum_pair hne]
    rw [hsum2]
  have ht_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine (measureReal_mono hsub).trans ?_
  refine (measure_ge_le_exp_mul_mgf (μ := μ) (X := fun ω ↦ ∑ t : Fin q, X t ω)
    (2 * (k₀ : ℝ)) ht_nn hint_sum).trans ?_
  rw [hmgf_sum]
  simp_rw [hmgf_t, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1p : (1 + (p.prob e₁ + p.prob e₂)) ^ q ≤ Real.exp ((q : ℝ) * (p.prob e₁ + p.prob e₂)) := by
    calc (1 + (p.prob e₁ + p.prob e₂)) ^ q
        ≤ (Real.exp (p.prob e₁ + p.prob e₂)) ^ q :=
          pow_le_pow_left₀ (by linarith [p.prob_nonneg e₁, p.prob_nonneg e₂])
            (by linarith [Real.add_one_le_exp (p.prob e₁ + p.prob e₂)]) q
      _ = Real.exp ((q : ℝ) * (p.prob e₁ + p.prob e₂)) := by rw [← Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left h1p (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  ring_nf
  exact le_rfl

private lemma star_exp_one_le : Real.exp 1 ≤ 27 / 8 := by
  have h13 : (2 / 3 : ℝ) ≤ (Real.exp (1 / 3 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
  have hmul : (2 / 3 : ℝ) * Real.exp (1 / 3 : ℝ) ≤ 1 := by
    calc (2 / 3 : ℝ) * Real.exp (1 / 3 : ℝ)
        ≤ (Real.exp (1 / 3 : ℝ))⁻¹ * Real.exp (1 / 3 : ℝ) := by gcongr
      _ = 1 := inv_mul_cancel₀ (Real.exp_ne_zero _)
  have hinv : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by linarith
  calc Real.exp 1 = Real.exp ((3 : ℕ) * (1 / 3 : ℝ)) := by norm_num
    _ = (Real.exp (1 / 3 : ℝ)) ^ 3 := Real.exp_nat_mul (1 / 3) 3
    _ ≤ (3 / 2 : ℝ) ^ 3 := by gcongr
    _ = 27 / 8 := by norm_num

private lemma star_bonferroni_arith {n : ℕ} (hn100 : 100 ≤ n) (hlog100 : 100 ≤ Real.log n)
    (hrpow : Real.log n / (n : ℝ) ^ (1 / 10 : ℝ) ≤ 1 / 1000) :
    1 / (n : ℝ) + (n : ℝ) ^ 2 * (Real.exp 1 * (n : ℝ) ^ (-(304 / 100 : ℝ))) <
      (n - 2 : ℝ) * ((1 / (Real.exp 1 * (8 * Real.log n + 2))) * Real.exp (-1) *
        (n : ℝ) ^ (-(184 / 100 : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := by linarith
  have hn_ge2 : (n : ℝ) - 2 ≥ (98 / 100 : ℝ) * n := by
    have : (100 : ℝ) ≤ n := by exact_mod_cast hn100
    linarith
  have hlog_ub : Real.exp 1 * (8 * Real.log n + 2) * Real.exp 1 ≤ 100 * Real.log n := by
    have hexp_ub : Real.exp 1 ≤ 27 / 8 := star_exp_one_le
    have hexp_pos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp 1 * (8 * Real.log n + 2) * Real.exp 1
        ≤ (27 / 8) * (8 * Real.log n + 2) * (27 / 8) := by gcongr
      _ ≤ 100 * Real.log n := by linarith
  have hinv_lb : (1 / (100 * Real.log n)) ≤
      (1 / (Real.exp 1 * (8 * Real.log n + 2))) * Real.exp (-1) := by
    calc (1 / (100 * Real.log n))
        ≤ 1 / (Real.exp 1 * (8 * Real.log n + 2) * Real.exp 1) := by gcongr
      _ = (1 / (Real.exp 1 * (8 * Real.log n + 2))) * Real.exp (-1) := by
          rw [Real.exp_neg]; field_simp [Real.exp_ne_zero]
  have hterm1 : (98 / 10000 : ℝ) * ((n : ℝ) ^ (-(84 / 100 : ℝ)) / Real.log n) ≤
      (n - 2 : ℝ) * ((1 / (Real.exp 1 * (8 * Real.log n + 2))) * Real.exp (-1) *
        (n : ℝ) ^ (-(184 / 100 : ℝ))) := by
    have hn_rpow : (n : ℝ) * (n : ℝ) ^ (-(184 / 100 : ℝ)) = (n : ℝ) ^ (-(84 / 100 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      norm_num
    have hn2_nonneg : (0 : ℝ) ≤ (n : ℝ) - 2 := by
      linarith [show (100 : ℝ) ≤ n by exact_mod_cast hn100]
    calc (98 / 10000 : ℝ) * ((n : ℝ) ^ (-(84 / 100 : ℝ)) / Real.log n)
        = ((98 / 100 : ℝ) * n) * ((1 / (100 * Real.log n)) * (n : ℝ) ^ (-(184 / 100 : ℝ))) := by
          rw [← hn_rpow]; ring
      _ ≤ (n - 2 : ℝ) * ((1 / (Real.exp 1 * (8 * Real.log n + 2))) * Real.exp (-1) *
            (n : ℝ) ^ (-(184 / 100 : ℝ))) := by
          gcongr
  have hterm2 : (n : ℝ) ^ 2 * (Real.exp 1 * (n : ℝ) ^ (-(304 / 100 : ℝ))) ≤
      (27 / 8 : ℝ) * (n : ℝ) ^ (-(104 / 100 : ℝ)) := by
    have hexp_ub : Real.exp 1 ≤ 27 / 8 := star_exp_one_le
    have hn_rpow : (n : ℝ) ^ 2 * (n : ℝ) ^ (-(304 / 100 : ℝ)) = (n : ℝ) ^ (-(104 / 100 : ℝ)) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
      norm_num
    calc (n : ℝ) ^ 2 * (Real.exp 1 * (n : ℝ) ^ (-(304 / 100 : ℝ)))
        = Real.exp 1 * ((n : ℝ) ^ 2 * (n : ℝ) ^ (-(304 / 100 : ℝ))) := by ring
      _ ≤ (27 / 8 : ℝ) * (n : ℝ) ^ (-(104 / 100 : ℝ)) := by rw [hn_rpow]; gcongr
  have h_compare : 1 / (n : ℝ) + (27 / 8 : ℝ) * (n : ℝ) ^ (-(104 / 100 : ℝ)) <
      (98 / 10000 : ℝ) * ((n : ℝ) ^ (-(84 / 100 : ℝ)) / Real.log n) := by
    have h1n : (1 / (n : ℝ)) = (n : ℝ) ^ (-1 : ℝ) := by rw [one_div, Real.rpow_neg_one]
    have h_le1 : (n : ℝ) ^ (-(104 / 100 : ℝ)) ≤ (n : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le
        (by linarith [show (100 : ℝ) ≤ n by exact_mod_cast hn100]) (by norm_num)
    have h_lhs : 1 / (n : ℝ) + (27 / 8 : ℝ) * (n : ℝ) ^ (-(104 / 100 : ℝ)) ≤
        (35 / 8 : ℝ) * (n : ℝ) ^ (-1 : ℝ) := by
      rw [h1n]; linarith
    have h_rpow_mul :
        (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) ≤ (n : ℝ) ^ (-(84 / 100 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le
        (by linarith [show (100 : ℝ) ≤ n by exact_mod_cast hn100]) (by norm_num)
    have h_rhs : (35 / 8 : ℝ) * (n : ℝ) ^ (-1 : ℝ) <
        (98 / 10000 : ℝ) * ((n : ℝ) ^ (-(84 / 100 : ℝ)) / Real.log n) := by
      rw [mul_div_assoc', lt_div_iff₀ hlog_pos]
      have h1 : (35 / 8 : ℝ) * (n : ℝ) ^ (-1 : ℝ) * Real.log n ≤
          (35 / 8000 : ℝ) * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ)) := by
        have hlog_le' : Real.log n ≤ (1 / 1000 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) := by
          rw [div_le_iff₀ (by positivity)] at hrpow; exact hrpow
        nlinarith [Real.rpow_pos_of_pos hn_pos (-1)]
      have h2 : (35 / 8000 : ℝ) * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ)) ≤
          (35 / 8000 : ℝ) * (n : ℝ) ^ (-(84 / 100 : ℝ)) := by
        gcongr
      have h3 : (35 / 8000 : ℝ) * (n : ℝ) ^ (-(84 / 100 : ℝ)) <
          (98 / 10000 : ℝ) * (n : ℝ) ^ (-(84 / 100 : ℝ)) :=
        mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      linarith
    linarith
  linarith

private lemma star_single_choose_lb {n q k₀ : ℕ}
    (hn100 : 100 ≤ n) (hlog100 : 100 ≤ Real.log n)
    (hrpow : Real.log n / (n : ℝ) ^ (1 / 10 : ℝ) ≤ 1 / 1000)
    (hlog132_gt : (27 / 100 : ℝ) < Real.log (132 / 100))
    (hq_gt : 8 * (n : ℝ) * Real.log n < q)
    (hq_le : (q : ℝ) ≤ 8 * n * Real.log n + 1)
    (hk₀_gt : (q : ℝ) / n < k₀) (hk₀_ge1 : 1 ≤ k₀)
    (hk₀_le : (k₀ : ℝ) ≤ 8 * Real.log n + 2) (hk₀_le_q : k₀ ≤ q) :
    (1 / (Real.exp 1 * (8 * Real.log n + 2))) * Real.exp (-1) * (n : ℝ) ^ (-(184 / 100 : ℝ)) ≤
      (Nat.choose q k₀ : ℝ) * (1 / (2 * (n : ℝ))) ^ k₀ *
        (1 - 1 / (2 * (n : ℝ))) ^ (q - k₀) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge100 : (100 : ℝ) ≤ n := by exact_mod_cast hn100
  have hexp1_gt : (271 / 100 : ℝ) < Real.exp 1 := by
    have h_sum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at h_sum
    linarith
  set r : ℝ := 1 / (2 * n)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hchoose : (((q - k₀ : ℕ) : ℝ) ^ k₀) / (Nat.factorial k₀ : ℝ) ≤ (Nat.choose q k₀ : ℝ) := by
    have hdesc : (q - k₀) ^ k₀ ≤ q.descFactorial k₀ := by
      calc (q - k₀) ^ k₀ = ∏ _j ∈ Finset.range k₀, (q - k₀) := by simp
        _ ≤ ∏ j ∈ Finset.range k₀, (q - j) :=
            Finset.prod_le_prod fun j hj ↦ by
              have hj' := Finset.mem_range.mp hj
              omega
        _ = q.descFactorial k₀ := (Nat.descFactorial_eq_prod_range q k₀).symm
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm] at hdesc
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hdesc
  have hfact := factorial_le_exp_mul_pow k₀ hk₀_ge1
  have hpow_lb : (1 - r) ^ (q - k₀) ≥ Real.exp (-1) * (n : ℝ) ^ (-4 : ℝ) := by
    have hexp_r := exp_neg_sub_sq_le_one_sub hr0 hr1
    have hpow1 : (Real.exp (-r - r ^ 2)) ^ (q - k₀) ≤ (1 - r) ^ (q - k₀) :=
      pow_le_pow_left₀ (Real.exp_nonneg _) hexp_r _
    have hpow2 : Real.exp (-(q : ℝ) * (r + r ^ 2)) ≤ (Real.exp (-r - r ^ 2)) ^ (q - k₀) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hqsub : ((q - k₀ : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le q k₀
      nlinarith [sq_nonneg r]
    have hqr : (q : ℝ) * (r + r ^ 2) ≤ 4 * Real.log n + 1 := by
      have h1 : (q : ℝ) * r ≤ 4 * Real.log n + 1 / (2 * n) := by
        have : (q : ℝ) * r = (q : ℝ) / (2 * n) := by simp [r]; ring
        rw [this, div_le_iff₀ (by positivity), add_mul, one_div_mul_cancel (by positivity)]
        linarith
      have h2 : (q : ℝ) * r ^ 2 ≤ 1 / 2 := by
        have : (q : ℝ) * r ^ 2 = (q : ℝ) / (4 * n ^ 2) := by simp [r]; ring
        rw [this, div_le_iff₀ (by positivity)]
        have hrpow_n : (n : ℝ) ^ (1 / 10 : ℝ) ≤ n := by
          simpa using Real.rpow_le_rpow_of_exponent_le
            (by linarith) (by norm_num : (1 / 10 : ℝ) ≤ 1)
        have hlog_le' : Real.log n ≤ (1 / 1000 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) := by
          rw [div_le_iff₀ (by positivity)] at hrpow; exact hrpow
        nlinarith
      have h3 : (1 : ℝ) / (2 * n) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hn4 : Real.exp (-1) * (n : ℝ) ^ (-4 : ℝ) = Real.exp (-(4 * Real.log n + 1)) := by
      rw [Real.rpow_neg hn_pos.le, neg_add', sub_eq_add_neg,
        Real.exp_add, Real.exp_neg (1 : ℝ),
        show (4 : ℝ) * Real.log n = Real.log ((n : ℝ) ^ 4) by rw [Real.log_pow]; norm_num,
        Real.exp_neg (Real.log ((n : ℝ) ^ 4)), Real.exp_log (by positivity)]
      field_simp [hn_pos.ne', Real.exp_ne_zero]; norm_num
    rw [hn4]
    exact (Real.exp_le_exp.mpr (by linarith)).trans (hpow2.trans hpow1)
  have hbase_ge : (132 / 100 : ℝ) ≤ ((q - k₀ : ℕ) : ℝ) * r * Real.exp 1 / k₀ := by
    have hqk : (4 * Real.log n - 1 : ℝ) ≤ ((q - k₀ : ℕ) : ℝ) * r := by
      have hcast : ((q - k₀ : ℕ) : ℝ) = (q : ℝ) - k₀ := by rw [Nat.cast_sub hk₀_le_q]
      rw [hcast]
      have hqr : 4 * Real.log n ≤ (q : ℝ) * r := by
        have : (q : ℝ) * r = (q : ℝ) / (2 * n) := by simp [r]; ring
        rw [this, le_div_iff₀ (by positivity)]
        linarith
      have hkr : (k₀ : ℝ) * r ≤ 1 := by
        have : (k₀ : ℝ) * r = (k₀ : ℝ) / (2 * n) := by simp [r]; ring
        rw [this, div_le_one (by positivity)]
        have hrpow_n : (n : ℝ) ^ (1 / 10 : ℝ) ≤ n := by
          simpa using Real.rpow_le_rpow_of_exponent_le
            (by linarith) (by norm_num : (1 / 10 : ℝ) ≤ 1)
        have hlog_le' : Real.log n ≤ (1 / 1000 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) := by
          rw [div_le_iff₀ (by positivity)] at hrpow; exact hrpow
        linarith
      linarith
    have hrat : (49 / 100 : ℝ) ≤ ((q - k₀ : ℕ) : ℝ) * r / k₀ := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    calc (132 / 100 : ℝ) ≤ (49 / 100 : ℝ) * Real.exp 1 := by linarith
      _ ≤ (((q - k₀ : ℕ) : ℝ) * r / k₀) * Real.exp 1 := by gcongr
      _ = ((q - k₀ : ℕ) : ℝ) * r * Real.exp 1 / k₀ := by ring
  have hpow_k0 : (n : ℝ) ^ (216 / 100 : ℝ) ≤
      (((q - k₀ : ℕ) : ℝ) * r * Real.exp 1 / k₀) ^ k₀ := by
    have hk0_ge : 8 * Real.log n ≤ (k₀ : ℝ) := by
      have : (8 * Real.log n : ℝ) < (q : ℝ) / n := by
        rw [lt_div_iff₀ hn_pos]; linarith
      linarith
    have h132_pow : Real.exp (216 / 100 * Real.log n) ≤ (132 / 100 : ℝ) ^ k₀ := by
      rw [← Real.exp_log (show (0 : ℝ) < 132 / 100 by norm_num), ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    have hrpow_eq : (n : ℝ) ^ (216 / 100 : ℝ) = Real.exp (216 / 100 * Real.log n) := by
      rw [Real.rpow_def_of_pos hn_pos]; ring_nf
    rw [hrpow_eq]
    exact h132_pow.trans (pow_le_pow_left₀ (by norm_num) hbase_ge k₀)
  have hprod_comb : ((Nat.choose q k₀ : ℝ) * r ^ k₀) ≥
      (1 / (Real.exp 1 * (8 * Real.log n + 2))) * (n : ℝ) ^ (216 / 100 : ℝ) := by
    have h1 : (((q - k₀ : ℕ) : ℝ) ^ k₀ / (Nat.factorial k₀ : ℝ)) * r ^ k₀ ≤
        (Nat.choose q k₀ : ℝ) * r ^ k₀ :=
      mul_le_mul_of_nonneg_right hchoose (pow_nonneg hr0 k₀)
    have h2 : (((q - k₀ : ℕ) : ℝ) * r * Real.exp 1 / k₀) ^ k₀ / (Real.exp 1 * k₀) ≤
        (((q - k₀ : ℕ) : ℝ) ^ k₀ / (Nat.factorial k₀ : ℝ)) * r ^ k₀ := by
      have hpos_den : 0 < Real.exp 1 * (k₀ : ℝ) * ((k₀ : ℝ) / Real.exp 1) ^ k₀ := by positivity
      have h3 : (((q - k₀ : ℕ) : ℝ) ^ k₀) /
          (Real.exp 1 * (k₀ : ℝ) * ((k₀ : ℝ) / Real.exp 1) ^ k₀) ≤
          ((q - k₀ : ℕ) : ℝ) ^ k₀ / (Nat.factorial k₀ : ℝ) :=
        div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg _) k₀) (by positivity) hfact
      have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hr0 k₀)
      refine le_trans (le_of_eq ?_) h4
      rw [div_pow, mul_pow, mul_pow, div_pow, div_pow]
      have hk0_ne : (k₀ : ℝ) ≠ 0 := by positivity
      field_simp [Real.exp_ne_zero, hk0_ne]
    have h3 : (1 / (Real.exp 1 * (8 * Real.log n + 2))) * (n : ℝ) ^ (216 / 100 : ℝ) ≤
        (((q - k₀ : ℕ) : ℝ) * r * Real.exp 1 / k₀) ^ k₀ / (Real.exp 1 * k₀) := by
      calc (1 / (Real.exp 1 * (8 * Real.log n + 2))) * (n : ℝ) ^ (216 / 100 : ℝ)
          ≤ (1 / (Real.exp 1 * k₀)) * (((q - k₀ : ℕ) : ℝ) * r * Real.exp 1 / k₀) ^ k₀ := by
            gcongr
        _ = (((q - k₀ : ℕ) : ℝ) * r * Real.exp 1 / k₀) ^ k₀ / (Real.exp 1 * k₀) := by ring
    exact h3.trans (h2.trans h1)
  have hn_exp : (n : ℝ) ^ (-(184 / 100 : ℝ)) = (n : ℝ) ^ (216 / 100 : ℝ) * (n : ℝ) ^ (-4 : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    norm_num
  calc (1 / (Real.exp 1 * (8 * Real.log n + 2))) * Real.exp (-1) * (n : ℝ) ^ (-(184 / 100 : ℝ))
      = ((1 / (Real.exp 1 * (8 * Real.log n + 2))) * (n : ℝ) ^ (216 / 100 : ℝ)) *
          (Real.exp (-1) * (n : ℝ) ^ (-4 : ℝ)) := by rw [hn_exp]; ring
    _ ≤ ((Nat.choose q k₀ : ℝ) * r ^ k₀) * (1 - r) ^ (q - k₀) := by
        gcongr
    _ = (Nat.choose q k₀ : ℝ) * r ^ k₀ * (1 - r) ^ (q - k₀) := by ring

/-- **Counterexample to Lemma 11 (`main.tex:723–729`) with constant `4` for `β = 1/2`.**
On `starNetwork n` (`K_{1, n-1}`) for sufficiently large `n`, taking `β = 1/2`,
`q = ⌊4 n log n / β⌋₊ + 1 > 4 n log n / β`, and an edge distribution putting `p_e = 1 / (2 n)`
on `n - 2` leaves and `1 - (n - 2) / (2 n)` on the remaining leaf, the probability that
`degRatio p ω v ≤ 2 deg v` for all `v` is strictly less than `1 - 1 / n`. -/
theorem lemma11_four_counterexample :
    ∃ (n : ℕ) (_hn : 2 ≤ n) (p : EdgeDist (starNetwork n)) (q : ℕ),
      (∀ e, (1 / 2 : ℝ) / ((Fintype.card (Fin n) : ℝ) * minDeg e) ≤ p.prob e) ∧
      4 * (Fintype.card (Fin n) : ℝ) * Real.log (Fintype.card (Fin n)) / (1 / 2 : ℝ) < q ∧
      (sampleMeasure p q).real
          {ω | ∀ v, degRatio p ω v ≤ 2 * (edgeDeg (starNetwork n) v : ℝ)} <
        1 - 1 / (Fintype.card (Fin n) : ℝ) := by
  -- Choose `n` large enough that `(n - 2) * n^{-1.84} - n^2 * n^{-3.09} > 1/n` (e.g. `n = 10^8`).
  -- More directly, prove existence of `N₀` via `Filter.Tendsto`!
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hb := Real.exp_bound (show |(69 / 100 : ℝ)| ≤ 1 by norm_num) (n := 5) (by norm_num)
    rw [abs_le] at hb
    have hsum : ∑ m ∈ Finset.range 5, (69 / 100 : ℝ) ^ m / (Nat.factorial m : ℝ) +
        |(69 / 100 : ℝ)| ^ 5 * ((5 + 1 : ℝ) / ((Nat.factorial 5 : ℝ) * 5)) < 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith [hb.2]
  have hexp1_gt : (271 / 100 : ℝ) < Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 6
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hlog132_gt : (27 / 100 : ℝ) < Real.log (132 / 100) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hb := Real.exp_bound (show |(27 / 100 : ℝ)| ≤ 1 by norm_num) (n := 4) (by norm_num)
    rw [abs_le] at hb
    have hsum : ∑ m ∈ Finset.range 4, (27 / 100 : ℝ) ^ m / (Nat.factorial m : ℝ) +
        |(27 / 100 : ℝ)| ^ 4 * ((4 + 1 : ℝ) / ((Nat.factorial 4 : ℝ) * 4)) < 132 / 100 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith [hb.2]
  -- Now take `n` large enough using `Filter.atTop`!
  -- Specifically, for `n` large:
  -- 1) `Real.log n ≥ 100`
  -- 2) `(n : ℝ) ^ (1 / 10 : ℝ) ≥ 100 * Real.log n` (since `log n / n^{1/10} → 0`)
  -- Wait: let's check what we need on `n`:
  -- Single-edge lower bound: `≥ (1 / (Real.exp 1 * k₀)) * Real.exp (-1) * n^{-1.84}`
  -- Pairwise upper bound: `≤ n^{-3.09}` (since `16 * 0.69 - 8 = 11.04 - 8 = 3.04 > 3.03`!).
  -- Union bound: `(n - 2) * (c / log n) * n^{-1.84} - n^2 * n^{-3.04} > 1 / n`!
  -- Since `1 - 1.84 = -0.84 > -1`, `(n - 2) * n^{-1.84} = Ω(n^{-0.84})`,
  -- while `1/n + n^2 * n^{-3.04} = n^{-1} + n^{-1.04} = O(n^{-1})`!
  -- So `n^{0.16} / log n → ∞`!
  have htend_log : Filter.Tendsto (fun n : ℕ ↦ Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htend_pow : Filter.Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ (1 / 10 : ℝ))
      Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ n : ℕ in Filter.atTop,
      100 ≤ n ∧ 100 ≤ Real.log n ∧
        Real.log n / (n : ℝ) ^ (1 / 10 : ℝ) ≤ 1 / (1000 : ℝ) := by
    refine (Filter.eventually_ge_atTop 100).and ?_
    refine (htend_log.eventually_ge_atTop 100).and ?_
    exact (htend_pow.eventually (Iio_mem_nhds (by norm_num))).mono fun n hn ↦ hn.le
  obtain ⟨n, hn100, hlog100, hrpow⟩ := hevent.exists
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := by linarith
  -- Construct `starDist` on `starNetwork n`:
  let lastV : Fin n := ⟨n - 1, by omega⟩
  have hlast_ne : lastV.val ≠ 0 := by simp [lastV]; omega
  let lastE : Edge (starNetwork n) :=
    ⟨s(⟨0, by omega⟩, lastV), by simp [starNetwork, hlast_ne]⟩
  let p : EdgeDist (starNetwork n) :=
    { prob := fun e ↦ if e = lastE then 1 - ((n : ℝ) - 2) / (2 * n) else 1 / (2 * n)
      prob_nonneg := fun e ↦ by
        split_ifs
        · rw [sub_nonneg, div_le_one (by positivity)]; linarith
        · positivity
      sum_prob := by
        -- Count edges of `starNetwork n`: `e ↔ {0, i}` for `i ≠ 0`, total `n - 1` edges.
        let f : {i : Fin n // i.val ≠ 0} → Edge (starNetwork n) :=
          fun i ↦ ⟨s(⟨0, by omega⟩, i.1), by simp [starNetwork, i.2]⟩
        have hf_bij : Function.Bijective f := by
          constructor
          · intro i j hij
            have hv := congrArg Subtype.val hij
            simp only [f, Sym2.eq_iff] at hv
            rcases hv with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Subtype.ext h2
            · exact absurd (congrArg Fin.val h1).symm j.2
          · rintro ⟨e, he⟩
            induction e using Sym2.ind with
            | _ a b =>
              simp only [ResistorNetwork.conductanceSym2_mk, starNetwork] at he
              split_ifs at he with h
              · rcases h with ⟨ha0, hb0⟩ | ⟨hb0, ha0⟩
                · refine ⟨⟨b, hb0⟩, Subtype.ext ?_⟩
                  have ha_eq : (⟨0, by omega⟩ : Fin n) = a := Fin.ext ha0.symm
                  simp [f, ha_eq]
                · refine ⟨⟨a, ha0⟩, Subtype.ext ?_⟩
                  have hb_eq : (⟨0, by omega⟩ : Fin n) = b := Fin.ext hb0.symm
                  simp [f, Sym2.eq_swap, hb_eq]
              · simp at he
        have hcardE : Fintype.card (Edge (starNetwork n)) = n - 1 := by
          rw [← Fintype.card_of_bijective hf_bij]
          have hcardSub : Fintype.card {i : Fin n // i.val ≠ 0} = n - 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_fin]
            have h0 : Fintype.card {i : Fin n // i.val = 0} = 1 := by
              rw [Fintype.card_eq_one_iff]
              exact ⟨⟨⟨0, by omega⟩, rfl⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (Fin.ext hx)⟩
            rw [h0]
          exact hcardSub
        have hsum_ite : ∑ e : Edge (starNetwork n),
            (if e = lastE then 1 - ((n : ℝ) - 2) / (2 * n) else 1 / (2 * n)) =
            (1 - ((n : ℝ) - 2) / (2 * n)) +
              ((Fintype.card (Edge (starNetwork n)) : ℝ) - 1) * (1 / (2 * n)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastE),
            show (if lastE = lastE then 1 - ((n : ℝ) - 2) / (2 * n) else 1 / (2 * n)) =
              1 - ((n : ℝ) - 2) / (2 * n) from by simp]
          have hrest : ∀ e ∈ Finset.univ.erase lastE,
              (if e = lastE then 1 - ((n : ℝ) - 2) / (2 * n) else 1 / (2 * n)) =
                1 / (2 * n) := fun e he ↦ by
            have hne := Finset.ne_of_mem_erase he
            simp [hne]
          rw [Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul,
            Finset.card_erase_of_mem (Finset.mem_univ lastE), Finset.card_univ]
          have hc1 : 1 ≤ Fintype.card (Edge (starNetwork n)) := by omega
          rw [Nat.cast_sub hc1, Nat.cast_one]
        rw [hsum_ite, hcardE]
        have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        rw [hn1_cast]
        field_simp
        ring }
  have hp_min : ∀ e, (1 / 2 : ℝ) / ((Fintype.card (Fin n) : ℝ) * minDeg e) ≤ p.prob e := by
    intro e
    have hmin_ge : 1 ≤ minDeg e := by
      have h1 : 1 ≤ edgeDeg (starNetwork n) e.tail := by
        rw [edgeDeg]
        exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr
          ⟨Finset.mem_univ e, e.mk_tail_head ▸ Sym2.mem_mk_left _ _⟩⟩
      have h2 : 1 ≤ edgeDeg (starNetwork n) e.head := by
        rw [edgeDeg]
        exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr
          ⟨Finset.mem_univ e, e.mk_tail_head ▸ Sym2.mem_mk_right _ _⟩⟩
      exact le_min h1 h2
    have hmin_real : (1 : ℝ) ≤ minDeg e := by exact_mod_cast hmin_ge
    have hlb : (1 / 2 : ℝ) / ((Fintype.card (Fin n) : ℝ) * minDeg e) ≤ 1 / (2 * n) := by
      rw [Fintype.card_fin]
      calc (1 / 2 : ℝ) / ((n : ℝ) * minDeg e) ≤ (1 / 2 : ℝ) / ((n : ℝ) * 1) := by gcongr
        _ = 1 / (2 * n) := by ring
    refine hlb.trans ?_
    change 1 / (2 * n) ≤ if e = lastE then 1 - ((n : ℝ) - 2) / (2 * n) else 1 / (2 * n)
    split_ifs
    · rw [le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]
      linarith
    · exact le_rfl
  let q : ℕ := ⌊8 * (n : ℝ) * Real.log n⌋₊ + 1
  have hq_gt :
      4 * (Fintype.card (Fin n) : ℝ) * Real.log (Fintype.card (Fin n)) / (1 / 2 : ℝ) < q := by
    rw [Fintype.card_fin]
    have h8 : 4 * (n : ℝ) * Real.log n / (1 / 2 : ℝ) = 8 * n * Real.log n := by ring
    rw [h8]
    push_cast [q]
    exact Nat.lt_floor_add_one _
  have hq_le : (q : ℝ) ≤ 8 * (n : ℝ) * Real.log n + 1 := by
    have h := Nat.floor_le (by positivity : (0 : ℝ) ≤ 8 * n * Real.log n)
    push_cast [q]
    linarith
  let k₀ : ℕ := ⌊(q : ℝ) / n⌋₊ + 1
  have hk₀_gt : (q : ℝ) / n < k₀ := by
    push_cast [k₀]
    exact Nat.lt_floor_add_one _
  have hk₀_ge1 : 1 ≤ k₀ := by omega
  have hk₀_le : (k₀ : ℝ) ≤ 8 * Real.log n + 2 := by
    have h1 : (⌊(q : ℝ) / n⌋₊ : ℝ) ≤ (q : ℝ) / n := Nat.floor_le (by positivity)
    have h2 : (q : ℝ) / n ≤ 8 * Real.log n + 1 / n := by
      rw [div_le_iff₀ hn_pos, add_mul, one_div_mul_cancel hn_pos.ne']
      linarith
    have h3 : (1 : ℝ) / n ≤ 1 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      exact div_le_one_of_le₀ hn1 hn_pos.le
    push_cast [k₀]
    linarith
  have hk₀_le_q : k₀ ≤ q := by
    have hq_gt' : 8 * (n : ℝ) * Real.log n < q := by
      rw [Fintype.card_fin] at hq_gt; linarith
    have hn100' : (100 : ℝ) ≤ n := by exact_mod_cast hn100
    have h1 : (k₀ : ℝ) ≤ q := by
      have : (8 * Real.log n + 2 : ℝ) ≤ 8 * n * Real.log n := by nlinarith
      linarith
    exact_mod_cast h1
  -- Define the `n - 2` leaf edges `e_i` for `i ∈ {1, ..., n - 2}`:
  let leaves : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2
  have hleaves_card : leaves.card = n - 2 := by
    have hbij : leaves.card = (Finset.Icc 1 (n - 2)).card := by
      refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun i _ j _ h ↦ Fin.ext h)
        (fun m hm ↦ ?_)
      · simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_Icc.mpr hi
      · simp only [Finset.mem_Icc] at hm
        exact ⟨⟨m, by omega⟩, by simp [leaves, hm.1, hm.2], rfl⟩
    rw [hbij, Nat.card_Icc]
    omega
  let leafEdge : ∀ i ∈ leaves, Edge (starNetwork n) :=
    fun i hi ↦ ⟨s(⟨0, by omega⟩, i), by
      have hi1 := (Finset.mem_filter.mp hi).2.1
      simp [starNetwork, show i.val ≠ 0 by omega]⟩
  -- For any `i ∈ leaves`, `p.prob (leafEdge i hi) = 1 / (2 * n)` and `edgeDeg = 1`:
  have hp_leaf : ∀ i (hi : i ∈ leaves), p.prob (leafEdge i hi) = 1 / (2 * n) := by
    intro i hi
    have hne_last : leafEdge i hi ≠ lastE := by
      intro h
      have hv := congrArg Subtype.val h
      simp only [leafEdge, lastE, Sym2.eq_iff] at hv
      have hi_le := (Finset.mem_filter.mp hi).2.2
      rcases hv with ⟨_, h2⟩ | ⟨h1, _⟩
      · have hval := congrArg Fin.val h2
        simp [lastV] at hval
        omega
      · have hval := congrArg Fin.val h1
        simp [lastV] at hval
        omega
    dsimp only [p]
    simp only [hne_last, ↓reduceIte]
  -- Single-leaf event `E i = {ω | k₀ ≤ sampleCount ω (leafEdge i hi)}`:
  let E (i : Fin n) : Set (Fin q → Edge (starNetwork n)) :=
    if hi : i ∈ leaves then {ω | k₀ ≤ sampleCount ω (leafEdge i hi)} else ∅
  have hE_meas : ∀ i ∈ leaves, MeasurableSet (E i) := fun i _ ↦
    (Set.to_countable _).measurableSet
  -- Single-leaf lower bound:
  have hE_lb : ∀ i ∈ leaves,
      (1 / (Real.exp 1 * (8 * Real.log n + 2))) * Real.exp (-1) * (n : ℝ) ^ (-(184 / 100 : ℝ)) ≤
        (sampleMeasure p q).real (E i) := by
    intro i hi
    have hsub : {ω : Fin q → Edge (starNetwork n) | sampleCount ω (leafEdge i hi) = k₀} ⊆ E i := by
      intro ω hω
      simp only [E, hi, ↓reduceDIte, Set.mem_ofPred_eq] at *
      omega
    refine le_trans ?_ (measureReal_mono hsub)
    rw [sampleCount_eq_measureReal p q k₀ hk₀_le_q (leafEdge i hi), hp_leaf i hi]
    have hq_gt' : 8 * (n : ℝ) * Real.log n < q := by
      rw [Fintype.card_fin] at hq_gt; linarith
    exact star_single_choose_lb hn100 hlog100 hrpow hlog132_gt hq_gt' hq_le hk₀_gt hk₀_ge1
      hk₀_le hk₀_le_q
  -- Pairwise upper bound:
  have hE_pair : ∀ i ∈ leaves, ∀ j ∈ leaves.filter (· ≠ i),
      (sampleMeasure p q).real (E i ∩ E j) ≤ Real.exp 1 * (n : ℝ) ^ (-(304 / 100 : ℝ)) := by
    intro i hi j hj
    have hj' := Finset.mem_filter.mp hj
    have hij : i ≠ j := hj'.2.symm
    have he_ne : leafEdge i hi ≠ leafEdge j hj'.1 := by
      intro h
      have hv := congrArg Subtype.val h
      simp only [leafEdge, Sym2.eq_iff] at hv
      have hi1 := (Finset.mem_filter.mp hi).2.1
      have hj1 := (Finset.mem_filter.mp hj'.1).2.1
      rcases hv with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hij (Fin.ext (congrArg Fin.val h2))
      · exact absurd (congrArg Fin.val h1) (by omega)
    have heq_inter : E i ∩ E j =
        {ω | k₀ ≤ sampleCount ω (leafEdge i hi) ∧ k₀ ≤ sampleCount ω (leafEdge j hj'.1)} := by
      ext ω
      simp [E, hi, hj'.1]
    rw [heq_inter]
    refine (sampleCount_pair_ge_le p q k₀ he_ne).trans ?_
    rw [hp_leaf i hi, hp_leaf j hj'.1]
    have hexp_bound : -(2 * Real.log 2) * k₀ + q * (1 / (2 * n) + 1 / (2 * n)) ≤
        -(304 / 100 : ℝ) * Real.log n + 1 := by
      have hk0_ge : 8 * Real.log n ≤ (k₀ : ℝ) := by
        have hq_gt' : 8 * (n : ℝ) * Real.log n < q := by
          rw [Fintype.card_fin] at hq_gt; linarith
        have : (8 * Real.log n : ℝ) < (q : ℝ) / n := by
          rw [lt_div_iff₀ hn_pos]; linarith
        linarith
      have hqr : (q : ℝ) * (1 / (2 * n) + 1 / (2 * n)) ≤ 8 * Real.log n + 1 := by
        have : (q : ℝ) * (1 / (2 * n) + 1 / (2 * n)) = (q : ℝ) / n := by field_simp; ring
        have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        rw [this, div_le_iff₀ hn_pos]
        nlinarith
      have hlog2_mul : 2 * Real.log 2 * k₀ ≥ 1104 / 100 * Real.log n := by nlinarith
      linarith
    have hrhs : Real.exp (-(304 / 100 : ℝ) * Real.log n + 1) =
        Real.exp 1 * (n : ℝ) ^ (-(304 / 100 : ℝ)) := by
      rw [Real.exp_add, Real.rpow_def_of_pos hn_pos]
      ring_nf
    rw [← hrhs]
    exact Real.exp_le_exp.mpr hexp_bound
  -- Assemble Bonferroni:
  have hbonf := bonferroni_union_ge (sampleMeasure p q) leaves E hE_meas
  have hsum_lb : (n - 2 : ℝ) * ((1 / (Real.exp 1 * (8 * Real.log n + 2))) * Real.exp (-1) *
      (n : ℝ) ^ (-(184 / 100 : ℝ))) ≤ ∑ i ∈ leaves, (sampleMeasure p q).real (E i) := by
    have h1 := Finset.sum_le_sum hE_lb
    rw [Finset.sum_const, nsmul_eq_mul, hleaves_card, Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_two] at h1
    exact h1
  have hsum_pair : ∑ i ∈ leaves, ∑ j ∈ leaves.filter (· ≠ i), (sampleMeasure p q).real (E i ∩ E j) ≤
      (n : ℝ) ^ 2 * (Real.exp 1 * (n : ℝ) ^ (-(304 / 100 : ℝ))) := by
    have h1 : ∑ i ∈ leaves, ∑ j ∈ leaves.filter (· ≠ i), (sampleMeasure p q).real (E i ∩ E j) ≤
        ∑ _i ∈ leaves, ∑ _j ∈ leaves, (Real.exp 1 * (n : ℝ) ^ (-(304 / 100 : ℝ))) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      refine (Finset.sum_le_sum (hE_pair i hi)).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
        positivity
    refine h1.trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul, hleaves_card]
    have hle : ((n - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 2
    have hnn : (0 : ℝ) ≤ Real.exp 1 * (n : ℝ) ^ (-(304 / 100 : ℝ)) := by positivity
    calc ((n - 2 : ℕ) : ℝ) * (((n - 2 : ℕ) : ℝ) * (Real.exp 1 * (n : ℝ) ^ (-(304 / 100 : ℝ))))
        ≤ (n : ℝ) * ((n : ℝ) * (Real.exp 1 * (n : ℝ) ^ (-(304 / 100 : ℝ)))) := by gcongr
      _ = (n : ℝ) ^ 2 * (Real.exp 1 * (n : ℝ) ^ (-(304 / 100 : ℝ))) := by ring
  -- Compare `(n - 2) * ... - n^2 * ... > 1 / n` using `n >= 100` and `log n / n^{1/10} <= 1/1000`:
  have hbad_gt_inv_n : 1 / (n : ℝ) < (sampleMeasure p q).real (⋃ i ∈ leaves, E i) := by
    have h_arith := star_bonferroni_arith hn100 hlog100 hrpow
    have hdiff : (n - 2 : ℝ) * ((1 / (Real.exp 1 * (8 * Real.log n + 2))) * Real.exp (-1) *
        (n : ℝ) ^ (-(184 / 100 : ℝ))) -
        (n : ℝ) ^ 2 * (Real.exp 1 * (n : ℝ) ^ (-(304 / 100 : ℝ))) ≤
        (sampleMeasure p q).real (⋃ i ∈ leaves, E i) :=
      (sub_le_sub hsum_lb hsum_pair).trans hbonf
    exact lt_of_lt_of_le (by linarith only [h_arith]) hdiff
  -- Finally, `(⋃ i ∈ leaves, E i) ⊆ {ω | ∀ v, degRatio p ω v ≤ 2 * edgeDeg (starNetwork n) v}ᶜ`:
  have hbad_sub : (⋃ i ∈ leaves, E i) ⊆
      {ω : Fin q → Edge (starNetwork n) |
        ∀ v, degRatio p ω v ≤ 2 * (edgeDeg (starNetwork n) v : ℝ)}ᶜ := by
    intro ω hω hgood
    obtain ⟨i, hi, hEi⟩ := Set.mem_iUnion₂.mp hω
    dsimp only [E] at hEi
    split_ifs at hEi
    have hdeg_le := hgood i
    have hfilt : (Finset.univ.filter fun e : Edge (starNetwork n) ↦ i ∈ e.val) =
        {leafEdge i hi} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hie
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b =>
          simp only [ResistorNetwork.conductanceSym2_mk, starNetwork] at he
          have hi_ne0 : i.val ≠ 0 := by
            have := (Finset.mem_filter.mp hi).2.1; omega
          split_ifs at he with h
          · rcases h with ⟨ha0, hb0⟩ | ⟨hb0, ha0⟩
            · simp only [Sym2.mem_iff] at hie
              have hbi : b = i := by
                rcases hie with rfl | rfl
                · exact absurd ha0 hi_ne0
                · rfl
              have ha' : a = ⟨0, by omega⟩ := Fin.ext ha0
              exact Subtype.ext (show s(a, b) = (leafEdge i hi).val by rw [ha', hbi])
            · simp only [Sym2.mem_iff] at hie
              have hai : a = i := by
                rcases hie with rfl | rfl
                · rfl
                · exact absurd hb0 hi_ne0
              have hb' : b = ⟨0, by omega⟩ := Fin.ext hb0
              exact Subtype.ext (show s(a, b) = (leafEdge i hi).val by
                rw [hai, hb']; exact Sym2.eq_swap)
          · simp at he
      · rintro rfl
        simp [leafEdge]
    have hdeg_i : edgeDeg (starNetwork n) i = 1 := by
      rw [edgeDeg, hfilt, Finset.card_singleton]
    have hratio_i : degRatio p ω i = sampleScale p ω (leafEdge i hi) := by
      rw [degRatio, hfilt, Finset.sum_singleton]
    rw [hratio_i, hdeg_i, Nat.cast_one, mul_one, sampleScale_def, hp_leaf i hi] at hdeg_le
    have hcnt_le : (sampleCount ω (leafEdge i hi) : ℝ) ≤ (q : ℝ) / n := by
      have h1 : (sampleCount ω (leafEdge i hi) : ℝ) / ((q : ℝ) * (1 / (2 * n))) =
          2 * (sampleCount ω (leafEdge i hi) : ℝ) / ((q : ℝ) / n) := by
        field_simp
      rw [h1, div_le_iff₀ (by positivity)] at hdeg_le
      linarith
    have hk0_le_cnt : (k₀ : ℝ) ≤ sampleCount ω (leafEdge i hi) := by exact_mod_cast hEi
    linarith
  have hmeas_good : MeasurableSet
      {ω : Fin q → Edge (starNetwork n) |
        ∀ v, degRatio p ω v ≤ 2 * (edgeDeg (starNetwork n) v : ℝ)} :=
    (Set.to_countable _).measurableSet
  have hbad_le := measureReal_mono hbad_sub (measure_ne_top (sampleMeasure p q) _)
  rw [measureReal_compl hmeas_good, probReal_univ] at hbad_le
  refine ⟨n, hn2, p, q, hp_min, hq_gt, by rw [Fintype.card_fin]; linarith⟩

end Papers.arxiv_0803_0929
