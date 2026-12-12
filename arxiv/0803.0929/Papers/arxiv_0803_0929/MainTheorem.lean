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

public import Papers.arxiv_0803_0929.Sparsify

import Mathlib.Data.Sym.Card

/-!
# Theorem 1 and Corollary 6: Spectral Sparsification by Effective-Resistance Sampling

Theorem 1 (`main.tex:158–164`) and Corollary 6 (`main.tex:476–484`) of Spielman–Srivastava
(`arXiv:0803.0929v4`).

The quantitative core is `sparsify_approx_prob`: if `q ≥ 9 C² n log n / ε²` (`C ≥ 1`, `n ≥ 2`)
edges are sampled from any distribution `p` with `α² p_e ≥ w_e R_e / (n - 1)` and `α ε ≤ 1`, then
with probability at least `1 - 1/n`,
`(1 - αε) xᵀ L x ≤ xᵀ L̃ x ≤ (1 + αε) xᵀ L x` for all `x`.

## Main declarations

- `two_mul_card_edge_le`: `2 m ≤ n (n - 1)`.
- `three_div_eight_mul_sq_le_chernoffUpperRate`: `3 δ² / 8 ≤ h₊(δ)` on `[0, 1]`.
- `sparsify_approx_prob`: the explicit-probability sampling theorem.
- `theorem1_explicit` and `theorem1` (**Theorem 1**).
- `corollary6_explicit` and `corollary6` (**Corollary 6**, repaired;
  see `README.md`, Formalization Notes).
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory ElectricalNetwork ElectricalNetwork.ResistorNetwork
  Finset
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_0803_0929

universe u

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ResistorNetwork V}

/-! ### 1. Numerical lemmas -/

omit [DecidableEq V] in
/-- A simple graph on `n` vertices has at most `n (n - 1) / 2` edges: `2 m ≤ n (n - 1)`. -/
theorem two_mul_card_edge_le :
    2 * Fintype.card (Edge N) ≤ Fintype.card V * (Fintype.card V - 1) := by
  classical
  have hinj : Function.Injective
      (fun e : Edge N ↦ (⟨e.val, fun hd ↦ by
        rw [← e.mk_tail_head] at hd
        exact e.tail_ne_head (Sym2.mk_isDiag_iff.mp hd)⟩ : {a : Sym2 V // ¬ a.IsDiag})) := by
    intro e f h
    have h' : e.val = f.val := congrArg (fun x : {a : Sym2 V // ¬ a.IsDiag} ↦ x.val) h
    exact Subtype.ext h'
  have h1 := Fintype.card_le_of_injective _ hinj
  rw [Sym2.card_subtype_not_diag, Nat.choose_two_right] at h1
  have h2 : 2 * (Fintype.card V * (Fintype.card V - 1) / 2) ≤
      Fintype.card V * (Fintype.card V - 1) := Nat.mul_div_le _ _
  omega

/-- The Bernstein comparison `3 δ² / 8 ≤ h₊(δ) = (1 + δ) log (1 + δ) - δ` for `δ ∈ [0, 1]`. -/
theorem three_div_eight_mul_sq_le_chernoffUpperRate {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    3 / 8 * δ ^ 2 ≤ chernoffUpperRate δ := by
  rw [chernoffUpperRate_eq_bennettRate]
  refine le_trans ?_ (bernstein_rate_le_bennettRate hδ0)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg δ]

/-- `exp (-(3 log n)) = 1 / n³`. -/
theorem exp_neg_three_mul_log {n : ℝ} (hn : 0 < n) : Real.exp (-(3 * Real.log n)) = (n ^ 3)⁻¹ := by
  rw [Real.exp_neg, show 3 * Real.log n = Real.log (n ^ 3) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity)]

/-! ### 2. The explicit-probability sampling theorem -/

/-- The event that `H` is an `η`-spectral approximation of `G` (Eq. (2), `main.tex:162`). -/
def SpectralApprox (N : ResistorNetwork V) (η : ℝ) (L' : Matrix V V ℝ) : Prop :=
  ∀ x : V → ℝ, (1 - η) * (x ⬝ᵥ N.laplacianMatrix *ᵥ x) ≤ x ⬝ᵥ L' *ᵥ x ∧
    x ⬝ᵥ L' *ᵥ x ≤ (1 + η) * (x ⬝ᵥ N.laplacianMatrix *ᵥ x)

private lemma prob_pos_of_lower_bound (hn : 2 ≤ Fintype.card V) (p : EdgeDist N) {α : ℝ}
    (hp : ∀ e, e.weight * e.resistance / ((Fintype.card V : ℝ) - 1) ≤ α ^ 2 * p.prob e)
    (e : Edge N) : 0 < p.prob e := by
  have hn2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have h1 : 0 < e.weight * e.resistance / ((Fintype.card V : ℝ) - 1) :=
    div_pos (mul_pos e.weight_pos e.resistance_pos) (by linarith)
  have hpe := hp e
  by_contra hle
  have h0 : α ^ 2 * p.prob e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hle)
  linarith

/-- Sample-matrix norm bound `‖sampleMatrix p e‖ ≤ α² n` under `α² p_e ≥ w_e R_e / (n - 1)`. -/
private lemma norm_sampleMatrix_le_sq_mul_card (hn : 2 ≤ Fintype.card V) (p : EdgeDist N)
    {α : ℝ} (hα : 1 ≤ α)
    (hp : ∀ e, e.weight * e.resistance / ((Fintype.card V : ℝ) - 1) ≤ α ^ 2 * p.prob e)
    (e : Edge N) :
    ‖sampleMatrix p e‖ ≤ α ^ 2 * (Fintype.card V : ℝ) := by
  have hn2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
  have hpos := prob_pos_of_lower_bound hn p hp e
  refine (norm_sampleMatrix_le p e).trans ?_
  have h1 : e.weight * e.resistance ≤ α ^ 2 * ((Fintype.card V : ℝ) - 1) * p.prob e := by
    have hpe := hp e
    rw [div_le_iff₀ hn1] at hpe
    linarith
  have h2 : (p.prob e)⁻¹ * (e.weight * e.resistance) ≤ α ^ 2 * ((Fintype.card V : ℝ) - 1) := by
    rw [inv_mul_le_iff₀ hpos]
    linarith
  nlinarith [sq_nonneg α, hα]

/-- Real-analytic exponent comparison `3 log n ≤ q h₊(δ) / (α² n)` for `δ = 0.99 α ε`. -/
private lemma three_mul_log_le_chernoff_exponent {n α ε C : ℝ} {q : ℕ}
    (hn2 : 2 ≤ n) (hα : 1 ≤ α) (hε : 0 < ε) (hαε : α * ε ≤ 1) (hC : 1 ≤ C)
    (hq : 9 * C ^ 2 * n * Real.log n / ε ^ 2 ≤ q) :
    3 * Real.log n ≤ (q : ℝ) * chernoffUpperRate (99 / 100 * (α * ε)) / (α ^ 2 * n) := by
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hα0 : 0 < α := by linarith
  have hδ0 : 0 < 99 / 100 * (α * ε) := by positivity
  have hδ1 : 99 / 100 * (α * ε) < 1 := by nlinarith
  have hrate := three_div_eight_mul_sq_le_chernoffUpperRate hδ0.le hδ1.le
  rw [le_div_iff₀ (by positivity)]
  have hq' : 9 * C ^ 2 * n * Real.log n ≤ q * ε ^ 2 := by
    rwa [div_le_iff₀ (by positivity)] at hq
  have hC2 : 1 ≤ C ^ 2 := by nlinarith
  have hrate' : 3 / 8 * (99 / 100 * (α * ε)) ^ 2 * q ≤
      q * chernoffUpperRate (99 / 100 * (α * ε)) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  have hnl : 0 ≤ n * Real.log n := mul_nonneg (by linarith) hlog.le
  have h9 : 9 * n * Real.log n ≤ q * ε ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hC2 hnl]
  have hmul := mul_le_mul_of_nonneg_left h9 (sq_nonneg α)
  have hnn : 0 ≤ α ^ 2 * (n * Real.log n) := mul_nonneg (sq_nonneg α) hnl
  nlinarith

/-- **Quantitative sampling theorem (sharp failure bound).** Let `G` have `n ≥ 2` vertices, let
`α ≥ 1`, `0 < ε`, `α ε ≤ 1`, `C ≥ 1`, and `q ≥ 9 C² n log n / ε²`. If `p` is an edge distribution
with `α² p_e ≥ w_e R_e / (n - 1)` for every `e`, then `q` independent samples from `p` give a
graph `H` with `(1 - αε) xᵀ L x ≤ xᵀ L̃ x ≤ (1 + αε) xᵀ L x` for all `x`, with probability at
least `1 - (n - 1)/n²`. -/
theorem sparsify_approx_prob_sharp (hn : 2 ≤ Fintype.card V) (p : EdgeDist N)
    {α : ℝ} (hα : 1 ≤ α)
    (hp : ∀ e, e.weight * e.resistance / ((Fintype.card V : ℝ) - 1) ≤ α ^ 2 * p.prob e)
    {ε : ℝ} (hε : 0 < ε) (hαε : α * ε ≤ 1) {C : ℝ} (hC : 1 ≤ C) {q : ℕ}
    (hq : 9 * C ^ 2 * Fintype.card V * Real.log (Fintype.card V) / ε ^ 2 ≤ q) :
    1 - ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ^ 2 ≤
      (sampleMeasure p q).real {ω | SpectralApprox N (α * ε) (sampleLaplacian p ω)} := by
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hn2 : (2 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hn
  have hn1 : 0 < n - 1 := by linarith
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hα0 : 0 < α := by linarith
  have hpos : ∀ e, 0 < p.prob e := prob_pos_of_lower_bound hn p hp
  have hqpos : 0 < q := by
    have : 0 < 9 * C ^ 2 * n * Real.log n / ε ^ 2 := by positivity
    exact_mod_cast this.trans_le hq
  have hK : ∀ e, ‖sampleMatrix p e‖ ≤ α ^ 2 * n := norm_sampleMatrix_le_sq_mul_card hn p hα hp
  set δ : ℝ := 99 / 100 * (α * ε) with hδ_def
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by nlinarith
  have htail := measureReal_norm_gt_le_of_norm_le p hpos (by positivity) hK hqpos hδ0 hδ1
  have hexp := three_mul_log_le_chernoff_exponent hn2 hα hε hαε hC hq
  have hbad : (sampleMeasure p q).real {ω | δ < ‖projMatrix N * diagonal (sampleScale p ω) *
      projMatrix N - projMatrix N * projMatrix N‖} ≤ (n - 1) / n ^ 2 := by
    refine htail.trans ?_
    have hm : (2 * Fintype.card (Edge N) : ℝ) ≤ n * (n - 1) := by
      have h' : ((2 * Fintype.card (Edge N) : ℕ) : ℝ) ≤
          ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by
        exact_mod_cast two_mul_card_edge_le (N := N)
      rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_ofNat] at h'
    have he : Real.exp (-(q : ℝ) * chernoffUpperRate δ / (α ^ 2 * n)) ≤ (n ^ 3)⁻¹ := by
      rw [← exp_neg_three_mul_log (by linarith : (0 : ℝ) < n)]
      refine Real.exp_le_exp.mpr ?_
      rw [neg_mul, neg_div]
      linarith
    calc 2 * (Fintype.card (Edge N) : ℝ) *
          Real.exp (-(q : ℝ) * chernoffUpperRate δ / (α ^ 2 * n))
        ≤ n * (n - 1) * (n ^ 3)⁻¹ := by gcongr
      _ = (n - 1) / n ^ 2 := by field_simp
  have hsub : {ω : Fin q → Edge N | δ < ‖projMatrix N * diagonal (sampleScale p ω) *
      projMatrix N - projMatrix N * projMatrix N‖}ᶜ ⊆
      {ω : Fin q → Edge N | SpectralApprox N (α * ε) (sampleLaplacian p ω)} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
    intro x
    rw [sampleLaplacian_def]
    exact lemma4 (ε := α * ε) (sampleScale p ω)
      (hω.trans (by rw [hδ_def]; nlinarith [mul_pos hα0 hε])) x
  have hmeas : MeasurableSet {ω : Fin q → Edge N | δ < ‖projMatrix N *
      diagonal (sampleScale p ω) * projMatrix N - projMatrix N * projMatrix N‖} :=
    (Set.to_countable _).measurableSet
  calc 1 - (n - 1) / n ^ 2 ≤ 1 - (sampleMeasure p q).real {ω | δ < ‖projMatrix N *
        diagonal (sampleScale p ω) * projMatrix N - projMatrix N * projMatrix N‖} := by linarith
    _ = (sampleMeasure p q).real {ω | δ < ‖projMatrix N *
        diagonal (sampleScale p ω) * projMatrix N - projMatrix N * projMatrix N‖}ᶜ := by
          rw [measureReal_compl hmeas, probReal_univ]
    _ ≤ _ := measureReal_mono hsub

/-- **Quantitative sampling theorem.** Under the hypotheses of `sparsify_approx_prob_sharp`, the
spectral approximation holds with probability at least `1 - 1/n`. -/
theorem sparsify_approx_prob (hn : 2 ≤ Fintype.card V) (p : EdgeDist N)
    {α : ℝ} (hα : 1 ≤ α)
    (hp : ∀ e, e.weight * e.resistance / ((Fintype.card V : ℝ) - 1) ≤ α ^ 2 * p.prob e)
    {ε : ℝ} (hε : 0 < ε) (hαε : α * ε ≤ 1) {C : ℝ} (hC : 1 ≤ C) {q : ℕ}
    (hq : 9 * C ^ 2 * Fintype.card V * Real.log (Fintype.card V) / ε ^ 2 ≤ q) :
    1 - 1 / (Fintype.card V : ℝ) ≤
      (sampleMeasure p q).real {ω | SpectralApprox N (α * ε) (sampleLaplacian p ω)} := by
  refine le_trans ?_ (sparsify_approx_prob_sharp hn p hα hp hε hαε hC hq)
  have hn2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have : ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ^ 2 ≤ 1 / (Fintype.card V : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-! ### 3. Theorem 1 -/

omit [DecidableEq V] in
/-- Any edge distribution forces `n ≥ 2` (the graph has an edge). -/
theorem EdgeDist.two_le_card (p : EdgeDist N) : 2 ≤ Fintype.card V := by
  by_cases h : Nonempty (Edge N)
  · obtain ⟨e⟩ := h
    exact Fintype.one_lt_card_iff.mpr ⟨_, _, e.tail_ne_head⟩
  · have := p.sum_prob
    rw [not_nonempty_iff] at h
    simp at this

/-- **Theorem 1 (explicit form).** For connected `G` with `n ≥ 2`, `0 < ε ≤ 1`, `C ≥ 1`, and
`q ≥ 9 C² n log n / ε²`, sampling `q` edges from `p_e = w_e R_e / (n - 1)` gives
`(1 - ε) xᵀ L x ≤ xᵀ L̃ x ≤ (1 + ε) xᵀ L x` for all `x` with probability at least `1 - 1/n`. -/
theorem theorem1_explicit (hconn : N.Connected) (hn : 2 ≤ Fintype.card V) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) {C : ℝ} (hC : 1 ≤ C) {q : ℕ}
    (hq : 9 * C ^ 2 * Fintype.card V * Real.log (Fintype.card V) / ε ^ 2 ≤ q) :
    1 - 1 / (Fintype.card V : ℝ) ≤ (sampleMeasure (resistanceDist N hconn hn) q).real
      {ω | SpectralApprox N ε (sampleLaplacian (resistanceDist N hconn hn) ω)} := by
  have := sparsify_approx_prob hn (resistanceDist N hconn hn) le_rfl
    (fun e ↦ by rw [resistanceDist_prob, one_pow, one_mul]) hε0 (by rwa [one_mul]) hC hq
  simpa only [one_mul] using this

/-- **Theorem 1** (`main.tex:158–164`). There is an absolute constant `C > 0` such that for every
connected weighted graph `G` on `n` vertices, every `1/√n < ε ≤ 1`, and `q = ⌈9 C² n log n / ε²⌉`,
the graph `H = Sparsify(G, q)` (sampling with `p_e = w_e R_e / (n - 1)`) satisfies
`(1 - ε) xᵀ L x ≤ xᵀ L̃ x ≤ (1 + ε) xᵀ L x` for all `x` with probability at least `1/2`.

The paper's "`n` sufficiently large" is not needed: the statement holds for every `n` (an edge
distribution exists only when `n ≥ 2`). -/
theorem theorem1 : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (N : ResistorNetwork V), N.Connected →
      ∀ ε : ℝ, 1 / Real.sqrt (Fintype.card V) < ε → ε ≤ 1 →
      ∀ p : EdgeDist N,
        (∀ e, p.prob e = e.weight * e.resistance / ((Fintype.card V : ℝ) - 1)) →
      ∀ q : ℕ, q = ⌈9 * C ^ 2 * Fintype.card V * Real.log (Fintype.card V) / ε ^ 2⌉₊ →
        1 / 2 ≤ (sampleMeasure p q).real
          {ω | SpectralApprox N ε (sampleLaplacian p ω)} := by
  refine ⟨1, one_pos, fun {V} _ _ N _ ε hε hε1 p hp q hq ↦ ?_⟩
  have hn := p.two_le_card
  have hε0 : 0 < ε := lt_of_le_of_lt (by positivity) hε
  have hn2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have key := sparsify_approx_prob hn p le_rfl (fun e ↦ by rw [hp, one_pow, one_mul]) hε0
    (by rwa [one_mul]) le_rfl (hq ▸ Nat.le_ceil _)
  simp only [one_mul] at key
  refine le_trans ?_ key
  rw [div_le_iff₀ (by norm_num)] at *
  have : 1 / (Fintype.card V : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
  linarith

/-! ### 4. Corollary 6 (sampling with approximate resistances) -/

/-- **Corollary 6 (quantitative, Lemma 4 orientation).** Let `G` be connected, `α ≥ 1`, and let
`Z_e ≥ R_e / α` with `∑ w_e Z_e ≤ α ∑ w_e R_e`. Sampling `q ≥ 9 C² n log n / ε²` edges
(`C ≥ 1`, `0 < ε`, `α ε ≤ 1`) from `p'_e = w_e Z_e / ∑ w_f Z_f` gives
`(1 - αε) xᵀ L x ≤ xᵀ L̃ x ≤ (1 + αε) xᵀ L x` for all `x` with probability at least `1 - 1/n`. -/
theorem corollary6_explicit (hconn : N.Connected) {α : ℝ} (hα : 1 ≤ α) (Z : Edge N → ℝ)
    (hZ : ∀ e, e.resistance / α ≤ Z e)
    (hsum : ∑ e : Edge N, e.weight * Z e ≤ α * ∑ e : Edge N, e.weight * e.resistance)
    (p : EdgeDist N) (hp : ∀ e, p.prob e = e.weight * Z e / ∑ f, f.weight * Z f)
    {ε : ℝ} (hε : 0 < ε) (hαε : α * ε ≤ 1) {C : ℝ} (hC : 1 ≤ C) {q : ℕ}
    (hq : 9 * C ^ 2 * Fintype.card V * Real.log (Fintype.card V) / ε ^ 2 ≤ q) :
    1 - 1 / (Fintype.card V : ℝ) ≤
      (sampleMeasure p q).real {ω | SpectralApprox N (α * ε) (sampleLaplacian p ω)} := by
  have hn := p.two_le_card
  have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  have hα0 : 0 < α := by linarith
  have hfost := sum_weight_mul_resistance hconn
  rw [hfost] at hsum
  have hSpos : 0 < ∑ f, f.weight * Z f := by
    have : ∑ f : Edge N, f.weight * (f.resistance / α) ≤ ∑ f, f.weight * Z f :=
      Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_left (hZ f) f.weight_pos.le
    have h2 : ∑ f : Edge N, f.weight * (f.resistance / α) = ((Fintype.card V : ℝ) - 1) / α := by
      simp_rw [mul_div_assoc']
      rw [← Finset.sum_div, hfost]
    rw [h2] at this
    exact (div_pos hn1 hα0).trans_le this
  refine sparsify_approx_prob hn p hα (fun e ↦ ?_) hε hαε hC hq
  rw [hp, div_le_iff₀ hn1]
  have hZe := hZ e
  rw [div_le_iff₀ hα0] at hZe
  have hw := e.weight_pos
  -- `w R ≤ α w Z` and `∑ w Z ≤ α (n - 1)`
  have h1 : e.weight * e.resistance ≤ α * (e.weight * Z e) := by nlinarith
  have h2 : α * (e.weight * Z e) * (∑ f, f.weight * Z f) ≤
      α * (e.weight * Z e) * (α * ((Fintype.card V : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left hsum (by nlinarith [(hZ e), e.resistance_pos])
  have h3 : α ^ 2 * (e.weight * Z e / ∑ f, f.weight * Z f) * ((Fintype.card V : ℝ) - 1) *
      (∑ f, f.weight * Z f) = α ^ 2 * (e.weight * Z e) * ((Fintype.card V : ℝ) - 1) := by
    field_simp
  have h4 : e.weight * e.resistance * (∑ f, f.weight * Z f) ≤
      α ^ 2 * (e.weight * Z e / ∑ f, f.weight * Z f) * ((Fintype.card V : ℝ) - 1) *
      (∑ f, f.weight * Z f) := by
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_right h1 hSpos.le]
  exact le_of_mul_le_mul_right h4 hSpos

/-- The two-sided bound `(1 - η) b ≤ a ≤ (1 + η) b` for `0 ≤ a`, `0 ≤ η ≤ 1`, obtained from
`(1 - η/2) a ≤ b ≤ (1 + η/2) a`. -/
theorem swap_approx {a b η : ℝ} (ha : 0 ≤ a) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (h1 : (1 - η / 2) * a ≤ b) (h2 : b ≤ (1 + η / 2) * a) :
    (1 - η) * b ≤ a ∧ a ≤ (1 + η) * b := by
  have h3 := mul_nonneg hη0 ha
  have h4 := mul_nonneg (mul_nonneg hη0 hη0) ha
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Corollary 6** (`main.tex:476–484`), in the paper's orientation
`(1 - εα) xᵀ L̃ x ≤ xᵀ L x ≤ (1 + εα) xᵀ L̃ x`, with the repair `εα ≤ 1` (see `README.md`).
There is an absolute constant `C > 0` such that for every connected `G`, every `α ≥ 1`, every
`Z` with `Z_e ≥ R_e / α` and `∑ w_e Z_e ≤ α ∑ w_e R_e`, every `1/√n < ε ≤ 1` with `εα ≤ 1`, and
`q = ⌈9 C² n log n / ε²⌉`, sampling from `p'_e = w_e Z_e / ∑ w_f Z_f` gives the bound with
probability at least `1/2`. -/
theorem corollary6 : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (N : ResistorNetwork V), N.Connected →
      ∀ (α : ℝ), 1 ≤ α → ∀ Z : Edge N → ℝ, (∀ e, e.resistance / α ≤ Z e) →
      ∑ e : Edge N, e.weight * Z e ≤ α * ∑ e : Edge N, e.weight * e.resistance →
      ∀ ε : ℝ, 1 / Real.sqrt (Fintype.card V) < ε → ε ≤ 1 → ε * α ≤ 1 →
      ∀ p : EdgeDist N, (∀ e, p.prob e = e.weight * Z e / ∑ f, f.weight * Z f) →
      ∀ q : ℕ, q = ⌈9 * C ^ 2 * Fintype.card V * Real.log (Fintype.card V) / ε ^ 2⌉₊ →
        1 / 2 ≤ (sampleMeasure p q).real {ω | ∀ x : V → ℝ,
          (1 - ε * α) * (x ⬝ᵥ sampleLaplacian p ω *ᵥ x) ≤ x ⬝ᵥ N.laplacianMatrix *ᵥ x ∧
          x ⬝ᵥ N.laplacianMatrix *ᵥ x ≤ (1 + ε * α) * (x ⬝ᵥ sampleLaplacian p ω *ᵥ x)} := by
  refine ⟨2, two_pos, fun {V} _ _ N hconn α hα Z hZ hsum ε hε _ hεα p hp q hq ↦ ?_⟩
  have hn := p.two_le_card
  have hε0 : 0 < ε := lt_of_le_of_lt (by positivity) hε
  have hn2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hq' : 9 * 1 ^ 2 * (Fintype.card V : ℝ) * Real.log (Fintype.card V) / (ε / 2) ^ 2 ≤ q := by
    refine le_trans (le_of_eq ?_) (hq ▸ Nat.le_ceil _)
    field_simp
  have key := corollary6_explicit hconn hα Z hZ hsum p hp (half_pos hε0)
    (by nlinarith) le_rfl hq'
  refine le_trans ?_ (le_trans key (measureReal_mono fun ω hω x ↦ ?_))
  · have : 1 / (Fintype.card V : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    linarith
  · obtain ⟨h1, h2⟩ := hω x
    have hη : α * (ε / 2) = ε * α / 2 := by ring
    rw [hη] at h1 h2
    exact swap_approx (dotProduct_laplacian_nonneg x) (by positivity) hεα h1 h2

/-- A 3-vertex path network `0 — 1 — 2` with unit conductances. -/
@[expose] def path3Network : ResistorNetwork (Fin 3) where
  conductance i j := if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
  conductance_nonneg i j := by split_ifs <;> norm_num
  conductance_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  conductance_self i := by fin_cases i <;> rfl

/-- `path3Network` is connected. -/
theorem path3Network_connected : path3Network.Connected := by
  rw [ResistorNetwork.connected_iff]
  refine ⟨fun u v ↦ ?_⟩
  have h01 : path3Network.supportGraph.Adj 0 1 := by simp [path3Network]
  have h12 : path3Network.supportGraph.Adj 1 2 := by simp [path3Network]
  fin_cases u <;> fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact h01.symm.reachable
  · exact SimpleGraph.Reachable.refl 1
  · exact h12.reachable
  · exact (h01.reachable.trans h12.reachable).symm
  · exact h12.symm.reachable
  · exact SimpleGraph.Reachable.refl 2

private lemma one_sub_mul_le_pow_of_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ q : ℕ, 1 - (q : ℝ) * r ≤ (1 - r) ^ q
  | 0 => by simp
  | q + 1 => by
    have ih := one_sub_mul_le_pow_of_le_one hr0 hr1 q
    have h1 : 0 ≤ 1 - r := sub_nonneg.mpr hr1
    have hmul := mul_le_mul_of_nonneg_right ih h1
    have hq : 0 ≤ (q : ℝ) * r ^ 2 := by positivity
    have hid : (1 - (q : ℝ) * r) * (1 - r) = 1 - ((q : ℝ) + 1) * r + (q : ℝ) * r ^ 2 := by ring
    rw [pow_succ]
    push_cast
    linarith

/-- **Counterexample to Corollary 6 (`main.tex:476–484`) without `ε * α ≤ 1`.**
On `path3Network` (`P_3`), for any `C > 0`, taking `ε = 1`, `q = ⌈9 C² n log n / ε²⌉`, and
`α = q + 2` (so `ε * α > 1`), with `Z(e₁) = R_{e₁} / α` on `e₁ = {0, 1}` and
`Z(e₂) = 2 α - R_{e₁} / α` on `e₂ = {1, 2}`, all hypotheses of `corollary6` except `ε * α ≤ 1`
hold, yet the paper's bound fails with probability `> 1 / 2` because `e₁` is unsampled with
probability `(1 - p'(e₁))^q ≥ 1 - q / α² > 1 / 2`. -/
theorem corollary6_unbounded_counterexample :
    ∀ C : ℝ, 0 < C →
      ∃ (α : ℝ) (Z : Edge path3Network → ℝ) (ε : ℝ) (p : EdgeDist path3Network) (q : ℕ),
        1 ≤ α ∧
        (∀ e, e.resistance / α ≤ Z e) ∧
        ∑ e : Edge path3Network, e.weight * Z e ≤
          α * ∑ e : Edge path3Network, e.weight * e.resistance ∧
        1 / Real.sqrt (Fintype.card (Fin 3)) < ε ∧ ε ≤ 1 ∧
        (∀ e, p.prob e = e.weight * Z e / ∑ f, f.weight * Z f) ∧
        q = ⌈9 * C ^ 2 * Fintype.card (Fin 3) * Real.log (Fintype.card (Fin 3)) / ε ^ 2⌉₊ ∧
        (sampleMeasure p q).real {ω | ∀ x : Fin 3 → ℝ,
          (1 - ε * α) * (x ⬝ᵥ sampleLaplacian p ω *ᵥ x) ≤
              x ⬝ᵥ path3Network.laplacianMatrix *ᵥ x ∧
            x ⬝ᵥ path3Network.laplacianMatrix *ᵥ x ≤
              (1 + ε * α) * (x ⬝ᵥ sampleLaplacian p ω *ᵥ x)} < 1 / 2 := by
  intro C _
  let q : ℕ := ⌈9 * C ^ 2 * Fintype.card (Fin 3) * Real.log (Fintype.card (Fin 3)) / (1 : ℝ) ^ 2⌉₊
  let α : ℝ := (q : ℝ) + 2
  have hα1 : 1 ≤ α := by simp only [α]; linarith [Nat.cast_nonneg (α := ℝ) q]
  have hα_pos : 0 < α := by linarith
  let e₁ : Edge path3Network := ⟨s(0, 1), by simp [path3Network]⟩
  let e₂ : Edge path3Network := ⟨s(1, 2), by simp [path3Network]⟩
  have he_ne : e₁ ≠ e₂ := by
    intro h
    have hv := congrArg Subtype.val h
    simp [e₁, e₂] at hv
  have he_univ : (Finset.univ : Finset (Edge path3Network)) = {e₁, e₂} := by
    ext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      fin_cases a <;> fin_cases b
      · simp [path3Network] at he
      · exact ⟨fun _ ↦ Finset.mem_insert.mpr (Or.inl (Subtype.ext rfl)), fun _ ↦ Finset.mem_univ _⟩
      · simp [path3Network] at he
      · exact ⟨fun _ ↦ Finset.mem_insert.mpr (Or.inl (Subtype.ext Sym2.eq_swap)),
          fun _ ↦ Finset.mem_univ _⟩
      · simp [path3Network] at he
      · exact ⟨fun _ ↦ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext rfl))),
          fun _ ↦ Finset.mem_univ _⟩
      · simp [path3Network] at he
      · exact ⟨fun _ ↦ Finset.mem_insert.mpr
            (Or.inr (Finset.mem_singleton.mpr (Subtype.ext Sym2.eq_swap))),
          fun _ ↦ Finset.mem_univ _⟩
      · simp [path3Network] at he
  have hw1 : e₁.weight = 1 := by rw [Edge.weight_def]; simp [e₁, path3Network]
  have hw2 : e₂.weight = 1 := by rw [Edge.weight_def]; simp [e₂, path3Network]
  have hfost : e₁.resistance + e₂.resistance = 2 := by
    have h := sum_weight_mul_resistance path3Network_connected
    rw [he_univ, Finset.sum_pair he_ne, hw1, hw2, one_mul, one_mul, Fintype.card_fin] at h
    norm_num at h
    exact h
  have hr1_pos : 0 < e₁.resistance := e₁.resistance_pos
  have hr2_pos : 0 < e₂.resistance := e₂.resistance_pos
  let Z : Edge path3Network → ℝ := fun e ↦
    if e = e₁ then e₁.resistance / α else 2 * α - e₁.resistance / α
  have hZ1 : Z e₁ = e₁.resistance / α := by simp [Z]
  have hZ2 : Z e₂ = 2 * α - e₁.resistance / α := by simp [Z, he_ne.symm]
  have hZ_ge : ∀ e, e.resistance / α ≤ Z e := by
    intro e
    have hmem : e ∈ ({e₁, e₂} : Finset (Edge path3Network)) := by
      rw [← he_univ]; exact Finset.mem_univ e
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · rw [hZ1]
    · rw [hZ2]
      have hα2_ge : 2 ≤ α := by simp only [α]; linarith [Nat.cast_nonneg (α := ℝ) q]
      have hsum_div : e₁.resistance / α + e₂.resistance / α = 2 / α := by
        rw [← add_div, hfost]
      have hα2 : 2 / α ≤ 2 * α := by
        rw [div_le_iff₀ hα_pos]
        nlinarith [hα2_ge]
      linarith
  have hsumZ : ∑ e : Edge path3Network, e.weight * Z e = 2 * α := by
    rw [he_univ, Finset.sum_pair he_ne, hw1, hw2, one_mul, one_mul, hZ1, hZ2]
    ring
  have hsum_le : ∑ e : Edge path3Network, e.weight * Z e ≤
      α * ∑ e : Edge path3Network, e.weight * e.resistance := by
    rw [sum_weight_mul_resistance path3Network_connected, Fintype.card_fin, hsumZ]
    norm_num
    linarith
  have hZ_nn : ∀ e, 0 ≤ Z e := fun e ↦ le_trans (div_nonneg e.resistance_pos.le hα_pos.le) (hZ_ge e)
  have hsumZ_pos : 0 < ∑ e : Edge path3Network, e.weight * Z e := by rw [hsumZ]; linarith
  let p : EdgeDist path3Network :=
    { prob := fun e ↦ e.weight * Z e / ∑ f, f.weight * Z f
      prob_nonneg := fun e ↦ div_nonneg (mul_nonneg e.weight_pos.le (hZ_nn e)) hsumZ_pos.le
      sum_prob := by
        rw [← Finset.sum_div, div_self hsumZ_pos.ne'] }
  have hp_prob : ∀ e, p.prob e = e.weight * Z e / ∑ f, f.weight * Z f := fun _ ↦ rfl
  have hp1 : p.prob e₁ ≤ 1 / α ^ 2 := by
    rw [hp_prob, hw1, one_mul, hsumZ, hZ1]
    have hdiv : e₁.resistance / α / (2 * α) = e₁.resistance / (2 * α ^ 2) := by
      field_simp
    rw [hdiv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hε_gt : 1 / Real.sqrt (Fintype.card (Fin 3)) < (1 : ℝ) := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by simp)), Real.lt_sqrt (by norm_num)]
    simp
  refine ⟨α, Z, 1, p, q, hα1, hZ_ge, hsum_le, hε_gt, le_rfl, hp_prob, rfl, ?_⟩
  let bad : Set (Fin q → Edge path3Network) := {ω | ∀ i : Fin q, ω i ≠ e₁}
  have hbad_sub : bad ⊆ {ω | ∀ x : Fin 3 → ℝ,
      (1 - 1 * α) * (x ⬝ᵥ sampleLaplacian p ω *ᵥ x) ≤
          x ⬝ᵥ path3Network.laplacianMatrix *ᵥ x ∧
        x ⬝ᵥ path3Network.laplacianMatrix *ᵥ x ≤
          (1 + 1 * α) * (x ⬝ᵥ sampleLaplacian p ω *ᵥ x)}ᶜ := by
    intro ω hω hgood
    let x : Fin 3 → ℝ := ![1, 0, 0]
    have hquad := (hgood x).2
    have hL : x ⬝ᵥ path3Network.laplacianMatrix *ᵥ x = 1 := by
      rw [dotProduct_laplacian_eq_sum_edge, he_univ, Finset.sum_pair he_ne]
      have h1 : (x e₁.head - x e₁.tail) ^ 2 = 1 := by
        have ht := e₁.mk_tail_head
        have hpair : (e₁.tail = 0 ∧ e₁.head = 1) ∨ (e₁.tail = 1 ∧ e₁.head = 0) := by
          have hs : s(e₁.tail, e₁.head) = s(0, 1) := ht
          rw [Sym2.eq_iff] at hs
          exact hs
        rcases hpair with ⟨ht0, hh1⟩ | ⟨ht1, hh0⟩
        · simp [x, ht0, hh1]
        · simp [x, ht1, hh0]
      have h2 : (x e₂.head - x e₂.tail) ^ 2 = 0 := by
        have ht := e₂.mk_tail_head
        have hpair : (e₂.tail = 1 ∧ e₂.head = 2) ∨ (e₂.tail = 2 ∧ e₂.head = 1) := by
          have hs : s(e₂.tail, e₂.head) = s(1, 2) := ht
          rw [Sym2.eq_iff] at hs
          exact hs
        rcases hpair with ⟨ht1, hh2⟩ | ⟨ht2, hh1⟩
        · simp [x, ht1, hh2]
        · simp [x, ht2, hh1]
      rw [hw1, hw2, h1, h2]
      norm_num
    have hS : x ⬝ᵥ sampleLaplacian p ω *ᵥ x = 0 := by
      rw [sampleLaplacian_def, dotProduct_reweightedLaplacian]
      simp only [dotProduct, mulVec_diagonal, he_univ, Finset.sum_pair he_ne]
      have hsc1 : sampleScale p ω e₁ = 0 := by
        rw [sampleScale_def, sampleCount_def]
        have hfilt : (Finset.univ.filter fun i : Fin q ↦ ω i = e₁) = ∅ := by
          ext i; simp [hω i]
        rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]
      have hw2_inc : (wIncidence path3Network *ᵥ x) e₂ = 0 := by
        rw [wIncidence_mulVec_apply]
        have ht := e₂.mk_tail_head
        have hpair : (e₂.tail = 1 ∧ e₂.head = 2) ∨ (e₂.tail = 2 ∧ e₂.head = 1) := by
          have hs : s(e₂.tail, e₂.head) = s(1, 2) := ht
          rw [Sym2.eq_iff] at hs
          exact hs
        rcases hpair with ⟨ht1, hh2⟩ | ⟨ht2, hh1⟩
        · simp [x, ht1, hh2]
        · simp [x, ht2, hh1]
      rw [hsc1, hw2_inc]
      simp
    rw [hL, hS, mul_zero] at hquad
    linarith
  have hbad_meas : (sampleMeasure p q).real bad = (1 - p.prob e₁) ^ q := by
    have hpi : bad = Set.pi Set.univ fun _ : Fin q ↦ ({e₁}ᶜ : Set (Edge path3Network)) := by
      ext ω; simp [bad]
    rw [Measure.real, hpi, sampleMeasure_def, Measure.pi_pi]
    have hcompl : p.toPMF.toMeasure ({e₁}ᶜ : Set (Edge path3Network)) =
        ENNReal.ofReal (1 - p.prob e₁) := by
      have hmeas : MeasurableSet ({e₁} : Set (Edge path3Network)) := measurableSet_singleton e₁
      rw [measure_compl hmeas (measure_ne_top _ _), measure_univ]
      have hsing : (p.toPMF.toMeasure ({e₁} : Set (Edge path3Network))).toReal = p.prob e₁ :=
        p.toMeasure_real_singleton e₁
      have hprob_nn : 0 ≤ p.prob e₁ := p.prob_nonneg e₁
      have hne_top : p.toPMF.toMeasure ({e₁} : Set (Edge path3Network)) ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hne_top, hsing, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ hprob_nn]
    have hle1 : p.prob e₁ ≤ 1 := by
      rw [hp_prob, div_le_one hsumZ_pos]
      exact Finset.single_le_sum (fun f _ ↦ mul_nonneg f.weight_pos.le (hZ_nn f))
        (Finset.mem_univ e₁)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcompl,
      ← ENNReal.ofReal_pow (sub_nonneg.mpr hle1)]
    exact ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hle1) q)
  have hbad_gt : 1 / 2 < (sampleMeasure p q).real bad := by
    rw [hbad_meas]
    have hp1_nn : 0 ≤ p.prob e₁ := p.prob_nonneg e₁
    have hp1_le1 : p.prob e₁ ≤ 1 := by
      rw [hp_prob, div_le_one hsumZ_pos]
      exact Finset.single_le_sum (fun f _ ↦ mul_nonneg f.weight_pos.le (hZ_nn f))
        (Finset.mem_univ e₁)
    have hbern := one_sub_mul_le_pow_of_le_one hp1_nn hp1_le1 q
    have hq_lt : (q : ℝ) * p.prob e₁ < 1 / 2 := by
      have h1 : (q : ℝ) * p.prob e₁ ≤ (q : ℝ) * (1 / α ^ 2) :=
        mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg q)
      have h2 : (q : ℝ) * (1 / α ^ 2) < 1 / 2 := by
        rw [mul_one_div, div_lt_iff₀ (sq_pos_of_pos hα_pos)]
        simp only [α]
        nlinarith [Nat.cast_nonneg (α := ℝ) q]
      linarith
    linarith
  have hcompl_le : (sampleMeasure p q).real {ω | ∀ x : Fin 3 → ℝ,
      (1 - 1 * α) * (x ⬝ᵥ sampleLaplacian p ω *ᵥ x) ≤
          x ⬝ᵥ path3Network.laplacianMatrix *ᵥ x ∧
        x ⬝ᵥ path3Network.laplacianMatrix *ᵥ x ≤
          (1 + 1 * α) * (x ⬝ᵥ sampleLaplacian p ω *ᵥ x)} ≤
      1 - (sampleMeasure p q).real bad := by
    have hmeas : MeasurableSet {ω : Fin q → Edge path3Network | ∀ x : Fin 3 → ℝ,
        (1 - 1 * α) * (x ⬝ᵥ sampleLaplacian p ω *ᵥ x) ≤
            x ⬝ᵥ path3Network.laplacianMatrix *ᵥ x ∧
          x ⬝ᵥ path3Network.laplacianMatrix *ᵥ x ≤
            (1 + 1 * α) * (x ⬝ᵥ sampleLaplacian p ω *ᵥ x)} :=
      (Set.to_countable _).measurableSet
    have h1 := measureReal_mono hbad_sub (measure_ne_top (sampleMeasure p q) _)
    rw [measureReal_compl hmeas, probReal_univ] at h1
    linarith
  linarith

end Papers.arxiv_0803_0929
