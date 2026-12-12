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

public import Papers.arxiv_0803_0929.AchlioptasJL
public import Papers.arxiv_0803_0929.Projection

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 4: Computing Approximate Resistances

Section 4 of Spielman–Srivastava (`arXiv:0803.0929v4`, `main.tex:495–708`): the embedding
identity `R_uv = ‖W^{1/2} B L⁺ (χ_u - χ_v)‖²`, Achlioptas's Johnson–Lindenstrauss Lemma 7
(imported from `AchlioptasJL`), the solver-error Lemma 9 (`lem:error2`), the probabilistic
dimension-reduction Theorem 2 (`theorem2`, `theorem2_explicit`), and the resistance lower bound
of Proposition 10 (`pro:resistances`).

The running-time claims (the `Õ(m log r / ε²)` bound of Theorem 2 and the Spielman–Teng solver
complexity of Theorem 8) are not formalized; the solver accuracy guarantee enters as an explicit
hypothesis `hrow` (see `README.md`).

All three results rest on the **Dirichlet bound**
`(x(u) - x(v))² ≤ R_uv · xᵀ L x` (`sq_sub_le_mpEffectiveResistance_mul`). It replaces the paper's
path-plus-Cauchy–Schwarz argument in Lemma 9 and gives a stronger intermediate estimate, which is
then specialized to the paper's precision `δ`.

## Main declarations

- `colDistSq Z u v = ‖Z (χ_u - χ_v)‖²`, `colDistSq_eq_dotProduct`.
- `resistanceEmbedding`, `mpEffectiveResistance_eq_embedding_distSq` (`main.tex:505–511`).
- `theorem2_jl`: deterministic JL accuracy for the embedding gives `(1 ± ε)` resistance estimates
  for `Z = Q W^{1/2} B L⁺`.
- `lemma9`: solver accuracy `‖z_i - z̃_i‖_L ≤ δ ‖z_i‖_L` gives `(1 ± ε)²` estimates for `Z̃`.
- `theorem2_explicit`, `theorem2`: probabilistic Theorem 2 over random `±1/√k` matrices
  `Q ~ rademacherJLMeasure k (Edge N)` with `k = ⌈C log n / ε²⌉`, achieving `(1 ± ε)` estimates
  for `jlMatrix N (Matrix.of Q)` and every row-approximation `Z̃` with probability at least
  `1 - 1/n`.
- `theorem2_correctness`: deterministic correctness step given `hJL` and `hrow`.
- `prop10` (`u ≠ v`) and `prop10_diag_counterexample` (the literal `u = v` case fails).
-/

public section

noncomputable section

open Matrix MeasureTheory ElectricalNetwork ElectricalNetwork.ResistorNetwork Finset

namespace Papers.arxiv_0803_0929

universe u

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ResistorNetwork V}

/-! ### 1. The Dirichlet bound -/

omit [DecidableEq V] in
theorem dotProduct_unitDemand (u v : V) (x : V → ℝ) : unitDemand u v ⬝ᵥ x = x u - x v := by
  classical
  rw [unitDemand_eq_single_sub_single, sub_dotProduct, single_dotProduct, single_dotProduct,
    one_mul, one_mul]

omit [DecidableEq V] in
theorem mulVec_unitDemand_apply {ι : Type*} (Z : Matrix ι V ℝ) (u v : V) (i : ι) :
    (Z *ᵥ unitDemand u v) i = Z i u - Z i v := by
  rw [mulVec, dotProduct_comm, dotProduct_unitDemand]

/-- `L L⁺ (χ_u - χ_v) = χ_u - χ_v` when `u` and `v` are connected. -/
theorem laplacian_mulVec_lapPinv_unitDemand {u v : V} (hreach : N.supportGraph.Reachable u v) :
    N.laplacianMatrix *ᵥ (lapPinv N *ᵥ unitDemand u v) = unitDemand u v := by
  have h := isUnitPotential_hermitianPseudoInverse_mulVec hreach
  rw [isUnitPotential_def] at h
  rw [lapPinv_def, laplacianMatrix_mulVec_eq_netCurrent]
  exact funext h

/-- The bilinear form of the Laplacian factors through `W^{1/2} B`. -/
theorem dotProduct_laplacian_eq_wIncidence' (y x : V → ℝ) :
    y ⬝ᵥ N.laplacianMatrix *ᵥ x = (wIncidence N *ᵥ y) ⬝ᵥ (wIncidence N *ᵥ x) := by
  rw [← transpose_wIncidence_mul_wIncidence, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]

/-- The energy of the unit potential is the effective resistance. -/
theorem mpEffectiveResistance_eq_energy {u v : V} (hreach : N.supportGraph.Reachable u v) :
    N.mpEffectiveResistance u v =
      (lapPinv N *ᵥ unitDemand u v) ⬝ᵥ N.laplacianMatrix *ᵥ (lapPinv N *ᵥ unitDemand u v) := by
  rw [laplacian_mulVec_lapPinv_unitDemand hreach, dotProduct_comm, mpEffectiveResistance_def,
    lapPinv_def]

/-- **Dirichlet bound.** If `u` and `v` are connected, then for every `x`,
`(x(u) - x(v))² ≤ R_uv · xᵀ L x`. -/
theorem sq_sub_le_mpEffectiveResistance_mul {u v : V} (hreach : N.supportGraph.Reachable u v)
    (x : V → ℝ) :
    (x u - x v) ^ 2 ≤ N.mpEffectiveResistance u v * (x ⬝ᵥ N.laplacianMatrix *ᵥ x) := by
  set φ := lapPinv N *ᵥ unitDemand u v
  have h1 : x u - x v = φ ⬝ᵥ N.laplacianMatrix *ᵥ x := by
    rw [← dotProduct_unitDemand, ← laplacian_mulVec_lapPinv_unitDemand hreach, dotProduct_comm,
      dotProduct_mulVec, ← mulVec_transpose, laplacianMatrix_transpose, dotProduct_comm]
  rw [h1, mpEffectiveResistance_eq_energy hreach, dotProduct_laplacian_eq_wIncidence',
    dotProduct_laplacian_eq_wIncidence', dotProduct_laplacian_eq_wIncidence']
  simp only [dotProduct, ← sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-! ### 2. Proposition 10 -/

omit [Fintype V] [DecidableEq V] in
theorem conductance_le_of_weight_le {wmax : ℝ} (hwmax : ∀ e : Edge N, e.weight ≤ wmax)
    (hw0 : 0 ≤ wmax) (i j : V) : N.conductance i j ≤ wmax := by
  rcases (N.conductance_nonneg i j).eq_or_lt with h | h
  · rw [← h]; exact hw0
  · have hp : 0 < N.conductanceSym2 s(i, j) := by rwa [N.conductanceSym2_mk]
    let e : Edge N := ⟨s(i, j), hp⟩
    have h2 : e.weight = N.conductance i j := (Edge.weight_def e).trans (N.conductanceSym2_mk i j)
    exact h2 ▸ hwmax e

omit [DecidableEq V] in
theorem sum_sum_sub_sq (x : V → ℝ) :
    ∑ i, ∑ j, (x i - x j) ^ 2 =
      2 * (Fintype.card V : ℝ) * ∑ i, x i ^ 2 - 2 * (∑ i, x i) ^ 2 := by
  have h : ∀ i j, (x i - x j) ^ 2 = x i ^ 2 + x j ^ 2 - 2 * x i * x j := fun i j ↦ by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

omit [Fintype V] [DecidableEq V] in
theorem exists_edge_of_ne (hconn : N.Connected) {u v : V} (huv : u ≠ v) :
    Nonempty (Edge N) := by
  obtain ⟨p⟩ := hconn.preconnected u v
  cases p with
  | nil => exact absurd rfl huv
  | cons h _ => exact ⟨⟨s(u, _), by rw [N.conductanceSym2_mk]; exact h⟩⟩

/-- **Proposition 10** (`main.tex:681–686`), for distinct vertices. If `G` is connected and every
edge weight is at most `w_max`, then `R_uv ≥ 2 / (n w_max)` for all `u ≠ v`.

The proof tests the Dirichlet bound with `x = χ_u - χ_v` and compares `xᵀ L x` with the
Laplacian of `w_max K_n`; this is the energy form of the paper's Rayleigh-monotonicity argument. -/
theorem prop10 (hconn : N.Connected) {wmax : ℝ} (hwmax : ∀ e : Edge N, e.weight ≤ wmax)
    {u v : V} (huv : u ≠ v) :
    2 / ((Fintype.card V : ℝ) * wmax) ≤ N.mpEffectiveResistance u v := by
  obtain ⟨e⟩ := exists_edge_of_ne hconn huv
  have hw0 : 0 < wmax := e.weight_pos.trans_le (hwmax e)
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨u⟩
  set x := unitDemand u v
  have hd := sq_sub_le_mpEffectiveResistance_mul (hconn.preconnected u v) x
  have hxu : x u - x v = 2 := by
    simp only [x]
    rw [unitDemand_apply_left huv, unitDemand_apply_right huv]
    norm_num
  have hsq : ∑ i, x i ^ 2 = 2 := by
    have := dotProduct_unitDemand u v x
    rw [hxu] at this
    rw [← this, dotProduct]
    simp only [sq]
    rfl
  have hsum : ∑ i, x i = 0 := sum_unitDemand u v
  have hE : x ⬝ᵥ N.laplacianMatrix *ᵥ x ≤ wmax * (Fintype.card V : ℝ) * 2 := by
    rw [dotProduct_laplacianMatrix_mulVec_eq_half_sum_sq]
    calc (1 / 2 : ℝ) * ∑ i, ∑ j, N.conductance i j * (x i - x j) ^ 2
        ≤ (1 / 2 : ℝ) * ∑ i, ∑ j, wmax * (x i - x j) ^ 2 := by
          gcongr with i _ j _
          exact conductance_le_of_weight_le hwmax hw0.le i j
      _ = wmax * (Fintype.card V : ℝ) * 2 := by
          simp only [← Finset.mul_sum]
          rw [sum_sum_sub_sq, hsq, hsum]
          ring
  rw [hxu] at hd
  rw [div_le_iff₀ (by positivity)]
  have hR := N.mpEffectiveResistance_nonneg u v
  nlinarith

/-- The literal Proposition 10 fails on the diagonal: `R_uu = 0 < 2 / (n w_max)`. -/
theorem prop10_diag_counterexample (u : V) {wmax : ℝ} (hw : 0 < wmax) :
    ¬ 2 / ((Fintype.card V : ℝ) * wmax) ≤ N.mpEffectiveResistance u u := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨u⟩
  rw [mpEffectiveResistance_self, not_le]
  positivity

/-! ### 3. The resistance embedding and Theorem 2 (Johnson–Lindenstrauss step) -/

/-- `colDistSq Z u v = ‖Z (χ_u - χ_v)‖² = ∑_i (Z(i, u) - Z(i, v))²`: the squared distance between
columns `u` and `v` of `Z`. -/
def colDistSq {ι : Type*} [Fintype ι] (Z : Matrix ι V ℝ) (u v : V) : ℝ :=
  ∑ i, (Z i u - Z i v) ^ 2

omit [Fintype V] [DecidableEq V] in
/-- Definitional unfolding of `colDistSq`. -/
theorem colDistSq_def {ι : Type*} [Fintype ι] (Z : Matrix ι V ℝ) (u v : V) :
    colDistSq Z u v = ∑ i, (Z i u - Z i v) ^ 2 := by
  rw [colDistSq]

omit [DecidableEq V] in
theorem colDistSq_eq_dotProduct {ι : Type*} [Fintype ι] (Z : Matrix ι V ℝ) (u v : V) :
    colDistSq Z u v = (Z *ᵥ unitDemand u v) ⬝ᵥ (Z *ᵥ unitDemand u v) := by
  simp only [colDistSq, dotProduct, mulVec_unitDemand_apply, sq]

/-- The squared Euclidean distance `‖a - b‖²`. -/
def distSq {ι : Type*} [Fintype ι] (a b : ι → ℝ) : ℝ := (a - b) ⬝ᵥ (a - b)

omit [DecidableEq V] in
theorem distSq_nonneg {ι : Type*} [Fintype ι] (a b : ι → ℝ) : 0 ≤ distSq a b := by
  rw [distSq, dotProduct]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- The resistance embedding `v ↦ W^{1/2} B L⁺ χ_v` (`main.tex:511–513`). -/
def resistanceEmbedding (N : ResistorNetwork V) (v : V) : Edge N → ℝ :=
  wIncidence N *ᵥ (lapPinv N *ᵥ Pi.single v 1)

/-- `Z = Q W^{1/2} B L⁺` (`main.tex:546`). -/
def jlMatrix {ι : Type*} (N : ResistorNetwork V) (Q : Matrix ι (Edge N) ℝ) : Matrix ι V ℝ :=
  Q * wIncidence N * lapPinv N

theorem resistanceEmbedding_sub (u v : V) :
    resistanceEmbedding N u - resistanceEmbedding N v =
      wIncidence N *ᵥ (lapPinv N *ᵥ unitDemand u v) := by
  rw [resistanceEmbedding, resistanceEmbedding, ← mulVec_sub, ← mulVec_sub,
    unitDemand_eq_single_sub_single]

/-- **Effective resistances are squared embedding distances** (`main.tex:505–511`):
`R_uv = ‖W^{1/2} B L⁺ (χ_u - χ_v)‖²` for connected `u, v`. -/
theorem mpEffectiveResistance_eq_embedding_distSq {u v : V}
    (hreach : N.supportGraph.Reachable u v) :
    N.mpEffectiveResistance u v =
      distSq (resistanceEmbedding N u) (resistanceEmbedding N v) := by
  rw [distSq, resistanceEmbedding_sub, ← dotProduct_laplacian_eq_wIncidence',
    mpEffectiveResistance_eq_energy hreach]

theorem jlMatrix_mulVec_unitDemand {ι : Type*} (Q : Matrix ι (Edge N) ℝ) (u v : V) :
    jlMatrix N Q *ᵥ unitDemand u v =
      Q *ᵥ resistanceEmbedding N u - Q *ᵥ resistanceEmbedding N v := by
  rw [← mulVec_sub, resistanceEmbedding_sub, jlMatrix, ← mulVec_mulVec, ← mulVec_mulVec]

/-- **Theorem 2, Johnson–Lindenstrauss step** (`main.tex:511–521`). If `Q` preserves all
pairwise squared distances of the resistance embedding up to `1 ± ε`, then
`Z = Q W^{1/2} B L⁺` satisfies `(1 - ε) R_uv ≤ ‖Z (χ_u - χ_v)‖² ≤ (1 + ε) R_uv` for all `u, v`. -/
theorem theorem2_jl (hconn : N.Connected) {ι : Type*} [Fintype ι] (Q : Matrix ι (Edge N) ℝ)
    {ε : ℝ}
    (hJL : ∀ u v, (1 - ε) * distSq (resistanceEmbedding N u) (resistanceEmbedding N v) ≤
        distSq (Q *ᵥ resistanceEmbedding N u) (Q *ᵥ resistanceEmbedding N v) ∧
      distSq (Q *ᵥ resistanceEmbedding N u) (Q *ᵥ resistanceEmbedding N v) ≤
        (1 + ε) * distSq (resistanceEmbedding N u) (resistanceEmbedding N v))
    (u v : V) :
    (1 - ε) * N.mpEffectiveResistance u v ≤ colDistSq (jlMatrix N Q) u v ∧
      colDistSq (jlMatrix N Q) u v ≤ (1 + ε) * N.mpEffectiveResistance u v := by
  rw [colDistSq_eq_dotProduct, jlMatrix_mulVec_unitDemand,
    mpEffectiveResistance_eq_embedding_distSq (hconn.preconnected u v)]
  exact hJL u v

/-! ### 4. Lemma 9 (solver error) -/

omit [Fintype V] [DecidableEq V] in
/-- The reverse triangle inequality for column distances:
`|‖Z (χ_u - χ_v)‖ - ‖Z̃ (χ_u - χ_v)‖| ≤ ‖(Z - Z̃)(χ_u - χ_v)‖`. -/
theorem abs_sqrt_colDistSq_sub_le {ι : Type*} [Fintype ι] (Z Zt : Matrix ι V ℝ) (u v : V) :
    |Real.sqrt (colDistSq Z u v) - Real.sqrt (colDistSq Zt u v)| ≤
      Real.sqrt (colDistSq (Z - Zt) u v) := by
  set a : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ Z i u - Z i v
  set b : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ Zt i u - Zt i v
  have hn : ∀ (c : EuclideanSpace ℝ ι), ‖c‖ = Real.sqrt (∑ i, c i ^ 2) := by
    intro c
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have ha : ‖a‖ = Real.sqrt (colDistSq Z u v) := by rw [hn]; rfl
  have hb : ‖b‖ = Real.sqrt (colDistSq Zt u v) := by rw [hn]; rfl
  have hab : ‖a - b‖ = Real.sqrt (colDistSq (Z - Zt) u v) := by
    rw [hn, colDistSq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [a, b, WithLp.ofLp_sub, Pi.sub_apply, Matrix.sub_apply]
    ring
  rw [← ha, ← hb, ← hab]
  exact abs_norm_sub_norm_le a b

/-- Precision bookkeeping for Lemma 9: for `0 < wmin ≤ wmax` and
`0 ≤ δ ≤ γ √(2 (1 - ε) wmin / ((1 + ε) n³ wmax))`, `δ² (1 + ε)(n - 1) ≤ γ² (1 - ε)`. -/
private lemma lemma9_precision_aux {n ε δ wmin wmax γ : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hwmin : 0 < wmin) (hw : wmin ≤ wmax) (hwmax : 0 < wmax) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ γ * Real.sqrt (2 * (1 - ε) * wmin / ((1 + ε) * n ^ 3 * wmax))) :
    δ ^ 2 * ((1 + ε) * (n - 1)) ≤ γ ^ 2 * (1 - ε) := by
  set X := 2 * (1 - ε) * wmin / ((1 + ε) * n ^ 3 * wmax)
  have hpos : 0 < (1 + ε) * n ^ 3 * wmax := by positivity
  have hX : 0 < X := div_pos (mul_pos (mul_pos two_pos (sub_pos.mpr hε1)) hwmin) hpos
  have hδ2 : δ ^ 2 ≤ γ ^ 2 * Real.sqrt X ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hδ0 hδ 2
  rw [Real.sq_sqrt hX.le] at hδ2
  have hkey : X * ((1 + ε) * (n - 1)) ≤ 1 - ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    have h0 : 0 ≤ (n - 1) * (n ^ 2 + n - 1) := mul_nonneg (by linarith) (by nlinarith)
    have h1 : 2 * (n - 1) ≤ n ^ 3 := by nlinarith
    have h2 : 2 * (n - 1) * wmin ≤ n ^ 3 * wmax := by nlinarith
    have h3 : 0 ≤ (1 - ε) * (1 + ε) := by nlinarith
    nlinarith
  calc δ ^ 2 * ((1 + ε) * (n - 1)) ≤ γ ^ 2 * X * ((1 + ε) * (n - 1)) := by
        gcongr
    _ ≤ γ ^ 2 * (1 - ε) := by
        rw [mul_assoc]; gcongr

/-- Precision bookkeeping for Lemma 9: the paper's `δ` makes
`δ² (1 + ε)(n - 1) ≤ (ε/3)² (1 - ε)`. -/
theorem lemma9_precision {n ε δ wmin wmax : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hwmin : 0 < wmin) (hw : wmin ≤ wmax) (hwmax : 0 < wmax) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ ε / 3 * Real.sqrt (2 * (1 - ε) * wmin / ((1 + ε) * n ^ 3 * wmax))) :
    δ ^ 2 * ((1 + ε) * (n - 1)) ≤ (ε / 3) ^ 2 * (1 - ε) :=
  lemma9_precision_aux hn hε0 hε1 hwmin hw hwmax hδ0 hδ

/-- `∑_i ‖z_i‖_L² = ∑_{ab ∈ E} w_{ab} ‖Z (χ_a - χ_b)‖²`. -/
theorem sum_rows_laplacian_eq {ι : Type*} [Fintype ι] (Z : Matrix ι V ℝ) :
    ∑ i, Z i ⬝ᵥ N.laplacianMatrix *ᵥ Z i = ∑ e : Edge N, e.weight * colDistSq Z e.head e.tail := by
  simp_rw [dotProduct_laplacian_eq_sum_edge, colDistSq, Finset.mul_sum]
  exact Finset.sum_comm

/-- The algebraic core of Lemma 9: if `a ≥ 0`, `(1 - ε) R ≤ a²`, `a² ≤ (1 + ε) R`, and
`|a - b| ≤ (ε/3) a`, then `(1 - ε)² R ≤ b² ≤ (1 + ε)² R`. -/
theorem lemma9_algebra {R a b ε : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (hε0 : 0 < ε) (hε1 : ε < 1)
    (h1 : (1 - ε) * R ≤ a ^ 2) (h2 : a ^ 2 ≤ (1 + ε) * R) (hab : |a - b| ≤ ε / 3 * a) :
    (1 - ε) ^ 2 * R ≤ b ^ 2 ∧ b ^ 2 ≤ (1 + ε) ^ 2 * R := by
  rw [abs_le] at hab
  have hb1 : (1 - ε / 3) * a ≤ b := by linarith
  have hb2 : b ≤ (1 + ε / 3) * a := by linarith
  have hb0 : 0 ≤ (1 - ε / 3) * a := mul_nonneg (by linarith) ha
  constructor
  · have hsq : ((1 - ε / 3) * a) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hb0 hb1 2
    have : (1 - ε) ^ 2 * R ≤ (1 - ε / 3) ^ 2 * ((1 - ε) * R) := by
      have hc : (1 - ε) ^ 2 ≤ (1 - ε / 3) ^ 2 * (1 - ε) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hε1.le)
          (by positivity : (0 : ℝ) ≤ ε / 3 + ε ^ 2 / 9)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (1 - ε / 3))]
  · have hsq : b ^ 2 ≤ ((1 + ε / 3) * a) ^ 2 := pow_le_pow_left₀ (hb0.trans hb1) hb2 2
    have : (1 + ε / 3) ^ 2 * ((1 + ε) * R) ≤ (1 + ε) ^ 2 * R := by
      have hc : (1 + ε / 3) ^ 2 * (1 + ε) ≤ (1 + ε) ^ 2 := by
        have : (0 : ℝ) ≤ ε / 3 - ε ^ 2 / 9 := by nlinarith
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + ε) this]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (1 + ε / 3))]

/-- Intermediate Dirichlet-bound estimate for Lemma 9:
`‖(Z - Z̃)(χ_u - χ_v)‖² ≤ R_uv · δ² · (1 + ε)(n - 1)`. -/
private lemma colDistSq_sub_le_of_row_approx (hconn : N.Connected) {ι : Type*} [Fintype ι]
    (Z Zt : Matrix ι V ℝ) {ε δ : ℝ}
    (hZ : ∀ u v, colDistSq Z u v ≤ (1 + ε) * N.mpEffectiveResistance u v)
    (hrow : ∀ i, Real.sqrt ((Z i - Zt i) ⬝ᵥ N.laplacianMatrix *ᵥ (Z i - Zt i)) ≤
      δ * Real.sqrt (Z i ⬝ᵥ N.laplacianMatrix *ᵥ Z i))
    (u v : V) :
    colDistSq (Z - Zt) u v ≤
      N.mpEffectiveResistance u v * (δ ^ 2 * ((1 + ε) * ((Fintype.card V : ℝ) - 1))) := by
  set R := N.mpEffectiveResistance u v
  have hR := N.mpEffectiveResistance_nonneg u v
  have hrow2 : ∀ i, (Z i - Zt i) ⬝ᵥ N.laplacianMatrix *ᵥ (Z i - Zt i) ≤
      δ ^ 2 * (Z i ⬝ᵥ N.laplacianMatrix *ᵥ Z i) := by
    intro i
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hrow i) 2
    rwa [Real.sq_sqrt (dotProduct_laplacian_nonneg _), mul_pow,
      Real.sq_sqrt (dotProduct_laplacian_nonneg _)] at h
  calc colDistSq (Z - Zt) u v
      = ∑ i, ((Z i - Zt i) u - (Z i - Zt i) v) ^ 2 := rfl
    _ ≤ ∑ i, R * ((Z i - Zt i) ⬝ᵥ N.laplacianMatrix *ᵥ (Z i - Zt i)) :=
        Finset.sum_le_sum fun i _ ↦ sq_sub_le_mpEffectiveResistance_mul
          (hconn.preconnected u v) _
    _ ≤ ∑ i, R * (δ ^ 2 * (Z i ⬝ᵥ N.laplacianMatrix *ᵥ Z i)) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow2 i) hR
    _ = R * (δ ^ 2 * ∑ e : Edge N, e.weight * colDistSq Z e.head e.tail) := by
        rw [← sum_rows_laplacian_eq, Finset.mul_sum, Finset.mul_sum]
    _ ≤ R * (δ ^ 2 * ∑ e : Edge N, e.weight * ((1 + ε) * e.resistance)) := by
        gcongr with e _
        · exact e.weight_pos.le
        · rw [Edge.resistance_eq_mpEffectiveResistance]
          exact hZ e.head e.tail
    _ = R * (δ ^ 2 * ((1 + ε) * ((Fintype.card V : ℝ) - 1))) := by
        rw [← sum_weight_mul_resistance hconn]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ ↦ by ring

/-- **Lemma 9** (`lem:error2`, `main.tex:567–593`). Let `G` be connected with edge weights in
`[w_min, w_max]`, `0 < ε < 1`, and suppose `Z` satisfies
`(1 - ε) R_uv ≤ ‖Z (χ_u - χ_v)‖² ≤ (1 + ε) R_uv` for all `u, v`. If the rows `z̃_i` of `Z̃` satisfy
`‖z_i - z̃_i‖_L ≤ δ ‖z_i‖_L` with
`0 ≤ δ ≤ (ε/3) √(2 (1 - ε) w_min / ((1 + ε) n³ w_max))`, then
`(1 - ε)² R_uv ≤ ‖Z̃ (χ_u - χ_v)‖² ≤ (1 + ε)² R_uv` for all `u, v`. -/
theorem lemma9 (hconn : N.Connected) {ι : Type*} [Fintype ι] (Z Zt : Matrix ι V ℝ)
    {ε δ wmin wmax : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hwmin_pos : 0 < wmin) (hwmax_pos : 0 < wmax)
    (hwmin : ∀ e : Edge N, wmin ≤ e.weight) (hwmax : ∀ e : Edge N, e.weight ≤ wmax)
    (hZ : ∀ u v, (1 - ε) * N.mpEffectiveResistance u v ≤ colDistSq Z u v ∧
      colDistSq Z u v ≤ (1 + ε) * N.mpEffectiveResistance u v)
    (hrow : ∀ i, Real.sqrt ((Z i - Zt i) ⬝ᵥ N.laplacianMatrix *ᵥ (Z i - Zt i)) ≤
      δ * Real.sqrt (Z i ⬝ᵥ N.laplacianMatrix *ᵥ Z i))
    (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ ε / 3 * Real.sqrt (2 * (1 - ε) * wmin /
      ((1 + ε) * (Fintype.card V : ℝ) ^ 3 * wmax)))
    (u v : V) :
    (1 - ε) ^ 2 * N.mpEffectiveResistance u v ≤ colDistSq Zt u v ∧
      colDistSq Zt u v ≤ (1 + ε) ^ 2 * N.mpEffectiveResistance u v := by
  rcases eq_or_ne u v with rfl | huv
  · simp [colDistSq, mpEffectiveResistance_self]
  obtain ⟨e₀⟩ := exists_edge_of_ne hconn huv
  have hn : (1 : ℝ) ≤ Fintype.card V := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨u⟩
  set R := N.mpEffectiveResistance u v
  have hR := N.mpEffectiveResistance_nonneg u v
  have hD := colDistSq_sub_le_of_row_approx hconn Z Zt (fun a b ↦ (hZ a b).right) hrow u v
  have hprec := lemma9_precision hn hε0 hε1 hwmin_pos ((hwmin e₀).trans (hwmax e₀))
    hwmax_pos hδ0 hδ
  set a := Real.sqrt (colDistSq Z u v)
  have hS : 0 ≤ colDistSq Z u v := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ha2 : a ^ 2 = colDistSq Z u v := Real.sq_sqrt hS
  have hSt : 0 ≤ colDistSq Zt u v := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ht : Real.sqrt (colDistSq (Z - Zt) u v) ≤ ε / 3 * a := by
    rw [show ε / 3 * a = Real.sqrt ((ε / 3) ^ 2 * colDistSq Z u v) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]]
    refine Real.sqrt_le_sqrt ?_
    calc colDistSq (Z - Zt) u v ≤ R * (δ ^ 2 * ((1 + ε) * ((Fintype.card V : ℝ) - 1))) := hD
      _ ≤ R * ((ε / 3) ^ 2 * (1 - ε)) := mul_le_mul_of_nonneg_left hprec hR
      _ = (ε / 3) ^ 2 * ((1 - ε) * R) := by ring
      _ ≤ (ε / 3) ^ 2 * colDistSq Z u v := by gcongr; exact (hZ u v).left
  have hab := (abs_sqrt_colDistSq_sub_le Z Zt u v).trans ht
  have key := lemma9_algebra hR (Real.sqrt_nonneg _) hε0 hε1
    (by rw [ha2]; exact (hZ u v).left) (by rw [ha2]; exact (hZ u v).right) hab
  rwa [Real.sq_sqrt hSt] at key

/-- **Theorem 2 (deterministic step).** Let `G` be connected with edge weights in `[w_min, w_max]`,
`0 < ε < 1`. If `Q` satisfies the Johnson–Lindenstrauss guarantee on the resistance embedding
and the rows `z̃_i` of `Z̃` approximate the rows `z_i` of `Z = Q W^{1/2} B L⁺` to `L`-norm
precision `δ` as in Lemma 9, then `(1 - ε)² R_uv ≤ ‖Z̃ (χ_u - χ_v)‖² ≤ (1 + ε)² R_uv` for every
pair `u, v` (`main.tex:210–217`, `main.tex:546–565`). -/
theorem theorem2_correctness (hconn : N.Connected) {ι : Type*} [Fintype ι]
    (Q : Matrix ι (Edge N) ℝ) (Zt : Matrix ι V ℝ) {ε δ wmin wmax : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) (hwmin_pos : 0 < wmin) (hwmax_pos : 0 < wmax)
    (hwmin : ∀ e : Edge N, wmin ≤ e.weight) (hwmax : ∀ e : Edge N, e.weight ≤ wmax)
    (hJL : ∀ u v, (1 - ε) * distSq (resistanceEmbedding N u) (resistanceEmbedding N v) ≤
        distSq (Q *ᵥ resistanceEmbedding N u) (Q *ᵥ resistanceEmbedding N v) ∧
      distSq (Q *ᵥ resistanceEmbedding N u) (Q *ᵥ resistanceEmbedding N v) ≤
        (1 + ε) * distSq (resistanceEmbedding N u) (resistanceEmbedding N v))
    (hrow : ∀ i, Real.sqrt ((jlMatrix N Q i - Zt i) ⬝ᵥ N.laplacianMatrix *ᵥ
        (jlMatrix N Q i - Zt i)) ≤
      δ * Real.sqrt (jlMatrix N Q i ⬝ᵥ N.laplacianMatrix *ᵥ jlMatrix N Q i))
    (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ ε / 3 * Real.sqrt (2 * (1 - ε) * wmin /
      ((1 + ε) * (Fintype.card V : ℝ) ^ 3 * wmax)))
    (u v : V) :
    (1 - ε) ^ 2 * N.mpEffectiveResistance u v ≤ colDistSq Zt u v ∧
      colDistSq Zt u v ≤ (1 + ε) ^ 2 * N.mpEffectiveResistance u v :=
  lemma9 hconn (jlMatrix N Q) Zt hε0 hε1 hwmin_pos hwmax_pos hwmin hwmax (theorem2_jl hconn Q hJL)
    hrow hδ0 hδ u v

/-- **Theorem 2 (probabilistic, explicit dimension bound)** (`main.tex:210–217`).
For connected `G` on `n ≥ 2` vertices with edge weights in `[w_min, w_max]` (`0 < w_min`),
`0 < ε < 1`, `k ≥ 24 log n / ε²`, and solver precision
`0 ≤ δ ≤ (ε / 100) √(2 (1 - ε) w_min / ((1 + ε) n³ w_max))`, a random `±1/√k` matrix
`Q ~ rademacherJLMeasure k (Edge N)` satisfies with probability at least `1 - 1/n`:
both `Z = Q W^{1/2} B L⁺` and every `k × n` row-approximation `Z̃` satisfying the `L`-norm
solver accuracy `‖z_i - z̃_i‖_L ≤ δ ‖z_i‖_L` achieve the sharp `(1 ± ε)` effective-resistance
estimates `(1 - ε) R_uv ≤ ‖Z̃ (χ_u - χ_v)‖² ≤ (1 + ε) R_uv` for all `u, v : V`. -/
theorem theorem2_explicit (hconn : N.Connected) (hn : 2 ≤ Fintype.card V)
    {ε δ wmin wmax : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hwmin_pos : 0 < wmin)
    (hwmin : ∀ e : Edge N, wmin ≤ e.weight) (hwmax : ∀ e : Edge N, e.weight ≤ wmax)
    (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ ε / 100 * Real.sqrt (2 * (1 - ε) * wmin /
      ((1 + ε) * (Fintype.card V : ℝ) ^ 3 * wmax)))
    {k : ℕ} (hk : 24 * Real.log (Fintype.card V) / ε ^ 2 ≤ k) :
    1 - 1 / (Fintype.card V : ℝ) ≤ (rademacherJLMeasure k (Edge N)).real {Q |
      (∀ u v, (1 - ε) * N.mpEffectiveResistance u v ≤ colDistSq (jlMatrix N (Matrix.of Q)) u v ∧
        colDistSq (jlMatrix N (Matrix.of Q)) u v ≤ (1 + ε) * N.mpEffectiveResistance u v) ∧
      ∀ Zt : Matrix (Fin k) V ℝ,
        (∀ i, Real.sqrt ((jlMatrix N (Matrix.of Q) i - Zt i) ⬝ᵥ N.laplacianMatrix *ᵥ
            (jlMatrix N (Matrix.of Q) i - Zt i)) ≤
          δ * Real.sqrt (jlMatrix N (Matrix.of Q) i ⬝ᵥ N.laplacianMatrix *ᵥ
            jlMatrix N (Matrix.of Q) i)) →
        ∀ u v, (1 - ε) * N.mpEffectiveResistance u v ≤ colDistSq Zt u v ∧
          colDistSq Zt u v ≤ (1 + ε) * N.mpEffectiveResistance u v} := by
  have hL7 := lemma7_sharp hn (resistanceEmbedding N) hε0 hε1.le hk
  refine hL7.trans (measureReal_mono (fun Q hQ ↦ ?_) (measure_ne_top _ _))
  set ε₁ : ℝ := 19 / 20 * ε
  have hε₁_0 : 0 < ε₁ := by positivity
  have hε₁_1 : ε₁ < 1 := by simp only [ε₁]; linarith
  have hJL : ∀ u v, (1 - ε₁) * distSq (resistanceEmbedding N u) (resistanceEmbedding N v) ≤
      distSq (Matrix.of Q *ᵥ resistanceEmbedding N u) (Matrix.of Q *ᵥ resistanceEmbedding N v) ∧
    distSq (Matrix.of Q *ᵥ resistanceEmbedding N u) (Matrix.of Q *ᵥ resistanceEmbedding N v) ≤
      (1 + ε₁) * distSq (resistanceEmbedding N u) (resistanceEmbedding N v) := hQ
  have hZ := theorem2_jl hconn (Matrix.of Q) hJL
  refine ⟨fun u v ↦ ?_, fun Zt hrow u v ↦ ?_⟩
  · have hR := N.mpEffectiveResistance_nonneg u v
    obtain ⟨h1, h2⟩ := hZ u v
    have hlo : 1 - ε ≤ 1 - ε₁ := by simp only [ε₁]; linarith
    have hhi : 1 + ε₁ ≤ 1 + ε := by simp only [ε₁]; linarith
    exact ⟨by nlinarith, by nlinarith⟩
  · rcases eq_or_ne u v with rfl | huv
    · simp [colDistSq, mpEffectiveResistance_self]
    obtain ⟨e₀⟩ := exists_edge_of_ne hconn huv
    have hwmax0 : 0 < wmax := e₀.weight_pos.trans_le (hwmax e₀)
    have hn1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
    have hδ₁ : δ ≤ ε / 100 * Real.sqrt (2 * (1 - ε₁) * wmin /
        ((1 + ε₁) * (Fintype.card V : ℝ) ^ 3 * wmax)) := by
      refine hδ.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
      have hnum : 2 * (1 - ε) * wmin ≤ 2 * (1 - ε₁) * wmin := by
        have : 1 - ε ≤ 1 - ε₁ := by simp only [ε₁]; linarith
        nlinarith
      have hden_pos : 0 < (1 + ε₁) * (Fintype.card V : ℝ) ^ 3 * wmax := by positivity
      have hden_le : (1 + ε₁) * (Fintype.card V : ℝ) ^ 3 * wmax ≤
          (1 + ε) * (Fintype.card V : ℝ) ^ 3 * wmax := by
        have : 1 + ε₁ ≤ 1 + ε := by simp only [ε₁]; linarith
        nlinarith [pow_pos (by linarith : (0 : ℝ) < Fintype.card V) 3]
      exact div_le_div₀ (by positivity) hnum hden_pos hden_le
    have hprec := lemma9_precision_aux hn1 hε₁_0 hε₁_1 hwmin_pos ((hwmin e₀).trans (hwmax e₀))
      hwmax0 hδ0 hδ₁
    set R := N.mpEffectiveResistance u v
    have hR := N.mpEffectiveResistance_nonneg u v
    have hD := colDistSq_sub_le_of_row_approx hconn (jlMatrix N (Matrix.of Q)) Zt
      (fun a b ↦ (hZ a b).right) hrow u v
    set a := Real.sqrt (colDistSq (jlMatrix N (Matrix.of Q)) u v)
    have hS : 0 ≤ colDistSq (jlMatrix N (Matrix.of Q)) u v :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have ha2 : a ^ 2 = colDistSq (jlMatrix N (Matrix.of Q)) u v := Real.sq_sqrt hS
    have hSt : 0 ≤ colDistSq Zt u v := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have ht : Real.sqrt (colDistSq (jlMatrix N (Matrix.of Q) - Zt) u v) ≤ ε / 100 * a := by
      rw [show ε / 100 * a = Real.sqrt ((ε / 100) ^ 2 * colDistSq (jlMatrix N (Matrix.of Q)) u v) by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]]
      refine Real.sqrt_le_sqrt ?_
      calc colDistSq (jlMatrix N (Matrix.of Q) - Zt) u v
          ≤ R * (δ ^ 2 * ((1 + ε₁) * ((Fintype.card V : ℝ) - 1))) := hD
        _ ≤ R * ((ε / 100) ^ 2 * (1 - ε₁)) := mul_le_mul_of_nonneg_left hprec hR
        _ = (ε / 100) ^ 2 * ((1 - ε₁) * R) := by ring
        _ ≤ (ε / 100) ^ 2 * colDistSq (jlMatrix N (Matrix.of Q)) u v := by
            gcongr; exact (hZ u v).left
    have hab := (abs_sqrt_colDistSq_sub_le (jlMatrix N (Matrix.of Q)) Zt u v).trans ht
    rw [abs_le] at hab
    set b := Real.sqrt (colDistSq Zt u v)
    have hb1 : (1 - ε / 100) * a ≤ b := by linarith
    have hb2 : b ≤ (1 + ε / 100) * a := by linarith
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb0_lo : 0 ≤ (1 - ε / 100) * a := mul_nonneg (by linarith) ha0
    have hlo_sq : ((1 - ε / 100) * a) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hb0_lo hb1 2
    have hhi_sq : b ^ 2 ≤ ((1 + ε / 100) * a) ^ 2 := pow_le_pow_left₀ (hb0_lo.trans hb1) hb2 2
    have hc_lo : 1 - ε ≤ (1 - ε / 100) ^ 2 * (1 - ε₁) := by
      have hid : (1 - ε / 100) ^ 2 * (1 - 19 / 20 * ε) - (1 - ε) =
          ε * (3 / 100 + 191 / 10000 * ε - 19 / 200000 * ε ^ 2) := by ring
      have hε2 : ε ^ 2 ≤ ε := by nlinarith
      have hpos : 0 ≤ 3 / 100 + 191 / 10000 * ε - 19 / 200000 * ε ^ 2 := by linarith
      have hdiff : 0 ≤ (1 - ε / 100) ^ 2 * (1 - 19 / 20 * ε) - (1 - ε) := by
        rw [hid]; exact mul_nonneg hε0.le hpos
      simp only [ε₁]
      linarith
    have hc_hi : (1 + ε / 100) ^ 2 * (1 + ε₁) ≤ 1 + ε := by
      have hid : (1 + ε) - (1 + ε / 100) ^ 2 * (1 + 19 / 20 * ε) =
          ε * (3 / 100 - 191 / 10000 * ε - 19 / 200000 * ε ^ 2) := by ring
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      have hpos1 : 0 ≤ 3 / 100 - 191 / 10000 * ε - 19 / 200000 * ε ^ 2 := by linarith
      have hdiff : 0 ≤ (1 + ε) - (1 + ε / 100) ^ 2 * (1 + 19 / 20 * ε) := by
        rw [hid]; exact mul_nonneg hε0.le hpos1
      simp only [ε₁]
      linarith
    rw [Real.sq_sqrt hSt] at hlo_sq hhi_sq
    obtain ⟨hZ1, hZ2⟩ := hZ u v
    rw [← ha2] at hZ1 hZ2
    constructor
    · calc (1 - ε) * R ≤ (1 - ε / 100) ^ 2 * (1 - ε₁) * R := mul_le_mul_of_nonneg_right hc_lo hR
        _ = (1 - ε / 100) ^ 2 * ((1 - ε₁) * R) := by ring
        _ ≤ (1 - ε / 100) ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_left hZ1 (sq_nonneg _)
        _ = ((1 - ε / 100) * a) ^ 2 := by ring
        _ ≤ colDistSq Zt u v := hlo_sq
    · calc colDistSq Zt u v ≤ ((1 + ε / 100) * a) ^ 2 := hhi_sq
        _ = (1 + ε / 100) ^ 2 * a ^ 2 := by ring
        _ ≤ (1 + ε / 100) ^ 2 * ((1 + ε₁) * R) := mul_le_mul_of_nonneg_left hZ2 (sq_nonneg _)
        _ = (1 + ε / 100) ^ 2 * (1 + ε₁) * R := by ring
        _ ≤ (1 + ε) * R := mul_le_mul_of_nonneg_right hc_hi hR

/-- **Theorem 2** (`main.tex:210–217`, probabilistic dimension-reduction statement).
For every connected weighted graph `G` on `n ≥ 2` vertices with edge weights in `[w_min, w_max]`
(`0 < w_min`), every `0 < ε < 1`, `k = ⌈24 log n / ε²⌉`, and solver precision
`0 ≤ δ ≤ (ε / 100) √(2 (1 - ε) w_min / ((1 + ε) n³ w_max))`, a random `±1/√k` matrix
`Q ~ rademacherJLMeasure k (Edge N)` satisfies with probability at least `1 - 1/n` that
`Z = Q W^{1/2} B L⁺` and every `k × n` row-approximation `Z̃` satisfying
`‖z_i - z̃_i‖_L ≤ δ ‖z_i‖_L` achieve `(1 - ε) R_uv ≤ ‖Z̃ (χ_u - χ_v)‖² ≤ (1 + ε) R_uv` for all
`u, v : V`. -/
theorem theorem2 {V : Type u} [Fintype V] [DecidableEq V] (N : ResistorNetwork V)
    (hconn : N.Connected) (hn : 2 ≤ Fintype.card V)
    {ε δ wmin wmax : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hwmin_pos : 0 < wmin)
    (hwmin : ∀ e : Edge N, wmin ≤ e.weight) (hwmax : ∀ e : Edge N, e.weight ≤ wmax)
    (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ ε / 100 * Real.sqrt (2 * (1 - ε) * wmin /
      ((1 + ε) * (Fintype.card V : ℝ) ^ 3 * wmax)))
    {k : ℕ} (hk : k = ⌈24 * Real.log (Fintype.card V) / ε ^ 2⌉₊) :
    1 - 1 / (Fintype.card V : ℝ) ≤ (rademacherJLMeasure k (Edge N)).real {Q |
      (∀ u v, (1 - ε) * N.mpEffectiveResistance u v ≤
          colDistSq (jlMatrix N (Matrix.of Q)) u v ∧
        colDistSq (jlMatrix N (Matrix.of Q)) u v ≤
          (1 + ε) * N.mpEffectiveResistance u v) ∧
      ∀ Zt : Matrix (Fin k) V ℝ,
        (∀ i, Real.sqrt ((jlMatrix N (Matrix.of Q) i - Zt i) ⬝ᵥ N.laplacianMatrix *ᵥ
            (jlMatrix N (Matrix.of Q) i - Zt i)) ≤
          δ * Real.sqrt (jlMatrix N (Matrix.of Q) i ⬝ᵥ N.laplacianMatrix *ᵥ
            jlMatrix N (Matrix.of Q) i)) →
        ∀ u v, (1 - ε) * N.mpEffectiveResistance u v ≤ colDistSq Zt u v ∧
          colDistSq Zt u v ≤ (1 + ε) * N.mpEffectiveResistance u v} :=
  theorem2_explicit hconn hn hε0 hε1 hwmin_pos hwmin hwmax hδ0 hδ (hk ▸ Nat.le_ceil _)

end Papers.arxiv_0803_0929
