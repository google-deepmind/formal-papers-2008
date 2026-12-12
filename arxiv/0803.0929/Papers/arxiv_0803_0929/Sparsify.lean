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

public import Papers.arxiv_0803_0929.Projection
public import PaperLib.Probability.Concentration.MatrixChernoff
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import PaperLib.Probability.Concentration.InverseGramMoment
import PaperLib.Analysis.Matrix.SpectralOperators

/-!
# The Sampling Procedure `Sparsify` and its Matrix-Chernoff Analysis

The random sampling procedure `H = Sparsify(G, q)` of Spielman–Srivastava
(`arXiv:0803.0929v4`, `main.tex:139–150`, `main.tex:379–392`) and the concentration estimate
`‖Π S Π - Π Π‖₂ ≤ δ` used in the proofs of Theorem 1 and Corollary 6 (`main.tex:437–493`).

`q` edges are drawn independently with replacement from a distribution `p` on `E`
(`sampleMeasure p q`); edge `e` receives weight `w̃_e = S(e, e) w_e` with
`S(e, e) = (# times e is sampled) / (q p_e)` (`sampleScale`, Eq. (3)), and `L̃` is the Laplacian
of the resulting graph `H` (`sampleLaplacian`).

The paper bounds `E ‖Π S Π - Π Π‖₂` by the Rudelson–Vershynin inequality quoted as Lemma 5 (which,
as quoted, is false; see `Papers.arxiv_0803_0929.lemma5_counterexample`) and concludes by Markov's
inequality. Here the same quantity is controlled by Tropp's Matrix Chernoff inequality
(`Matrix.matrix_chernoff_norm_avg_sub_one_gt`) applied to the independent isotropic PSD matrices
`p_e⁻¹ Π(·, e) Π(·, e)ᵀ + (I - Π)` (`sampleMatrix`), whose empirical average minus `I` is exactly
`Π S Π - Π Π` (`avg_sampleMatrix_sub_one`).

## Main declarations

- `EdgeDist`, `EdgeDist.toPMF`, `sampleMeasure`, `sampleCount`, `sampleScale`, `sampleLaplacian`,
  `card_sampleScale_ne_zero_le`.
- `resistanceDist`: the distribution `p_e = w_e R_e / (n - 1)` of `main.tex:441`.
- `sampleMatrix`, `avg_sampleMatrix_sub_one`, `integral_sampleMatrix`, `norm_sampleMatrix_le`.
- `measureReal_norm_gt_le_of_norm_le`: the Matrix-Chernoff tail bound
  `P(δ < ‖Π S Π - Π Π‖₂) ≤ 2 m exp(-q h₊(δ) / K)` under `‖sampleMatrix p e‖ ≤ K`.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory ElectricalNetwork ElectricalNetwork.ResistorNetwork
  Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ENNReal

namespace Papers.arxiv_0803_0929

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ResistorNetwork V}

/-! ### 1. Edge distributions and the sampling measure -/

/-- Edges carry the discrete σ-algebra. -/
instance Edge.instMeasurableSpace : MeasurableSpace (Edge N) := ⊤

instance Edge.instDiscreteMeasurableSpace : DiscreteMeasurableSpace (Edge N) :=
  ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩

/-- A probability distribution `p = (p_e)_{e ∈ E}` on the edges of `G`. -/
structure EdgeDist (N : ResistorNetwork V) where
  /-- The probability `p_e` of drawing edge `e`. -/
  prob : Edge N → ℝ
  prob_nonneg : ∀ e, 0 ≤ prob e
  sum_prob : ∑ e, prob e = 1

/-- The probability mass function of an edge distribution. -/
def EdgeDist.toPMF (p : EdgeDist N) : PMF (Edge N) :=
  PMF.ofFintype (fun e ↦ ENNReal.ofReal (p.prob e)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ p.prob_nonneg e, p.sum_prob, ENNReal.ofReal_one])

omit [DecidableEq V] in
theorem EdgeDist.toMeasure_real_singleton (p : EdgeDist N) (e : Edge N) :
    p.toPMF.toMeasure.real {e} = p.prob e := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton e),
    EdgeDist.toPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (p.prob_nonneg e)]

/-- The law of `q` independent draws with replacement from `p` (`main.tex:146`). -/
def sampleMeasure (p : EdgeDist N) (q : ℕ) : Measure (Fin q → Edge N) :=
  Measure.pi fun _ ↦ p.toPMF.toMeasure

omit [DecidableEq V] in
theorem sampleMeasure_def (p : EdgeDist N) (q : ℕ) :
    sampleMeasure p q = Measure.pi fun _ ↦ p.toPMF.toMeasure := by
  rw [sampleMeasure]

instance (p : EdgeDist N) (q : ℕ) : IsProbabilityMeasure (sampleMeasure p q) := by
  rw [sampleMeasure]; infer_instance

/-- The number of times edge `e` is drawn in the sample `ω`. -/
def sampleCount {q : ℕ} (ω : Fin q → Edge N) (e : Edge N) : ℕ :=
  (Finset.univ.filter fun i ↦ ω i = e).card

omit [Fintype V] in
theorem sampleCount_def {q : ℕ} (ω : Fin q → Edge N) (e : Edge N) :
    sampleCount ω e = (Finset.univ.filter fun i ↦ ω i = e).card := by
  rw [sampleCount]

/-- The diagonal reweighting `S(e, e) = (# times e is sampled) / (q p_e)` (Eq. (3),
`main.tex:381–382`). -/
def sampleScale (p : EdgeDist N) {q : ℕ} (ω : Fin q → Edge N) (e : Edge N) : ℝ :=
  (sampleCount ω e : ℝ) / (q * p.prob e)

theorem sampleScale_def (p : EdgeDist N) {q : ℕ} (ω : Fin q → Edge N) (e : Edge N) :
    sampleScale p ω e = (sampleCount ω e : ℝ) / (q * p.prob e) := by
  rw [sampleScale]

/-- The sampled graph `H = Sparsify(G, q)` has at most `q` edges of nonzero weight. -/
theorem card_sampleScale_ne_zero_le (p : EdgeDist N) {q : ℕ} (ω : Fin q → Edge N) :
    (Finset.univ.filter fun e : Edge N ↦ sampleScale p ω e ≠ 0).card ≤ q := by
  have hsub : (Finset.univ.filter fun e : Edge N ↦ sampleScale p ω e ≠ 0) ⊆
      Finset.univ.image ω := by
    intro e he
    have hne : sampleScale p ω e ≠ 0 := (Finset.mem_filter.mp he).right
    have hcnt : sampleCount ω e ≠ 0 := by
      intro h0
      apply hne
      simp [sampleScale, h0]
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcnt)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).right⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

omit [DecidableEq V] in
/-- `E f(ω_i) = ∑_e p_e f(e)` under the sampling measure. -/
theorem integral_comp_eval (p : EdgeDist N) {q : ℕ} (i : Fin q) (f : Edge N → ℝ) :
    ∫ ω, f (ω i) ∂(sampleMeasure p q) = ∑ e, p.prob e * f e := by
  rw [sampleMeasure, ← integral_map (measurable_pi_apply i).aemeasurable
      StronglyMeasurable.of_discrete.aestronglyMeasurable,
    (measurePreserving_eval (fun _ : Fin q ↦ p.toPMF.toMeasure) i).map_eq,
    integral_fintype Integrable.of_finite]
  simp_rw [EdgeDist.toMeasure_real_singleton, smul_eq_mul]

omit [DecidableEq V] in
/-- The coordinates `f(ω_1), …, f(ω_q)` are independent under the sampling measure. -/
theorem iIndepFun_comp_eval (p : EdgeDist N) (q : ℕ) {β : Type*} [MeasurableSpace β]
    (f : Edge N → β) :
    iIndepFun (fun (i : Fin q) (ω : Fin q → Edge N) ↦ f (ω i)) (sampleMeasure p q) :=
  iIndepFun_pi (μ := fun _ ↦ p.toPMF.toMeasure) (X := fun _ ↦ f)
    fun _ ↦ Measurable.of_discrete.aemeasurable

omit [DecidableEq V] in
theorem memLp_comp_eval (p : EdgeDist N) {q : ℕ} (i : Fin q) (f : Edge N → ℝ)
    (r : ENNReal) : MemLp (fun ω : Fin q → Edge N ↦ f (ω i)) r (sampleMeasure p q) :=
  (MemLp.of_discrete (f := f) (μ := p.toPMF.toMeasure)).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin q ↦ p.toPMF.toMeasure) i)

/-- The Laplacian `L̃ = Bᵀ W^{1/2} S W^{1/2} B` of the sampled graph `H` (`main.tex:389`). -/
def sampleLaplacian (p : EdgeDist N) {q : ℕ} (ω : Fin q → Edge N) : Matrix V V ℝ :=
  reweightedLaplacian N (sampleScale p ω)

theorem sampleLaplacian_def (p : EdgeDist N) {q : ℕ} (ω : Fin q → Edge N) :
    sampleLaplacian p ω = reweightedLaplacian N (sampleScale p ω) := by
  rw [sampleLaplacian]

/-- The effective-resistance sampling distribution `p_e = w_e R_e / (n - 1)` of `main.tex:441`
(well defined since `∑_e w_e R_e = n - 1`). -/
def resistanceDist (N : ResistorNetwork V) (hconn : N.Connected) (hn : 2 ≤ Fintype.card V) :
    EdgeDist N where
  prob e := e.weight * e.resistance / ((Fintype.card V : ℝ) - 1)
  prob_nonneg e := by
    have : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
    exact div_nonneg (mul_nonneg e.weight_pos.le e.resistance_pos.le) (by linarith)
  sum_prob := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    rw [← Finset.sum_div, sum_weight_mul_resistance hconn, div_self (by linarith)]

theorem resistanceDist_prob (hconn : N.Connected) (hn : 2 ≤ Fintype.card V) (e : Edge N) :
    (resistanceDist N hconn hn).prob e = e.weight * e.resistance / ((Fintype.card V : ℝ) - 1) :=
  by rw [resistanceDist]

/-! ### 2. The isotropic sample matrices -/

/-- The column `Π(·, e)`. -/
def projCol (N : ResistorNetwork V) (e : Edge N) : Edge N → ℝ := fun f ↦ projMatrix N f e

/-- The isotropic PSD sample matrix `p_e⁻¹ Π(·, e) Π(·, e)ᵀ + (I - Π)` attached to edge `e`. -/
def sampleMatrix (p : EdgeDist N) (e : Edge N) : Matrix (Edge N) (Edge N) ℝ :=
  (p.prob e)⁻¹ • vecMulVec (projCol N e) (projCol N e) + (1 - projMatrix N)

theorem sum_vecMulVec_projCol :
    ∑ e, vecMulVec (projCol N e) (projCol N e) = projMatrix N := by
  ext i j
  rw [Matrix.sum_apply]
  conv_rhs => rw [← projMatrix_mul_self, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [vecMulVec_apply, projCol, projCol, ← transpose_apply (projMatrix N) e j,
    transpose_projMatrix]

theorem projMatrix_mul_diagonal_mul_projMatrix (S : Edge N → ℝ) :
    projMatrix N * diagonal S * projMatrix N =
      ∑ e, S e • vecMulVec (projCol N e) (projCol N e) := by
  ext i j
  rw [Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [mul_diagonal, Matrix.smul_apply, vecMulVec_apply, projCol, projCol, smul_eq_mul,
    ← transpose_apply (projMatrix N) e j, transpose_projMatrix]
  ring

/-- `∑_i f(ω_i) = ∑_e (# times e is sampled) • f(e)`. -/
theorem sum_comp_eq_sum_sampleCount {M : Type*} [AddCommMonoid M] {q : ℕ}
    (ω : Fin q → Edge N) (f : Edge N → M) :
    ∑ i, f (ω i) = ∑ e, sampleCount ω e • f e := by
  rw [← Finset.sum_fiberwise Finset.univ ω (fun i ↦ f (ω i))]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [sampleCount, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).right]

/-- The empirical average of the sample matrices, minus `I`, is `Π S Π - Π Π`
(`main.tex:444–449`). -/
theorem avg_sampleMatrix_sub_one (p : EdgeDist N) {q : ℕ} (hq : 0 < q) (ω : Fin q → Edge N) :
    ((q : ℝ)⁻¹ • ∑ i, sampleMatrix p (ω i)) - 1 =
      projMatrix N * diagonal (sampleScale p ω) * projMatrix N -
        projMatrix N * projMatrix N := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [projMatrix_mul_self, projMatrix_mul_diagonal_mul_projMatrix]
  simp only [sampleMatrix, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_add]
  rw [sum_comp_eq_sum_sampleCount ω
    (fun e ↦ (p.prob e)⁻¹ • vecMulVec (projCol N e) (projCol N e)), Finset.smul_sum]
  have : ∀ e, (q : ℝ)⁻¹ • (sampleCount ω e • ((p.prob e)⁻¹ •
      vecMulVec (projCol N e) (projCol N e))) =
      sampleScale p ω e • vecMulVec (projCol N e) (projCol N e) := by
    intro e
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, sampleScale, div_eq_mul_inv, mul_inv]
    congr 1
    ring
  simp_rw [this]
  simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hq', one_smul]
  abel

/-! ### 3. PSD-ness, norm bounds, and mean of the sample matrices -/

theorem posSemidef_projMatrix : (projMatrix N).PosSemidef := by
  have h := (posSemidef_hermitianPseudoInverse
    (posSemidef_laplacianMatrix N)).mul_mul_conjTranspose_same (wIncidence N)
  rwa [conjTranspose_eq_transpose_of_trivial, ← lapPinv_def, ← projMatrix_eq] at h

theorem one_sub_projMatrix_mul_self :
    (1 - projMatrix N) * (1 - projMatrix N) = 1 - projMatrix N := by
  rw [sub_mul, mul_sub, mul_sub, projMatrix_mul_self, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul]
  abel

theorem posSemidef_one_sub_projMatrix : (1 - projMatrix N).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (1 - projMatrix N)
  rwa [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one, transpose_projMatrix,
    one_sub_projMatrix_mul_self] at h

theorem norm_one_sub_projMatrix_le : ‖(1 : Matrix (Edge N) (Edge N) ℝ) - projMatrix N‖ ≤ 1 := by
  refine (posSemidef_one_sub_projMatrix.le_smul_one_iff_l2_opNorm_le_of_nonneg zero_le_one).mp ?_
  rw [Matrix.le_iff, one_smul, sub_sub_cancel]
  exact posSemidef_projMatrix

theorem posSemidef_sampleMatrix (p : EdgeDist N) (e : Edge N) :
    (sampleMatrix p e).PosSemidef := by
  refine PosSemidef.add (PosSemidef.smul ?_ (inv_nonneg.mpr (p.prob_nonneg e)))
    posSemidef_one_sub_projMatrix
  simpa using posSemidef_vecMulVec_self_star (projCol N e)

/-- `‖p_e⁻¹ Π(·, e) Π(·, e)ᵀ + (I - Π)‖₂ ≤ p_e⁻¹ w_e R_e + 1` (`main.tex:457–461`). -/
theorem norm_sampleMatrix_le (p : EdgeDist N) (e : Edge N) :
    ‖sampleMatrix p e‖ ≤ (p.prob e)⁻¹ * (e.weight * e.resistance) + 1 := by
  refine (norm_add_le _ _).trans (add_le_add ?_ norm_one_sub_projMatrix_le)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (p.prob_nonneg e))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (p.prob_nonneg e))
  refine (l2_opNorm_vecMulVec_self_le (projCol N e)).trans (le_of_eq ?_)
  rw [← projMatrix_apply_self, projMatrix_apply_self_eq_sum_sq]
  rfl

/-- `E[p_e⁻¹ Π(·, e) Π(·, e)ᵀ + (I - Π)] = Π Π + (I - Π) = I` (`main.tex:453–456`). -/
theorem integral_sampleMatrix (p : EdgeDist N) (hp : ∀ e, 0 < p.prob e) :
    ∫ e, sampleMatrix p e ∂p.toPMF.toMeasure = 1 := by
  rw [integral_fintype Integrable.of_finite]
  simp_rw [EdgeDist.toMeasure_real_singleton, sampleMatrix, smul_add, smul_smul,
    mul_inv_cancel₀ (hp _).ne', one_smul]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, p.sum_prob, one_smul, sum_vecMulVec_projCol]
  abel

/-! ### 4. The Matrix-Chernoff tail bound -/

/-- **Matrix-Chernoff tail bound for `Sparsify`.** If every sample matrix has spectral norm at
most `K`, then `P(δ < ‖Π S Π - Π Π‖₂) ≤ 2 m exp(-q h₊(δ) / K)` for `δ ∈ (0, 1)`, where
`h₊(δ) = (1 + δ) log (1 + δ) - δ`. -/
theorem measureReal_norm_gt_le_of_norm_le (p : EdgeDist N) (hp : ∀ e, 0 < p.prob e) {K : ℝ}
    (hK : 0 < K) (hbd : ∀ e, ‖sampleMatrix p e‖ ≤ K) {q : ℕ} (hq : 0 < q) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (sampleMeasure p q).real {ω | δ < ‖projMatrix N * diagonal (sampleScale p ω) *
        projMatrix N - projMatrix N * projMatrix N‖} ≤
      2 * (Fintype.card (Edge N) : ℝ) * Real.exp (-(q : ℝ) * chernoffUpperRate δ / K) := by
  have hmeasY : Measurable (sampleMatrix p) := Measurable.of_discrete
  have hind : iIndepFun (fun (i : Fin q) (ω : Fin q → Edge N) ↦ sampleMatrix p (ω i))
      (sampleMeasure p q) :=
    iIndepFun_pi (μ := fun _ ↦ p.toPMF.toMeasure) (X := fun _ ↦ sampleMatrix p)
      fun _ ↦ hmeasY.aemeasurable
  have hmeas : ∀ i : Fin q, AEMeasurable (fun ω : Fin q → Edge N ↦ sampleMatrix p (ω i))
      (sampleMeasure p q) := fun i ↦ (hmeasY.comp (measurable_pi_apply i)).aemeasurable
  have hpsd : ∀ i : Fin q, ∀ᵐ ω ∂(sampleMeasure p q), (sampleMatrix p (ω i)).PosSemidef :=
    fun i ↦ Filter.Eventually.of_forall fun ω ↦ posSemidef_sampleMatrix p (ω i)
  have hbdd : ∀ i : Fin q, ∀ᵐ ω ∂(sampleMeasure p q), ‖sampleMatrix p (ω i)‖ ≤ K :=
    fun i ↦ Filter.Eventually.of_forall fun ω ↦ hbd (ω i)
  have hmean : ∀ i : Fin q, ∫ ω, sampleMatrix p (ω i) ∂(sampleMeasure p q) = 1 := by
    intro i
    rw [sampleMeasure, ← integral_map (measurable_pi_apply i).aemeasurable
      StronglyMeasurable.of_discrete.aestronglyMeasurable,
      (measurePreserving_eval (fun _ : Fin q ↦ p.toPMF.toMeasure) i).map_eq]
    exact integral_sampleMatrix p hp
  have key := matrix_chernoff_norm_avg_sub_one_gt hq hind hmeas hpsd hK hbdd hmean hδ0 hδ1
  have hset : {ω : Fin q → Edge N | δ < ‖projMatrix N * diagonal (sampleScale p ω) *
      projMatrix N - projMatrix N * projMatrix N‖} =
      {ω | δ < ‖((q : ℝ)⁻¹ • ∑ i, sampleMatrix p (ω i)) - 1‖} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, avg_sampleMatrix_sub_one p hq ω]
  rw [hset]
  exact key

end Papers.arxiv_0803_0929
