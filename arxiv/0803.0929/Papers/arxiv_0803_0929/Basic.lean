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

public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance

/-!
# Weighted Graphs, Incidence Matrices, Laplacians, and Effective Resistance

Section 2 ("Preliminaries") of Spielman–Srivastava, *Graph Sparsification by Effective
Resistances* (`arXiv:0803.0929v4`, `main.tex:261–327`).

A weighted undirected graph `G = (V, E, w)` is an `ElectricalNetwork.ResistorNetwork V` whose
symmetric conductance function `N.conductance` plays the role of the weights `w_{uv}`; its edge
set `E` is the type `Edge N` of unordered pairs `e = {u, v}` with `w_e > 0`. Edges are oriented
by an arbitrary but fixed representative (`Edge.tail`, `Edge.head`), as in `main.tex:264`.

## Main declarations

- `Edge`, `Edge.tail`, `Edge.head`, `Edge.weight`: the edge set `E`, its orientation, and the
  positive weights `w_e`.
- `incidence` (`B`), `weightDiag` (`W`), `sqrtWeightDiag` (`W^{1/2}`), and
  `transpose_incidence_mul_weightDiag_mul_incidence` (`L = Bᵀ W B`, `main.tex:265`).
- `dotProduct_laplacian_eq_sum_edge` (`xᵀ L x = ∑_{uv ∈ E} w_{uv} (x u - x v)²`, `main.tex:154`).
- `lapPinv` (`L⁺`, `main.tex:285–290`), `incidence_mul_lapPinv_mul_laplacian`
  (`B L⁺ L = B`, i.e. `L⁺ L` is the identity on `ker(L)^⊥`).
- `Edge.resistance` (`R_e = b_e L⁺ b_eᵀ`, `main.tex:315–327`) and
  `sum_weight_mul_resistance` (`∑_e w_e R_e = n - 1` for connected `G`).
-/

public section

noncomputable section

open Matrix ElectricalNetwork ElectricalNetwork.ResistorNetwork Finset

namespace Papers.arxiv_0803_0929

variable {V : Type*}

/-! ### 1. Edges, orientation, and weights -/

/-- The edge set `E` of the weighted graph `G = (V, E, w)` underlying a resistor network:
unordered pairs `{u, v}` carrying strictly positive weight `w_{uv}`. -/
@[expose] def Edge (N : ResistorNetwork V) : Type _ :=
  {e : Sym2 V // 0 < N.conductanceSym2 e}

variable {N : ResistorNetwork V}

instance Edge.instFintype [Fintype V] : Fintype (Edge N) := by
  classical exact inferInstanceAs (Fintype {e : Sym2 V // 0 < N.conductanceSym2 e})

instance Edge.instDecidableEq [DecidableEq V] : DecidableEq (Edge N) :=
  inferInstanceAs (DecidableEq {e : Sym2 V // 0 < N.conductanceSym2 e})

/-- The tail of an edge under the fixed arbitrary orientation of `main.tex:264`. -/
def Edge.tail (e : Edge N) : V := (Quot.out e.val).fst

/-- The head of an edge under the fixed arbitrary orientation of `main.tex:264`. -/
def Edge.head (e : Edge N) : V := (Quot.out e.val).snd

/-- The positive weight `w_e` of an edge. -/
def Edge.weight (e : Edge N) : ℝ := N.conductanceSym2 e.val

theorem Edge.mk_tail_head (e : Edge N) : s(e.tail, e.head) = e.val := by
  rw [Edge.tail, Edge.head]
  exact Quot.out_eq e.val

theorem Edge.weight_pos (e : Edge N) : 0 < e.weight := e.property

theorem Edge.weight_def (e : Edge N) : e.weight = N.conductanceSym2 e.val := by
  rw [Edge.weight]

theorem Edge.weight_eq (e : Edge N) : e.weight = N.conductance e.tail e.head := by
  rw [Edge.weight, ← e.mk_tail_head, conductanceSym2_mk]

theorem Edge.tail_ne_head (e : Edge N) : e.tail ≠ e.head := by
  intro h
  have := e.weight_pos
  rw [e.weight_eq, h, N.conductance_self] at this
  exact lt_irrefl _ this

theorem Edge.adj (e : Edge N) : N.supportGraph.Adj e.tail e.head := by
  have := e.weight_pos
  rw [e.weight_eq] at this
  exact this

section Finite

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Summing over the edge set equals summing over all unordered pairs, for any summand that
vanishes off the support. -/
theorem sum_edge_eq_sum_sym2 {M : Type*} [AddCommMonoid M] (f : Sym2 V → M)
    (hf : ∀ e, ¬ 0 < N.conductanceSym2 e → f e = 0) :
    ∑ e : Edge N, f e.val = ∑ e : Sym2 V, f e := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun e ↦ 0 < N.conductanceSym2 e)
    (fun e _ h ↦ by by_contra hp; exact h (hf e hp))]
  exact (Finset.sum_subtype (Finset.univ.filter fun e ↦ 0 < N.conductanceSym2 e)
    (by simp) f).symm

/-! ### 2. Incidence matrix and Laplacian -/

/-- The signed edge-vertex incidence matrix `B` (`main.tex:265–269`): `B(e, v) = 1` if `v` is the
head of `e`, `-1` if `v` is its tail, and `0` otherwise. -/
def incidence (N : ResistorNetwork V) : Matrix (Edge N) V ℝ :=
  Matrix.of fun e v ↦ if v = e.head then 1 else if v = e.tail then -1 else 0

omit [Fintype V] in
theorem incidence_apply (e : Edge N) (v : V) :
    incidence N e v = if v = e.head then 1 else if v = e.tail then -1 else 0 := by
  simp only [incidence, Matrix.of_apply]

omit [Fintype V] in
/-- The row `b_e` of `B` is `χ_head - χ_tail` (`main.tex:273`). -/
theorem incidence_row (e : Edge N) :
    incidence N e = unitDemand e.head e.tail := by
  funext v
  rw [incidence_apply, unitDemand_eq_single_sub_single]
  have hne := e.tail_ne_head
  by_cases h1 : v = e.head
  · subst h1; simp [hne.symm]
  · by_cases h2 : v = e.tail
    · subst h2; simp [hne]
    · simp [h1, h2]

/-- The diagonal weight matrix `W` with `W(e, e) = w_e`. -/
def weightDiag (N : ResistorNetwork V) : Matrix (Edge N) (Edge N) ℝ :=
  Matrix.diagonal fun e ↦ e.weight

/-- The diagonal matrix `W^{1/2}` with entries `√w_e`. -/
def sqrtWeightDiag (N : ResistorNetwork V) : Matrix (Edge N) (Edge N) ℝ :=
  Matrix.diagonal fun e ↦ Real.sqrt e.weight

omit [Fintype V] in
theorem weightDiag_def : weightDiag N = Matrix.diagonal fun e ↦ e.weight := by
  rw [weightDiag]

omit [Fintype V] in
theorem sqrtWeightDiag_def : sqrtWeightDiag N = Matrix.diagonal fun e ↦ Real.sqrt e.weight := by
  rw [sqrtWeightDiag]

theorem sqrtWeightDiag_mul_self : sqrtWeightDiag N * sqrtWeightDiag N = weightDiag N := by
  rw [sqrtWeightDiag, weightDiag, diagonal_mul_diagonal]
  congr 1
  funext e
  exact Real.mul_self_sqrt e.weight_pos.le

omit [Fintype V] in
theorem transpose_sqrtWeightDiag : (sqrtWeightDiag N)ᵀ = sqrtWeightDiag N := by
  rw [sqrtWeightDiag, diagonal_transpose]

/-- Rank-one expansion `Aᵀ diag(d) A = ∑_e d_e a_eᵀ a_e`. -/
theorem transpose_mul_diagonal_mul_eq_sum {ι E : Type*} [Fintype E] [DecidableEq E]
    (A : Matrix E ι ℝ) (d : E → ℝ) :
    Aᵀ * diagonal d * A = ∑ e, d e • vecMulVec (A e) (A e) := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [diagonal_mul, transpose_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  ring

/-- `L = Bᵀ W B` (`main.tex:265`): the Laplacian of `G` factors through the incidence matrix. -/
theorem transpose_incidence_mul_weightDiag_mul_incidence :
    (incidence N)ᵀ * weightDiag N * incidence N = N.laplacianMatrix := by
  rw [weightDiag, transpose_mul_diagonal_mul_eq_sum, laplacianMatrix_eq_sum_sym2]
  have h : ∀ e : Edge N, e.weight • vecMulVec (incidence N e) (incidence N e) =
      N.conductanceSym2 e.val • rankOnePairSym2 e.val := by
    intro e
    rw [incidence_row, ← rankOnePair_eq_vecMulVec_unitDemand, rankOnePair_symm, Edge.weight,
      ← e.mk_tail_head, rankOnePairSym2_mk]
  rw [Finset.sum_congr rfl fun e _ ↦ h e]
  refine sum_edge_eq_sum_sym2 (fun e ↦ N.conductanceSym2 e • rankOnePairSym2 e) fun e he ↦ ?_
  have : N.conductanceSym2 e = 0 := le_antisymm (not_lt.mp he) (N.conductanceSym2_nonneg e)
  simp [this]

/-- `(B x)(e) = x(head e) - x(tail e)`. -/
theorem incidence_mulVec_apply (x : V → ℝ) (e : Edge N) :
    (incidence N *ᵥ x) e = x e.head - x e.tail := by
  rw [Matrix.mulVec, incidence_row, unitDemand_eq_single_sub_single, sub_dotProduct,
    single_dotProduct, single_dotProduct, one_mul, one_mul]

/-- The quadratic form of `L = Bᵀ W B` is `x ⬝ (Bᵀ W B) x = ∑_e w_e ((B x)_e)²`. -/
theorem dotProduct_laplacian_eq_sum_incidence (x : V → ℝ) :
    x ⬝ᵥ N.laplacianMatrix *ᵥ x = ∑ e : Edge N, e.weight * ((incidence N *ᵥ x) e) ^ 2 := by
  rw [← transpose_incidence_mul_weightDiag_mul_incidence, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose, weightDiag, dotProduct]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [mulVec_diagonal]
  ring

/-- The quadratic form of the Laplacian (`main.tex:154`):
`xᵀ L x = ∑_{uv ∈ E} w_{uv} (x(u) - x(v))²`. -/
theorem dotProduct_laplacian_eq_sum_edge (x : V → ℝ) :
    x ⬝ᵥ N.laplacianMatrix *ᵥ x = ∑ e : Edge N, e.weight * (x e.head - x e.tail) ^ 2 := by
  rw [dotProduct_laplacian_eq_sum_incidence]
  simp_rw [incidence_mulVec_apply]

/-- The Laplacian quadratic form is nonnegative. -/
theorem dotProduct_laplacian_nonneg (x : V → ℝ) : 0 ≤ x ⬝ᵥ N.laplacianMatrix *ᵥ x := by
  rw [dotProduct_laplacian_eq_sum_edge]
  exact Finset.sum_nonneg fun e _ ↦ mul_nonneg e.weight_pos.le (sq_nonneg _)

/-- `ker L ⊆ ker B` (`main.tex:277–282`): if `L y = 0` then `B y = 0`. -/
theorem incidence_mulVec_eq_zero_of_laplacian {y : V → ℝ} (hy : N.laplacianMatrix *ᵥ y = 0) :
    incidence N *ᵥ y = 0 := by
  have h0 : ∑ e : Edge N, e.weight * ((incidence N *ᵥ y) e) ^ 2 = 0 := by
    rw [← dotProduct_laplacian_eq_sum_incidence, hy, dotProduct_zero]
  have hnn : ∀ e ∈ (Finset.univ : Finset (Edge N)),
      0 ≤ e.weight * ((incidence N *ᵥ y) e) ^ 2 :=
    fun e _ ↦ mul_nonneg e.weight_pos.le (sq_nonneg _)
  funext e
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 e (Finset.mem_univ e)
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h e.weight_pos.ne'
  · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h

/-! ### 3. The pseudoinverse and effective resistance -/

/-- The Moore–Penrose pseudoinverse `L⁺ = ∑_i λ_i⁻¹ u_i u_iᵀ` of the Laplacian
(`main.tex:285–290`), realized by the Hermitian functional calculus. -/
def lapPinv (N : ResistorNetwork V) : Matrix V V ℝ :=
  N.laplacianMatrix.hermitianPseudoInverse

theorem lapPinv_def : lapPinv N = N.laplacianMatrix.hermitianPseudoInverse := by
  rw [lapPinv]

theorem isHermitian_lapPinv : (lapPinv N).IsHermitian :=
  isHermitian_hermitianPseudoInverse _

theorem transpose_lapPinv : (lapPinv N)ᵀ = lapPinv N := by
  have := (isHermitian_lapPinv (N := N)).eq
  rwa [conjTranspose_eq_transpose_of_trivial] at this

theorem lapPinv_mul_laplacian_mul_lapPinv :
    lapPinv N * N.laplacianMatrix * lapPinv N = lapPinv N :=
  hermitianPseudoInverse_mul_self_mul _

theorem laplacian_mul_lapPinv_mul_laplacian :
    N.laplacianMatrix * lapPinv N * N.laplacianMatrix = N.laplacianMatrix :=
  mul_hermitianPseudoInverse_mul (isHermitian_laplacianMatrix N)

/-- `L⁺ L` is the identity on `ker(L)^⊥ ⊇ im(Bᵀ)`, in the form `B L⁺ L = B` (`main.tex:291–296`). -/
theorem incidence_mul_lapPinv_mul_laplacian :
    incidence N * (lapPinv N * N.laplacianMatrix) = incidence N := by
  have key : ∀ x : V → ℝ,
      incidence N *ᵥ ((lapPinv N * N.laplacianMatrix) *ᵥ x) = incidence N *ᵥ x := by
    intro x
    have hker : N.laplacianMatrix *ᵥ (x - (lapPinv N * N.laplacianMatrix) *ᵥ x) = 0 := by
      rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, laplacian_mul_lapPinv_mul_laplacian,
        sub_self]
    have := incidence_mulVec_eq_zero_of_laplacian hker
    rw [mulVec_sub, sub_eq_zero] at this
    exact this.symm
  ext e v
  have := congrFun (key (Pi.single v 1)) e
  rwa [mulVec_mulVec, mulVec_single_one, mulVec_single_one] at this

/-- The effective resistance `R_e = b_e L⁺ b_eᵀ` across an edge (`main.tex:325–327`). -/
def Edge.resistance (e : Edge N) : ℝ :=
  incidence N e ⬝ᵥ lapPinv N *ᵥ incidence N e

theorem Edge.resistance_def (e : Edge N) :
    e.resistance = incidence N e ⬝ᵥ lapPinv N *ᵥ incidence N e := by
  rw [Edge.resistance]

theorem Edge.resistance_eq_mpEffectiveResistance (e : Edge N) :
    e.resistance = N.mpEffectiveResistance e.head e.tail := by
  rw [Edge.resistance, incidence_row, mpEffectiveResistance_def, lapPinv]

theorem Edge.resistance_eq_sym2 (e : Edge N) :
    e.resistance = N.mpEffectiveResistanceSym2 e.val := by
  rw [e.resistance_eq_mpEffectiveResistance, ← e.mk_tail_head, Sym2.eq_swap,
    mpEffectiveResistanceSym2_mk]

theorem Edge.resistance_pos (e : Edge N) : 0 < e.resistance := by
  rw [e.resistance_eq_mpEffectiveResistance]
  exact mpEffectiveResistance_pos_of_ne_of_reachable e.tail_ne_head.symm e.adj.symm.reachable

/-- `∑_e w_e R_e = n - 1` for connected `G` (`main.tex:440`, Foster's identity). -/
theorem sum_weight_mul_resistance (hconn : N.Connected) :
    ∑ e : Edge N, e.weight * e.resistance = (Fintype.card V : ℝ) - 1 := by
  rw [← foster_sum_sym2_of_connected hconn]
  simp_rw [Edge.resistance_eq_sym2, Edge.weight]
  refine sum_edge_eq_sum_sym2 (fun e ↦ N.conductanceSym2 e * N.mpEffectiveResistanceSym2 e)
    fun e he ↦ ?_
  have : N.conductanceSym2 e = 0 := le_antisymm (not_lt.mp he) (N.conductanceSym2_nonneg e)
  simp [this]

end Finite

end Papers.arxiv_0803_0929
