module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alvaro Francisco Huertas-Rosero,
"An Algorithm for Singular Value Decomposition of Matrices in Blocks", arXiv:0804.4305 (v2,
DCS Technical Report TR-2008-269, 2008-06-07), https://arxiv.org/abs/0804.4305.
Original paper copyright (c) 2008 Alvaro Francisco Huertas-Rosero, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_0804_4305.BlockPartition
public import Papers.arxiv_0804_4305.TraceTrickIteration

/-!
# Global Asymptotic Convergence of the Iterative Block-SVD Trace Trick

Formalization of the global convergence results for the iterative block-SVD trace-trick
algorithm from Section 8 (lines 417–456) of Alvaro Francisco Huertas-Rosero, *An Algorithm for
Singular Value Decomposition of Matrices in Blocks* (`arXiv:0804.4305v2`).

## Main declarations

* `Papers.«arxiv-0804.4305».exists_tendsto_traceTrickIter_block11_trace`: convergence of the
  monotone nondecreasing `(1, 1)`-block trace sequence `(traceTrickIter k G).toBlocks₁₁.trace`
  to a finite limit for every symmetric partitioned matrix `G`.
* `Papers.«arxiv-0804.4305».tendsto_traceTrickIter_toBlocks₁₂_zero`: global convergence of the
  off-diagonal block `(traceTrickIter k G).toBlocks₁₂` to `0` as `k → ∞`.
* `Papers.«arxiv-0804.4305».tendsto_traceTrickIter_blockNondiagonality_zero`: global convergence
  of `blockNondiagonality (traceTrickIter k G)` to `0` as `k → ∞`.
* `Papers.«arxiv-0804.4305».tendsto_traceTrickIter_offDiag_frobenius_sq_zero`: global convergence
  of the squared Frobenius norm of the off-diagonal blocks of `traceTrickIter k G` to `0` as
  `k → ∞`.

## Source correspondence

Corresponds to `SVD_block_algorithm.tex` (`arXiv:0804.4305v2`),
Section 8 (lines 417–456):
* `Papers.«arxiv-0804.4305».exists_tendsto_traceTrickIter_block11_trace`,
* `Papers.«arxiv-0804.4305».tendsto_traceTrickIter_toBlocks₁₂_zero`,
* `Papers.«arxiv-0804.4305».tendsto_traceTrickIter_blockNondiagonality_zero`,
* `Papers.«arxiv-0804.4305».tendsto_traceTrickIter_offDiag_frobenius_sq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_0804_4305

open Matrix
open scoped InnerProductSpace Matrix

/-! ### Global Convergence of the Iterative Trace Trick -/

section GlobalConvergence

private lemma abs_entry_le_one_of_transpose_mul_self {p q : Type*} [Fintype p] [DecidableEq q]
    {U : Matrix p q ℝ} (hU : Uᵀ * U = 1) (i : p) (j : q) : |U i j| ≤ 1 := by
  classical
  have hjj : ∑ x : p, U x j ^ 2 = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, ← sq, Matrix.one_apply_eq] using
      congrFun (congrFun hU j) j
  have hsq : U i j ^ 2 ≤ 1 := hjj ▸ Finset.single_le_sum (fun x _ ↦ sq_nonneg (U x j))
    (Finset.mem_univ i)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma abs_conj_entry_le {p q a b : Type*} [Fintype p] [Fintype q]
    {U : Matrix p a ℝ} {V : Matrix q b ℝ} (M : Matrix p q ℝ)
    (hU : ∀ x i, |U x i| ≤ 1) (hV : ∀ y j, |V y j| ≤ 1) (i : a) (j : b) :
    |(Uᵀ * M * V) i j| ≤ ∑ x : p, ∑ y : q, |M x y| := by
  have hentry : (Uᵀ * M * V) i j = ∑ x : p, ∑ y : q, U x i * M x y * V y j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun x _ ↦
      Finset.sum_congr rfl fun y _ ↦ by ring)
  rw [hentry]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
  rw [abs_mul, abs_mul]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hV y j) |>.trans
    (mul_le_of_le_one_left (abs_nonneg _) (hU x i))

private lemma abs_traceTrickIter_entry_le {n₁ n₂ : ℕ} (k : ℕ)
    (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) (a b : Fin n₁ ⊕ Fin n₂) :
    |(traceTrickIter k G) a b| ≤ ∑ x, ∑ y, |G x y| := by
  rw [traceTrickIter_eq_conj]
  have hQ := (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp
    (traceTrickIterOrthogonal_mem_orthogonalGroup k G)
  exact abs_conj_entry_le G (abs_entry_le_one_of_transpose_mul_self hQ)
    (abs_entry_le_one_of_transpose_mul_self hQ) a b

/-- For any symmetric partitioned matrix `G`, the monotone nondecreasing sequence
`k ↦ (traceTrickIter k G).toBlocks₁₁.trace` converges to a finite limit. -/
theorem exists_tendsto_traceTrickIter_block11_trace {n₁ n₂ : ℕ}
    {G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ} (hG : G.IsSymm) :
    ∃ L : ℝ, Filter.Tendsto (fun k ↦ (traceTrickIter k G).toBlocks₁₁.trace)
      Filter.atTop (nhds L) := by
  let C := ∑ x : Fin n₁ ⊕ Fin n₂, ∑ y : Fin n₁ ⊕ Fin n₂, |G x y|
  have hbdd : BddAbove (Set.range fun k ↦ (traceTrickIter k G).toBlocks₁₁.trace) := by
    refine ⟨n₁ * C, ?_⟩
    rintro _ ⟨k, rfl⟩
    calc (traceTrickIter k G).toBlocks₁₁.trace
        = ∑ i : Fin n₁, (traceTrickIter k G) (Sum.inl i) (Sum.inl i) := rfl
      _ ≤ ∑ _i : Fin n₁, C := Finset.sum_le_sum fun i _ ↦
            (le_abs_self _).trans (abs_traceTrickIter_entry_le k G (Sum.inl i) (Sum.inl i))
      _ = n₁ * C := by simp
  exact ⟨_, tendsto_atTop_ciSup (monotone_traceTrickIter_block11_trace hG) hbdd⟩

private lemma isCompact_pi2_box {p q : Type*} (B : ℝ) :
    IsCompact {f : p → q → ℝ | ∀ i j, f i j ∈ Set.Icc (-B) B} := by
  have heq : {f : p → q → ℝ | ∀ i j, f i j ∈ Set.Icc (-B) B} =
      Set.univ.pi fun _ : p ↦ Set.univ.pi fun _ : q ↦ Set.Icc (-B) B :=
    Set.ext fun _ ↦ ⟨fun h i _ j _ ↦ h i j, fun h i j ↦ h i trivial j trivial⟩
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma isCompact_pi1_box {p : Type*} (B : ℝ) :
    IsCompact {v : p → ℝ | ∀ i, v i ∈ Set.Icc (-B) B} := by
  have heq : {v : p → ℝ | ∀ i, v i ∈ Set.Icc (-B) B} =
      Set.univ.pi fun _ : p ↦ Set.Icc (-B) B :=
    Set.ext fun _ ↦ ⟨fun h i _ ↦ h i, fun h i ↦ h i trivial⟩
  rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma continuous_of_pi2 {p q : Type*} :
    Continuous (fun f : p → q → ℝ ↦ Matrix.of f) :=
  continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)

private lemma exists_bounded_step_witness {n₁ n₂ : ℕ}
    {G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ} (hG : G.IsSymm) (k : ℕ) :
    let r := min n₁ n₂
    let C := ∑ x : Fin n₁ ⊕ Fin n₂, ∑ y : Fin n₁ ⊕ Fin n₂, |G x y|
    let C_sub := ((n₁ + n₂ : ℝ) ^ 2 + 1) * C
    let B := 1 + ((2 * r + 1 : ℝ) ^ 2) * C_sub
    ∃ (U₁ : Matrix (Fin n₁) (Fin r) ℝ) (U₂ : Matrix (Fin n₂) (Fin r) ℝ)
      (d_N : Fin r → ℝ) (Q_red : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ)
      (d₁ d₂ : Fin r → ℝ),
      let Gk := traceTrickIter k G
      (∀ i j, |U₁ i j| ≤ B) ∧ (∀ i j, |U₂ i j| ≤ B) ∧ (∀ i, |d_N i| ≤ B) ∧
      (∀ x y, |Q_red x y| ≤ B) ∧ (∀ i, |d₁ i| ≤ B) ∧ (∀ j, |d₂ j| ≤ B) ∧
      Gk.toBlocks₁₂ = U₁ * Matrix.diagonal d_N * U₂ᵀ ∧
      Q_red ∈ Matrix.orthogonalGroup (Fin r ⊕ Fin r) ℝ ∧
      Q_redᵀ * traceTrickReducedMatrix (U₁ᵀ * Gk.toBlocks₁₁ * U₁)
          (U₂ᵀ * Gk.toBlocks₂₂ * U₂) d_N * Q_red =
        Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂) ∧
      (∀ i j : Fin r, d₂ j ≤ d₁ i) ∧
      (traceTrickIter (k + 1) G).toBlocks₁₁.trace - Gk.toBlocks₁₁.trace =
        (∑ i : Fin r, d₁ i) - (U₁ᵀ * Gk.toBlocks₁₁ * U₁).trace := by
  intro r C C_sub B
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hC_sub_nn : 0 ≤ C_sub := by positivity
  let Gm := traceTrickIter k G
  obtain ⟨U₁, _, U₂, _, d_N, α₁, β₁, β₂, α₂, d₁, d₂, _, _,
    h₁, h₂, -, hsvd, hsvd_proj, hQ_red, hred, hsep, htr_diff, -⟩ :=
    traceTrickStep_blocks_of_isSymm (isSymm_traceTrickIter k hG)
  obtain ⟨hU₁_c, -, -⟩ := (fromCols_transpose_mul_self_eq_one_iff _ _).mp h₁
  obtain ⟨hU₂_c, -, -⟩ := (fromCols_transpose_mul_self_eq_one_iff _ _).mp h₂
  let Q_red := Matrix.fromBlocks α₁ β₂ β₁ α₂
  have hU₁_1 := abs_entry_le_one_of_transpose_mul_self hU₁_c
  have hU₂_1 := abs_entry_le_one_of_transpose_mul_self hU₂_c
  have hQr_1 := abs_entry_le_one_of_transpose_mul_self
    ((Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hQ_red)
  have h1_le_B : (1 : ℝ) ≤ B := by
    dsimp [B]; linarith [show (0 : ℝ) ≤ (2 * r + 1) ^ 2 * C_sub by positivity]
  have hGm_le : ∀ x y, |Gm x y| ≤ C := abs_traceTrickIter_entry_le k G
  have hsum_blk : ∀ {p q : Type} [Fintype p] [Fintype q] (fp : p → Fin n₁ ⊕ Fin n₂)
      (fq : q → Fin n₁ ⊕ Fin n₂),
      (Fintype.card p : ℝ) * Fintype.card q ≤ (n₁ + n₂ : ℝ) ^ 2 + 1 →
      ∑ x : p, ∑ y : q, |Gm (fp x) (fq y)| ≤ C_sub := fun fp fq hcard ↦
    (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hGm_le _ _).trans <| by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hcard hC_nn
  have hnn : (0 : ℝ) ≤ n₁ ∧ (0 : ℝ) ≤ n₂ := ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩
  have hsum12 : ∑ x : Fin n₁, ∑ y : Fin n₂, |Gm.toBlocks₁₂ x y| ≤ C_sub :=
    hsum_blk Sum.inl Sum.inr (by simp; nlinarith)
  have hsum11 : ∑ x : Fin n₁, ∑ y : Fin n₁, |Gm.toBlocks₁₁ x y| ≤ C_sub :=
    hsum_blk Sum.inl Sum.inl (by simp; nlinarith)
  have hsum22 : ∑ x : Fin n₂, ∑ y : Fin n₂, |Gm.toBlocks₂₂ x y| ≤ C_sub :=
    hsum_blk Sum.inr Sum.inr (by simp; nlinarith)
  have hdN_sub : ∀ i, |d_N i| ≤ C_sub := fun i ↦ by
    have hi := congrFun (congrFun hsvd_proj i) i
    rw [Matrix.diagonal_apply_eq] at hi
    exact (hi ▸ abs_conj_entry_le Gm.toBlocks₁₂ hU₁_1 hU₂_1 i i).trans hsum12
  have hdiag_le : ∀ i j : Fin r, |Matrix.diagonal d_N i j| ≤ C_sub := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simpa using hdN_sub i
    · simp [hij, hC_sub_nn]
  have hMred_entry : ∀ x y : Fin r ⊕ Fin r,
      |traceTrickReducedMatrix (U₁ᵀ * Gm.toBlocks₁₁ * U₁) (U₂ᵀ * Gm.toBlocks₂₂ * U₂) d_N x y| ≤
        C_sub := by
    rw [traceTrickReducedMatrix_def]
    rintro (i | i) (j | j)
    · exact (abs_conj_entry_le Gm.toBlocks₁₁ hU₁_1 hU₁_1 i j).trans hsum11
    · exact hdiag_le i j
    · exact hdiag_le i j
    · exact (abs_conj_entry_le Gm.toBlocks₂₂ hU₂_1 hU₂_1 i j).trans hsum22
  have hsum_red : ∑ x : Fin r ⊕ Fin r, ∑ y : Fin r ⊕ Fin r,
      |traceTrickReducedMatrix (U₁ᵀ * Gm.toBlocks₁₁ * U₁)
        (U₂ᵀ * Gm.toBlocks₂₂ * U₂) d_N x y| ≤ B := by
    refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hMred_entry x y).trans ?_
    have heq : (∑ _x : Fin r ⊕ Fin r, ∑ _y : Fin r ⊕ Fin r, C_sub) =
        ((r : ℝ) + r) * ((r : ℝ) + r) * C_sub := by simp; ring
    have hr4 : ((r : ℝ) + r) * ((r : ℝ) + r) ≤ (2 * r + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) r]
    rw [heq]; dsimp [B]; linarith [mul_le_mul_of_nonneg_right hr4 hC_sub_nn]
  have hd₁_le : ∀ i, |d₁ i| ≤ B := fun i ↦ by
    have hi : ((Q_redᵀ * traceTrickReducedMatrix (U₁ᵀ * Gm.toBlocks₁₁ * U₁)
        (U₂ᵀ * Gm.toBlocks₂₂ * U₂) d_N * Q_red) (Sum.inl i) (Sum.inl i)) = d₁ i := by
      dsimp only [Q_red, Gm]; rw [hred]; simp
    exact hi ▸ (abs_conj_entry_le _ hQr_1 hQr_1 (Sum.inl i) (Sum.inl i)).trans hsum_red
  have hd₂_le : ∀ j, |d₂ j| ≤ B := fun j ↦ by
    have hj : ((Q_redᵀ * traceTrickReducedMatrix (U₁ᵀ * Gm.toBlocks₁₁ * U₁)
        (U₂ᵀ * Gm.toBlocks₂₂ * U₂) d_N * Q_red) (Sum.inr j) (Sum.inr j)) = d₂ j := by
      dsimp only [Q_red, Gm]; rw [hred]; simp
    exact hj ▸ (abs_conj_entry_le _ hQr_1 hQr_1 (Sum.inr j) (Sum.inr j)).trans hsum_red
  have hC_sub_le_B : C_sub ≤ B := by
    have hr1 : (1 : ℝ) ≤ (2 * r + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
    dsimp [B]; linarith [mul_le_mul_of_nonneg_right hr1 hC_sub_nn]
  exact ⟨U₁, U₂, d_N, Q_red, d₁, d₂,
    fun i j ↦ (hU₁_1 i j).trans h1_le_B, fun i j ↦ (hU₂_1 i j).trans h1_le_B,
    fun i ↦ (hdN_sub i).trans hC_sub_le_B, fun x y ↦ (hQr_1 x y).trans h1_le_B,
    hd₁_le, hd₂_le, hsvd, hQ_red, hred, hsep, traceTrickIter_succ k G ▸ htr_diff⟩

private def stepWitnessBox (n₁ n₂ r : ℕ) (B : ℝ) :
    Set (((Fin n₁ ⊕ Fin n₂) → (Fin n₁ ⊕ Fin n₂) → ℝ) × (Fin n₁ → Fin r → ℝ) ×
      (Fin n₂ → Fin r → ℝ) × (Fin r → ℝ) × ((Fin r ⊕ Fin r) → (Fin r ⊕ Fin r) → ℝ) ×
      (Fin r → ℝ) × (Fin r → ℝ)) :=
  let box2 (p q : Type) := {f : p → q → ℝ | ∀ x y, f x y ∈ Set.Icc (-B) B}
  let box1 (p : Type) := {v : p → ℝ | ∀ i, v i ∈ Set.Icc (-B) B}
  box2 (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ×ˢ
    (box2 (Fin n₁) (Fin r) ×ˢ (box2 (Fin n₂) (Fin r) ×ˢ
      (box1 (Fin r) ×ˢ (box2 (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ×ˢ
        (box1 (Fin r) ×ˢ box1 (Fin r))))))

private lemma isCompact_step_witness_box (n₁ n₂ r : ℕ) (B : ℝ) :
    IsCompact (stepWitnessBox n₁ n₂ r B) :=
  (isCompact_pi2_box B).prod <| (isCompact_pi2_box B).prod <| (isCompact_pi2_box B).prod <|
    (isCompact_pi1_box B).prod <| (isCompact_pi2_box B).prod <|
      (isCompact_pi1_box B).prod (isCompact_pi1_box B)

private lemma submatrix_sum_blocks {n₁ n₂ : ℕ}
    (M : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    M.submatrix Sum.inl Sum.inl = M.toBlocks₁₁ ∧
    M.submatrix Sum.inl Sum.inr = M.toBlocks₁₂ ∧
    M.submatrix Sum.inr Sum.inr = M.toBlocks₂₂ :=
  ⟨by ext i j; rfl, by ext i j; rfl, by ext i j; rfl⟩

/-- **Global Off-Diagonal Convergence Theorem**: for any symmetric partitioned matrix `G`, the
off-diagonal `(1, 2)` block `(traceTrickIter k G).toBlocks₁₂` converges to `0` as `k → ∞`. -/
theorem tendsto_traceTrickIter_toBlocks₁₂_zero {n₁ n₂ : ℕ}
    {G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ} (hG : G.IsSymm) :
    Filter.Tendsto (fun k ↦ (traceTrickIter k G).toBlocks₁₂) Filter.atTop (nhds 0) := by
  classical
  suffices hpi : Filter.Tendsto
      (fun k (i : Fin n₁) (j : Fin n₂) ↦ (traceTrickIter k G).toBlocks₁₂ i j)
      Filter.atTop (nhds 0) by
    have hfn : (fun k ↦ Matrix.of fun i j ↦ (traceTrickIter k G).toBlocks₁₂ i j) =
        fun k ↦ (traceTrickIter k G).toBlocks₁₂ := funext fun _ ↦ by ext i j; rfl
    simpa only [Function.comp_def, show Matrix.of (0 : Fin n₁ → Fin n₂ → ℝ) = 0 from rfl, hfn]
      using (continuous_of_pi2.tendsto 0).comp hpi
  by_contra hnot
  rw [tendsto_pi_nhds] at hnot; push Not at hnot; obtain ⟨i₀, hnot_i⟩ := hnot
  rw [tendsto_pi_nhds] at hnot_i; push Not at hnot_i; obtain ⟨j₀, hnot_ij⟩ := hnot_i
  rw [Metric.tendsto_atTop] at hnot_ij; push Not at hnot_ij; obtain ⟨ε, hε, hfreq⟩ := hnot_ij
  let φ : ℕ → ℕ := fun m ↦ (hfreq m).choose
  have hφ_ge : ∀ m, m ≤ φ m := fun m ↦ (hfreq m).choose_spec.1
  have hφ_dist : ∀ m, ε ≤ |(traceTrickIter (φ m) G).toBlocks₁₂ i₀ j₀| := fun m ↦ by
    dsimp only [φ]; simpa [Real.dist_eq] using (hfreq m).choose_spec.2
  have hφ_atTop : Filter.Tendsto φ Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono hφ_ge Filter.tendsto_id
  obtain ⟨L, hL⟩ := exists_tendsto_traceTrickIter_block11_trace hG
  let r := min n₁ n₂
  let C := ∑ x : Fin n₁ ⊕ Fin n₂, ∑ y : Fin n₁ ⊕ Fin n₂, |G x y|
  let C_sub := ((n₁ + n₂ : ℝ) ^ 2 + 1) * C
  let B := 1 + ((2 * r + 1 : ℝ) ^ 2) * C_sub
  have hC_sub_nn : 0 ≤ C_sub := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hstep_m := fun m ↦ exists_bounded_step_witness hG (φ m)
  let U₁_seq := fun m ↦ (hstep_m m).choose
  let U₂_seq := fun m ↦ (hstep_m m).choose_spec.choose
  let dN_seq := fun m ↦ (hstep_m m).choose_spec.choose_spec.choose
  let Qr_seq := fun m ↦ (hstep_m m).choose_spec.choose_spec.choose_spec.choose
  let d₁_seq := fun m ↦ (hstep_m m).choose_spec.choose_spec.choose_spec.choose_spec.choose
  let d₂_seq := fun m ↦
    (hstep_m m).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hspec_m := fun m ↦
    (hstep_m m).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let Q_seq := fun m ↦ traceTrickIterOrthogonal (φ m) G
  have heta : ∀ {p q : Type} (M : Matrix p q ℝ), Matrix.of (fun a b ↦ M a b) = M :=
    fun M ↦ by ext a b; rfl
  let w := fun m ↦ ((fun x y ↦ Q_seq m x y), (fun i j ↦ U₁_seq m i j),
    (fun i j ↦ U₂_seq m i j), dN_seq m, (fun x y ↦ Qr_seq m x y), d₁_seq m, d₂_seq m)
  have hw_mem : ∀ m, w m ∈ stepWitnessBox n₁ n₂ r B := fun m ↦ by
    have hQm_1 := abs_entry_le_one_of_transpose_mul_self
      ((Matrix.mem_orthogonalGroup_iff' _ ℝ).mp
        (traceTrickIterOrthogonal_mem_orthogonalGroup (φ m) G))
    have h1_le_B : (1 : ℝ) ≤ B := by
      dsimp [B]; linarith [show (0 : ℝ) ≤ (2 * r + 1) ^ 2 * C_sub by positivity]
    have hm := hspec_m m; dsimp only at hm; rcases hm with ⟨h1, h2, h3, h4, h5, h6, -⟩
    exact Set.mem_prod.mpr ⟨fun x y ↦ Set.mem_Icc.mpr (abs_le.mp ((hQm_1 x y).trans h1_le_B)),
      Set.mem_prod.mpr ⟨fun i j ↦ Set.mem_Icc.mpr (abs_le.mp (h1 i j)),
      Set.mem_prod.mpr ⟨fun i j ↦ Set.mem_Icc.mpr (abs_le.mp (h2 i j)),
      Set.mem_prod.mpr ⟨fun i ↦ Set.mem_Icc.mpr (abs_le.mp (h3 i)),
      Set.mem_prod.mpr ⟨fun x y ↦ Set.mem_Icc.mpr (abs_le.mp (h4 x y)),
      Set.mem_prod.mpr ⟨fun i ↦ Set.mem_Icc.mpr (abs_le.mp (h5 i)),
       fun j ↦ Set.mem_Icc.mpr (abs_le.mp (h6 j))⟩⟩⟩⟩⟩⟩
  obtain ⟨⟨Q_f, U₁_f, U₂_f, dN_lim, Qr_f, d₁_lim, d₂_lim⟩, -, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_step_witness_box n₁ n₂ r B).tendsto_subseq hw_mem
  let Q_lim : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ := Matrix.of Q_f
  let U₁_lim : Matrix (Fin n₁) (Fin r) ℝ := Matrix.of U₁_f
  let U₂_lim : Matrix (Fin n₂) (Fin r) ℝ := Matrix.of U₂_f
  let Qr_lim : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := Matrix.of Qr_f
  let G_lim := Q_limᵀ * G * Q_lim
  have hGm_of : ∀ k, (Matrix.of (w (ψ k)).1)ᵀ * G * Matrix.of (w (ψ k)).1 =
      traceTrickIter (φ (ψ k)) G := fun k ↦ by
    dsimp only [w]; rw [heta (Q_seq (ψ k)), ← traceTrickIter_eq_conj]
  have hsub_blocks := @submatrix_sum_blocks n₁ n₂
  have hG12_ne : G_lim.toBlocks₁₂ ≠ 0 := by
    have hge_ε : ε ≤ |((Q_limᵀ * G * Q_lim).submatrix Sum.inl Sum.inr) i₀ j₀| :=
      (isClosed_le (f := fun _ ↦ ε)
        (g := fun p ↦
          |(((Matrix.of p.1)ᵀ * G * Matrix.of p.1).submatrix Sum.inl Sum.inr) i₀ j₀|)
        (by fun_prop) (by fun_prop)).mem_of_tendsto hψ_lim
        (Filter.Eventually.of_forall fun k ↦ by
          rw [Function.comp_apply, Set.mem_ofPred_eq, hGm_of k, (hsub_blocks _).2.1]
          exact hφ_dist (ψ k))
    rw [(hsub_blocks G_lim).2.1] at hge_ε
    intro h0; rw [h0, Matrix.zero_apply, abs_zero] at hge_ε; linarith
  have hsvd_lim : G_lim.toBlocks₁₂ = U₁_lim * Matrix.diagonal dN_lim * U₂_limᵀ := by
    rw [← (hsub_blocks G_lim).2.1]
    exact (isClosed_eq
      (f := fun p ↦ ((Matrix.of p.1)ᵀ * G * Matrix.of p.1).submatrix Sum.inl Sum.inr)
      (g := fun p ↦ Matrix.of p.2.1 * Matrix.diagonal p.2.2.2.1 * (Matrix.of p.2.2.1)ᵀ)
      (by fun_prop) (by fun_prop)).mem_of_tendsto hψ_lim (Filter.Eventually.of_forall fun k ↦ by
        rw [Function.comp_apply, Set.mem_ofPred_eq, hGm_of k, (hsub_blocks _).2.1]
        dsimp only [w]; rw [heta (U₁_seq (ψ k)), heta (U₂_seq (ψ k))]
        exact (hspec_m (ψ k)).2.2.2.2.2.2.1)
  have hdN_ne : Matrix.diagonal dN_lim ≠ 0 := fun hd0 ↦
    hG12_ne (by rw [hsvd_lim, hd0, Matrix.mul_zero, Matrix.zero_mul])
  have hQr_orth : Qr_lim ∈ Matrix.orthogonalGroup (Fin r ⊕ Fin r) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    exact (isClosed_eq (f := fun p ↦ Matrix.of p.2.2.2.2.1 * (Matrix.of p.2.2.2.2.1)ᵀ)
      (g := fun _ ↦ (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ))
      (by fun_prop) (by fun_prop)).mem_of_tendsto hψ_lim (Filter.Eventually.of_forall fun k ↦ by
        rw [Function.comp_apply, Set.mem_ofPred_eq]; dsimp only [w]; rw [heta (Qr_seq (ψ k))]
        exact (Matrix.mem_orthogonalGroup_iff _ ℝ).mp (hspec_m (ψ k)).2.2.2.2.2.2.2.1)
  have hred_lim : Qr_limᵀ * traceTrickReducedMatrix (U₁_limᵀ * G_lim.toBlocks₁₁ * U₁_lim)
        (U₂_limᵀ * G_lim.toBlocks₂₂ * U₂_lim) dN_lim * Qr_lim =
      Matrix.fromBlocks (Matrix.diagonal d₁_lim) 0 0 (Matrix.diagonal d₂_lim) := by
    rw [← (hsub_blocks G_lim).1, ← (hsub_blocks G_lim).2.2, traceTrickReducedMatrix_def]
    exact (isClosed_eq
      (f := fun p ↦ (Matrix.of p.2.2.2.2.1)ᵀ *
        Matrix.fromBlocks
          ((Matrix.of p.2.1)ᵀ *
            (((Matrix.of p.1)ᵀ * G * Matrix.of p.1).submatrix Sum.inl Sum.inl) *
            Matrix.of p.2.1)
          (Matrix.diagonal p.2.2.2.1) (Matrix.diagonal p.2.2.2.1)
          ((Matrix.of p.2.2.1)ᵀ *
            (((Matrix.of p.1)ᵀ * G * Matrix.of p.1).submatrix Sum.inr Sum.inr) *
            Matrix.of p.2.2.1) *
        Matrix.of p.2.2.2.2.1)
      (g := fun p ↦ Matrix.fromBlocks (Matrix.diagonal p.2.2.2.2.2.1) 0 0
        (Matrix.diagonal p.2.2.2.2.2.2))
      (by fun_prop) (by fun_prop)).mem_of_tendsto hψ_lim (Filter.Eventually.of_forall fun k ↦ by
        rw [Function.comp_apply, Set.mem_ofPred_eq, hGm_of k, (hsub_blocks _).1,
          (hsub_blocks _).2.2]
        dsimp only [w]
        rw [heta (Qr_seq (ψ k)), heta (U₁_seq (ψ k)), heta (U₂_seq (ψ k)),
          ← traceTrickReducedMatrix_def]
        exact (hspec_m (ψ k)).2.2.2.2.2.2.2.2.1)
  have hsep_lim : ∀ i j : Fin r, d₂_lim j ≤ d₁_lim i := fun i j ↦
    (isClosed_le (f := fun p ↦ p.2.2.2.2.2.2 j) (g := fun p ↦ p.2.2.2.2.2.1 i)
      (by fun_prop) (by fun_prop)).mem_of_tendsto hψ_lim
      (Filter.Eventually.of_forall fun k ↦ (hspec_m (ψ k)).2.2.2.2.2.2.2.2.2.1 i j)
  have hQr_fb := (Matrix.fromBlocks_toBlocks Qr_lim).symm
  have hgt_lim := lt_of_le_of_lt (le_max_left _ _)
    (traceTrick_reduced_trace_gt_of_offDiag_ne_zero
      (U₁_limᵀ * G_lim.toBlocks₁₁ * U₁_lim) (U₂_limᵀ * G_lim.toBlocks₂₂ * U₂_lim)
      hdN_ne (hQr_fb ▸ hQr_orth) (hQr_fb ▸ hred_lim) hsep_lim)
  have ht_lhs : Filter.Tendsto
      (fun k ↦ (traceTrickIter (φ (ψ k) + 1) G).toBlocks₁₁.trace -
        (traceTrickIter (φ (ψ k)) G).toBlocks₁₁.trace) Filter.atTop (nhds (L - L)) := by
    have hcomp := hφ_atTop.comp hψ_mono.tendsto_atTop
    exact (hL.comp (Filter.tendsto_atTop_mono (fun k ↦ Nat.le_succ _) hcomp)).sub (hL.comp hcomp)
  let diffFun := fun p :
      ((Fin n₁ ⊕ Fin n₂) → (Fin n₁ ⊕ Fin n₂) → ℝ) × (Fin n₁ → Fin r → ℝ) ×
      (Fin n₂ → Fin r → ℝ) × (Fin r → ℝ) × ((Fin r ⊕ Fin r) → (Fin r ⊕ Fin r) → ℝ) ×
      (Fin r → ℝ) × (Fin r → ℝ) ↦
    (∑ i : Fin r, p.2.2.2.2.2.1 i) - ((Matrix.of p.2.1)ᵀ *
      (((Matrix.of p.1)ᵀ * G * Matrix.of p.1).submatrix Sum.inl Sum.inl) * Matrix.of p.2.1).trace
  have hcont_diff : Continuous diffFun := by dsimp [diffFun]; fun_prop
  have ht_rhs : Filter.Tendsto (fun k ↦ diffFun (w (ψ k))) Filter.atTop
      (nhds ((∑ i : Fin r, d₁_lim i) - (U₁_limᵀ * G_lim.toBlocks₁₁ * U₁_lim).trace)) := by
    have hval : diffFun (Q_f, U₁_f, U₂_f, dN_lim, Qr_f, d₁_lim, d₂_lim) =
        (∑ i : Fin r, d₁_lim i) - (U₁_limᵀ * G_lim.toBlocks₁₁ * U₁_lim).trace := by
      dsimp only [diffFun]; rw [(hsub_blocks G_lim).1]
    rw [← hval]; exact (hcont_diff.tendsto _).comp hψ_lim
  have hfun_diff : (fun k ↦ (traceTrickIter (φ (ψ k) + 1) G).toBlocks₁₁.trace -
        (traceTrickIter (φ (ψ k)) G).toBlocks₁₁.trace) = fun k ↦ diffFun (w (ψ k)) := by
    ext k; dsimp only [diffFun]; rw [hGm_of k, (hsub_blocks _).1]; dsimp only [w]
    rw [heta (U₁_seq (ψ k))]; exact (hspec_m (ψ k)).2.2.2.2.2.2.2.2.2.2
  rw [hfun_diff] at ht_lhs
  have hzero_eq := tendsto_nhds_unique ht_lhs ht_rhs
  linarith

/-- **Global Nondiagonality Convergence Theorem**: for any symmetric partitioned matrix `G`,
`blockNondiagonality (traceTrickIter k G) → 0` as `k → ∞`. -/
theorem tendsto_traceTrickIter_blockNondiagonality_zero {n₁ n₂ : ℕ}
    {G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ} (hG : G.IsSymm) :
    Filter.Tendsto (fun k ↦ blockNondiagonality (traceTrickIter k G)) Filter.atTop (nhds 0) := by
  have hcont : Filter.Tendsto (fun M : Matrix (Fin n₁) (Fin n₂) ℝ ↦ Matrix.nuclearNorm M)
      (nhds 0) (nhds (Matrix.nuclearNorm (0 : Matrix (Fin n₁) (Fin n₂) ℝ))) :=
    Matrix.continuous_nuclearNorm.tendsto 0
  rw [Matrix.nuclearNorm_zero] at hcont
  simpa only [blockNondiagonality_def, Function.comp_def] using
    hcont.comp (tendsto_traceTrickIter_toBlocks₁₂_zero hG)

private lemma trace_transpose_mul_self_eq_sum_sq {p q : Type*} [Fintype p] [Fintype q]
    (X : Matrix p q ℝ) : (Xᵀ * X).trace = ∑ a : p, ∑ b : q, X a b ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

private lemma offDiag_frobenius_sq_eq_two_mul_trace_toBlocks₁₂ {n₁ n₂ : ℕ}
    {M : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ} (hM : M.IsSymm) :
    let D := Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂
    ((M - D)ᵀ * (M - D)).trace = 2 * (M.toBlocks₁₂ᵀ * M.toBlocks₁₂).trace := by
  intro D
  rw [trace_transpose_mul_self_eq_sum_sq (M - D), Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type]
  have h11 : ∑ i : Fin n₁, ∑ j : Fin n₁, (M - D) (Sum.inl i) (Sum.inl j) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp only [Matrix.sub_apply, D, Matrix.fromBlocks_apply₁₁]
      exact sq_eq_zero_iff.mpr (sub_self _)
  have h22 : ∑ i : Fin n₂, ∑ j : Fin n₂, (M - D) (Sum.inr i) (Sum.inr j) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp only [Matrix.sub_apply, D, Matrix.fromBlocks_apply₂₂]
      exact sq_eq_zero_iff.mpr (sub_self _)
  have h12 : ∑ i : Fin n₁, ∑ j : Fin n₂, (M - D) (Sum.inl i) (Sum.inr j) ^ 2 =
      (M.toBlocks₁₂ᵀ * M.toBlocks₁₂).trace := by
    rw [trace_transpose_mul_self_eq_sum_sq M.toBlocks₁₂]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [D, Matrix.fromBlocks_apply₁₂, Matrix.toBlocks₁₂]
  have h21 : ∑ i : Fin n₂, ∑ j : Fin n₁, (M - D) (Sum.inr i) (Sum.inl j) ^ 2 =
      (M.toBlocks₁₂ᵀ * M.toBlocks₁₂).trace := by
    rw [trace_transpose_mul_self_eq_sum_sq M.toBlocks₁₂, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym : M (Sum.inr j) (Sum.inl i) = M (Sum.inl i) (Sum.inr j) :=
      hM.apply (Sum.inl i) (Sum.inr j)
    simp only [Matrix.sub_apply, D, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, sub_zero,
      Matrix.toBlocks₁₂, Matrix.of_apply, hsym]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h11, h12, h21, h22]
  ring

/-- **Global Off-Diagonal Frobenius Convergence Theorem**: for any symmetric partitioned matrix `G`,
the squared Frobenius norm of the off-diagonal blocks of `traceTrickIter k G` converges to `0` as
`k → ∞`. -/
theorem tendsto_traceTrickIter_offDiag_frobenius_sq_zero {n₁ n₂ : ℕ}
    {G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ} (hG : G.IsSymm) :
    Filter.Tendsto
      (fun k ↦
        let Gk := traceTrickIter k G
        let Dk := Matrix.fromBlocks Gk.toBlocks₁₁ 0 0 Gk.toBlocks₂₂
        ((Gk - Dk)ᵀ * (Gk - Dk)).trace)
      Filter.atTop (nhds 0) := by
  have hnonneg : ∀ k : ℕ,
      (0 : ℝ) ≤
        let Gk := traceTrickIter k G
        let Dk := Matrix.fromBlocks Gk.toBlocks₁₁ 0 0 Gk.toBlocks₂₂
        ((Gk - Dk)ᵀ * (Gk - Dk)).trace := fun k ↦ by
    dsimp only
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle : ∀ k : ℕ,
      (let Gk := traceTrickIter k G
       let Dk := Matrix.fromBlocks Gk.toBlocks₁₁ 0 0 Gk.toBlocks₂₂
       ((Gk - Dk)ᵀ * (Gk - Dk)).trace) ≤
        2 * blockNondiagonality (traceTrickIter k G) ^ 2 := fun k ↦ by
    dsimp only
    rw [offDiag_frobenius_sq_eq_two_mul_trace_toBlocks₁₂ (isSymm_traceTrickIter k hG)]
    exact mul_le_mul_of_nonneg_left
      (trace_toBlocks₁₂_le_blockNondiagonality_sq (traceTrickIter k G)) (by norm_num)
  have hlim : Filter.Tendsto (fun k ↦ 2 * blockNondiagonality (traceTrickIter k G) ^ 2)
      Filter.atTop (nhds 0) := by
    simpa using ((tendsto_traceTrickIter_blockNondiagonality_zero hG).pow 2).const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hnonneg hle

end GlobalConvergence

end Papers.arxiv_0804_4305
