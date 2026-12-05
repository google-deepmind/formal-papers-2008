module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Bambusi, A. Carati, T. Penati, "Boundary
   effects on the dynamics of chains of coupled oscillators", arXiv:0802.2211,
   https://arxiv.org/abs/0802.2211, DOI: https://doi.org/10.1088/0951-7715/22/4/013. Original
   paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_0802_2211.PhaseSpace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Klein–Gordon Lattice Hamiltonians, DBC Skew-Symmetric Embedding, and Complex Coordinates

This module formalizes the periodic and Dirichlet Klein–Gordon Hamiltonians, their `ContDiff ℝ ⊤`
regularity and canonical Hamiltonian vector fields, the diagonalization of `H₀` in rescaled Fourier
coordinates, reflection and skew-symmetric invariance of the periodic and Dirichlet-extended flows,
the skew-symmetric Dirichlet-to-periodic embedding with vector-field equivariance, and the complex
coordinates `ψ` and `(ξ, η)` of Bambusi, Carati, and Penati (`arXiv:0802.2211v1`).

## Main declarations
* `Papers.«arxiv-0802.2211».hamH00`, `hamH01`, `hamH0`, `hamH1`, `hamH1PBC`, `hamH2`, `hamTotal`,
  `hamTotalPBC`, `contDiff_ham*`, `hamiltonianVectorField_ham*`: Hamiltonians and vector fields.
* `Papers.«arxiv-0802.2211».IsSkewSymmetric`, `reflectPhase`, `DBCPhaseSpace`, `dbcSymplecticForm`,
  `dbcHamTotal`, `dbcExtend`, `isSkewSymmetric_hamiltonianVectorField_hamTotalPBC_zero`,
  `isSkewSymmetric_hamiltonianVectorField_hamTotal`, `hamiltonianVectorField_hamTotal_dbcExtend`.
* `Papers.«arxiv-0802.2211».psiCoeff`, `toPsiSite`, `toXiSite`, `toEtaSite`: complex coordinates.

## Source correspondence

* Klein–Gordon Hamiltonians `(2.1)`–`(2.6)`, even-potential symmetry (Remark 2.1), `(2.9)`,
  skew-symmetric extension (Remark 3.1), and complex variables `(3.56)`–`(3.60)`, `(3.70)`.

## Implementation notes

* The discrete step sequence `stepSeq` uses `j ≤ -1` (`(3.8)`), and `H₀₁` equals
  `+(a / 2) ⟨q, Δ₁ q⟩` (`(3.58)`). At `j = -(N + 1)`, `reflectIdx` fixes `j` while
  `s_{-(N + 1)} = -1`, adding `(2 α / 3) q_{-(N + 1)}³` to `H₁ ∘ reflectPhase`; since
  `q_{-(N + 1)} = 0` on `IsSkewSymmetric`, `X_H` preserves `IsSkewSymmetric` for all `a, α, β : ℝ`.
  See `README.md` (`## Formalization Notes`).
-/

public section
namespace Papers.arxiv_0802_2211

private noncomputable def siteFstCLM (N : ℕ) (s σ : ℝ) (j : LatticeIdx N) :
    PhaseSpace N s σ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun z ↦ toSiteSeq z.1 j, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
private noncomputable def siteSndCLM (N : ℕ) (s σ : ℝ) (j : LatticeIdx N) :
    PhaseSpace N s σ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun z ↦ toSiteSeq z.2 j, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
private noncomputable def coeffFstCLM (N : ℕ) (s σ : ℝ) (k : LatticeIdx N) :
    PhaseSpace N s σ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun z ↦ z.1.coeff k, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
private noncomputable def coeffSndCLM (N : ℕ) (s σ : ℝ) (k : LatticeIdx N) :
    PhaseSpace N s σ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun z ↦ z.2.coeff k, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
@[simp] private lemma siteSndCLM_apply (N : ℕ) (s σ : ℝ) (j : LatticeIdx N)
    (z : PhaseSpace N s σ) : siteSndCLM N s σ j z = toSiteSeq z.2 j := rfl
@[simp] private lemma coeffFstCLM_apply (N : ℕ) (s σ : ℝ) (k : LatticeIdx N)
    (z : PhaseSpace N s σ) : coeffFstCLM N s σ k z = z.1.coeff k := rfl
@[simp] private lemma coeffSndCLM_apply (N : ℕ) (s σ : ℝ) (k : LatticeIdx N)
    (z : PhaseSpace N s σ) : coeffSndCLM N s σ k z = z.2.coeff k := rfl
private lemma hasFDerivAt_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Finset ι) {A : ι → E → ℝ} {A' : ι → E →L[ℝ] ℝ} {x : E}
    (h : ∀ i ∈ u, HasFDerivAt (A i) (A' i) x) :
    HasFDerivAt (fun y ↦ ∑ i ∈ u, A i y) (∑ i ∈ u, A' i) x :=
  (show (∑ i ∈ u, A i) = fun y ↦ ∑ i ∈ u, A i y by ext y; simp) ▸ HasFDerivAt.sum h

section Hamiltonians
variable {N : ℕ} {s σ : ℝ}
/-- Quadratic on-site Klein–Gordon Hamiltonian `H₀₀(p, q) = ∑_j (p_j² + q_j²) / 2`. -/
noncomputable def hamH00 (z : PhaseSpace N s σ) : ℝ :=
  ∑ j : LatticeIdx N, ((toSiteSeq z.1 j) ^ 2 + (toSiteSeq z.2 j) ^ 2) / 2
lemma hamH00_def (z : PhaseSpace N s σ) :
    hamH00 z = ∑ j : LatticeIdx N, ((toSiteSeq z.1 j) ^ 2 + (toSiteSeq z.2 j) ^ 2) / 2 := by rfl
@[simp] lemma hamH00_zero : hamH00 (0 : PhaseSpace N s σ) = 0 := by simp [hamH00]
/-- Nearest-neighbor harmonic coupling Hamiltonian `H₀₁(p, q) = (a / 2) ∑_j (q_j - q_{j-1})²`. -/
noncomputable def hamH01 (a : ℝ) (z : PhaseSpace N s σ) : ℝ :=
  (a / 2) * ∑ j : LatticeIdx N, (toSiteSeq z.2 j - toSiteSeq z.2 (shiftLeftIdx N j)) ^ 2
lemma hamH01_def (a : ℝ) (z : PhaseSpace N s σ) : hamH01 a z =
    (a / 2) * ∑ j : LatticeIdx N, (toSiteSeq z.2 j - toSiteSeq z.2 (shiftLeftIdx N j)) ^ 2 := by rfl
@[simp] lemma hamH01_zero_left (z : PhaseSpace N s σ) : hamH01 0 z = 0 := by simp [hamH01]
@[simp] lemma hamH01_zero_right (a : ℝ) : hamH01 a (0 : PhaseSpace N s σ) = 0 := by simp [hamH01]
/-- Full quadratic Klein–Gordon Hamiltonian `H₀ = H₀₀ + H₀₁`. -/
noncomputable def hamH0 (a : ℝ) (z : PhaseSpace N s σ) : ℝ := hamH00 z + hamH01 a z
lemma hamH0_def (a : ℝ) (z : PhaseSpace N s σ) : hamH0 a z = hamH00 z + hamH01 a z := by rfl
@[simp] lemma hamH0_zero_left (z : PhaseSpace N s σ) : hamH0 0 z = hamH00 z := by simp [hamH0]
@[simp] lemma hamH0_zero_right (a : ℝ) : hamH0 a (0 : PhaseSpace N s σ) = 0 := by simp [hamH0]
/-- Extended cubic nonlinearity `H₁(p, q) = (α / 3) ∑_j s_j q_j³` with step sign `s_j`. -/
noncomputable def hamH1 (α : ℝ) (z : PhaseSpace N s σ) : ℝ :=
  (α / 3) * ∑ j : LatticeIdx N, stepSeq j.1 * (toSiteSeq z.2 j) ^ 3
lemma hamH1_def (α : ℝ) (z : PhaseSpace N s σ) :
    hamH1 α z = (α / 3) * ∑ j : LatticeIdx N, stepSeq j.1 * (toSiteSeq z.2 j) ^ 3 := by rfl
@[simp] lemma hamH1_zero_left (z : PhaseSpace N s σ) : hamH1 0 z = 0 := by simp [hamH1]
@[simp] lemma hamH1_zero_right (α : ℝ) : hamH1 α (0 : PhaseSpace N s σ) = 0 := by simp [hamH1]
/-- Periodic cubic nonlinearity `H₁^{PBC}(p, q) = (α / 3) ∑_j q_j³` without step sign. -/
noncomputable def hamH1PBC (α : ℝ) (z : PhaseSpace N s σ) : ℝ :=
  (α / 3) * ∑ j : LatticeIdx N, (toSiteSeq z.2 j) ^ 3
lemma hamH1PBC_def (α : ℝ) (z : PhaseSpace N s σ) :
    hamH1PBC α z = (α / 3) * ∑ j : LatticeIdx N, (toSiteSeq z.2 j) ^ 3 := by rfl
@[simp] lemma hamH1PBC_zero_left (z : PhaseSpace N s σ) : hamH1PBC 0 z = 0 := by simp [hamH1PBC]
@[simp] lemma hamH1PBC_zero_right (α) : hamH1PBC α (0 : PhaseSpace N s σ) = 0 := by simp [hamH1PBC]
/-- Quartic nonlinearity `H₂(p, q) = (β / 4) ∑_j q_j⁴`. -/
noncomputable def hamH2 (β : ℝ) (z : PhaseSpace N s σ) : ℝ :=
  (β / 4) * ∑ j : LatticeIdx N, (toSiteSeq z.2 j) ^ 4
lemma hamH2_def (β : ℝ) (z : PhaseSpace N s σ) :
    hamH2 β z = (β / 4) * ∑ j : LatticeIdx N, (toSiteSeq z.2 j) ^ 4 := by rfl
@[simp] lemma hamH2_zero_left (z : PhaseSpace N s σ) : hamH2 0 z = 0 := by simp [hamH2]
@[simp] lemma hamH2_zero_right (β : ℝ) : hamH2 β (0 : PhaseSpace N s σ) = 0 := by simp [hamH2]
/-- Total extended Klein–Gordon Hamiltonian `H = H₀ + H₁ + H₂`. -/
noncomputable def hamTotal (a α β : ℝ) (z : PhaseSpace N s σ) : ℝ :=
  hamH0 a z + hamH1 α z + hamH2 β z
lemma hamTotal_def (a α β : ℝ) (z : PhaseSpace N s σ) :
    hamTotal a α β z = hamH0 a z + hamH1 α z + hamH2 β z := by rfl
@[simp] lemma hamTotal_zero (a α β) : hamTotal a α β (0 : PhaseSpace N s σ) = 0 := by
  simp [hamTotal]
/-- Total periodic Klein–Gordon Hamiltonian `H^{PBC} = H₀ + H₁^{PBC} + H₂`. -/
noncomputable def hamTotalPBC (a α β : ℝ) (z : PhaseSpace N s σ) : ℝ :=
  hamH0 a z + hamH1PBC α z + hamH2 β z
lemma hamTotalPBC_def (a α β : ℝ) (z : PhaseSpace N s σ) :
    hamTotalPBC a α β z = hamH0 a z + hamH1PBC α z + hamH2 β z := by rfl
@[simp] lemma hamTotalPBC_zero (a α β) : hamTotalPBC a α β (0 : PhaseSpace N s σ) = 0 := by
  simp [hamTotalPBC]

/-- Parseval representation of `H₀₀` in Fourier coordinates. -/
theorem hamH00_eq_sum_coeff (z : PhaseSpace N s σ) :
    hamH00 z = ∑ k : LatticeIdx N, ((z.1.coeff k) ^ 2 + (z.2.coeff k) ^ 2) / 2 := by
  simp only [hamH00, add_div, Finset.sum_add_distrib, ← Finset.sum_div, sq]
  rw [sum_toSiteSeq_mul, sum_toSiteSeq_mul]
/-- Representation of `H₀₁` as `(a / 2) ⟨q, Δ₁ q⟩`. -/
theorem hamH01_eq_sum_laplacian (a : ℝ) (z : PhaseSpace N s σ) : hamH01 a z =
    (a / 2) * ∑ j : LatticeIdx N, toSiteSeq z.2 j * discreteLaplacian N (toSiteSeq z.2) j := by
  rw [hamH01, sum_mul_discreteLaplacian_self]
/-- Representation of `H₀₁` in Fourier coordinates. -/
theorem hamH01_eq_sum_coeff (a : ℝ) (z : PhaseSpace N s σ) : hamH01 a z =
    2 * a * ∑ k : LatticeIdx N,
      Real.sin ((k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 * (z.2.coeff k) ^ 2 := by
  rw [hamH01_eq_sum_laplacian]
  let qhat : WeightedSeq N s σ :=
    ⟨fun k ↦ 4 * Real.sin ((k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 * z.2.coeff k⟩
  have hdl : discreteLaplacian N (toSiteSeq z.2) = toSiteSeq qhat := by
    ext j; rw [discreteLaplacian_toSiteSeq, toSiteSeq_def]
  rw [hdl, sum_toSiteSeq_mul, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by dsimp [qhat]; ring
/-- Diagonalization of `H₀` in rescaled Fourier coordinates `(2.9)`. -/
theorem hamH0_fromRescaledFourier (a : ℝ) (ha : 0 ≤ a) (z : PhaseSpace N s σ) :
    hamH0 a (fromRescaledFourier N s σ a ha z) =
      ∑ k : LatticeIdx N, modeFreq N a k.1 * ((z.1.coeff k) ^ 2 + (z.2.coeff k) ^ 2) / 2 := by
  rw [hamH0, hamH00_eq_sum_coeff, hamH01_eq_sum_coeff]
  simp only [fromRescaledFourier_fst_coeff, fromRescaledFourier_snd_coeff]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hm : 0 ≤ 1 + 4 * a * Real.sin ((k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 := by
    have := sq_nonneg (Real.sin ((k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2))); nlinarith
  have hωpos : 0 < modeFreq N a k.1 := modeFreq_pos N ha k.1
  have hωsq : modeFreq N a k.1 ^ 2 =
      1 + 4 * a * Real.sin ((k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 := by
    rw [modeFreq_def, Real.sq_sqrt hm]
  rw [mul_pow, div_pow, Real.sq_sqrt hωpos.le]; apply mul_right_cancel₀ hωpos.ne'
  linear_combination (1 / 2 + 2 * a * Real.sin ((k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2) *
    div_mul_cancel₀ (z.2.coeff k ^ 2) hωpos.ne' - (z.2.coeff k ^ 2 / 2) * hωsq
/-- Splitting of `H₀` in rescaled Fourier coordinates into `H₀₀ + ∑ ν_k (p̂_k² + q̂_k²) / 2`. -/
theorem hamH0_fromRescaledFourier_split (a : ℝ) (ha : 0 ≤ a) (z : PhaseSpace N s σ) :
    hamH0 a (fromRescaledFourier N s σ a ha z) = hamH00 z + ∑ k : LatticeIdx N,
      freqShift N a k.1 * ((z.1.coeff k) ^ 2 + (z.2.coeff k) ^ 2) / 2 := by
  rw [hamH0_fromRescaledFourier a ha z, hamH00_eq_sum_coeff, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [freqShift_def]; ring

/-- `H₀₀` is `ContDiff ℝ ⊤` on `PhaseSpace N s σ`. -/
theorem contDiff_hamH00 : ContDiff ℝ ⊤ (hamH00 (N := N) (s := s) (σ := σ)) :=
  ContDiff.sum fun j _ ↦
    (((siteFstCLM N s σ j).contDiff.pow 2).add ((siteSndCLM N s σ j).contDiff.pow 2)).div_const 2
/-- `H₀₁(a)` is `ContDiff ℝ ⊤` on `PhaseSpace N s σ`. -/
theorem contDiff_hamH01 (a : ℝ) : ContDiff ℝ ⊤ (hamH01 (N := N) (s := s) (σ := σ) a) :=
  contDiff_const.mul <| ContDiff.sum fun j _ ↦
    ((siteSndCLM N s σ j).contDiff.sub (siteSndCLM N s σ (shiftLeftIdx N j)).contDiff).pow 2
/-- `H₀(a)` is `ContDiff ℝ ⊤` on `PhaseSpace N s σ`. -/
theorem contDiff_hamH0 (a : ℝ) : ContDiff ℝ ⊤ (hamH0 (N := N) (s := s) (σ := σ) a) :=
  contDiff_hamH00.add (contDiff_hamH01 a)
/-- `H₁(α)` is `ContDiff ℝ ⊤` on `PhaseSpace N s σ`. -/
theorem contDiff_hamH1 (α : ℝ) : ContDiff ℝ ⊤ (hamH1 (N := N) (s := s) (σ := σ) α) :=
  contDiff_const.mul <| ContDiff.sum fun j _ ↦
    contDiff_const.mul ((siteSndCLM N s σ j).contDiff.pow 3)
/-- `H₁^{PBC}(α)` is `ContDiff ℝ ⊤` on `PhaseSpace N s σ`. -/
theorem contDiff_hamH1PBC (α : ℝ) : ContDiff ℝ ⊤ (hamH1PBC (N := N) (s := s) (σ := σ) α) :=
  contDiff_const.mul <| ContDiff.sum fun j _ ↦ (siteSndCLM N s σ j).contDiff.pow 3
/-- `H₂(β)` is `ContDiff ℝ ⊤` on `PhaseSpace N s σ`. -/
theorem contDiff_hamH2 (β : ℝ) : ContDiff ℝ ⊤ (hamH2 (N := N) (s := s) (σ := σ) β) :=
  contDiff_const.mul <| ContDiff.sum fun j _ ↦ (siteSndCLM N s σ j).contDiff.pow 4
/-- `H(a, α, β)` is `ContDiff ℝ ⊤` on `PhaseSpace N s σ`. -/
theorem contDiff_hamTotal (a α β : ℝ) :
    ContDiff ℝ ⊤ (hamTotal (N := N) (s := s) (σ := σ) a α β) :=
  ((contDiff_hamH0 a).add (contDiff_hamH1 α)).add (contDiff_hamH2 β)
/-- `H^{PBC}(a, α, β)` is `ContDiff ℝ ⊤` on `PhaseSpace N s σ`. -/
theorem contDiff_hamTotalPBC (a α β : ℝ) :
    ContDiff ℝ ⊤ (hamTotalPBC (N := N) (s := s) (σ := σ) a α β) :=
  ((contDiff_hamH0 a).add (contDiff_hamH1PBC α)).add (contDiff_hamH2 β)

private lemma hamiltonianVectorField_add_apply {F G : PhaseSpace N s σ → ℝ}
    (z : PhaseSpace N s σ) (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (fun y ↦ F y + G y) z =
      (phaseSymplecticForm N s σ).hamiltonianVectorField F z +
        (phaseSymplecticForm N s σ).hamiltonianVectorField G z := by
  simpa using (phaseSymplecticForm N s σ).hamiltonianVectorField_const_mul_add_const_mul hF hG 1 1
private lemma hamiltonianVectorField_diag_quad (cp cq : LatticeIdx N → ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (fun y : PhaseSpace N s σ ↦
      ∑ k : LatticeIdx N, (cp k * (y.1.coeff k) ^ 2 + cq k * (y.2.coeff k) ^ 2) / 2) z =
      ⟨⟨fun k ↦ -cq k * z.2.coeff k⟩, ⟨fun k ↦ cp k * z.1.coeff k⟩⟩ := by
  have hd := (hasFDerivAt_finset_sum Finset.univ fun k _ ↦
    ((((coeffFstCLM N s σ k).hasFDerivAt (x := z)).pow 2).const_mul (cp k)).add
      ((((coeffSndCLM N s σ k).hasFDerivAt (x := z)).pow 2).const_mul (cq k))).const_mul (2 : ℝ)⁻¹
  have hfn : (fun y : PhaseSpace N s σ ↦ (2 : ℝ)⁻¹ * ∑ i : LatticeIdx N,
      (((fun y ↦ cp i * coeffFstCLM N s σ i y ^ 2) +
        fun y ↦ cq i * coeffSndCLM N s σ i y ^ 2) y)) =
      fun y ↦ ∑ k : LatticeIdx N, (cp k * (y.1.coeff k) ^ 2 + cq k * (y.2.coeff k) ^ 2) / 2 := by
    ext y; simp only [Pi.add_apply, coeffFstCLM_apply, coeffSndCLM_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfn] at hd; symm
  rw [(phaseSymplecticForm N s σ).eq_hamiltonianVectorField_iff, hd.fderiv]; intro v
  simp only [phaseSymplecticForm_apply, FunLike.coe_smul, FunLike.coe_sum, add_apply,
    Pi.smul_apply, Finset.sum_apply, coeffFstCLM_apply, coeffSndCLM_apply, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_ofNat, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma hamiltonianVectorField_weighted_snd_pow
    (c : ℝ) (w : LatticeIdx N → ℝ) (m : ℕ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField
        (fun y : PhaseSpace N s σ ↦ c * ∑ j : LatticeIdx N, w j * (toSiteSeq y.2 j) ^ m) z =
      ⟨ofSiteSeq N s σ (fun j ↦ -(c * (m : ℝ) * w j * (toSiteSeq z.2 j) ^ (m - 1))), 0⟩ := by
  have hd := (hasFDerivAt_finset_sum Finset.univ fun j _ ↦
    (((siteSndCLM N s σ j).hasFDerivAt (x := z)).pow m).const_mul (w j)).const_mul c
  have hfn : (fun y : PhaseSpace N s σ ↦ c * ∑ i : LatticeIdx N, w i * siteSndCLM N s σ i y ^ m) =
      fun y ↦ c * ∑ j : LatticeIdx N, w j * (toSiteSeq y.2 j) ^ m := by ext y; simp
  rw [hfn] at hd; symm
  rw [(phaseSymplecticForm N s σ).eq_hamiltonianVectorField_iff, hd.fderiv]; intro v
  rw [phaseSymplecticForm_eq_sum_site]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, siteSndCLM_apply,
    nsmul_eq_mul, smul_eq_mul, toSiteSeq_zero, toSiteSeq_ofSiteSeq, zero_mul, zero_sub,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Canonical Hamiltonian vector field of `H₀₀`: `X_{H₀₀}(p, q) = (-q, p)`. -/
theorem hamiltonianVectorField_hamH00 (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField hamH00 z = ⟨-z.2, z.1⟩ := by
  rw [show (hamH00 : PhaseSpace N s σ → ℝ) = fun y ↦
      ∑ k : LatticeIdx N, (1 * (y.1.coeff k) ^ 2 + 1 * (y.2.coeff k) ^ 2) / 2 by
    ext y; simp [hamH00_eq_sum_coeff], hamiltonianVectorField_diag_quad]; ext k <;> simp
private lemma hamiltonianVectorField_hamH01_eq_coeff (a : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH01 a) z =
      ⟨⟨fun k ↦ -4 * a *
          Real.sin ((k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 * z.2.coeff k⟩, 0⟩ := by
  rw [show (hamH01 a : PhaseSpace N s σ → ℝ) = fun y ↦ ∑ k : LatticeIdx N, (0 * (y.1.coeff k) ^ 2 +
      (4 * a * Real.sin ((k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2) * (y.2.coeff k) ^ 2) / 2 by
    ext y; rw [hamH01_eq_sum_coeff, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    hamiltonianVectorField_diag_quad]; ext k <;> simp
/-- Canonical Hamiltonian vector field of `H₀₁(a)` in site coordinates: `X_{H₀₁} = (-a Δ₁ q, 0)`. -/
theorem hamiltonianVectorField_hamH01 (a : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH01 a) z =
      ⟨ofSiteSeq N s σ (fun j ↦ -a * discreteLaplacian N (toSiteSeq z.2) j), 0⟩ := by
  rw [hamiltonianVectorField_hamH01_eq_coeff]; congr 1; let w : WeightedSeq N s σ :=
    ⟨fun k ↦ -4 * a * Real.sin ((k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 * z.2.coeff k⟩
  rw [show (fun j ↦ -a * discreteLaplacian N (toSiteSeq z.2) j) = toSiteSeq w by
    ext j; rw [discreteLaplacian_toSiteSeq, toSiteSeq_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [w]; ring, ofSiteSeq_toSiteSeq]
/-- Canonical Hamiltonian vector field of `H₀(a)`: `X_{H₀}(p, q) = (-q - a Δ₁ q, p)`. -/
theorem hamiltonianVectorField_hamH0 (a : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH0 a) z =
      ⟨ofSiteSeq N s σ (fun j ↦ -toSiteSeq z.2 j - a * discreteLaplacian N (toSiteSeq z.2) j),
        z.1⟩ := by
  rw [show hamH0 a = fun y : PhaseSpace N s σ ↦ hamH00 y + hamH01 a y from rfl,
    hamiltonianVectorField_add_apply z (contDiff_hamH00.differentiable (by simp) z)
      ((contDiff_hamH01 a).differentiable (by simp) z),
    hamiltonianVectorField_hamH00, hamiltonianVectorField_hamH01]; ext k
  · rw [← ofSiteSeq_toSiteSeq z.2]
    simp only [PhaseSpace.add_fst, WeightedSeq.add_coeff, WeightedSeq.neg_coeff, ofSiteSeq_coeff,
      toSiteSeq_ofSiteSeq, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp
/-- Canonical Hamiltonian vector field of `H₀(a)` in Fourier coordinates. -/
theorem hamiltonianVectorField_hamH0_eq_coeff (a : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH0 a) z =
      ⟨⟨fun k ↦ -(1 + 4 * a *
          Real.sin ((k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2) * z.2.coeff k⟩, z.1⟩ := by
  rw [show hamH0 a = fun y : PhaseSpace N s σ ↦ hamH00 y + hamH01 a y from rfl,
    hamiltonianVectorField_add_apply z (contDiff_hamH00.differentiable (by simp) z)
      ((contDiff_hamH01 a).differentiable (by simp) z),
    hamiltonianVectorField_hamH00, hamiltonianVectorField_hamH01_eq_coeff]
  ext k <;> [(simp; ring); simp]
/-- Canonical Hamiltonian vector field of `H₁(α)`: `X_{H₁}(p, q) = (-α s q², 0)`. -/
theorem hamiltonianVectorField_hamH1 (α : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH1 α) z =
      ⟨ofSiteSeq N s σ (fun j ↦ -α * stepSeq j.1 * (toSiteSeq z.2 j) ^ 2), 0⟩ := by
  rw [show hamH1 α = fun y : PhaseSpace N s σ ↦
      (α / 3) * ∑ j : LatticeIdx N, stepSeq j.1 * (toSiteSeq y.2 j) ^ 3 from rfl,
    hamiltonianVectorField_weighted_snd_pow]; congr 2; ext j; push_cast; ring
/-- Canonical Hamiltonian vector field of `H₁^{PBC}(α)`: `X_{H₁^{PBC}}(p, q) = (-α q², 0)`. -/
theorem hamiltonianVectorField_hamH1PBC (α : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH1PBC α) z =
      ⟨ofSiteSeq N s σ (fun j ↦ -α * (toSiteSeq z.2 j) ^ 2), 0⟩ := by
  rw [show hamH1PBC α = fun y : PhaseSpace N s σ ↦
      (α / 3) * ∑ j : LatticeIdx N, (1 : ℝ) * (toSiteSeq y.2 j) ^ 3 by ext y; simp [hamH1PBC],
    hamiltonianVectorField_weighted_snd_pow]; congr 2; ext j; push_cast; ring
/-- Canonical Hamiltonian vector field of `H₂(β)`: `X_{H₂}(p, q) = (-β q³, 0)`. -/
theorem hamiltonianVectorField_hamH2 (β : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH2 β) z =
      ⟨ofSiteSeq N s σ (fun j ↦ -β * (toSiteSeq z.2 j) ^ 3), 0⟩ := by
  rw [show hamH2 β = fun y : PhaseSpace N s σ ↦
      (β / 4) * ∑ j : LatticeIdx N, (1 : ℝ) * (toSiteSeq y.2 j) ^ 4 by ext y; simp [hamH2],
    hamiltonianVectorField_weighted_snd_pow]; congr 2; ext j; push_cast; ring
private lemma hamiltonianVectorField_hamTotal_eq_add (a α β : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (hamTotal a α β) z =
      (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH0 a) z +
        (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH1 α) z +
        (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH2 β) z := by
  have hd0 := (contDiff_hamH0 a).differentiable (by simp) z
  have hd1 := (contDiff_hamH1 α).differentiable (by simp) z
  have hd2 := (contDiff_hamH2 β).differentiable (by simp) z
  rw [show hamTotal a α β = fun y ↦ (hamH0 a y + hamH1 α y) + hamH2 β y from rfl,
    hamiltonianVectorField_add_apply z (hd0.fun_add hd1) hd2,
    hamiltonianVectorField_add_apply z hd0 hd1]
/-- Explicit site-coordinate formula `(3.11)` for `X_H(p, q) = (-q - a Δ₁ q - α s q² - β q³, p)`. -/
theorem hamiltonianVectorField_hamTotal (a α β : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (hamTotal a α β) z =
      ⟨ofSiteSeq N s σ (fun j ↦ -toSiteSeq z.2 j - a * discreteLaplacian N (toSiteSeq z.2) j -
          α * stepSeq j.1 * (toSiteSeq z.2 j) ^ 2 - β * (toSiteSeq z.2 j) ^ 3), z.1⟩ := by
  rw [hamiltonianVectorField_hamTotal_eq_add, hamiltonianVectorField_hamH0,
    hamiltonianVectorField_hamH1, hamiltonianVectorField_hamH2]; ext k
  · simp only [PhaseSpace.add_fst, WeightedSeq.add_coeff, ofSiteSeq_coeff, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp
/-- Explicit site-coordinate formula `(2.2)` for `X_{H^{PBC}} = (-q - a Δ₁ q - α q² - β q³, p)`. -/
theorem hamiltonianVectorField_hamTotalPBC (a α β : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (hamTotalPBC a α β) z =
      ⟨ofSiteSeq N s σ (fun j ↦ -toSiteSeq z.2 j - a * discreteLaplacian N (toSiteSeq z.2) j -
          α * (toSiteSeq z.2 j) ^ 2 - β * (toSiteSeq z.2 j) ^ 3), z.1⟩ := by
  have hd0 := (contDiff_hamH0 a).differentiable (by simp) z
  have hd1 := (contDiff_hamH1PBC α).differentiable (by simp) z
  have hd2 := (contDiff_hamH2 β).differentiable (by simp) z
  rw [show hamTotalPBC a α β = fun y ↦ (hamH0 a y + hamH1PBC α y) + hamH2 β y from rfl,
    hamiltonianVectorField_add_apply z (hd0.fun_add hd1) hd2,
    hamiltonianVectorField_add_apply z hd0 hd1,
    hamiltonianVectorField_hamH0, hamiltonianVectorField_hamH1PBC, hamiltonianVectorField_hamH2]
  ext k
  · simp only [PhaseSpace.add_fst, WeightedSeq.add_coeff, ofSiteSeq_coeff, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp
end Hamiltonians

section DBCEmbedding
private def reflectEquiv (N : ℕ) : LatticeIdx N ≃ LatticeIdx N :=
  ⟨reflectIdx N, reflectIdx N, reflectIdx_reflectIdx N, reflectIdx_reflectIdx N⟩
private def shiftRightEquiv (N : ℕ) : LatticeIdx N ≃ LatticeIdx N :=
  ⟨shiftRightIdx N, shiftLeftIdx N, shiftLeftIdx_shiftRightIdx N, shiftRightIdx_shiftLeftIdx N⟩

/-- Skew-symmetric periodic subspace: `(p_{-j}, q_{-j}) = -(p_j, q_j)`. -/
def IsSkewSymmetric {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) : Prop :=
  ∀ j : LatticeIdx N, toSiteSeq z.1 (reflectIdx N j) = -toSiteSeq z.1 j ∧
    toSiteSeq z.2 (reflectIdx N j) = -toSiteSeq z.2 j
lemma isSkewSymmetric_def {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) : IsSkewSymmetric z =
    (∀ j : LatticeIdx N, toSiteSeq z.1 (reflectIdx N j) = -toSiteSeq z.1 j ∧
      toSiteSeq z.2 (reflectIdx N j) = -toSiteSeq z.2 j) := by rfl
@[simp] lemma isSkewSymmetric_zero {N : ℕ} {s σ : ℝ} :
    IsSkewSymmetric (0 : PhaseSpace N s σ) := fun _ ↦ by simp
lemma IsSkewSymmetric.nyquist_snd_eq_zero {N : ℕ} {s σ : ℝ} {z : PhaseSpace N s σ}
    (hz : IsSkewSymmetric z) : toSiteSeq z.2 ⟨-(N : ℤ) - 1, by omega⟩ = 0 := by
  have h := (hz ⟨-(N : ℤ) - 1, by omega⟩).2; rw [reflectIdx_of_eq rfl] at h; linarith

private noncomputable def reflectPhaseFun (N : ℕ) (s σ : ℝ) (z : PhaseSpace N s σ) :
    PhaseSpace N s σ :=
  ⟨ofSiteSeq N s σ (fun j ↦ -toSiteSeq z.1 (reflectIdx N j)),
   ofSiteSeq N s σ (fun j ↦ -toSiteSeq z.2 (reflectIdx N j))⟩
private lemma reflectPhaseFun_involutive (N : ℕ) (s σ : ℝ) :
    Function.Involutive (reflectPhaseFun N s σ) := fun z ↦ by
  ext k <;> [change (ofSiteSeq N s σ _).coeff k = z.1.coeff k;
    change (ofSiteSeq N s σ _).coeff k = z.2.coeff k] <;>
  · simp only [reflectPhaseFun, ofSiteSeq_coeff, toSiteSeq_ofSiteSeq, reflectIdx_reflectIdx,
      neg_neg]
    exact congrArg (fun p : WeightedSeq N s σ ↦ p.coeff k) (ofSiteSeq_toSiteSeq _)
/-- Reflection involution on `PhaseSpace N s σ` sending `(p_j, q_j) ↦ (-p_{-j}, -q_{-j})`. -/
noncomputable def reflectPhase (N : ℕ) (s σ : ℝ) : PhaseSpace N s σ ≃ₗ[ℝ] PhaseSpace N s σ where
  toFun := reflectPhaseFun N s σ
  invFun := reflectPhaseFun N s σ
  left_inv := reflectPhaseFun_involutive N s σ
  right_inv := reflectPhaseFun_involutive N s σ
  map_add' _ _ := by
    ext k <;> simp only [reflectPhaseFun, PhaseSpace.add_fst, PhaseSpace.add_snd,
      WeightedSeq.add_coeff, ofSiteSeq_coeff, toSiteSeq_add, ← Finset.sum_add_distrib] <;>
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' _ _ := by ext k <;> simp [reflectPhaseFun, ofSiteSeq_coeff, mul_assoc, ← Finset.mul_sum]
@[simp] lemma toSiteSeq_reflectPhase_fst {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) (j) :
    toSiteSeq (reflectPhase N s σ z).1 j = -toSiteSeq z.1 (reflectIdx N j) :=
  toSiteSeq_ofSiteSeq N s σ _ j
@[simp] lemma toSiteSeq_reflectPhase_snd {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) (j) :
    toSiteSeq (reflectPhase N s σ z).2 j = -toSiteSeq z.2 (reflectIdx N j) :=
  toSiteSeq_ofSiteSeq N s σ _ j
@[simp] lemma reflectPhase_reflectPhase {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) :
    reflectPhase N s σ (reflectPhase N s σ z) = z := (reflectPhase N s σ).left_inv z
@[simp] lemma reflectPhase_symm (N : ℕ) (s σ : ℝ) :
    (reflectPhase N s σ).symm = reflectPhase N s σ := by rfl
/-- `reflectPhase` is an exact linear symplectomorphism of `phaseSymplecticForm`. -/
theorem isSymplectomorphism_reflectPhase (N : ℕ) (s σ : ℝ) :
    TauCeti.SymplecticForm.IsSymplectomorphism
      (phaseSymplecticForm N s σ) (phaseSymplecticForm N s σ) (reflectPhase N s σ) := by
  rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]; intro z w
  simp only [phaseSymplecticForm_eq_sum_site, toSiteSeq_reflectPhase_fst,
    toSiteSeq_reflectPhase_snd, neg_mul_neg]
  exact Equiv.sum_comp (reflectEquiv N) fun j ↦
    toSiteSeq z.2 j * toSiteSeq w.1 j - toSiteSeq z.1 j * toSiteSeq w.2 j

section ReflectionInvariance
variable {N : ℕ} {s σ : ℝ}
/-- Fixed-point characterization of `IsSkewSymmetric` via `reflectPhase`. -/
theorem isSkewSymmetric_iff_reflectPhase (z : PhaseSpace N s σ) :
    IsSkewSymmetric z ↔ reflectPhase N s σ z = z := by
  refine ⟨fun h ↦ ?_, fun h j ↦ ?_⟩
  · ext k <;> [rw [show (reflectPhase N s σ z).1 = z.1 by
        rw [← ofSiteSeq_toSiteSeq (reflectPhase N s σ z).1, ← ofSiteSeq_toSiteSeq z.1]
        congr 1; ext j; rw [toSiteSeq_reflectPhase_fst, (h j).1, neg_neg]];
      rw [show (reflectPhase N s σ z).2 = z.2 by
        rw [← ofSiteSeq_toSiteSeq (reflectPhase N s σ z).2, ← ofSiteSeq_toSiteSeq z.2]
        congr 1; ext j; rw [toSiteSeq_reflectPhase_snd, (h j).2, neg_neg]]]
  · have h1 := congrArg (fun w : PhaseSpace N s σ ↦ toSiteSeq w.1 j) h
    have h2 := congrArg (fun w : PhaseSpace N s σ ↦ toSiteSeq w.2 j) h
    simp only [toSiteSeq_reflectPhase_fst, toSiteSeq_reflectPhase_snd] at h1 h2
    exact ⟨by linarith, by linarith⟩
/-- Fourier-mode characterization of `IsSkewSymmetric`: cosine modes `k ≤ 0` vanish. -/
theorem isSkewSymmetric_iff_coeff (z : PhaseSpace N s σ) :
    IsSkewSymmetric z ↔ ∀ k : LatticeIdx N, k.1 ≤ 0 → z.1.coeff k = 0 ∧ z.2.coeff k = 0 := by
  have hneg : ∀ (p : WeightedSeq N s σ) (k : LatticeIdx N),
      (ofSiteSeq N s σ (fun j ↦ -toSiteSeq p (reflectIdx N j))).coeff k =
        if 1 ≤ k.1 then p.coeff k else -p.coeff k := fun p k ↦ by
    have hsum : (ofSiteSeq N s σ (fun j ↦ -toSiteSeq p (reflectIdx N j))).coeff k =
        ∑ j : LatticeIdx N, -toSiteSeq p j * fourierBasisPBC N k (reflectIdx N j) := by
      rw [ofSiteSeq_coeff, ← Equiv.sum_comp (reflectEquiv N)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change -toSiteSeq p (reflectIdx N (reflectIdx N j)) * fourierBasisPBC N k (reflectIdx N j) = _
      rw [reflectIdx_reflectIdx]
    rw [hsum]; simp_rw [fourierBasisPBC_reflectIdx]; split_ifs with hk
    · rw [show (∑ j : LatticeIdx N, -toSiteSeq p j * -fourierBasisPBC N k j) =
          (ofSiteSeq N s σ (toSiteSeq p)).coeff k by
        rw [ofSiteSeq_coeff]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, ofSiteSeq_toSiteSeq]
    · rw [show (∑ j : LatticeIdx N, -toSiteSeq p j * fourierBasisPBC N k j) =
          -(ofSiteSeq N s σ (toSiteSeq p)).coeff k by
        rw [ofSiteSeq_coeff, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring, ofSiteSeq_toSiteSeq]
  rw [isSkewSymmetric_iff_reflectPhase]; refine ⟨fun hz k hk ↦ ?_, fun hk ↦ ?_⟩
  · have h1 := congrArg (fun w : PhaseSpace N s σ ↦ w.1.coeff k) hz
    have h2 := congrArg (fun w : PhaseSpace N s σ ↦ w.2.coeff k) hz
    change (ofSiteSeq N s σ (fun j ↦ -toSiteSeq z.1 (reflectIdx N j))).coeff k = z.1.coeff k at h1
    change (ofSiteSeq N s σ (fun j ↦ -toSiteSeq z.2 (reflectIdx N j))).coeff k = z.2.coeff k at h2
    rw [hneg, ite_eq_right (by omega)] at h1 h2; exact ⟨by linarith, by linarith⟩
  · ext k <;>
      [change (ofSiteSeq N s σ (fun j ↦ -toSiteSeq z.1 (reflectIdx N j))).coeff k = z.1.coeff k;
       change (ofSiteSeq N s σ (fun j ↦ -toSiteSeq z.2 (reflectIdx N j))).coeff k = z.2.coeff k] <;>
    · rw [hneg]; split_ifs; · rfl
      · have h0 := hk k (by omega); linarith [h0.1, h0.2]
/-- Reflection equivariance of `X_H` for differentiable `reflectPhase`-invariant `H`. -/
theorem reflectPhase_hamiltonianVectorField {H : PhaseSpace N s σ → ℝ} (hDiff : Differentiable ℝ H)
    (hInv : ∀ w, H (reflectPhase N s σ w) = H w) (z : PhaseSpace N s σ) :
    reflectPhase N s σ ((phaseSymplecticForm N s σ).hamiltonianVectorField H z) =
      (phaseSymplecticForm N s σ).hamiltonianVectorField H (reflectPhase N s σ z) := by
  rw [(phaseSymplecticForm N s σ).eq_hamiltonianVectorField_iff]; intro v
  let RCLM : PhaseSpace N s σ →L[ℝ] PhaseSpace N s σ :=
    (reflectPhase N s σ).toLinearMap.toContinuousLinearMap
  have hcomp : HasFDerivAt (fun w ↦ H (RCLM w))
      ((fderiv ℝ H (RCLM (reflectPhase N s σ z))).comp RCLM) (reflectPhase N s σ z) :=
    (hDiff (RCLM (reflectPhase N s σ z))).hasFDerivAt.comp (reflectPhase N s σ z) RCLM.hasFDerivAt
  rw [show (fun w ↦ H (RCLM w)) = H from funext hInv] at hcomp
  have hfd : fderiv ℝ H (reflectPhase N s σ z) v = fderiv ℝ H z (reflectPhase N s σ v) := by
    simpa [RCLM] using congrArg (fun L : PhaseSpace N s σ →L[ℝ] ℝ ↦ L v) hcomp.fderiv
  calc phaseSymplecticForm N s σ
        (reflectPhase N s σ ((phaseSymplecticForm N s σ).hamiltonianVectorField H z)) v
      = phaseSymplecticForm N s σ
          (reflectPhase N s σ ((phaseSymplecticForm N s σ).hamiltonianVectorField H z))
          (reflectPhase N s σ (reflectPhase N s σ v)) := by rw [reflectPhase_reflectPhase]
    _ = phaseSymplecticForm N s σ ((phaseSymplecticForm N s σ).hamiltonianVectorField H z)
          (reflectPhase N s σ v) := (isSymplectomorphism_reflectPhase N s σ).apply _ _
    _ = fderiv ℝ H (reflectPhase N s σ z) v := by
        rw [(phaseSymplecticForm N s σ).apply_hamiltonianVectorField H z _, hfd]
/-- Any differentiable `reflectPhase`-invariant Hamiltonian preserves `IsSkewSymmetric`. -/
theorem isSkewSymmetric_hamiltonianVectorField_of_reflectPhase_eq {H : PhaseSpace N s σ → ℝ}
    (hDiff : Differentiable ℝ H) (hInv : ∀ w, H (reflectPhase N s σ w) = H w)
    {z : PhaseSpace N s σ} (hz : IsSkewSymmetric z) :
    IsSkewSymmetric ((phaseSymplecticForm N s σ).hamiltonianVectorField H z) := by
  rw [isSkewSymmetric_iff_reflectPhase] at hz ⊢
  rw [reflectPhase_hamiltonianVectorField hDiff hInv z, hz]

/-- `H₀₀` is invariant under `reflectPhase`. -/
@[simp] theorem hamH00_reflectPhase (z : PhaseSpace N s σ) :
    hamH00 (reflectPhase N s σ z) = hamH00 z := by
  simp only [hamH00, toSiteSeq_reflectPhase_fst, toSiteSeq_reflectPhase_snd, even_two.neg_pow]
  exact Equiv.sum_comp (reflectEquiv N) fun j ↦ (toSiteSeq z.1 j ^ 2 + toSiteSeq z.2 j ^ 2) / 2
/-- `H₀₁(a)` is invariant under `reflectPhase`. -/
@[simp] theorem hamH01_reflectPhase (a : ℝ) (z : PhaseSpace N s σ) :
    hamH01 a (reflectPhase N s σ z) = hamH01 a z := by
  simp only [hamH01, toSiteSeq_reflectPhase_snd, reflectIdx_shiftLeftIdx]; congr 1
  trans ∑ j : LatticeIdx N, (-toSiteSeq z.2 j - -toSiteSeq z.2 (shiftRightIdx N j)) ^ 2
  · exact Equiv.sum_comp (reflectEquiv N) fun j ↦
      (-toSiteSeq z.2 j - -toSiteSeq z.2 (shiftRightIdx N j)) ^ 2
  · rw [← Equiv.sum_comp (shiftRightEquiv N).symm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (-toSiteSeq z.2 (shiftLeftIdx N j) -
      -toSiteSeq z.2 (shiftRightIdx N (shiftLeftIdx N j))) ^ 2 = _
    rw [shiftRightIdx_shiftLeftIdx]; ring
/-- `H₀(a)` is invariant under `reflectPhase`. -/
@[simp] theorem hamH0_reflectPhase (a : ℝ) (z : PhaseSpace N s σ) :
    hamH0 a (reflectPhase N s σ z) = hamH0 a z := by simp [hamH0]
/-- `H₁^{PBC}(α)` is odd under `reflectPhase`. -/
@[simp] theorem hamH1PBC_reflectPhase (α : ℝ) (z : PhaseSpace N s σ) :
    hamH1PBC α (reflectPhase N s σ z) = -hamH1PBC α z := by
  simp only [hamH1PBC, toSiteSeq_reflectPhase_snd, ← mul_neg]; congr 1
  trans ∑ j : LatticeIdx N, (-toSiteSeq z.2 j) ^ 3
  · exact Equiv.sum_comp (reflectEquiv N) fun j ↦ (-toSiteSeq z.2 j) ^ 3
  · rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- `H₂(β)` is invariant under `reflectPhase`. -/
@[simp] theorem hamH2_reflectPhase (β : ℝ) (z : PhaseSpace N s σ) :
    hamH2 β (reflectPhase N s σ z) = hamH2 β z := by
  have h4 : ∀ x : ℝ, (-x) ^ 4 = x ^ 4 := fun _ ↦ by ring
  simp only [hamH2, toSiteSeq_reflectPhase_snd, h4]
  exact congrArg ((β / 4) * ·) (Equiv.sum_comp (reflectEquiv N) fun j ↦ toSiteSeq z.2 j ^ 4)
/-- Even-potential (`α = 0`) periodic Klein–Gordon Hamiltonian is invariant under `reflectPhase`. -/
@[simp] theorem hamTotalPBC_zero_reflectPhase (a β : ℝ) (z : PhaseSpace N s σ) :
    hamTotalPBC a 0 β (reflectPhase N s σ z) = hamTotalPBC a 0 β z := by simp [hamTotalPBC]
/-- Even-potential (`α = 0`) periodic Klein–Gordon vector field preserves `IsSkewSymmetric`. -/
theorem isSkewSymmetric_hamiltonianVectorField_hamTotalPBC_zero (a β : ℝ)
    {z : PhaseSpace N s σ} (hz : IsSkewSymmetric z) :
    IsSkewSymmetric ((phaseSymplecticForm N s σ).hamiltonianVectorField (hamTotalPBC a 0 β) z) :=
  isSkewSymmetric_hamiltonianVectorField_of_reflectPhase_eq
    ((contDiff_hamTotalPBC a 0 β).differentiable (by simp)) (hamTotalPBC_zero_reflectPhase a β) hz
/-- Transformation of `H₁(α)` under `reflectPhase` with Nyquist boundary term at `-(N + 1)`. -/
theorem hamH1_reflectPhase (α : ℝ) (z : PhaseSpace N s σ) :
    hamH1 α (reflectPhase N s σ z) =
      hamH1 α z + (2 * α / 3) * (toSiteSeq z.2 ⟨-(N : ℤ) - 1, by omega⟩) ^ 3 := by
  let jN : LatticeIdx N := ⟨-(N : ℤ) - 1, by omega⟩
  have hsum : (∑ j : LatticeIdx N, stepSeq j.1 * (-toSiteSeq z.2 (reflectIdx N j)) ^ 3) =
      ∑ j : LatticeIdx N, stepSeq (reflectIdx N j).1 * (-toSiteSeq z.2 j) ^ 3 := by
    rw [← Equiv.sum_comp (reflectEquiv N)]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change stepSeq (reflectIdx N j).1 * (-toSiteSeq z.2 (reflectIdx N (reflectIdx N j))) ^ 3 = _
    rw [reflectIdx_reflectIdx]
  have hdiff : (∑ j : LatticeIdx N, (stepSeq (reflectIdx N j).1 * (-toSiteSeq z.2 j) ^ 3 -
      stepSeq j.1 * toSiteSeq z.2 j ^ 3)) = 2 * toSiteSeq z.2 jN ^ 3 := by
    rw [Finset.sum_eq_single jN]
    · rw [reflectIdx_of_eq (j := jN) rfl, stepSeq_of_neg (by dsimp [jN]; omega)]; ring
    · intro j _ hjne
      rw [reflectIdx_of_ne (fun h ↦ hjne (by ext; exact h))]; simp only [stepSeq_neg]; ring
    · intro h; exact absurd (Finset.mem_univ jN) h
  rw [hamH1, hamH1]; simp only [toSiteSeq_reflectPhase_snd]; rw [hsum]
  rw [Finset.sum_sub_distrib] at hdiff; dsimp [jN] at hdiff; linear_combination (α / 3) * hdiff
/-- Transformation of `H(a, α, β)` under `reflectPhase`. -/
theorem hamTotal_reflectPhase (a α β : ℝ) (z : PhaseSpace N s σ) :
    hamTotal a α β (reflectPhase N s σ z) =
      hamTotal a α β z + (2 * α / 3) * (toSiteSeq z.2 ⟨-(N : ℤ) - 1, by omega⟩) ^ 3 := by
  simp only [hamTotal, hamH0_reflectPhase, hamH1_reflectPhase, hamH2_reflectPhase]; ring
/-- `H(a, α, β)` is invariant under `reflectPhase` on the skew-symmetric subspace. -/
theorem hamTotal_reflectPhase_of_isSkewSymmetric (a α β : ℝ)
    {z : PhaseSpace N s σ} (hz : IsSkewSymmetric z) :
    hamTotal a α β (reflectPhase N s σ z) = hamTotal a α β z := by
  rw [hamTotal_reflectPhase, hz.nyquist_snd_eq_zero]; ring
/-- Step-extended Klein–Gordon vector field `X_H` preserves `IsSkewSymmetric` for all `a, α, β`. -/
theorem isSkewSymmetric_hamiltonianVectorField_hamTotal (a α β : ℝ)
    {z : PhaseSpace N s σ} (hz : IsSkewSymmetric z) :
    IsSkewSymmetric ((phaseSymplecticForm N s σ).hamiltonianVectorField (hamTotal a α β) z) := by
  have hH0 := isSkewSymmetric_hamiltonianVectorField_of_reflectPhase_eq
    ((contDiff_hamH0 a).differentiable (by simp)) (hamH0_reflectPhase a) hz
  have hH2 := isSkewSymmetric_hamiltonianVectorField_of_reflectPhase_eq
    ((contDiff_hamH2 β).differentiable (by simp)) (hamH2_reflectPhase β) hz
  have hH1 : IsSkewSymmetric ((phaseSymplecticForm N s σ).hamiltonianVectorField (hamH1 α) z) := by
    rw [hamiltonianVectorField_hamH1]; intro j; refine ⟨?_, by simp⟩
    simp only [toSiteSeq_ofSiteSeq]; by_cases hj : j.1 = -(N : ℤ) - 1
    · rw [show j = ⟨-(N : ℤ) - 1, by omega⟩ by ext; exact hj, reflectIdx_of_eq rfl,
        hz.nyquist_snd_eq_zero]; ring
    · rw [reflectIdx_of_ne hj]; simp only [stepSeq_neg]
      rw [← reflectIdx_of_ne hj, (hz j).2]; ring
  rw [hamiltonianVectorField_hamTotal_eq_add]; intro j
  simp only [PhaseSpace.add_fst, PhaseSpace.add_snd, toSiteSeq_add]
  exact ⟨by linarith [(hH0 j).1, (hH1 j).1, (hH2 j).1],
    by linarith [(hH0 j).2, (hH1 j).2, (hH2 j).2]⟩
end ReflectionInvariance

/-- Dirichlet Fourier coefficient with respect to `fourierBasisDBC`. -/
noncomputable def dbcFourierCoeff (N : ℕ) (u : Fin N → ℝ) (k : Fin N) : ℝ :=
  ∑ j : Fin N, u j * fourierBasisDBC N k j
lemma dbcFourierCoeff_def (N : ℕ) (u : Fin N → ℝ) (k : Fin N) :
    dbcFourierCoeff N u k = ∑ j : Fin N, u j * fourierBasisDBC N k j := by rfl
@[simp] lemma dbcFourierCoeff_zero (N) (k) : dbcFourierCoeff N 0 k = 0 := by simp [dbcFourierCoeff]
@[simp] lemma dbcFourierCoeff_add (N : ℕ) (u v : Fin N → ℝ) (k : Fin N) :
    dbcFourierCoeff N (u + v) k = dbcFourierCoeff N u k + dbcFourierCoeff N v k := by
  simp [dbcFourierCoeff, add_mul, Finset.sum_add_distrib]
@[simp] lemma dbcFourierCoeff_smul (N : ℕ) (c : ℝ) (u : Fin N → ℝ) (k : Fin N) :
    dbcFourierCoeff N (c • u) k = c * dbcFourierCoeff N u k := by
  simp [dbcFourierCoeff, mul_assoc, ← Finset.mul_sum]
/-- Fourier inversion on `N` interior sites with respect to `fourierBasisDBC`. -/
theorem sum_dbcFourierCoeff_mul (N : ℕ) (u : Fin N → ℝ) (j : Fin N) :
    ∑ k : Fin N, dbcFourierCoeff N u k * fourierBasisDBC N k j = u j := by
  simp only [dbcFourierCoeff, Finset.sum_mul]; rw [Finset.sum_comm]
  have h' : ∀ m : Fin N, (∑ k : Fin N, u m * fourierBasisDBC N k m * fourierBasisDBC N k j) =
      u m * (if m = j then 1 else 0) := fun m ↦ by
    rw [show (∑ k : Fin N, u m * fourierBasisDBC N k m * fourierBasisDBC N k j) =
        u m * ∑ k : Fin N, fourierBasisDBC N k m * fourierBasisDBC N k j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      sum_fourierBasisDBC_transpose]
  simp [h']
/-- Phase space `(Fin N → ℝ) × (Fin N → ℝ)` for Dirichlet boundary conditions. -/
@[ext] structure DBCPhaseSpace (N : ℕ) (s σ : ℝ) where
  /-- Particle momenta `(p_1, ..., p_N)`. -/
  p : Fin N → ℝ
  /-- Particle displacements `(q_1, ..., q_N)`. -/
  q : Fin N → ℝ

namespace DBCPhaseSpace
section Ops
variable {N : ℕ} {s σ : ℝ}
instance : Zero (DBCPhaseSpace N s σ) := ⟨⟨0, 0⟩⟩
instance : Add (DBCPhaseSpace N s σ) := ⟨fun z w ↦ ⟨z.1 + w.1, z.2 + w.2⟩⟩
instance : Neg (DBCPhaseSpace N s σ) := ⟨fun z ↦ ⟨-z.1, -z.2⟩⟩
instance : Sub (DBCPhaseSpace N s σ) := ⟨fun z w ↦ ⟨z.1 - w.1, z.2 - w.2⟩⟩
instance : SMul ℝ (DBCPhaseSpace N s σ) := ⟨fun c z ↦ ⟨c • z.1, c • z.2⟩⟩
@[simp] lemma zero_fst : (0 : DBCPhaseSpace N s σ).1 = 0 := by rfl
@[simp] lemma zero_snd : (0 : DBCPhaseSpace N s σ).2 = 0 := by rfl
@[simp] lemma add_fst (z w : DBCPhaseSpace N s σ) : (z + w).1 = z.1 + w.1 := by rfl
@[simp] lemma add_snd (z w : DBCPhaseSpace N s σ) : (z + w).2 = z.2 + w.2 := by rfl
@[simp] lemma neg_fst (z : DBCPhaseSpace N s σ) : (-z).1 = -z.1 := by rfl
@[simp] lemma neg_snd (z : DBCPhaseSpace N s σ) : (-z).2 = -z.2 := by rfl
@[simp] lemma sub_fst (z w : DBCPhaseSpace N s σ) : (z - w).1 = z.1 - w.1 := by rfl
@[simp] lemma sub_snd (z w : DBCPhaseSpace N s σ) : (z - w).2 = z.2 - w.2 := by rfl
@[simp] lemma smul_fst (c : ℝ) (z : DBCPhaseSpace N s σ) : (c • z).1 = c • z.1 := by rfl
@[simp] lemma smul_snd (c : ℝ) (z : DBCPhaseSpace N s σ) : (c • z).2 = c • z.2 := by rfl
instance : AddCommGroup (DBCPhaseSpace N s σ) :=
  { add_assoc := fun _ _ _ ↦ by ext <;> simp [add_assoc]
    zero_add := fun _ ↦ by ext <;> simp, add_zero := fun _ ↦ by ext <;> simp
    nsmul := nsmulRec, zsmul := zsmulRec
    neg_add_cancel := fun _ ↦ by ext <;> simp, add_comm := fun _ _ ↦ by ext <;> simp [add_comm] }
instance : Module ℝ (DBCPhaseSpace N s σ) :=
  { one_smul := fun _ ↦ by ext <;> simp, mul_smul := fun _ _ _ ↦ by ext <;> simp [mul_assoc]
    smul_zero := fun _ ↦ by ext <;> simp, smul_add := fun _ _ _ ↦ by ext <;> simp [mul_add]
    add_smul := fun _ _ _ ↦ by ext <;> simp [add_mul], zero_smul := fun _ ↦ by ext <;> simp }
end Ops
/-- Linear equivalence onto `(Fin N → ℝ) × (Fin N → ℝ)`. -/
@[expose] def equivProd (N : ℕ) (s σ : ℝ) :
    DBCPhaseSpace N s σ ≃ₗ[ℝ] (Fin N → ℝ) × (Fin N → ℝ) :=
  { toFun := fun w ↦ (w.1, w.2), invFun := fun pq ↦ ⟨pq.1, pq.2⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
instance {N : ℕ} {s σ : ℝ} : FiniteDimensional ℝ (DBCPhaseSpace N s σ) :=
  (equivProd N s σ).symm.finiteDimensional
/-- Weighted Dirichlet inner product core. -/
@[instance_reducible] noncomputable def innerCore (N : ℕ) (s σ : ℝ) :
    InnerProductSpace.Core ℝ (DBCPhaseSpace N s σ) where
  inner z w := latticeSpacing N * ∑ k : Fin N, sobolevWeight (2 * s) (2 * σ) ((k.1 : ℤ) + 1) *
    (dbcFourierCoeff N z.1 k * dbcFourierCoeff N w.1 k +
      dbcFourierCoeff N z.2 k * dbcFourierCoeff N w.2 k)
  conj_inner_symm _ _ := by
    simp only [conj_trivial]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  re_inner_nonneg z := by
    rw [RCLike.re_to_real]
    exact mul_nonneg (latticeSpacing_pos N).le <| Finset.sum_nonneg fun k _ ↦
      mul_nonneg (sobolevWeight_pos (2 * s) (2 * σ) ((k.1 : ℤ) + 1)).le
        (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  add_left _ _ _ := by
    simp only [add_fst, add_snd, dbcFourierCoeff_add, ← mul_add, ← Finset.sum_add_distrib]
    exact congrArg (latticeSpacing N * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  smul_left _ _ _ := by
    simp only [smul_fst, smul_snd, dbcFourierCoeff_smul, conj_trivial, mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  definite z hz := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg
      (sobolevWeight_pos (2 * s) (2 * σ) ((k.1 : ℤ) + 1)).le
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))).mp
      ((mul_eq_zero.mp hz).resolve_left (latticeSpacing_ne_zero N))
    have hc : ∀ k : Fin N, dbcFourierCoeff N z.1 k = 0 ∧ dbcFourierCoeff N z.2 k = 0 := fun k ↦ by
      have h := (mul_eq_zero.mp (h0 k (Finset.mem_univ k))).resolve_left
        (sobolevWeight_pos (2 * s) (2 * σ) ((k.1 : ℤ) + 1)).ne'
      have hp0 := mul_self_nonneg (dbcFourierCoeff N z.1 k)
      have hq0 := mul_self_nonneg (dbcFourierCoeff N z.2 k)
      exact ⟨mul_self_eq_zero.mp (by linarith), mul_self_eq_zero.mp (by linarith)⟩
    ext j <;> [rw [← sum_dbcFourierCoeff_mul N z.1 j]; rw [← sum_dbcFourierCoeff_mul N z.2 j]] <;>
      simp [fun k ↦ (hc k).1, fun k ↦ (hc k).2]
noncomputable instance {N : ℕ} {s σ : ℝ} : NormedAddCommGroup (DBCPhaseSpace N s σ) :=
  (innerCore N s σ).toNormedAddCommGroup
noncomputable instance {N : ℕ} {s σ : ℝ} : InnerProductSpace ℝ (DBCPhaseSpace N s σ) :=
  InnerProductSpace.ofCore (innerCore N s σ).toCore
lemma norm_sq_eq {N : ℕ} {s σ : ℝ} (w : DBCPhaseSpace N s σ) :
    ‖w‖ ^ 2 = latticeSpacing N * ∑ k : Fin N, sobolevWeight (2 * s) (2 * σ) ((k.1 : ℤ) + 1) *
      (dbcFourierCoeff N w.1 k ^ 2 + dbcFourierCoeff N w.2 k ^ 2) := by
  rw [← real_inner_self_eq_norm_sq]; change latticeSpacing N * ∑ k : Fin N, _ = _
  exact congrArg (latticeSpacing N * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
end DBCPhaseSpace

private noncomputable def dbcSymplecticBilin (N : ℕ) (s σ : ℝ) :
    LinearMap.BilinForm ℝ (DBCPhaseSpace N s σ) :=
  LinearMap.mk₂ ℝ (fun z w ↦ ∑ j : Fin N, (z.2 j * w.1 j - z.1 j * w.2 j))
    (fun _ _ _ ↦ by simp only [DBCPhaseSpace.add_fst, DBCPhaseSpace.add_snd, Pi.add_apply,
      ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by simp only [DBCPhaseSpace.smul_fst, DBCPhaseSpace.smul_snd, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by simp only [DBCPhaseSpace.add_fst, DBCPhaseSpace.add_snd, Pi.add_apply,
      ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by simp only [DBCPhaseSpace.smul_fst, DBCPhaseSpace.smul_snd, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
/-- Canonical Darboux symplectic form on `DBCPhaseSpace N s σ`. -/
noncomputable def dbcSymplecticForm (N : ℕ) (s σ : ℝ) :
    TauCeti.SymplecticForm (DBCPhaseSpace N s σ) where
  toBilinForm := dbcSymplecticBilin N s σ
  isAlt _ := by simp [dbcSymplecticBilin, mul_comm]
  nondegenerate := by
    refine (LinearMap.IsAlt.isRefl (B := dbcSymplecticBilin N s σ)
      (fun _ ↦ by simp [dbcSymplecticBilin, mul_comm])).nondegenerate_iff_separatingLeft.mpr ?_
    have h0 : ∀ (u : Fin N → ℝ), (∑ i, u i * u i = 0) → ∀ j, u j = 0 := fun u hu j ↦
      mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_self_nonneg (u i)).mp hu j (Finset.mem_univ j))
    intro z hz; ext j
    · exact h0 z.1 (by simpa [dbcSymplecticBilin] using hz ⟨0, -z.1⟩) j
    · exact h0 z.2 (by simpa [dbcSymplecticBilin] using hz ⟨z.2, 0⟩) j
@[simp] lemma dbcSymplecticForm_apply (N : ℕ) (s σ : ℝ) (z w : DBCPhaseSpace N s σ) :
    dbcSymplecticForm N s σ z w = ∑ j : Fin N, (z.2 j * w.1 j - z.1 j * w.2 j) := by rfl
/-- Zero-padded DBC site extension with `q_0 = q_{N+1} = 0`. -/
def dbcSitePad {N : ℕ} (q : Fin N → ℝ) (j : ℕ) : ℝ :=
  if h : 1 ≤ j ∧ j ≤ N then q ⟨j - 1, by omega⟩ else 0
lemma dbcSitePad_def {N : ℕ} (q : Fin N → ℝ) (j : ℕ) :
    dbcSitePad q j = if h : 1 ≤ j ∧ j ≤ N then q ⟨j - 1, by omega⟩ else 0 := by rfl

section DBCHamiltonians
variable {N : ℕ} {s σ : ℝ}
/-- Quadratic DBC Hamiltonian `H₀^{DBC}`. -/
noncomputable def dbcHamH0 (a : ℝ) (w : DBCPhaseSpace N s σ) : ℝ :=
  ∑ j : Fin N, ((w.1 j) ^ 2 + (w.2 j) ^ 2) / 2 +
    (a / 2) * ∑ j : Fin (N + 1), (dbcSitePad w.2 (j.1 + 1) - dbcSitePad w.2 j.1) ^ 2
lemma dbcHamH0_def (a : ℝ) (w : DBCPhaseSpace N s σ) : dbcHamH0 a w =
    ∑ j : Fin N, ((w.1 j) ^ 2 + (w.2 j) ^ 2) / 2 +
      (a / 2) * ∑ j : Fin (N + 1), (dbcSitePad w.2 (j.1 + 1) - dbcSitePad w.2 j.1) ^ 2 := by rfl
@[simp] lemma dbcHamH0_zero_left (w : DBCPhaseSpace N s σ) :
    dbcHamH0 0 w = ∑ j : Fin N, ((w.1 j) ^ 2 + (w.2 j) ^ 2) / 2 := by simp [dbcHamH0]
@[simp] lemma dbcHamH0_zero_right (a) : dbcHamH0 a (0 : DBCPhaseSpace N s σ) = 0 := by
  simp [dbcHamH0, dbcSitePad]
/-- Cubic DBC Hamiltonian `H₁^{DBC}`. -/
noncomputable def dbcHamH1 (α : ℝ) (w : DBCPhaseSpace N s σ) : ℝ := (α / 3) * ∑ j, (w.2 j) ^ 3
lemma dbcHamH1_def (α : ℝ) (w : DBCPhaseSpace N s σ) :
    dbcHamH1 α w = (α / 3) * ∑ j : Fin N, (w.2 j) ^ 3 := by rfl
@[simp] lemma dbcHamH1_zero_left (w : DBCPhaseSpace N s σ) : dbcHamH1 0 w = 0 := by simp [dbcHamH1]
@[simp] lemma dbcHamH1_zero_right (α) : dbcHamH1 α (0 : DBCPhaseSpace N s σ) = 0 := by
  simp [dbcHamH1]
/-- Quartic DBC Hamiltonian `H₂^{DBC}`. -/
noncomputable def dbcHamH2 (β : ℝ) (w : DBCPhaseSpace N s σ) : ℝ := (β / 4) * ∑ j, (w.2 j) ^ 4
lemma dbcHamH2_def (β : ℝ) (w : DBCPhaseSpace N s σ) :
    dbcHamH2 β w = (β / 4) * ∑ j : Fin N, (w.2 j) ^ 4 := by rfl
@[simp] lemma dbcHamH2_zero_left (w : DBCPhaseSpace N s σ) : dbcHamH2 0 w = 0 := by simp [dbcHamH2]
@[simp] lemma dbcHamH2_zero_right (β) : dbcHamH2 β (0 : DBCPhaseSpace N s σ) = 0 := by
  simp [dbcHamH2]
/-- Total DBC Klein–Gordon Hamiltonian `H^{DBC} = H₀^{DBC} + H₁^{DBC} + H₂^{DBC}`. -/
noncomputable def dbcHamTotal (a α β : ℝ) (w : DBCPhaseSpace N s σ) : ℝ :=
  dbcHamH0 a w + dbcHamH1 α w + dbcHamH2 β w
lemma dbcHamTotal_def (a α β : ℝ) (w : DBCPhaseSpace N s σ) :
    dbcHamTotal a α β w = dbcHamH0 a w + dbcHamH1 α w + dbcHamH2 β w := by rfl
@[simp] lemma dbcHamTotal_zero (a α β) :
    dbcHamTotal a α β (0 : DBCPhaseSpace N s σ) = 0 := by simp [dbcHamTotal]
end DBCHamiltonians
/-- Odd zero-padded periodic site extension of an interior Dirichlet profile `u : Fin N → ℝ`. -/
def dbcExtendSite {N : ℕ} (u : Fin N → ℝ) (j : LatticeIdx N) : ℝ :=
  if h1 : 1 ≤ j.1 then u ⟨(j.1 - 1).toNat, by have := j.2; omega⟩
  else if h2 : -(N : ℤ) ≤ j.1 ∧ j.1 ≤ -1 then -u ⟨(-j.1 - 1).toNat, by omega⟩ else 0
lemma dbcExtendSite_def {N : ℕ} (u : Fin N → ℝ) (j : LatticeIdx N) : dbcExtendSite u j =
    if h1 : 1 ≤ j.1 then u ⟨(j.1 - 1).toNat, by have := j.2; omega⟩
    else if h2 : -(N : ℤ) ≤ j.1 ∧ j.1 ≤ -1 then -u ⟨(-j.1 - 1).toNat, by omega⟩ else 0 := by rfl
private lemma dbcExtendSite_pos_idx {N : ℕ} (u : Fin N → ℝ) (j : Fin N) :
    dbcExtendSite u ⟨(j.1 : ℤ) + 1, by omega⟩ = u j := by
  simp only [dbcExtendSite, show (1 : ℤ) ≤ (j.1 : ℤ) + 1 by omega, ↓reduceDIte]; congr 1; ext; simp
private lemma dbcExtendSite_neg_idx {N : ℕ} (u : Fin N → ℝ) (j : Fin N) :
    dbcExtendSite u ⟨-(j.1 : ℤ) - 1, by omega⟩ = -u j := by
  simp only [dbcExtendSite, show ¬ (1 : ℤ) ≤ -(j.1 : ℤ) - 1 by omega,
    show -(N : ℤ) ≤ -(j.1 : ℤ) - 1 ∧ -(j.1 : ℤ) - 1 ≤ -1 by omega, and_self, ↓reduceDIte]
  congr 2; ext; simp
private lemma dbcExtendSite_zero_idx {N : ℕ} (u : Fin N → ℝ) :
    dbcExtendSite u ⟨0, by omega⟩ = 0 := by simp [dbcExtendSite]
private lemma dbcExtendSite_nyquist_idx {N : ℕ} (u : Fin N → ℝ) :
    dbcExtendSite u ⟨-(N : ℤ) - 1, by omega⟩ = 0 := by
  have : (0 : ℤ) ≤ N := Nat.cast_nonneg N
  simp only [dbcExtendSite, show ¬ (1 : ℤ) ≤ -(N : ℤ) - 1 by omega,
    show ¬ (-(N : ℤ) ≤ -(N : ℤ) - 1 ∧ -(N : ℤ) - 1 ≤ -1) by omega, ↓reduceDIte]
/-- Odd reflection property of `dbcExtendSite`. -/
theorem dbcExtendSite_reflect {N : ℕ} (u : Fin N → ℝ) (j : LatticeIdx N) :
    dbcExtendSite u (reflectIdx N j) = -dbcExtendSite u j := by
  have hj := j.2; by_cases hN : j.1 = -(N : ℤ) - 1
  · rw [show j = ⟨-(N : ℤ) - 1, by omega⟩ by ext; exact hN, reflectIdx_of_eq rfl,
      dbcExtendSite_nyquist_idx]; ring
  · rw [reflectIdx_of_ne hN]; by_cases h1 : 1 ≤ j.1
    · simp only [dbcExtendSite, h1, show ¬ (1 : ℤ) ≤ -j.1 by omega,
        show -(N : ℤ) ≤ -j.1 ∧ -j.1 ≤ -1 by omega, and_self, ↓reduceDIte]; congr 2; ext; simp
    · by_cases h2 : -(N : ℤ) ≤ j.1 ∧ j.1 ≤ -1
      · simp only [dbcExtendSite, h1, h2, show (1 : ℤ) ≤ -j.1 by omega, and_self, ↓reduceDIte,
          neg_neg]
      · have hjz : j = ⟨0, by omega⟩ := by ext; simp; omega
        simp [hjz, dbcExtendSite]
/-- Linear skew-symmetric periodic extension `DBCPhaseSpace N s σ →ₗ[ℝ] PhaseSpace N s σ`. -/
noncomputable def dbcExtend (N : ℕ) (s σ : ℝ) :
    DBCPhaseSpace N s σ →ₗ[ℝ] PhaseSpace N s σ where
  toFun w := ⟨ofSiteSeq N s σ (dbcExtendSite w.1), ofSiteSeq N s σ (dbcExtendSite w.2)⟩
  map_add' _ _ := by
    ext k <;> simp only [PhaseSpace.add_fst, PhaseSpace.add_snd, WeightedSeq.add_coeff,
      ofSiteSeq_coeff, ← Finset.sum_add_distrib] <;>
    (refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [dbcExtendSite]; split_ifs <;> simp <;> ring)
  map_smul' _ _ := by
    ext k <;> simp only [PhaseSpace.smul_fst, PhaseSpace.smul_snd, WeightedSeq.smul_coeff,
      ofSiteSeq_coeff, Finset.mul_sum] <;>
    (refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [dbcExtendSite]; split_ifs <;> simp <;> ring)
@[simp] lemma toSiteSeq_dbcExtend_fst {N : ℕ} {s σ : ℝ} (w : DBCPhaseSpace N s σ)
    (j : LatticeIdx N) : toSiteSeq (dbcExtend N s σ w).1 j = dbcExtendSite w.1 j :=
  toSiteSeq_ofSiteSeq N s σ _ j
@[simp] lemma toSiteSeq_dbcExtend_snd {N : ℕ} {s σ : ℝ} (w : DBCPhaseSpace N s σ)
    (j : LatticeIdx N) : toSiteSeq (dbcExtend N s σ w).2 j = dbcExtendSite w.2 j :=
  toSiteSeq_ofSiteSeq N s σ _ j
/-- Every `dbcExtend` image lies in the skew-symmetric periodic subspace. -/
theorem isSkewSymmetric_dbcExtend {N : ℕ} {s σ : ℝ} (w : DBCPhaseSpace N s σ) :
    IsSkewSymmetric (dbcExtend N s σ w) := fun _ ↦
  ⟨by simp [dbcExtendSite_reflect], by simp [dbcExtendSite_reflect]⟩
/-- The range of `dbcExtend` is exactly the skew-symmetric periodic subspace. -/
theorem mem_range_dbcExtend_iff {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) :
    z ∈ LinearMap.range (dbcExtend N s σ) ↔ IsSkewSymmetric z := by
  refine ⟨by rintro ⟨w, rfl⟩; exact isSkewSymmetric_dbcExtend w, fun hz ↦ ?_⟩
  refine ⟨⟨fun j ↦ toSiteSeq z.1 ⟨(j.1 : ℤ) + 1, by omega⟩,
      fun j ↦ toSiteSeq z.2 ⟨(j.1 : ℤ) + 1, by omega⟩⟩, ?_⟩
  have heq : ∀ (p : WeightedSeq N s σ), (∀ j, toSiteSeq p (reflectIdx N j) = -toSiteSeq p j) →
      ofSiteSeq N s σ (dbcExtendSite fun j : Fin N ↦ toSiteSeq p ⟨(j.1 : ℤ) + 1, by omega⟩) = p :=
      fun p hp ↦ by
    conv_rhs => rw [← ofSiteSeq_toSiteSeq p]
    congr 1; ext j; have hj := j.2; dsimp [dbcExtendSite]; split_ifs with h1 h2
    · congr 1; ext; simp; omega
    · have hpj := hp ⟨-j.1, by omega⟩
      rw [show reflectIdx N ⟨-j.1, by omega⟩ = j by
        rw [reflectIdx_of_ne (by simp; omega)]; ext; simp] at hpj
      rw [show (⟨((-j.1 - 1).toNat : ℤ) + 1, by omega⟩ : LatticeIdx N) =
          ⟨-j.1, by omega⟩ by ext; simp; omega]; linarith
    · rcases (show j.1 = 0 ∨ j.1 = -(N : ℤ) - 1 by omega) with h0 | hN
      · have hpj := hp j
        rw [show reflectIdx N j = j by rw [reflectIdx_of_ne (by omega)]; ext; simp [h0]] at hpj
        linarith
      · have hpj := hp j; rw [reflectIdx_of_eq hN] at hpj; linarith
  ext k <;> [exact congrArg (fun p : WeightedSeq N s σ ↦ p.coeff k) (heq z.1 fun j ↦ (hz j).1);
    exact congrArg (fun p : WeightedSeq N s σ ↦ p.coeff k) (heq z.2 fun j ↦ (hz j).2)]

private def dbcLatticeSplit (N : ℕ) : (Fin N ⊕ Fin N ⊕ Unit ⊕ Unit) ≃ LatticeIdx N where
  toFun := Sum.elim (fun j ↦ ⟨(j.1 : ℤ) + 1, by omega⟩) (Sum.elim
    (fun j ↦ ⟨-(j.1 : ℤ) - 1, by omega⟩)
    (Sum.elim (fun _ ↦ ⟨0, by omega⟩) (fun _ ↦ ⟨-(N : ℤ) - 1, by omega⟩)))
  invFun j := if h1 : 1 ≤ j.1 then Sum.inl ⟨(j.1 - 1).toNat, by have := j.2; omega⟩
    else if h2 : -(N : ℤ) ≤ j.1 ∧ j.1 ≤ -1 then Sum.inr (Sum.inl ⟨(-j.1 - 1).toNat, by omega⟩)
    else if j.1 = 0 then Sum.inr (Sum.inr (Sum.inl ())) else Sum.inr (Sum.inr (Sum.inr ()))
  left_inv := by
    rintro (j | j | ⟨⟩ | ⟨⟩) <;> dsimp
    · simp only [show (1 : ℤ) ≤ (j.1 : ℤ) + 1 by omega, ↓reduceDIte]; congr 1; ext; simp
    · simp only [show ¬ (1 : ℤ) ≤ -(j.1 : ℤ) - 1 by omega,
        show -(N : ℤ) ≤ -(j.1 : ℤ) - 1 ∧ -(j.1 : ℤ) - 1 ≤ -1 by omega, and_self, ↓reduceDIte]
      congr 2; ext; simp
    · simp
    · have : (0 : ℤ) ≤ N := Nat.cast_nonneg N
      simp only [show ¬ (1 : ℤ) ≤ -(N : ℤ) - 1 by omega, show -(N : ℤ) - 1 ≠ 0 by omega,
        show ¬ (-(N : ℤ) ≤ -(N : ℤ) - 1 ∧ -(N : ℤ) - 1 ≤ -1) by omega, ↓reduceDIte, ite_false]
  right_inv j := by have := j.2; dsimp; split_ifs with h1 h2 h0 <;> ext <;> simp at * <;> omega
private lemma sum_latticeIdx_split {N : ℕ} (f : LatticeIdx N → ℝ) : ∑ j : LatticeIdx N, f j =
    (∑ j : Fin N, f ⟨(j.1 : ℤ) + 1, by omega⟩) + (∑ j : Fin N, f ⟨-(j.1 : ℤ) - 1, by omega⟩) +
      f ⟨0, by omega⟩ + f ⟨-(N : ℤ) - 1, by omega⟩ := by
  rw [← Equiv.sum_comp (dbcLatticeSplit N)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, dbcLatticeSplit, Equiv.coe_fn_mk,
    Sum.elim_inl, Sum.elim_inr]; ring
private lemma sum_dbcExtendSite_mul {N : ℕ} (u v : Fin N → ℝ) :
    ∑ j : LatticeIdx N, dbcExtendSite u j * dbcExtendSite v j = 2 * ∑ j : Fin N, u j * v j := by
  rw [sum_latticeIdx_split]
  simp only [dbcExtendSite_pos_idx, dbcExtendSite_neg_idx, dbcExtendSite_zero_idx,
    dbcExtendSite_nyquist_idx, zero_mul, add_zero, neg_mul_neg]; ring
private lemma coeff_ofSiteSeq_dbcExtendSite {N : ℕ} {s σ : ℝ} (u : Fin N → ℝ) (k : LatticeIdx N) :
    (ofSiteSeq N s σ (dbcExtendSite u)).coeff k =
      if hk : 1 ≤ k.1 then
        Real.sqrt 2 * dbcFourierCoeff N u ⟨(k.1 - 1).toNat, by have := k.2; omega⟩ else 0 := by
  split_ifs with hk
  · let k0 : Fin N := ⟨(k.1 - 1).toNat, by have := k.2; omega⟩
    have hk_eq : k = ⟨(k0.1 : ℤ) + 1, by omega⟩ := by ext; simp [k0]; omega
    have hbasis : ∀ j : Fin N, fourierBasisPBC N k ⟨(j.1 : ℤ) + 1, by omega⟩ =
        fourierBasisDBC N k0 j / Real.sqrt 2 := fun j ↦ by
      rw [fourierBasisPBC_sin_part N hk, fourierBasisDBC_def, hk_eq]
      have : Real.sqrt 2 ≠ 0 := by positivity
      dsimp [k0]; push_cast; field_simp
    have hneg : ∀ j : Fin N, dbcExtendSite u ⟨-(j.1 : ℤ) - 1, by omega⟩ *
        fourierBasisPBC N k ⟨-(j.1 : ℤ) - 1, by omega⟩ =
        u j * fourierBasisPBC N k ⟨(j.1 : ℤ) + 1, by omega⟩ := fun j ↦ by
      have href : reflectIdx N ⟨(j.1 : ℤ) + 1, by omega⟩ = ⟨-(j.1 : ℤ) - 1, by omega⟩ := by
        rw [reflectIdx_of_ne (by simp; omega)]; ext; simp; omega
      rw [← href, dbcExtendSite_reflect, fourierBasisPBC_reflectIdx, ite_eq_left hk,
        dbcExtendSite_pos_idx, neg_mul_neg]
    have hsq2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
      rw [div_eq_iff (by positivity : Real.sqrt 2 ≠ 0), Real.mul_self_sqrt (by norm_num)]
    rw [ofSiteSeq_coeff, sum_latticeIdx_split]
    simp only [dbcExtendSite_pos_idx, dbcExtendSite_zero_idx, dbcExtendSite_nyquist_idx, zero_mul,
      add_zero, hneg, ← two_mul]; simp_rw [hbasis, dbcFourierCoeff]
    rw [show 2 * ∑ j : Fin N, u j * (fourierBasisDBC N k0 j / Real.sqrt 2) =
        (2 / Real.sqrt 2) * ∑ j : Fin N, u j * fourierBasisDBC N k0 j by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsq2]
  · have hz : IsSkewSymmetric ⟨ofSiteSeq N s σ (dbcExtendSite u), 0⟩ := fun _ ↦
      ⟨by simp [dbcExtendSite_reflect], by simp⟩
    exact ((isSkewSymmetric_iff_coeff _).mp hz k (by omega)).1
/-- `dbcExtend` scales the Sobolev norm by `√2`. -/
theorem norm_dbcExtend (N : ℕ) (s σ : ℝ) (w : DBCPhaseSpace N s σ) :
    ‖dbcExtend N s σ w‖ = Real.sqrt 2 * ‖w‖ := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, hs2, PhaseSpace.norm_sq_eq,
    WeightedSeq.norm_sq_eq, WeightedSeq.norm_sq_eq, DBCPhaseSpace.norm_sq_eq]
  have hsum : ∀ u : Fin N → ℝ, (∑ k : LatticeIdx N, sobolevWeight (2 * s) (2 * σ) k.1 *
      (ofSiteSeq N s σ (dbcExtendSite u)).coeff k ^ 2) =
      2 * ∑ k : Fin N, sobolevWeight (2 * s) (2 * σ) ((k.1 : ℤ) + 1) *
        dbcFourierCoeff N u k ^ 2 := fun u ↦ by
    have ht1 : ∀ k : Fin N, sobolevWeight (2 * s) (2 * σ) ((k.1 : ℤ) + 1) *
        (ofSiteSeq N s σ (dbcExtendSite u)).coeff ⟨(k.1 : ℤ) + 1, by omega⟩ ^ 2 =
        2 * (sobolevWeight (2 * s) (2 * σ) ((k.1 : ℤ) + 1) * dbcFourierCoeff N u k ^ 2) :=
      fun k ↦ by
        rw [coeff_ofSiteSeq_dbcExtendSite]
        simp only [show (1 : ℤ) ≤ (k.1 : ℤ) + 1 by omega, ↓reduceDIte]
        rw [show (⟨((k.1 : ℤ) + 1 - 1).toNat, by omega⟩ : Fin N) = k by ext; simp, mul_pow, hs2]
        ring
    have hle : ∀ k : LatticeIdx N, k.1 ≤ 0 →
        sobolevWeight (2 * s) (2 * σ) k.1 * (ofSiteSeq N s σ (dbcExtendSite u)).coeff k ^ 2 = 0 :=
      fun k hk ↦ by
        rw [coeff_ofSiteSeq_dbcExtendSite]; simp only [show ¬ 1 ≤ k.1 by omega, ↓reduceDIte]; ring
    have h2 : (∑ k : Fin N, sobolevWeight (2 * s) (2 * σ)
        (⟨-(k.1 : ℤ) - 1, by omega⟩ : LatticeIdx N).1 *
        (ofSiteSeq N s σ (dbcExtendSite u)).coeff ⟨-(k.1 : ℤ) - 1, by omega⟩ ^ 2) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hle _ (by dsimp; omega)
    rw [sum_latticeIdx_split, Finset.sum_congr rfl fun k _ ↦ ht1 k, h2,
      hle ⟨0, by omega⟩ (by dsimp; omega), hle ⟨-(N : ℤ) - 1, by omega⟩ (by dsimp; omega),
      ← Finset.mul_sum]; ring
  dsimp [dbcExtend]; rw [hsum w.1, hsum w.2]; simp only [mul_add, Finset.sum_add_distrib]; ring
/-- `dbcExtend` scales the canonical symplectic form by `2`. -/
theorem phaseSymplecticForm_dbcExtend (N : ℕ) (s σ : ℝ) (w₁ w₂ : DBCPhaseSpace N s σ) :
    phaseSymplecticForm N s σ (dbcExtend N s σ w₁) (dbcExtend N s σ w₂) =
      2 * dbcSymplecticForm N s σ w₁ w₂ := by
  rw [phaseSymplecticForm_eq_sum_site, dbcSymplecticForm_apply, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  simp_rw [toSiteSeq_dbcExtend_fst, toSiteSeq_dbcExtend_snd, sum_dbcExtendSite_mul]; ring
private lemma dbcExtendSite_nat_eq_dbcSitePad {N : ℕ} (u : Fin N → ℝ) {k : ℕ} (hk : k ≤ N) :
    dbcExtendSite u ⟨(k : ℤ), by omega⟩ = dbcSitePad u k := by
  by_cases hk0 : k = 0; · subst hk0; simp [dbcExtendSite, dbcSitePad]
  · simp only [dbcExtendSite, dbcSitePad, show (1 : ℤ) ≤ (k : ℤ) by omega,
      show 1 ≤ k ∧ k ≤ N from ⟨by omega, hk⟩, and_self, ↓reduceDIte]; congr 1; ext; simp
private lemma sum_dbcExtendSite_diff_sq {N : ℕ} (u : Fin N → ℝ) :
    (∑ j : LatticeIdx N, (dbcExtendSite u j - dbcExtendSite u (shiftLeftIdx N j)) ^ 2) =
      2 * ∑ m : Fin (N + 1), (dbcSitePad u (m.1 + 1) - dbcSitePad u m.1) ^ 2 := by
  let iA : Fin (N + 1) → LatticeIdx N := fun m ↦ ⟨(m.1 : ℤ), by omega⟩
  let iB : Fin (N + 1) → LatticeIdx N := fun m ↦ ⟨-(m.1 : ℤ) - 1, by omega⟩
  let eHalf : (Fin (N + 1) ⊕ Fin (N + 1)) ≃ LatticeIdx N :=
    ⟨Sum.elim iA iB, fun j ↦ if 0 ≤ j.1 then Sum.inl ⟨j.1.toNat, by have := j.2; omega⟩
      else Sum.inr ⟨(-j.1 - 1).toNat, by have := j.2; omega⟩,
      by rintro (m | m); · simp [iA]
         · simp only [Sum.elim_inr, iB, LatticeIdx.val_mk, show ¬ (0 : ℤ) ≤ -(m.1 : ℤ) - 1 by omega,
             ↓reduceIte]; congr 1; ext; simp,
      fun j ↦ by have := j.2; dsimp [iA, iB]; split_ifs <;> ext <;> simp <;> omega⟩
  let f : LatticeIdx N → ℝ := fun j ↦ (dbcExtendSite u j - dbcExtendSite u (shiftLeftIdx N j)) ^ 2
  have hRA : ∀ m : Fin (N + 1), f (shiftRightIdx N (iA m)) =
      (dbcSitePad u (m.1 + 1) - dbcSitePad u m.1) ^ 2 := fun m ↦ by
    dsimp [f]; rw [shiftLeftIdx_shiftRightIdx, dbcExtendSite_nat_eq_dbcSitePad u (by omega)]
    congr 2; by_cases hmN : m.1 = N
    · rw [show shiftRightIdx N (iA m) = ⟨-(N : ℤ) - 1, by omega⟩ by ext; simp [iA, hmN],
        dbcExtendSite_nyquist_idx]; simp [dbcSitePad, hmN]
    · rw [show shiftRightIdx N (iA m) = ⟨((m.1 + 1 : ℕ) : ℤ), by omega⟩ by ext; simp [iA, hmN],
        dbcExtendSite_nat_eq_dbcSitePad u (by omega)]
  have hRB : ∀ m : Fin (N + 1), f (shiftRightIdx N (iB m)) = f (shiftRightIdx N (iA m)) :=
      fun m ↦ by
    have href1 : shiftRightIdx N (iB m) = reflectIdx N (iA m) := by
      ext; simp [iA, iB, show (iB m).1 ≠ N by dsimp [iB]; omega,
        show (iA m).1 ≠ -(N : ℤ) - 1 by dsimp [iA]; omega]
    dsimp [f]; rw [href1, ← reflectIdx_shiftRightIdx N (iA m), dbcExtendSite_reflect,
      dbcExtendSite_reflect, shiftLeftIdx_shiftRightIdx]; ring
  trans ∑ j : LatticeIdx N, f (shiftRightIdx N j)
  · exact (Equiv.sum_comp (shiftRightEquiv N) f).symm
  · rw [← Equiv.sum_comp eHalf fun j ↦ f (shiftRightIdx N j)]
    simp only [Fintype.sum_sum_type, eHalf, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hRB, hRA]
    ring

section DBCEquivariance
variable {N : ℕ} {s σ : ℝ}
/-- `dbcExtend` scales the quadratic Hamiltonian `H₀` by `2`. -/
theorem hamH0_dbcExtend (a : ℝ) (w : DBCPhaseSpace N s σ) :
    hamH0 a (dbcExtend N s σ w) = 2 * dbcHamH0 a w := by
  have hH00 : hamH00 (dbcExtend N s σ w) = 2 * ∑ j : Fin N, ((w.1 j) ^ 2 + (w.2 j) ^ 2) / 2 := by
    simp only [hamH00, toSiteSeq_dbcExtend_fst, toSiteSeq_dbcExtend_snd, ← Finset.sum_div,
      Finset.sum_add_distrib, sq]; rw [sum_dbcExtendSite_mul, sum_dbcExtendSite_mul]; ring
  have hH01 : hamH01 a (dbcExtend N s σ w) =
      2 * ((a / 2) * ∑ j : Fin (N + 1), (dbcSitePad w.2 (j.1 + 1) - dbcSitePad w.2 j.1) ^ 2) := by
    rw [hamH01]; simp_rw [toSiteSeq_dbcExtend_snd]; rw [sum_dbcExtendSite_diff_sq]; ring
  rw [hamH0, dbcHamH0, hH00, hH01]; ring
/-- `dbcExtend` scales the cubic Hamiltonian `H₁` by `2`. -/
theorem hamH1_dbcExtend (α : ℝ) (w : DBCPhaseSpace N s σ) :
    hamH1 α (dbcExtend N s σ w) = 2 * dbcHamH1 α w := by
  have hstep : ∀ j : LatticeIdx N, stepSeq j.1 * dbcExtendSite w.2 j ^ 3 =
      dbcExtendSite (fun i ↦ w.2 i ^ 3) j * dbcExtendSite (fun _ ↦ 1) j := fun j ↦ by
    rw [stepSeq_def]; dsimp [dbcExtendSite]; split_ifs <;> first | omega | ring
  rw [hamH1, dbcHamH1]; simp_rw [toSiteSeq_dbcExtend_snd, hstep, sum_dbcExtendSite_mul]
  simp only [mul_one]; ring
/-- `dbcExtend` scales the quartic Hamiltonian `H₂` by `2`. -/
theorem hamH2_dbcExtend (β : ℝ) (w : DBCPhaseSpace N s σ) :
    hamH2 β (dbcExtend N s σ w) = 2 * dbcHamH2 β w := by
  have hpow : ∀ j : LatticeIdx N, dbcExtendSite w.2 j ^ 4 =
      dbcExtendSite (fun i ↦ w.2 i ^ 2) j * dbcExtendSite (fun i ↦ w.2 i ^ 2) j := fun j ↦ by
    dsimp [dbcExtendSite]; split_ifs <;> ring
  rw [hamH2, dbcHamH2]; simp_rw [toSiteSeq_dbcExtend_snd, hpow, sum_dbcExtendSite_mul]
  rw [show ∑ j : Fin N, w.2 j ^ 2 * w.2 j ^ 2 = ∑ j : Fin N, w.2 j ^ 4 from
    Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
/-- `dbcExtend` scales the total Klein–Gordon Hamiltonian by `2`. -/
theorem hamTotal_dbcExtend (a α β : ℝ) (w : DBCPhaseSpace N s σ) :
    hamTotal a α β (dbcExtend N s σ w) = 2 * dbcHamTotal a α β w := by
  rw [hamTotal, dbcHamTotal, hamH0_dbcExtend, hamH1_dbcExtend, hamH2_dbcExtend]; ring
/-- `H^{DBC}(a, α, β)` is `ContDiff ℝ ⊤` on `DBCPhaseSpace N s σ`. -/
theorem contDiff_dbcHamTotal (a α β : ℝ) :
    ContDiff ℝ ⊤ (dbcHamTotal (N := N) (s := s) (σ := σ) a α β) := by
  rw [show dbcHamTotal (N := N) (s := s) (σ := σ) a α β =
      fun w ↦ (2 : ℝ)⁻¹ * hamTotal a α β ((dbcExtend N s σ).toContinuousLinearMap w) by
    ext w; simp [hamTotal_dbcExtend]]
  exact contDiff_const.mul
    ((contDiff_hamTotal a α β).comp (dbcExtend N s σ).toContinuousLinearMap.contDiff)
/-- Exact equivariance of the Klein–Gordon Hamiltonian vector field under `dbcExtend`. -/
theorem hamiltonianVectorField_hamTotal_dbcExtend (a α β : ℝ) (w : DBCPhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (hamTotal a α β) (dbcExtend N s σ w) =
      dbcExtend N s σ
        ((dbcSymplecticForm N s σ).hamiltonianVectorField (dbcHamTotal a α β) w) := by
  obtain ⟨u, hu⟩ := (mem_range_dbcExtend_iff _).mpr
    (isSkewSymmetric_hamiltonianVectorField_hamTotal a α β (isSkewSymmetric_dbcExtend w))
  rw [← hu]; congr 1; rw [(dbcSymplecticForm N s σ).eq_hamiltonianVectorField_iff]; intro v
  let ECLM : DBCPhaseSpace N s σ →L[ℝ] PhaseSpace N s σ :=
    (dbcExtend N s σ).toContinuousLinearMap
  have hcomp : HasFDerivAt (fun w' ↦ hamTotal a α β (ECLM w'))
      ((fderiv ℝ (hamTotal a α β) (ECLM w)).comp ECLM) w :=
    ((contDiff_hamTotal a α β).differentiable (by simp) (ECLM w)).hasFDerivAt.comp w
      ECLM.hasFDerivAt
  have h2 : HasFDerivAt (fun w' : DBCPhaseSpace N s σ ↦ 2 * dbcHamTotal a α β w')
      ((2 : ℝ) • fderiv ℝ (dbcHamTotal a α β) w) w :=
    (((contDiff_dbcHamTotal a α β).differentiable (by simp) w).hasFDerivAt).const_mul 2
  rw [show (fun w' ↦ hamTotal a α β (ECLM w')) =
      (fun w' : DBCPhaseSpace N s σ ↦ 2 * dbcHamTotal a α β w') from
    funext (hamTotal_dbcExtend a α β)] at hcomp
  have hfd : fderiv ℝ (hamTotal a α β) (dbcExtend N s σ w) (dbcExtend N s σ v) =
      2 * fderiv ℝ (dbcHamTotal a α β) w v := by
    simpa [ECLM] using congrArg (fun L : DBCPhaseSpace N s σ →L[ℝ] ℝ ↦ L v) (hcomp.unique h2)
  have := calc 2 * dbcSymplecticForm N s σ u v
      = phaseSymplecticForm N s σ (dbcExtend N s σ u) (dbcExtend N s σ v) :=
        (phaseSymplecticForm_dbcExtend N s σ u v).symm
    _ = fderiv ℝ (hamTotal a α β) (dbcExtend N s σ w) (dbcExtend N s σ v) := by
        rw [hu]; exact (phaseSymplecticForm N s σ).apply_hamiltonianVectorField _ _ _
    _ = 2 * fderiv ℝ (dbcHamTotal a α β) w v := hfd
  linarith
end DBCEquivariance
end DBCEmbedding

section ComplexCoordinates
private lemma csqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num)
private lemma inv_csqrt2_sq : 2 * ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 := by
  rw [inv_pow, csqrt2_sq]; norm_num
variable {N : ℕ} {s σ : ℝ}
/-- Complex normal-mode Fourier coefficient `ψ̂_k = (p̂_k + i q̂_k) / √2` from `(3.1)`. -/
noncomputable def psiCoeff (z : PhaseSpace N s σ) (k : LatticeIdx N) : ℂ :=
  ((z.1.coeff k : ℂ) + Complex.I * (z.2.coeff k : ℂ)) / Real.sqrt 2
lemma psiCoeff_def (z : PhaseSpace N s σ) (k : LatticeIdx N) :
    psiCoeff z k = ((z.1.coeff k : ℂ) + Complex.I * (z.2.coeff k : ℂ)) / Real.sqrt 2 := by rfl
@[simp] lemma psiCoeff_zero (k) : psiCoeff (0 : PhaseSpace N s σ) k = 0 := by simp [psiCoeff]
@[simp] lemma psiCoeff_add (z w : PhaseSpace N s σ) (k : LatticeIdx N) :
    psiCoeff (z + w) k = psiCoeff z k + psiCoeff w k := by
  simp only [psiCoeff, PhaseSpace.add_fst, PhaseSpace.add_snd, WeightedSeq.add_coeff,
    Complex.ofReal_add]; ring
@[simp] lemma psiCoeff_smul (c : ℝ) (z : PhaseSpace N s σ) (k : LatticeIdx N) :
    psiCoeff (c • z) k = (c : ℂ) * psiCoeff z k := by
  simp only [psiCoeff, PhaseSpace.smul_fst, PhaseSpace.smul_snd, WeightedSeq.smul_coeff,
    Complex.ofReal_mul]; ring
/-- Complex site variable `ψ_j = ∑_k ψ̂_k ê_k(j) = (p_j + i q_j) / √2` from `(3.1)`. -/
noncomputable def toPsiSite (z : PhaseSpace N s σ) (j : LatticeIdx N) : ℂ :=
  ∑ k : LatticeIdx N, psiCoeff z k * (fourierBasisPBC N k j : ℂ)
lemma toPsiSite_def (z : PhaseSpace N s σ) (j : LatticeIdx N) :
    toPsiSite z j = ∑ k : LatticeIdx N, psiCoeff z k * (fourierBasisPBC N k j : ℂ) := by rfl
@[simp] lemma toPsiSite_zero (j) : toPsiSite (0 : PhaseSpace N s σ) j = 0 := by simp [toPsiSite]
@[simp] lemma toPsiSite_add (z w : PhaseSpace N s σ) (j) :
    toPsiSite (z + w) j = toPsiSite z j + toPsiSite w j := by
  simp [toPsiSite, add_mul, Finset.sum_add_distrib]
@[simp] lemma toPsiSite_smul (c : ℝ) (z : PhaseSpace N s σ) (j) :
    toPsiSite (c • z) j = (c : ℂ) * toPsiSite z j := by
  simp [toPsiSite, mul_assoc, ← Finset.mul_sum]
/-- Complex site coordinate `ξ_j = (p_j + i q_j) / √2` from `(3.32)`. -/
noncomputable def toXiSite (z : PhaseSpace N s σ) (j : LatticeIdx N) : ℂ :=
  ((toSiteSeq z.1 j : ℂ) + Complex.I * (toSiteSeq z.2 j : ℂ)) / Real.sqrt 2
lemma toXiSite_def (z : PhaseSpace N s σ) (j : LatticeIdx N) : toXiSite z j =
    ((toSiteSeq z.1 j : ℂ) + Complex.I * (toSiteSeq z.2 j : ℂ)) / Real.sqrt 2 := by rfl
@[simp] lemma toXiSite_zero (j) : toXiSite (0 : PhaseSpace N s σ) j = 0 := by simp [toXiSite]
@[simp] lemma toXiSite_add (z w : PhaseSpace N s σ) (j : LatticeIdx N) :
    toXiSite (z + w) j = toXiSite z j + toXiSite w j := by
  simp only [toXiSite, PhaseSpace.add_fst, PhaseSpace.add_snd, toSiteSeq_add,
    Complex.ofReal_add]; ring
@[simp] lemma toXiSite_smul (c : ℝ) (z : PhaseSpace N s σ) (j : LatticeIdx N) :
    toXiSite (c • z) j = (c : ℂ) * toXiSite z j := by
  simp only [toXiSite, PhaseSpace.smul_fst, PhaseSpace.smul_snd, toSiteSeq_smul,
    Complex.ofReal_mul]; ring
/-- Complex conjugate-dual site coordinate `η_j = (p_j - i q_j) / (i √2)` from `(3.32)`. -/
noncomputable def toEtaSite (z : PhaseSpace N s σ) (j : LatticeIdx N) : ℂ :=
  ((toSiteSeq z.1 j : ℂ) - Complex.I * (toSiteSeq z.2 j : ℂ)) / (Complex.I * Real.sqrt 2)
lemma toEtaSite_def (z : PhaseSpace N s σ) (j : LatticeIdx N) : toEtaSite z j =
    ((toSiteSeq z.1 j : ℂ) - Complex.I * (toSiteSeq z.2 j : ℂ)) / (Complex.I * Real.sqrt 2) := by
  rfl
@[simp] lemma toEtaSite_zero (j) : toEtaSite (0 : PhaseSpace N s σ) j = 0 := by simp [toEtaSite]
@[simp] lemma toEtaSite_add (z w : PhaseSpace N s σ) (j : LatticeIdx N) :
    toEtaSite (z + w) j = toEtaSite z j + toEtaSite w j := by
  simp only [toEtaSite, PhaseSpace.add_fst, PhaseSpace.add_snd, toSiteSeq_add,
    Complex.ofReal_add]; ring
@[simp] lemma toEtaSite_smul (c : ℝ) (z : PhaseSpace N s σ) (j : LatticeIdx N) :
    toEtaSite (c • z) j = (c : ℂ) * toEtaSite z j := by
  simp only [toEtaSite, PhaseSpace.smul_fst, PhaseSpace.smul_snd, toSiteSeq_smul,
    Complex.ofReal_mul]; ring
/-- Equality between the Fourier-synthesized complex variable `ψ_j` and site variable `ξ_j`. -/
theorem toPsiSite_eq_toXiSite (z : PhaseSpace N s σ) (j : LatticeIdx N) :
    toPsiSite z j = toXiSite z j := by
  rw [toPsiSite, toXiSite]; simp_rw [psiCoeff, toSiteSeq_def]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, add_div, Finset.sum_div,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Reality relation `η_j = -i ξ̄_j` between the complex site coordinates `(ξ_j, η_j)`. -/
theorem toEtaSite_eq_neg_I_mul_star_toXiSite (z : PhaseSpace N s σ) (j : LatticeIdx N) :
    toEtaSite z j = -Complex.I * starRingEnd ℂ (toXiSite z j) := by
  simp only [toEtaSite, toXiSite, div_eq_mul_inv, mul_inv_rev, Complex.inv_I, map_add, map_mul,
    map_inv₀, Complex.conj_I, Complex.conj_ofReal]; ring
/-- Reconstruction of momentum `p_j = (ξ_j + i η_j) / √2` from `(3.32)`. -/
theorem toSiteSeq_fst_eq_xi_add_eta (z : PhaseSpace N s σ) (j : LatticeIdx N) :
    (toSiteSeq z.1 j : ℂ) = (toXiSite z j + Complex.I * toEtaSite z j) / Real.sqrt 2 := by
  simp only [toXiSite, toEtaSite, div_eq_mul_inv, mul_inv_rev, Complex.inv_I]
  linear_combination -(toSiteSeq z.1 j : ℂ) * inv_csqrt2_sq +
    ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 *
      ((toSiteSeq z.1 j : ℂ) - Complex.I * (toSiteSeq z.2 j : ℂ)) * Complex.I_sq
/-- Reconstruction of displacement `q_j = (ξ_j - i η_j) / (i √2)` from `(3.32)`. -/
theorem toSiteSeq_snd_eq_xi_sub_eta (z : PhaseSpace N s σ) (j : LatticeIdx N) :
    (toSiteSeq z.2 j : ℂ) =
      (toXiSite z j - Complex.I * toEtaSite z j) / (Complex.I * Real.sqrt 2) := by
  simp only [toXiSite, toEtaSite, div_eq_mul_inv, mul_inv_rev, Complex.inv_I]
  linear_combination -(toSiteSeq z.2 j : ℂ) * inv_csqrt2_sq +
    ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 *
      (Complex.I * (toSiteSeq z.1 j : ℂ) - (Complex.I ^ 2 - 2) * (toSiteSeq z.2 j : ℂ)) *
        Complex.I_sq
/-- Identity `(3.33)`: `H₀₀(z) = i ∑_j ξ_j η_j`. -/
theorem hamH00_eq_I_mul_sum_xi_eta (z : PhaseSpace N s σ) :
    (hamH00 z : ℂ) = Complex.I * ∑ j : LatticeIdx N, toXiSite z j * toEtaSite z j := by
  simp only [hamH00, Complex.ofReal_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast; simp only [toXiSite, toEtaSite, div_eq_mul_inv, mul_inv_rev, Complex.inv_I]
  linear_combination -(((toSiteSeq z.1 j : ℂ) ^ 2 + (toSiteSeq z.2 j : ℂ) ^ 2) / 2) *
      inv_csqrt2_sq + ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 *
      ((toSiteSeq z.1 j : ℂ) ^ 2 - (Complex.I ^ 2 - 1) * (toSiteSeq z.2 j : ℂ) ^ 2) * Complex.I_sq
/-- Identity `(3.34)` (repaired `+` sign): `H₀₁(z)` in `(ξ, η)` and `discreteLaplacian`. -/
theorem hamH01_eq_xi_eta_laplacian (a : ℝ) (z : PhaseSpace N s σ) :
    (hamH01 a z : ℂ) = ((a : ℂ) / 2) * ∑ j : LatticeIdx N,
      ((toXiSite z j - Complex.I * toEtaSite z j) / (Complex.I * Real.sqrt 2)) *
        (discreteLaplacian N (fun k ↦
          ((toXiSite z k - Complex.I * toEtaSite z k) / (Complex.I * Real.sqrt 2)).re) j : ℂ) := by
  have hq : toSiteSeq z.2 = fun k ↦
      ((toXiSite z k - Complex.I * toEtaSite z k) / (Complex.I * Real.sqrt 2)).re := by
    ext k; rw [← toSiteSeq_snd_eq_xi_sub_eta, Complex.ofReal_re]
  rw [hamH01_eq_sum_laplacian, ← hq]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sum,
    toSiteSeq_snd_eq_xi_sub_eta]
/-- Identity `(3.37)`: `H₁(z) = (α / 3) ∑_j s_j ((ξ_j - i η_j) / (i √2))³`. -/
theorem hamH1_eq_sum_xi_eta (α : ℝ) (z : PhaseSpace N s σ) :
    (hamH1 α z : ℂ) = ((α : ℂ) / 3) * ∑ j : LatticeIdx N, (stepSeq j.1 : ℂ) *
      ((toXiSite z j - Complex.I * toEtaSite z j) / (Complex.I * Real.sqrt 2)) ^ 3 := by
  simp only [hamH1, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_sum, Complex.ofReal_pow, toSiteSeq_snd_eq_xi_sub_eta]
/-- Quartic expansion of `H₂(z)` in complex coordinates `(ξ, η)`. -/
theorem hamH2_eq_sum_xi_eta (β : ℝ) (z : PhaseSpace N s σ) :
    (hamH2 β z : ℂ) = ((β : ℂ) / 16) * ∑ j : LatticeIdx N,
      (toXiSite z j ^ 4 - 4 * Complex.I * toXiSite z j ^ 3 * toEtaSite z j -
        6 * toXiSite z j ^ 2 * toEtaSite z j ^ 2 +
        4 * Complex.I * toXiSite z j * toEtaSite z j ^ 3 + toEtaSite z j ^ 4) := by
  have hinv4 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 4 = (4 : ℂ)⁻¹ := by
    rw [inv_pow, show (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 by ring, csqrt2_sq]
    norm_num
  have hpowI : (-Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (-Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num
  simp only [hamH2, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_sum, Complex.ofReal_pow, toSiteSeq_snd_eq_xi_sub_eta]
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : (toXiSite z j - Complex.I * toEtaSite z j) ^ 4 =
      toXiSite z j ^ 4 - 4 * Complex.I * toXiSite z j ^ 3 * toEtaSite z j -
        6 * toXiSite z j ^ 2 * toEtaSite z j ^ 2 +
        4 * Complex.I * toXiSite z j * toEtaSite z j ^ 3 + toEtaSite z j ^ 4 := by
    linear_combination (6 * toXiSite z j ^ 2 * toEtaSite z j ^ 2 -
      4 * Complex.I * toXiSite z j * toEtaSite z j ^ 3 +
      (Complex.I ^ 2 - 1) * toEtaSite z j ^ 4) * Complex.I_sq
  simp only [div_eq_mul_inv, mul_inv_rev, Complex.inv_I, mul_pow]; rw [hpowI, hinv4, hexp]; ring
end ComplexCoordinates

end Papers.arxiv_0802_2211
