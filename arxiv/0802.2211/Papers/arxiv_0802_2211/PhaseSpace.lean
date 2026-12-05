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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_0802_2211.LatticeFourier
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.SymplecticTransport

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Sequence Spaces, Phase Space, and Canonical Symplectic Structure

This module formalizes the weighted Sobolev/analytic sequence spaces `ℓ²_{s,σ}`, the phase space
`P_{s,σ} = ℓ²_{s,σ} × ℓ²_{s,σ}`, the discrete Fourier synthesis/analysis transforms, the canonical
Darboux symplectic form, and the rescaled Fourier symplectomorphism for the 1D Klein–Gordon
oscillator chain of Bambusi, Carati, and Penati, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0802.2211».modeBracket`, `sobolevWeight`: Sobolev/analytic Fourier weights
  `[k]^s e^{σ |k|}` with `[k] = max 1 |k|`.
* `Papers.«arxiv-0802.2211».WeightedSeq`, `PhaseSpace`: weighted Hilbert sequence space `ℓ²_{s,σ}`
  and product Hilbert phase space `P_{s,σ} = ℓ²_{s,σ} × ℓ²_{s,σ}`.
* `Papers.«arxiv-0802.2211».toSiteSeq`, `ofSiteSeq`, `sum_toSiteSeq_mul`,
  `discreteLaplacian_toSiteSeq`: discrete Fourier transforms, Parseval identity, and Laplacian
  diagonalization.
* `Papers.«arxiv-0802.2211».fromRescaledFourier`, `toRescaledFourier`, `phaseSymplecticForm`,
  `isSymplectomorphism_toRescaledFourier`: canonical symplectic structure and rescaled Fourier
  symplectomorphism.

## Source correspondence

* Rescaled Fourier variables `(2.9)` from Section 2.1.
* Weighted sequence spaces `ℓ²_{s,σ}` and phase space `P_{s,σ}` from Definition 2.1 / `(2.12)`.
* Spectral representation of `Δ₁` in Fourier coordinates from Remark 3.7.

## Implementation notes

* The discrete Laplacian `(3.9)` acts on `toSiteSeq p` as a multiplier by
  `4 sin²(k π / (2 N + 2))`. See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_0802_2211

open scoped RealInnerProductSpace

section WeightedPhaseSpace

/-- Mode bracket `[k] = max 1 |k|`. -/
def modeBracket (k : ℤ) : ℝ :=
  max 1 |(k : ℝ)|

lemma modeBracket_def (k : ℤ) : modeBracket k = max 1 |(k : ℝ)| := by
  rfl

@[simp]
lemma modeBracket_zero : modeBracket 0 = 1 := by
  simp [modeBracket]

lemma one_le_modeBracket (k : ℤ) : 1 ≤ modeBracket k :=
  le_max_left 1 _

lemma modeBracket_pos (k : ℤ) : 0 < modeBracket k :=
  lt_of_lt_of_le zero_lt_one (one_le_modeBracket k)

@[simp]
lemma modeBracket_neg (k : ℤ) : modeBracket (-k) = modeBracket k := by
  simp [modeBracket, abs_neg]

/-- Sobolev/analytic mode weight `[k]^s e^{σ |k|}`. -/
noncomputable def sobolevWeight (s σ : ℝ) (k : ℤ) : ℝ :=
  modeBracket k ^ s * Real.exp (σ * |(k : ℝ)|)

lemma sobolevWeight_def (s σ : ℝ) (k : ℤ) :
    sobolevWeight s σ k = modeBracket k ^ s * Real.exp (σ * |(k : ℝ)|) := by
  rfl

@[simp]
lemma sobolevWeight_zero (k : ℤ) : sobolevWeight 0 0 k = 1 := by
  simp [sobolevWeight]

lemma sobolevWeight_pos (s σ : ℝ) (k : ℤ) : 0 < sobolevWeight s σ k := by
  unfold sobolevWeight
  exact mul_pos (Real.rpow_pos_of_pos (modeBracket_pos k) s) (Real.exp_pos _)

@[simp]
lemma sobolevWeight_neg (s σ : ℝ) (k : ℤ) : sobolevWeight s σ (-k) = sobolevWeight s σ k := by
  simp [sobolevWeight, modeBracket_neg, abs_neg]

lemma sobolevWeight_add (s₁ s₂ σ₁ σ₂ : ℝ) (k : ℤ) :
    sobolevWeight (s₁ + s₂) (σ₁ + σ₂) k =
      sobolevWeight s₁ σ₁ k * sobolevWeight s₂ σ₂ k := by
  simp only [sobolevWeight, Real.rpow_add (modeBracket_pos k), add_mul, Real.exp_add]
  ring

/-- Weighted Fourier sequence space `ℓ²_{s,σ}` on `2 N + 2` modes. -/
@[ext]
structure WeightedSeq (N : ℕ) (s σ : ℝ) where
  /-- Fourier mode coefficients. -/
  coeff : LatticeIdx N → ℝ

namespace WeightedSeq

variable {N : ℕ} {s σ : ℝ}

instance : Zero (WeightedSeq N s σ) := ⟨⟨0⟩⟩
instance : Add (WeightedSeq N s σ) := ⟨fun p q ↦ ⟨p.coeff + q.coeff⟩⟩
instance : Neg (WeightedSeq N s σ) := ⟨fun p ↦ ⟨-p.coeff⟩⟩
instance : Sub (WeightedSeq N s σ) := ⟨fun p q ↦ ⟨p.coeff - q.coeff⟩⟩
instance : SMul ℝ (WeightedSeq N s σ) := ⟨fun c p ↦ ⟨c • p.coeff⟩⟩

@[simp] lemma zero_coeff (k : LatticeIdx N) : (0 : WeightedSeq N s σ).coeff k = 0 := rfl
@[simp] lemma add_coeff (p q : WeightedSeq N s σ) (k : LatticeIdx N) :
    (p + q).coeff k = p.coeff k + q.coeff k := rfl
@[simp] lemma neg_coeff (p : WeightedSeq N s σ) (k : LatticeIdx N) :
    (-p).coeff k = -p.coeff k := rfl
@[simp] lemma sub_coeff (p q : WeightedSeq N s σ) (k : LatticeIdx N) :
    (p - q).coeff k = p.coeff k - q.coeff k := rfl
@[simp] lemma smul_coeff (c : ℝ) (p : WeightedSeq N s σ) (k : LatticeIdx N) :
    (c • p).coeff k = c * p.coeff k := rfl

instance : AddCommGroup (WeightedSeq N s σ) where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext; simp
  add_comm _ _ := by ext; simp [add_comm]

instance : Module ℝ (WeightedSeq N s σ) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [mul_add]
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp

/-- Linear equivalence between `WeightedSeq N s σ` and `LatticeIdx N → ℝ`. -/
@[expose] def equivFun (N : ℕ) (s σ : ℝ) : WeightedSeq N s σ ≃ₗ[ℝ] (LatticeIdx N → ℝ) where
  toFun := WeightedSeq.coeff
  invFun := WeightedSeq.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional ℝ (WeightedSeq N s σ) :=
  (equivFun N s σ).symm.finiteDimensional

/-- Weighted `ℓ²_{s,σ}` inner product core. -/
@[expose, instance_reducible]
noncomputable def innerCore (N : ℕ) (s σ : ℝ) :
    InnerProductSpace.Core ℝ (WeightedSeq N s σ) where
  inner p q :=
    latticeSpacing N *
      ∑ k : LatticeIdx N, sobolevWeight (2 * s) (2 * σ) k.1 * (p.coeff k * q.coeff k)
  conj_inner_symm p q := by
    simp only [conj_trivial]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  re_inner_nonneg p := by
    rw [RCLike.re_to_real]
    exact mul_nonneg (latticeSpacing_pos N).le <| Finset.sum_nonneg fun k _ ↦
      mul_nonneg (sobolevWeight_pos (2 * s) (2 * σ) k.1).le (mul_self_nonneg _)
  add_left p₁ p₂ q := by
    simp only [add_coeff]
    rw [← mul_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  smul_left p q r := by
    simp only [smul_coeff, conj_trivial]
    calc latticeSpacing N * ∑ k : LatticeIdx N,
          sobolevWeight (2 * s) (2 * σ) k.1 * (r * p.coeff k * q.coeff k)
        = latticeSpacing N * ∑ k : LatticeIdx N,
            r * (sobolevWeight (2 * s) (2 * σ) k.1 * (p.coeff k * q.coeff k)) := by
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = r * (latticeSpacing N * ∑ k : LatticeIdx N,
            sobolevWeight (2 * s) (2 * σ) k.1 * (p.coeff k * q.coeff k)) := by
          rw [← Finset.mul_sum]; ring
  definite p hp := by
    rw [mul_eq_zero] at hp
    have hsum : ∑ k : LatticeIdx N,
        sobolevWeight (2 * s) (2 * σ) k.1 * (p.coeff k * p.coeff k) = 0 :=
      hp.resolve_left (latticeSpacing_ne_zero N)
    have hterm : ∀ k ∈ Finset.univ,
        sobolevWeight (2 * s) (2 * σ) k.1 * (p.coeff k * p.coeff k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (sobolevWeight_pos (2 * s) (2 * σ) k.1).le (mul_self_nonneg _)).mp hsum
    ext k
    have hk := hterm k (Finset.mem_univ k)
    rw [mul_eq_zero] at hk
    exact mul_self_eq_zero.mp (hk.resolve_left (sobolevWeight_pos (2 * s) (2 * σ) k.1).ne')

noncomputable instance : NormedAddCommGroup (WeightedSeq N s σ) :=
  (innerCore N s σ).toNormedAddCommGroup

noncomputable instance : InnerProductSpace ℝ (WeightedSeq N s σ) :=
  InnerProductSpace.ofCore (innerCore N s σ).toCore

lemma inner_eq (p q : WeightedSeq N s σ) :
    ⟪p, q⟫ = latticeSpacing N *
      ∑ k : LatticeIdx N, sobolevWeight (2 * s) (2 * σ) k.1 * (p.coeff k * q.coeff k) :=
  rfl

lemma norm_sq_eq (p : WeightedSeq N s σ) :
    ‖p‖ ^ 2 = latticeSpacing N *
      ∑ k : LatticeIdx N, sobolevWeight (2 * s) (2 * σ) k.1 * (p.coeff k) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

end WeightedSeq

/-- Phase space `P_{s,σ} = ℓ²_{s,σ} × ℓ²_{s,σ}` with the Hilbert product norm. -/
@[ext]
structure PhaseSpace (N : ℕ) (s σ : ℝ) where
  /-- Momentum component `p`. -/
  p : WeightedSeq N s σ
  /-- Position component `q`. -/
  q : WeightedSeq N s σ

namespace PhaseSpace

variable {N : ℕ} {s σ : ℝ}

instance : Zero (PhaseSpace N s σ) := ⟨⟨0, 0⟩⟩
instance : Add (PhaseSpace N s σ) := ⟨fun z w ↦ ⟨z.1 + w.1, z.2 + w.2⟩⟩
instance : Neg (PhaseSpace N s σ) := ⟨fun z ↦ ⟨-z.1, -z.2⟩⟩
instance : Sub (PhaseSpace N s σ) := ⟨fun z w ↦ ⟨z.1 - w.1, z.2 - w.2⟩⟩
instance : SMul ℝ (PhaseSpace N s σ) := ⟨fun c z ↦ ⟨c • z.1, c • z.2⟩⟩

@[simp] lemma zero_fst : (0 : PhaseSpace N s σ).1 = 0 := rfl
@[simp] lemma zero_snd : (0 : PhaseSpace N s σ).2 = 0 := rfl
@[simp] lemma add_fst (z w : PhaseSpace N s σ) : (z + w).1 = z.1 + w.1 := rfl
@[simp] lemma add_snd (z w : PhaseSpace N s σ) : (z + w).2 = z.2 + w.2 := rfl
@[simp] lemma neg_fst (z : PhaseSpace N s σ) : (-z).1 = -z.1 := rfl
@[simp] lemma neg_snd (z : PhaseSpace N s σ) : (-z).2 = -z.2 := rfl
@[simp] lemma sub_fst (z w : PhaseSpace N s σ) : (z - w).1 = z.1 - w.1 := rfl
@[simp] lemma sub_snd (z w : PhaseSpace N s σ) : (z - w).2 = z.2 - w.2 := rfl
@[simp] lemma smul_fst (c : ℝ) (z : PhaseSpace N s σ) : (c • z).1 = c • z.1 := rfl
@[simp] lemma smul_snd (c : ℝ) (z : PhaseSpace N s σ) : (c • z).2 = c • z.2 := rfl

instance : AddCommGroup (PhaseSpace N s σ) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]

instance : Module ℝ (PhaseSpace N s σ) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [smul_add]
  add_smul _ _ _ := by ext <;> simp [add_smul]
  zero_smul _ := by ext <;> simp

/-- Linear equivalence `PhaseSpace N s σ ≃ₗ[ℝ] WeightedSeq N s σ × WeightedSeq N s σ`. -/
@[expose] def equivProd (N : ℕ) (s σ : ℝ) :
    PhaseSpace N s σ ≃ₗ[ℝ] WeightedSeq N s σ × WeightedSeq N s σ where
  toFun z := (z.1, z.2)
  invFun pq := ⟨pq.1, pq.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional ℝ (PhaseSpace N s σ) :=
  (equivProd N s σ).symm.finiteDimensional

/-- Product Hilbert inner product core on `PhaseSpace N s σ`. -/
@[expose, instance_reducible]
noncomputable def innerCore (N : ℕ) (s σ : ℝ) :
    InnerProductSpace.Core ℝ (PhaseSpace N s σ) where
  inner z w := ⟪z.1, w.1⟫ + ⟪z.2, w.2⟫
  conj_inner_symm z w := by simp only [conj_trivial, real_inner_comm]
  re_inner_nonneg z := by
    rw [RCLike.re_to_real]
    exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  add_left z₁ z₂ w := by simp only [add_fst, add_snd, inner_add_left]; ring
  smul_left z w r := by simp only [smul_fst, smul_snd, real_inner_smul_left, conj_trivial]; ring
  definite z hz := by
    have h1 : 0 ≤ ⟪z.1, z.1⟫ := real_inner_self_nonneg
    have h2 : 0 ≤ ⟪z.2, z.2⟫ := real_inner_self_nonneg
    exact PhaseSpace.ext ((inner_self_eq_zero (𝕜 := ℝ)).mp (by linarith))
      ((inner_self_eq_zero (𝕜 := ℝ)).mp (by linarith))

noncomputable instance : NormedAddCommGroup (PhaseSpace N s σ) :=
  (innerCore N s σ).toNormedAddCommGroup

noncomputable instance : InnerProductSpace ℝ (PhaseSpace N s σ) :=
  InnerProductSpace.ofCore (innerCore N s σ).toCore

lemma inner_eq (z w : PhaseSpace N s σ) :
    ⟪z, w⟫ = ⟪z.1, w.1⟫ + ⟪z.2, w.2⟫ :=
  rfl

lemma norm_sq_eq (z : PhaseSpace N s σ) :
    ‖z‖ ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Linear isometry equivalence onto `WithLp 2 (WeightedSeq N s σ × WeightedSeq N s σ)`. -/
noncomputable def prodL2Equiv (N : ℕ) (s σ : ℝ) :
    PhaseSpace N s σ ≃ₗᵢ[ℝ] WithLp 2 (WeightedSeq N s σ × WeightedSeq N s σ) where
  toFun z := WithLp.toLp 2 (z.1, z.2)
  invFun w := ⟨w.fst, w.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2, norm_sq_eq]
    rfl

end PhaseSpace

/-- Discrete Fourier synthesis map sending mode coefficients to lattice site coordinates. -/
@[expose] noncomputable def toSiteSeq {N : ℕ} {s σ : ℝ} (p : WeightedSeq N s σ) (j : LatticeIdx N) :
    ℝ :=
  ∑ k : LatticeIdx N, p.coeff k * fourierBasisPBC N k j

lemma toSiteSeq_def {N : ℕ} {s σ : ℝ} (p : WeightedSeq N s σ) (j : LatticeIdx N) :
    toSiteSeq p j = ∑ k : LatticeIdx N, p.coeff k * fourierBasisPBC N k j :=
  rfl

/-- Discrete Fourier analysis map sending lattice site values to mode coefficients. -/
@[expose] noncomputable def ofSiteSeq (N : ℕ) (s σ : ℝ) (f : LatticeIdx N → ℝ) :
    WeightedSeq N s σ :=
  ⟨fun k ↦ ∑ j : LatticeIdx N, f j * fourierBasisPBC N k j⟩

lemma ofSiteSeq_coeff (N : ℕ) (s σ : ℝ) (f : LatticeIdx N → ℝ) (k : LatticeIdx N) :
    (ofSiteSeq N s σ f).coeff k = ∑ j : LatticeIdx N, f j * fourierBasisPBC N k j :=
  rfl

@[simp]
lemma toSiteSeq_zero (N : ℕ) (s σ : ℝ) (j : LatticeIdx N) :
    toSiteSeq (0 : WeightedSeq N s σ) j = 0 := by
  simp [toSiteSeq]

@[simp]
lemma toSiteSeq_add {N : ℕ} {s σ : ℝ} (p q : WeightedSeq N s σ) (j : LatticeIdx N) :
    toSiteSeq (p + q) j = toSiteSeq p j + toSiteSeq q j := by
  simp [toSiteSeq, add_mul, Finset.sum_add_distrib]

@[simp]
lemma toSiteSeq_neg {N : ℕ} {s σ : ℝ} (p : WeightedSeq N s σ) (j : LatticeIdx N) :
    toSiteSeq (-p) j = -toSiteSeq p j := by
  simp [toSiteSeq, Finset.sum_neg_distrib]

@[simp]
lemma toSiteSeq_sub {N : ℕ} {s σ : ℝ} (p q : WeightedSeq N s σ) (j : LatticeIdx N) :
    toSiteSeq (p - q) j = toSiteSeq p j - toSiteSeq q j := by
  simp [toSiteSeq, sub_mul, Finset.sum_sub_distrib]

@[simp]
lemma toSiteSeq_smul {N : ℕ} {s σ : ℝ} (c : ℝ) (p : WeightedSeq N s σ) (j : LatticeIdx N) :
    toSiteSeq (c • p) j = c * toSiteSeq p j := by
  simp [toSiteSeq, mul_assoc, ← Finset.mul_sum]

@[simp]
theorem toSiteSeq_ofSiteSeq (N : ℕ) (s σ : ℝ) (f : LatticeIdx N → ℝ) (j : LatticeIdx N) :
    toSiteSeq (ofSiteSeq N s σ f) j = f j := by
  simp only [toSiteSeq, ofSiteSeq_coeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ m : LatticeIdx N,
      (∑ k : LatticeIdx N, f m * fourierBasisPBC N k m * fourierBasisPBC N k j) =
        f m * (if m = j then 1 else 0) := fun m ↦ by
    calc ∑ k : LatticeIdx N, f m * fourierBasisPBC N k m * fourierBasisPBC N k j
        = f m * ∑ k : LatticeIdx N, fourierBasisPBC N k m * fourierBasisPBC N k j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = f m * (if m = j then 1 else 0) := by rw [sum_fourierBasisPBC_transpose]
  simp [h]

@[simp]
theorem ofSiteSeq_toSiteSeq {N : ℕ} {s σ : ℝ} (p : WeightedSeq N s σ) :
    ofSiteSeq N s σ (toSiteSeq p) = p := by
  ext k
  simp only [ofSiteSeq_coeff, toSiteSeq, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ m : LatticeIdx N,
      (∑ j : LatticeIdx N, p.coeff m * fourierBasisPBC N m j * fourierBasisPBC N k j) =
        p.coeff m * (if m = k then 1 else 0) := fun m ↦ by
    calc ∑ j : LatticeIdx N, p.coeff m * fourierBasisPBC N m j * fourierBasisPBC N k j
        = p.coeff m * ∑ j : LatticeIdx N, fourierBasisPBC N m j * fourierBasisPBC N k j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = p.coeff m * (if m = k then 1 else 0) := by rw [sum_fourierBasisPBC_mul]
  simp [h]

/-- Parseval identity between site coordinates and Fourier coefficients. -/
theorem sum_toSiteSeq_mul {N : ℕ} {s σ : ℝ} (p₁ p₂ : WeightedSeq N s σ) :
    ∑ j : LatticeIdx N, toSiteSeq p₁ j * toSiteSeq p₂ j =
      ∑ k : LatticeIdx N, p₁.coeff k * p₂.coeff k := by
  simp only [toSiteSeq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  calc ∑ j : LatticeIdx N, ∑ k : LatticeIdx N,
        p₁.coeff k * fourierBasisPBC N k j * (p₂.coeff m * fourierBasisPBC N m j)
      = ∑ k : LatticeIdx N, p₁.coeff k * p₂.coeff m *
          ∑ j : LatticeIdx N, fourierBasisPBC N k j * fourierBasisPBC N m j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = p₁.coeff m * p₂.coeff m := by simp [sum_fourierBasisPBC_mul]

/-- Diagonalization of the discrete Laplacian on `toSiteSeq p`. -/
theorem discreteLaplacian_toSiteSeq {N : ℕ} {s σ : ℝ} (p : WeightedSeq N s σ) (j : LatticeIdx N) :
    discreteLaplacian N (toSiteSeq p) j =
      ∑ k : LatticeIdx N,
        4 * Real.sin ((k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 *
          p.coeff k * fourierBasisPBC N k j := by
  simp only [discreteLaplacian_def, toSiteSeq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h := congrArg (p.coeff k * ·) (discreteLaplacian_fourierBasisPBC N k j)
  rw [discreteLaplacian_def] at h
  linarith

/-- Rescaled-to-unrescaled Fourier coordinate transform `(2.7)` for `0 ≤ a`. -/
@[expose] noncomputable def fromRescaledFourier (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) :
    PhaseSpace N s σ ≃ₗ[ℝ] PhaseSpace N s σ where
  toFun z :=
    ⟨⟨fun k ↦ Real.sqrt (modeFreq N a k.1) * z.1.coeff k⟩,
     ⟨fun k ↦ z.2.coeff k / Real.sqrt (modeFreq N a k.1)⟩⟩
  invFun z :=
    ⟨⟨fun k ↦ z.1.coeff k / Real.sqrt (modeFreq N a k.1)⟩,
     ⟨fun k ↦ Real.sqrt (modeFreq N a k.1) * z.2.coeff k⟩⟩
  left_inv z := by
    ext k <;> dsimp
    · exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (modeFreq_pos N ha k.1)).ne'
    · exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (modeFreq_pos N ha k.1)).ne'
  right_inv z := by
    ext k <;> dsimp
    · exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (modeFreq_pos N ha k.1)).ne'
    · exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (modeFreq_pos N ha k.1)).ne'
  map_add' z w := by ext k <;> simp [mul_add, add_div]
  map_smul' c z := by ext k <;> simp [mul_left_comm, mul_div_assoc]

/-- Unrescaled-to-rescaled Fourier coordinate transform (inverse of `fromRescaledFourier`). -/
@[expose] noncomputable def toRescaledFourier (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) :
    PhaseSpace N s σ ≃ₗ[ℝ] PhaseSpace N s σ :=
  (fromRescaledFourier N s σ a ha).symm

@[simp]
lemma fromRescaledFourier_fst_coeff (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a)
    (z : PhaseSpace N s σ) (k : LatticeIdx N) :
    (fromRescaledFourier N s σ a ha z).1.coeff k = Real.sqrt (modeFreq N a k.1) * z.1.coeff k :=
  rfl

@[simp]
lemma fromRescaledFourier_snd_coeff (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a)
    (z : PhaseSpace N s σ) (k : LatticeIdx N) :
    (fromRescaledFourier N s σ a ha z).2.coeff k = z.2.coeff k / Real.sqrt (modeFreq N a k.1) :=
  rfl

@[simp]
lemma toRescaledFourier_fst_coeff (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a)
    (z : PhaseSpace N s σ) (k : LatticeIdx N) :
    (toRescaledFourier N s σ a ha z).1.coeff k = z.1.coeff k / Real.sqrt (modeFreq N a k.1) :=
  rfl

@[simp]
lemma toRescaledFourier_snd_coeff (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a)
    (z : PhaseSpace N s σ) (k : LatticeIdx N) :
    (toRescaledFourier N s σ a ha z).2.coeff k = Real.sqrt (modeFreq N a k.1) * z.2.coeff k :=
  rfl

@[simp]
lemma toRescaledFourier_symm (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) :
    (toRescaledFourier N s σ a ha).symm = fromRescaledFourier N s σ a ha :=
  rfl

@[simp]
lemma fromRescaledFourier_symm (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) :
    (fromRescaledFourier N s σ a ha).symm = toRescaledFourier N s σ a ha :=
  rfl

/-- Canonical Darboux symplectic bilinear form on `PhaseSpace N s σ`. -/
@[expose] noncomputable def phaseSymplecticBilin (N : ℕ) (s σ : ℝ) :
    LinearMap.BilinForm ℝ (PhaseSpace N s σ) :=
  LinearMap.mk₂ ℝ (fun z w ↦
      ∑ k : LatticeIdx N, (z.2.coeff k * w.1.coeff k - z.1.coeff k * w.2.coeff k))
    (fun z₁ z₂ w ↦ by
      simp only [PhaseSpace.add_fst, PhaseSpace.add_snd, WeightedSeq.add_coeff]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring)
    (fun c z w ↦ by
      simp only [PhaseSpace.smul_fst, PhaseSpace.smul_snd, WeightedSeq.smul_coeff, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring)
    (fun z w₁ w₂ ↦ by
      simp only [PhaseSpace.add_fst, PhaseSpace.add_snd, WeightedSeq.add_coeff]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring)
    (fun c z w ↦ by
      simp only [PhaseSpace.smul_fst, PhaseSpace.smul_snd, WeightedSeq.smul_coeff, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring)

/-- Canonical symplectic form `ω((p₁, q₁), (p₂, q₂)) = ∑ k (q₁_k p₂_k - p₁_k q₂_k)`. -/
@[expose] noncomputable def phaseSymplecticForm (N : ℕ) (s σ : ℝ) :
    TauCeti.SymplecticForm (PhaseSpace N s σ) where
  toBilinForm := phaseSymplecticBilin N s σ
  isAlt z := by simp [phaseSymplecticBilin, mul_comm]
  nondegenerate := by
    refine (LinearMap.IsAlt.isRefl (B := phaseSymplecticBilin N s σ)
      (fun z ↦ by simp [phaseSymplecticBilin, mul_comm])).nondegenerate_iff_separatingLeft.mpr ?_
    intro z hz
    have hq : ∀ k, z.2.coeff k = 0 := by
      have h := hz ⟨z.2, 0⟩
      simp only [phaseSymplecticBilin, LinearMap.mk₂_apply, WeightedSeq.zero_coeff,
        mul_zero, sub_zero] at h
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ ↦ mul_self_nonneg (z.2.coeff k))).mp h
      exact fun k ↦ mul_self_eq_zero.mp (hterm k (Finset.mem_univ k))
    have hp : ∀ k, z.1.coeff k = 0 := by
      have h := hz ⟨0, -z.1⟩
      simp only [phaseSymplecticBilin, LinearMap.mk₂_apply, WeightedSeq.zero_coeff,
        WeightedSeq.neg_coeff, mul_zero, mul_neg, zero_sub, neg_neg] at h
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ ↦ mul_self_nonneg (z.1.coeff k))).mp h
      exact fun k ↦ mul_self_eq_zero.mp (hterm k (Finset.mem_univ k))
    ext k <;> [exact hp k; exact hq k]

@[simp]
lemma phaseSymplecticForm_apply (N : ℕ) (s σ : ℝ) (z w : PhaseSpace N s σ) :
    phaseSymplecticForm N s σ z w =
      ∑ k : LatticeIdx N, (z.2.coeff k * w.1.coeff k - z.1.coeff k * w.2.coeff k) :=
  rfl

/-- Canonical symplectic form evaluated in lattice site coordinates. -/
theorem phaseSymplecticForm_eq_sum_site (N : ℕ) (s σ : ℝ) (z w : PhaseSpace N s σ) :
    phaseSymplecticForm N s σ z w =
      ∑ j : LatticeIdx N,
        (toSiteSeq z.2 j * toSiteSeq w.1 j - toSiteSeq z.1 j * toSiteSeq w.2 j) := by
  rw [Finset.sum_sub_distrib, sum_toSiteSeq_mul, sum_toSiteSeq_mul, ← Finset.sum_sub_distrib,
    phaseSymplecticForm_apply]

/-- The rescaled Fourier transform is an exact linear symplectomorphism. -/
theorem isSymplectomorphism_toRescaledFourier (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) :
    TauCeti.SymplecticForm.IsSymplectomorphism
      (phaseSymplecticForm N s σ) (phaseSymplecticForm N s σ)
      (toRescaledFourier N s σ a ha) := by
  rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]
  intro z w
  simp only [phaseSymplecticForm_apply, toRescaledFourier, fromRescaledFourier]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hs : Real.sqrt (modeFreq N a k.1) ≠ 0 :=
    (Real.sqrt_pos.mpr (modeFreq_pos N ha k.1)).ne'
  dsimp
  field_simp

/-- The inverse rescaled Fourier transform is also an exact linear symplectomorphism. -/
theorem isSymplectomorphism_fromRescaledFourier (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) :
    TauCeti.SymplecticForm.IsSymplectomorphism
      (phaseSymplecticForm N s σ) (phaseSymplecticForm N s σ)
      (fromRescaledFourier N s σ a ha) :=
  (isSymplectomorphism_toRescaledFourier N s σ a ha).symm

end WeightedPhaseSpace

end Papers.arxiv_0802_2211
