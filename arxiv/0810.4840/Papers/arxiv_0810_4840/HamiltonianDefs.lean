module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorit Aharonov, Michael Ben-Or, Fernando G.
   S. L. Brandao, Or Sattath, "The Pursuit of Uniqueness: Extending Valiant-Vazirani Theorem to
   the Probabilistic and Quantum Settings", arXiv:0810.4840, https://arxiv.org/abs/0810.4840,
   DOI: https://doi.org/10.22331/q-2022-03-17-668. Original paper copyright (c) 2008 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# 1-D Nearest-Neighbor 2-Local Hamiltonians and the Generalized Projection Lemma

This module defines the `d`-dimensional 1-D nearest-neighbor 2-local Hamiltonian promise problems
`OneDULH` (`unique_qma.tex:976-978`) and `OneDPGLH` (`unique_qma.tex:1001-1003`) over the exact
algebraic entry field `ℚ[√2, i]` (`QSqrt2I`), together with ascending sorted eigenvalues
(`nthMinEigenvalue`, `minEigenvalue`, `secondMinEigenvalue`) and the generalized Kempe–Kitaev–Regev
Projection Lemma (`projectionLemma_nthMinEigenvalue`) controlling **every** low-lying eigenvalue
(in particular both the ground energy `λ₀` and the first excited energy `λ₁`).

## Main definitions

- `Qudits`: `n`-site `d`-dimensional qudit Hilbert space `EuclideanSpace ℂ (Fin n → Fin d)`.
- `QSqrt2I`, `evalQSqrt2I`: exact algebraic entries `(a + b √2) + i (c + d √2)` with `a,b,c,d ∈ ℚ`.
- `TwoSiteEntry`, `TwoSiteTerm`, `OneDLocalHamInst`, `OneDPGLHInst`: polytime-encoded 1-D
  nearest-neighbor 2-local Hamiltonian instances with unary inverse-gap and norm-bound parameters.
- `evalOneDHam`: Hermitian operator `H = ∑_j H_j` on `Qudits inst.sites d`.
- `nthMinEigenvalue`, `minEigenvalue`, `secondMinEigenvalue`: ascending sorted eigenvalues of a
  symmetric operator.
- `OneDULH`, `OneDPGLH`: the 1-D Unique and Poly-Gapped Local Hamiltonian promise problems.

## Main results

- `isSymmetric_evalOneDHam`: `evalOneDHam inst` is Hermitian for every instance.
- `norm_evalOneDHam_le`: operator norm bound from entry bounds.
- `nthMinEigenvalue_mono`, `nthMinEigenvalue_eq_of_eigenbasis`,
  `abs_nthMinEigenvalue_sub_le`: basic spectral properties and Weyl perturbation.
- `projectionLemma_nthMinEigenvalue`: generalized Projection Lemma bounding `λ_k(H₁ + J H₂)`
  between `λ_k(H₁|_S) - ε` and `λ_k(H₁|_S)` for all `k < dim S` whenever `2 K + K² / ε ≤ J Δ`.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Complexity Turing.MultiTapeTM Finset
open scoped BigOperators InnerProductSpace

/-! ### Qudit Hilbert Space -/

/-- The `n`-site `d`-dimensional qudit Hilbert space `(ℂ^d)^{⊗ n}`. -/
abbrev Qudits (n d : ℕ) := EuclideanSpace ℂ (Fin n → Fin d)

/-- The computational basis vector `|s⟩ ∈ Qudits n d`. -/
@[expose] noncomputable def quditKet {n d : ℕ} (s : Fin n → Fin d) : Qudits n d :=
  WithLp.toLp 2 fun t => if t = s then 1 else 0

theorem quditKet_apply {n d : ℕ} (s t : Fin n → Fin d) :
    (quditKet s).ofLp t = if t = s then 1 else 0 := rfl

theorem norm_quditKet {n d : ℕ} (s : Fin n → Fin d) : ‖quditKet s‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_eq_single s]
  · simp [quditKet_apply]
  · intro t _ hne; simp [quditKet_apply, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem inner_quditKet {n d : ℕ} (s t : Fin n → Fin d) :
    inner ℂ (quditKet s) (quditKet t) = if s = t then 1 else 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [Finset.sum_eq_single s]
  · by_cases h : s = t <;> simp [quditKet_apply, h]
  · intro y _ hy; simp [quditKet_apply, hy]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem finrank_qudits (n d : ℕ) : Module.finrank ℂ (Qudits n d) = d ^ n := by
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-! ### Exact Entry Field `ℚ[√2, i]` and Encodings -/

/-- Exact element `(a + b √2) + i (c + d √2)` of `ℚ[√2, i]`, stored as `(a, (b, (c, d)))`. -/
abbrev QSqrt2I := ℚ × ℚ × ℚ × ℚ

/-- Evaluation of `QSqrt2I` into `ℂ`. -/
@[expose] noncomputable def evalQSqrt2I (z : QSqrt2I) : ℂ :=
  ⟨(z.1 : ℝ) + (z.2.1 : ℝ) * Real.sqrt 2,
   (z.2.2.1 : ℝ) + (z.2.2.2 : ℝ) * Real.sqrt 2⟩

/-- Explicit real and imaginary parts of `evalQSqrt2I`. -/
theorem evalQSqrt2I_eq (z : QSqrt2I) :
    evalQSqrt2I z =
      ⟨(z.1 : ℝ) + (z.2.1 : ℝ) * Real.sqrt 2,
       (z.2.2.1 : ℝ) + (z.2.2.2 : ℝ) * Real.sqrt 2⟩ := rfl

/-- Rational upper bound `|a| + 2|b| + |c| + 2|d|` on `‖evalQSqrt2I z‖` (using `√2 ≤ 2`). -/
@[expose] def normBoundQSqrt2I (z : QSqrt2I) : ℚ :=
  |z.1| + 2 * |z.2.1| + |z.2.2.1| + 2 * |z.2.2.2|

/-- Explicit formula for `normBoundQSqrt2I`. -/
theorem normBoundQSqrt2I_eq (z : QSqrt2I) :
    normBoundQSqrt2I z = |z.1| + 2 * |z.2.1| + |z.2.2.1| + 2 * |z.2.2.2| := rfl

theorem normBoundQSqrt2I_nonneg (z : QSqrt2I) : 0 ≤ normBoundQSqrt2I z := by
  unfold normBoundQSqrt2I; positivity

theorem norm_evalQSqrt2I_le (z : QSqrt2I) :
    ‖evalQSqrt2I z‖ ≤ (normBoundQSqrt2I z : ℝ) := by
  have hsq2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h1 : ‖evalQSqrt2I z‖ ≤ |(evalQSqrt2I z).re| + |(evalQSqrt2I z).im| :=
    Complex.norm_le_abs_re_add_abs_im (evalQSqrt2I z)
  have hre : |(evalQSqrt2I z).re| ≤ |(z.1 : ℝ)| + 2 * |(z.2.1 : ℝ)| := by
    calc |(z.1 : ℝ) + (z.2.1 : ℝ) * Real.sqrt 2|
        ≤ |(z.1 : ℝ)| + |(z.2.1 : ℝ) * Real.sqrt 2| := abs_add_le _ _
      _ = |(z.1 : ℝ)| + |(z.2.1 : ℝ)| * Real.sqrt 2 := by rw [abs_mul, abs_of_nonneg hsq2_nn]
      _ ≤ |(z.1 : ℝ)| + |(z.2.1 : ℝ)| * 2 := by gcongr
      _ = |(z.1 : ℝ)| + 2 * |(z.2.1 : ℝ)| := by ring
  have him : |(evalQSqrt2I z).im| ≤ |(z.2.2.1 : ℝ)| + 2 * |(z.2.2.2 : ℝ)| := by
    calc |(z.2.2.1 : ℝ) + (z.2.2.2 : ℝ) * Real.sqrt 2|
        ≤ |(z.2.2.1 : ℝ)| + |(z.2.2.2 : ℝ) * Real.sqrt 2| := abs_add_le _ _
      _ = |(z.2.2.1 : ℝ)| + |(z.2.2.2 : ℝ)| * Real.sqrt 2 := by
          rw [abs_mul, abs_of_nonneg hsq2_nn]
      _ ≤ |(z.2.2.1 : ℝ)| + |(z.2.2.2 : ℝ)| * 2 := by gcongr
      _ = |(z.2.2.1 : ℝ)| + 2 * |(z.2.2.2 : ℝ)| := by ring
  unfold normBoundQSqrt2I
  push_cast
  linarith

/-- Binary encoding of `QSqrt2I`. -/
@[expose] def encQSqrt2I : QSqrt2I ↪ List Bool :=
  encPair encRat (encPair encRat (encPair encRat encRat))

/-- Explicit pair-encoding formula for `encQSqrt2I`. -/
theorem encQSqrt2I_eq :
    encQSqrt2I = encPair encRat (encPair encRat (encPair encRat encRat)) := rfl

/-- Unary encoding of `Fin d`. -/
@[expose] def encFin (d : ℕ) : Fin d ↪ List Bool where
  toFun i := encUnary i.val
  inj' _ _ h := Fin.ext (encUnary.injective h)

/-- An elementary Hermitian 2-site entry `((r₁, r₂), (c₁, c₂), z)`, representing the Hermitian
operator `z |r₁, r₂⟩⟨c₁, c₂| + z̄ |c₁, c₂⟩⟨r₁, r₂|`. -/
abbrev TwoSiteEntry (d : ℕ) := (Fin d × Fin d) × (Fin d × Fin d) × QSqrt2I

/-- A sparse nearest-neighbor 2-site Hermitian term, represented as a list of elementary Hermitian
entries. -/
abbrev TwoSiteTerm (d : ℕ) := List (TwoSiteEntry d)

/-- Encoding of a `TwoSiteEntry d`. -/
@[expose] def encTwoSiteEntry (d : ℕ) : TwoSiteEntry d ↪ List Bool :=
  encPair (encPair (encFin d) (encFin d))
    (encPair (encPair (encFin d) (encFin d)) encQSqrt2I)

/-- Explicit pair-encoding formula for `encTwoSiteEntry`. -/
theorem encTwoSiteEntry_eq (d : ℕ) :
    encTwoSiteEntry d =
      encPair (encPair (encFin d) (encFin d))
        (encPair (encPair (encFin d) (encFin d)) encQSqrt2I) := rfl

/-- Encoding of a `TwoSiteTerm d`. -/
@[expose] def encTwoSiteTerm (d : ℕ) : TwoSiteTerm d ↪ List Bool :=
  encList (encTwoSiteEntry d)

/-- Explicit list-encoding formula for `encTwoSiteTerm`. -/
theorem encTwoSiteTerm_eq (d : ℕ) : encTwoSiteTerm d = encList (encTwoSiteEntry d) := rfl

/-- Sum of `2 * normBoundQSqrt2I` across all entries in a 2-site term, bounding its operator
norm. -/
@[expose] def termNormBound {d : ℕ} (t : TwoSiteTerm d) : ℚ :=
  (t.map fun e => 2 * normBoundQSqrt2I e.2.2).sum

/-- Explicit sum formula for `termNormBound`. -/
theorem termNormBound_eq_sum {d : ℕ} (t : TwoSiteTerm d) :
    termNormBound t = (t.map fun e => 2 * normBoundQSqrt2I e.2.2).sum := rfl

theorem termNormBound_nonneg {d : ℕ} (t : TwoSiteTerm d) : 0 ≤ termNormBound t := by
  unfold termNormBound
  induction t with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    have := normBoundQSqrt2I_nonneg e.2.2
    linarith

/-- An instance of the 1-D nearest-neighbor 2-local Hamiltonian problem on `d`-dimensional qudits:
`terms` lists the `n - 1` adjacent 2-site terms `H_0, ..., H_{n-2}` (so `sites = terms.length + 1`),
`a` and `b` are rational energy thresholds, and `invGap` and `normCap` are unary polynomial-scale
parameters witnessing `b - a ≥ 1 / invGap` and `∀ j, termNormBound H_j ≤ normCap`. -/
@[ext] structure OneDLocalHamInst (d : ℕ) where
  /-- Adjacent 2-site Hamiltonian terms `H_0, ..., H_{n-2}`. -/
  terms : List (TwoSiteTerm d)
  /-- Low energy threshold `a`. -/
  a : ℚ
  /-- High energy threshold `b`. -/
  b : ℚ
  /-- Unary inverse-gap parameter witnessing `1 / invGap ≤ b - a`. -/
  invGap : ℕ
  /-- Unary norm-bound parameter witnessing `∀ j, termNormBound H_j ≤ normCap`. -/
  normCap : ℕ

/-- Number of qudit sites `n = terms.length + 1`. -/
@[expose] def OneDLocalHamInst.sites {d : ℕ} (inst : OneDLocalHamInst d) : ℕ :=
  inst.terms.length + 1

/-- Explicit site count formula `inst.sites = inst.terms.length + 1`. -/
theorem OneDLocalHamInst.sites_eq {d : ℕ} (inst : OneDLocalHamInst d) :
    inst.sites = inst.terms.length + 1 := rfl

/-- Encoding of `OneDLocalHamInst d`, with `invGap` and `normCap` in unary so both are bounded by
the encoded input length. -/
@[expose] def encOneDLocalHamInst (d : ℕ) : OneDLocalHamInst d ↪ List Bool where
  toFun inst :=
    encPair (encList (encTwoSiteTerm d))
      (encPair encRat (encPair encRat (encPair encUnary encUnary)))
      (inst.terms, (inst.a, (inst.b, (inst.invGap, inst.normCap))))
  inj' x y h := by
    have h' := (encPair (encList (encTwoSiteTerm d))
      (encPair encRat (encPair encRat (encPair encUnary encUnary)))).injective h
    rcases x with ⟨t₁, a₁, b₁, g₁, c₁⟩
    rcases y with ⟨t₂, a₂, b₂, g₂, c₂⟩
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl

/-- Explicit encoding formula for `encOneDLocalHamInst`. -/
theorem encOneDLocalHamInst_apply {d : ℕ} (inst : OneDLocalHamInst d) :
    encOneDLocalHamInst d inst =
      encPair (encList (encTwoSiteTerm d))
        (encPair encRat (encPair encRat (encPair encUnary encUnary)))
        (inst.terms, (inst.a, (inst.b, (inst.invGap, inst.normCap)))) := rfl

theorem invGap_le_length_encOneDLocalHamInst {d : ℕ} (inst : OneDLocalHamInst d) :
    inst.invGap ≤ (encOneDLocalHamInst d inst).length := by
  have h1 := length_le_encPair_right (encList (encTwoSiteTerm d))
    (encPair encRat (encPair encRat (encPair encUnary encUnary)))
    (inst.terms, (inst.a, (inst.b, (inst.invGap, inst.normCap))))
  have h2 := length_le_encPair_right encRat (encPair encRat (encPair encUnary encUnary))
    (inst.a, (inst.b, (inst.invGap, inst.normCap)))
  have h3 := length_le_encPair_right encRat (encPair encUnary encUnary)
    (inst.b, (inst.invGap, inst.normCap))
  have h4 := length_le_encPair_left encUnary encUnary (inst.invGap, inst.normCap)
  dsimp only at h1 h2 h3 h4
  have hu : (encUnary inst.invGap).length = inst.invGap := by simp [encUnary_apply]
  change _ ≤ (encPair (encList (encTwoSiteTerm d)) _ _).length
  omega

theorem normCap_le_length_encOneDLocalHamInst {d : ℕ} (inst : OneDLocalHamInst d) :
    inst.normCap ≤ (encOneDLocalHamInst d inst).length := by
  have h1 := length_le_encPair_right (encList (encTwoSiteTerm d))
    (encPair encRat (encPair encRat (encPair encUnary encUnary)))
    (inst.terms, (inst.a, (inst.b, (inst.invGap, inst.normCap))))
  have h2 := length_le_encPair_right encRat (encPair encRat (encPair encUnary encUnary))
    (inst.a, (inst.b, (inst.invGap, inst.normCap)))
  have h3 := length_le_encPair_right encRat (encPair encUnary encUnary)
    (inst.b, (inst.invGap, inst.normCap))
  have h4 := length_le_encPair_right encUnary encUnary (inst.invGap, inst.normCap)
  dsimp only at h1 h2 h3 h4
  have hu : (encUnary inst.normCap).length = inst.normCap := by simp [encUnary_apply]
  change _ ≤ (encPair (encList (encTwoSiteTerm d)) _ _).length
  omega

/-- An instance of `OneDPGLH d`: a 1-D local Hamiltonian instance together with a rational spectral
gap lower bound `delta` (`unique_qma.tex:1001-1003`). -/
@[ext] structure OneDPGLHInst (d : ℕ) where
  /-- Underlying 1-D nearest-neighbor local Hamiltonian instance. -/
  ham : OneDLocalHamInst d
  /-- Promised spectral gap lower bound `Δ`. -/
  delta : ℚ

/-- Encoding of `OneDPGLHInst d`. -/
@[expose] def encOneDPGLHInst (d : ℕ) : OneDPGLHInst d ↪ List Bool where
  toFun inst := encPair (encOneDLocalHamInst d) encRat (inst.ham, inst.delta)
  inj' x y h := by
    have h' := (encPair (encOneDLocalHamInst d) encRat).injective h
    rcases x with ⟨h₁, d₁⟩; rcases y with ⟨h₂, d₂⟩
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl⟩; rfl

/-! ### Nearest-Neighbor Operator Semantics -/

/-- Update two adjacent sites `j` and `j + 1` of a qudit configuration `s : Fin n → Fin d`. -/
@[expose] def updatePair {n d : ℕ} (j : ℕ) (hj : j + 1 < n) (s : Fin n → Fin d)
    (a b : Fin d) : Fin n → Fin d :=
  Function.update (Function.update s ⟨j, by omega⟩ a) ⟨j + 1, hj⟩ b

theorem updatePair_left {n d : ℕ} (j : ℕ) (hj : j + 1 < n) (s : Fin n → Fin d) (a b : Fin d) :
    updatePair j hj s a b ⟨j, by omega⟩ = a := by
  simp [updatePair]

theorem updatePair_right {n d : ℕ} (j : ℕ) (hj : j + 1 < n) (s : Fin n → Fin d) (a b : Fin d) :
    updatePair j hj s a b ⟨j + 1, hj⟩ = b := by
  simp [updatePair]

theorem updatePair_other {n d : ℕ} (j : ℕ) (hj : j + 1 < n) (s : Fin n → Fin d) (a b : Fin d)
    {k : Fin n} (hk1 : k.val ≠ j) (hk2 : k.val ≠ j + 1) :
    updatePair j hj s a b k = s k := by
  have h1 : k ≠ ⟨j, by omega⟩ := fun h => hk1 (congrArg Fin.val h)
  have h2 : k ≠ ⟨j + 1, hj⟩ := fun h => hk2 (congrArg Fin.val h)
  simp [updatePair, Function.update_of_ne h1, Function.update_of_ne h2]

theorem updatePair_idem {n d : ℕ} (j : ℕ) (hj : j + 1 < n) (s : Fin n → Fin d)
    (a₁ b₁ a₂ b₂ : Fin d) :
    updatePair j hj (updatePair j hj s a₁ b₁) a₂ b₂ = updatePair j hj s a₂ b₂ := by
  funext k
  by_cases h1 : k.val = j
  · have hk : k = ⟨j, by omega⟩ := Fin.ext h1
    rw [hk, updatePair_left, updatePair_left]
  · by_cases h2 : k.val = j + 1
    · have hk : k = ⟨j + 1, hj⟩ := Fin.ext h2
      rw [hk, updatePair_right, updatePair_right]
    · simp [updatePair_other j hj _ _ _ h1 h2]

theorem updatePair_self {n d : ℕ} (j : ℕ) (hj : j + 1 < n) (s : Fin n → Fin d) :
    updatePair j hj s (s ⟨j, by omega⟩) (s ⟨j + 1, hj⟩) = s := by
  funext k
  by_cases h1 : k.val = j
  · have hk : k = ⟨j, by omega⟩ := Fin.ext h1; rw [hk, updatePair_left]
  · by_cases h2 : k.val = j + 1
    · have hk : k = ⟨j + 1, hj⟩ := Fin.ext h2; rw [hk, updatePair_right]
    · exact updatePair_other j hj s _ _ h1 h2

/-- Elementary 2-site rank-2 Hermitian operator `z |r₁, r₂⟩⟨c₁, c₂| + z̄ |c₁, c₂⟩⟨r₁, r₂|` acting
on sites `j` and `j + 1` of `Qudits n d`. -/
noncomputable def evalTwoSiteEntry {n d : ℕ} (j : ℕ) (hj : j + 1 < n)
    (e : TwoSiteEntry d) : Qudits n d →ₗ[ℂ] Qudits n d where
  toFun ψ := WithLp.toLp 2 fun y =>
    (if y ⟨j, by omega⟩ = e.1.1 ∧ y ⟨j + 1, hj⟩ = e.1.2 then
      evalQSqrt2I e.2.2 * ψ.ofLp (updatePair j hj y e.2.1.1 e.2.1.2)
    else 0) +
    (if y ⟨j, by omega⟩ = e.2.1.1 ∧ y ⟨j + 1, hj⟩ = e.2.1.2 then
      star (evalQSqrt2I e.2.2) * ψ.ofLp (updatePair j hj y e.1.1 e.1.2)
    else 0)
  map_add' u v := by
    ext y
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c u := by
    ext y
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem evalTwoSiteEntry_apply {n d : ℕ} (j : ℕ) (hj : j + 1 < n) (e : TwoSiteEntry d)
    (ψ : Qudits n d) (y : Fin n → Fin d) :
    (evalTwoSiteEntry j hj e ψ).ofLp y =
      (if y ⟨j, by omega⟩ = e.1.1 ∧ y ⟨j + 1, hj⟩ = e.1.2 then
        evalQSqrt2I e.2.2 * ψ.ofLp (updatePair j hj y e.2.1.1 e.2.1.2)
      else 0) +
      (if y ⟨j, by omega⟩ = e.2.1.1 ∧ y ⟨j + 1, hj⟩ = e.2.1.2 then
        star (evalQSqrt2I e.2.2) * ψ.ofLp (updatePair j hj y e.1.1 e.1.2)
      else 0) := by
  unfold evalTwoSiteEntry; rfl

/-- Helper: reindexing a 2-site sum by swapping the local values `(r₁, r₂) ↔ (c₁, c₂)`. -/
private theorem sum_twoSite_swap {n d : ℕ} (j : ℕ) (hj : j + 1 < n)
    (r₁ r₂ c₁ c₂ : Fin d) (f : (Fin n → Fin d) → (Fin n → Fin d) → ℂ) :
    (∑ y : Fin n → Fin d,
      if y ⟨j, by omega⟩ = r₁ ∧ y ⟨j + 1, hj⟩ = r₂ then f y (updatePair j hj y c₁ c₂) else 0) =
    ∑ y : Fin n → Fin d,
      if y ⟨j, by omega⟩ = c₁ ∧ y ⟨j + 1, hj⟩ = c₂ then f (updatePair j hj y r₁ r₂) y else 0 := by
  let sw : (Fin n → Fin d) → (Fin n → Fin d) := fun y =>
    if y ⟨j, by omega⟩ = r₁ ∧ y ⟨j + 1, hj⟩ = r₂ then updatePair j hj y c₁ c₂
    else if y ⟨j, by omega⟩ = c₁ ∧ y ⟨j + 1, hj⟩ = c₂ then updatePair j hj y r₁ r₂
    else y
  have hsw_inv (y : Fin n → Fin d) : sw (sw y) = y := by
    dsimp only [sw]
    by_cases h1 : y ⟨j, by omega⟩ = r₁ ∧ y ⟨j + 1, hj⟩ = r₂
    · rw [ite_eq_left h1]
      by_cases hrc : c₁ = r₁ ∧ c₂ = r₂
      · rcases hrc with ⟨rfl, rfl⟩
        rw [ite_eq_left ⟨updatePair_left .., updatePair_right ..⟩, updatePair_idem,
          ← h1.1, ← h1.2, updatePair_self]
      · have hnot : ¬ (updatePair j hj y c₁ c₂ ⟨j, by omega⟩ = r₁ ∧
            updatePair j hj y c₁ c₂ ⟨j + 1, hj⟩ = r₂) := by
          rw [updatePair_left, updatePair_right]; exact hrc
        rw [ite_eq_right hnot, ite_eq_left ⟨updatePair_left .., updatePair_right ..⟩,
          updatePair_idem, ← h1.1, ← h1.2, updatePair_self]
    · rw [ite_eq_right h1]
      by_cases h2 : y ⟨j, by omega⟩ = c₁ ∧ y ⟨j + 1, hj⟩ = c₂
      · rw [ite_eq_left h2, ite_eq_left ⟨updatePair_left .., updatePair_right ..⟩,
          updatePair_idem, ← h2.1, ← h2.2, updatePair_self]
      · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
  let τ : Equiv.Perm (Fin n → Fin d) :=
    { toFun := sw, invFun := sw, left_inv := hsw_inv, right_inv := hsw_inv }
  refine Fintype.sum_equiv τ _ _ fun y => ?_
  by_cases h1 : y ⟨j, by omega⟩ = r₁ ∧ y ⟨j + 1, hj⟩ = r₂
  · have hτ : τ y = updatePair j hj y c₁ c₂ := by
      change sw y = _; dsimp only [sw]; rw [ite_eq_left h1]
    rw [ite_eq_left h1, hτ, ite_eq_left ⟨updatePair_left .., updatePair_right ..⟩,
      updatePair_idem, ← h1.1, ← h1.2, updatePair_self]
  · rw [ite_eq_right h1]
    by_cases h2 : y ⟨j, by omega⟩ = c₁ ∧ y ⟨j + 1, hj⟩ = c₂
    · have hτ : τ y = updatePair j hj y r₁ r₂ := by
        change sw y = _; dsimp only [sw]; rw [ite_eq_right h1, ite_eq_left h2]
      have hne : ¬ (r₁ = c₁ ∧ r₂ = c₂) := fun h => h1 ⟨h2.1.trans h.1.symm, h2.2.trans h.2.symm⟩
      rw [hτ, ite_eq_right]
      rw [updatePair_left, updatePair_right]; exact hne
    · have hτ : τ y = y := by
        change sw y = _; dsimp only [sw]; rw [ite_eq_right h1, ite_eq_right h2]
      rw [hτ, ite_eq_right h2]

theorem isSymmetric_evalTwoSiteEntry {n d : ℕ} (j : ℕ) (hj : j + 1 < n) (e : TwoSiteEntry d) :
    (evalTwoSiteEntry j hj e).IsSymmetric := by
  intro u v
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    evalTwoSiteEntry_apply, star_add, mul_add, add_mul, Finset.sum_add_distrib]
  have h1 : (∑ y, v.ofLp y * star (if y ⟨j, by omega⟩ = e.1.1 ∧ y ⟨j + 1, hj⟩ = e.1.2 then
        evalQSqrt2I e.2.2 * u.ofLp (updatePair j hj y e.2.1.1 e.2.1.2) else 0)) =
      ∑ y, (if y ⟨j, by omega⟩ = e.2.1.1 ∧ y ⟨j + 1, hj⟩ = e.2.1.2 then
        star (evalQSqrt2I e.2.2) * v.ofLp (updatePair j hj y e.1.1 e.1.2) else 0) *
          star (u.ofLp y) := by
    have hL : (∑ y, v.ofLp y * star (if y ⟨j, by omega⟩ = e.1.1 ∧ y ⟨j + 1, hj⟩ = e.1.2 then
          evalQSqrt2I e.2.2 * u.ofLp (updatePair j hj y e.2.1.1 e.2.1.2) else 0)) =
        ∑ y, if y ⟨j, by omega⟩ = e.1.1 ∧ y ⟨j + 1, hj⟩ = e.1.2 then
          star (evalQSqrt2I e.2.2) * v.ofLp y *
            star (u.ofLp (updatePair j hj y e.2.1.1 e.2.1.2)) else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp [mul_left_comm, mul_comm]
    rw [hL, sum_twoSite_swap j hj e.1.1 e.1.2 e.2.1.1 e.2.1.2
      (fun a b => star (evalQSqrt2I e.2.2) * v.ofLp a * star (u.ofLp b))]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  have h2 : (∑ y, v.ofLp y * star (if y ⟨j, by omega⟩ = e.2.1.1 ∧ y ⟨j + 1, hj⟩ = e.2.1.2 then
        star (evalQSqrt2I e.2.2) * u.ofLp (updatePair j hj y e.1.1 e.1.2) else 0)) =
      ∑ y, (if y ⟨j, by omega⟩ = e.1.1 ∧ y ⟨j + 1, hj⟩ = e.1.2 then
        evalQSqrt2I e.2.2 * v.ofLp (updatePair j hj y e.2.1.1 e.2.1.2) else 0) *
          star (u.ofLp y) := by
    have hL : (∑ y, v.ofLp y * star (if y ⟨j, by omega⟩ = e.2.1.1 ∧ y ⟨j + 1, hj⟩ = e.2.1.2 then
          star (evalQSqrt2I e.2.2) * u.ofLp (updatePair j hj y e.1.1 e.1.2) else 0)) =
        ∑ y, if y ⟨j, by omega⟩ = e.2.1.1 ∧ y ⟨j + 1, hj⟩ = e.2.1.2 then
          evalQSqrt2I e.2.2 * v.ofLp y *
            star (u.ofLp (updatePair j hj y e.1.1 e.1.2)) else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp [mul_assoc, mul_left_comm, mul_comm]
    rw [hL, sum_twoSite_swap j hj e.2.1.1 e.2.1.2 e.1.1 e.1.2
      (fun a b => evalQSqrt2I e.2.2 * v.ofLp a * star (u.ofLp b))]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  rw [h1, h2, add_comm]

theorem norm_evalTwoSiteEntry_le {n d : ℕ} (j : ℕ) (hj : j + 1 < n) (e : TwoSiteEntry d)
    (ψ : Qudits n d) :
    ‖evalTwoSiteEntry j hj e ψ‖ ≤ 2 * (normBoundQSqrt2I e.2.2 : ℝ) * ‖ψ‖ := by
  let v₁ : Qudits n d := WithLp.toLp 2 fun y =>
    if y ⟨j, by omega⟩ = e.1.1 ∧ y ⟨j + 1, hj⟩ = e.1.2 then
      evalQSqrt2I e.2.2 * ψ.ofLp (updatePair j hj y e.2.1.1 e.2.1.2) else 0
  let v₂ : Qudits n d := WithLp.toLp 2 fun y =>
    if y ⟨j, by omega⟩ = e.2.1.1 ∧ y ⟨j + 1, hj⟩ = e.2.1.2 then
      star (evalQSqrt2I e.2.2) * ψ.ofLp (updatePair j hj y e.1.1 e.1.2) else 0
  have hsplit : evalTwoSiteEntry j hj e ψ = v₁ + v₂ := by ext y; rfl
  have hbound (r₁ r₂ c₁ c₂ : Fin d) (α : ℂ) (hα : ‖α‖ ≤ (normBoundQSqrt2I e.2.2 : ℝ)) :
      ‖(WithLp.toLp 2 fun y : Fin n → Fin d =>
          if y ⟨j, by omega⟩ = r₁ ∧ y ⟨j + 1, hj⟩ = r₂ then
            α * ψ.ofLp (updatePair j hj y c₁ c₂) else 0 : Qudits n d)‖ ≤
        (normBoundQSqrt2I e.2.2 : ℝ) * ‖ψ‖ := by
    have hnn : 0 ≤ (normBoundQSqrt2I e.2.2 : ℝ) * ‖ψ‖ :=
      mul_nonneg (by exact_mod_cast normBoundQSqrt2I_nonneg e.2.2) (norm_nonneg _)
    rw [← sq_le_sq₀ (norm_nonneg _) hnn, EuclideanSpace.norm_sq_eq, mul_pow,
      EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    have hreidx : (∑ y : Fin n → Fin d,
          ‖if y ⟨j, by omega⟩ = r₁ ∧ y ⟨j + 1, hj⟩ = r₂ then
            α * ψ.ofLp (updatePair j hj y c₁ c₂) else 0‖ ^ 2) =
        ∑ y : Fin n → Fin d,
          if y ⟨j, by omega⟩ = c₁ ∧ y ⟨j + 1, hj⟩ = c₂ then ‖α‖ ^ 2 * ‖ψ.ofLp y‖ ^ 2 else 0 := by
      have hcast := congrArg Complex.re
        (sum_twoSite_swap j hj r₁ r₂ c₁ c₂
          (fun _ b => ((‖α‖ ^ 2 * ‖ψ.ofLp b‖ ^ 2 : ℝ) : ℂ)))
      simp only [Complex.re_sum, apply_ite Complex.re, Complex.ofReal_re, Complex.zero_re] at hcast
      refine (Finset.sum_congr rfl fun y _ => ?_).trans hcast
      split_ifs <;> simp [mul_pow]
    rw [hreidx]
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hα 2) (sq_nonneg _)
    · positivity
  have hv₁ : ‖v₁‖ ≤ (normBoundQSqrt2I e.2.2 : ℝ) * ‖ψ‖ :=
    hbound e.1.1 e.1.2 e.2.1.1 e.2.1.2 (evalQSqrt2I e.2.2) (norm_evalQSqrt2I_le e.2.2)
  have hv₂ : ‖v₂‖ ≤ (normBoundQSqrt2I e.2.2 : ℝ) * ‖ψ‖ :=
    hbound e.2.1.1 e.2.1.2 e.1.1 e.1.2 (star (evalQSqrt2I e.2.2))
      (by rw [norm_star]; exact norm_evalQSqrt2I_le e.2.2)
  rw [hsplit]
  calc ‖v₁ + v₂‖ ≤ ‖v₁‖ + ‖v₂‖ := norm_add_le v₁ v₂
    _ ≤ (normBoundQSqrt2I e.2.2 : ℝ) * ‖ψ‖ + (normBoundQSqrt2I e.2.2 : ℝ) * ‖ψ‖ :=
        add_le_add hv₁ hv₂
    _ = 2 * (normBoundQSqrt2I e.2.2 : ℝ) * ‖ψ‖ := by ring

/-- Evaluation of a sparse 2-site term `L : TwoSiteTerm d` on adjacent sites `(j, j + 1)`. -/
noncomputable def evalTwoSiteTerm {n d : ℕ} (j : ℕ) (hj : j + 1 < n)
    (L : TwoSiteTerm d) : Qudits n d →ₗ[ℂ] Qudits n d :=
  (L.map (evalTwoSiteEntry j hj)).sum

theorem evalTwoSiteTerm_eq_sum {n d : ℕ} (j : ℕ) (hj : j + 1 < n) (L : TwoSiteTerm d) :
    evalTwoSiteTerm j hj L = (L.map (evalTwoSiteEntry j hj)).sum := by
  unfold evalTwoSiteTerm; rfl

theorem isSymmetric_evalTwoSiteTerm {n d : ℕ} (j : ℕ) (hj : j + 1 < n) (L : TwoSiteTerm d) :
    (evalTwoSiteTerm j hj L).IsSymmetric := by
  unfold evalTwoSiteTerm
  induction L with
  | nil => intro _ _; simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (isSymmetric_evalTwoSiteEntry j hj e).add ih

theorem norm_evalTwoSiteTerm_le {n d : ℕ} (j : ℕ) (hj : j + 1 < n) (L : TwoSiteTerm d)
    (ψ : Qudits n d) :
    ‖evalTwoSiteTerm j hj L ψ‖ ≤ (termNormBound L : ℝ) * ‖ψ‖ := by
  unfold evalTwoSiteTerm termNormBound
  induction L with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, Rat.cast_add, Rat.cast_mul,
      Rat.cast_ofNat]
    calc ‖evalTwoSiteEntry j hj e ψ + (es.map (evalTwoSiteEntry j hj)).sum ψ‖
        ≤ ‖evalTwoSiteEntry j hj e ψ‖ + ‖(es.map (evalTwoSiteEntry j hj)).sum ψ‖ :=
          norm_add_le _ _
      _ ≤ 2 * (normBoundQSqrt2I e.2.2 : ℝ) * ‖ψ‖ +
          ((es.map fun e => 2 * normBoundQSqrt2I e.2.2).sum : ℚ) * ‖ψ‖ :=
          add_le_add (norm_evalTwoSiteEntry_le j hj e ψ) ih
      _ = (2 * (normBoundQSqrt2I e.2.2 : ℝ) +
          ((es.map fun e => 2 * normBoundQSqrt2I e.2.2).sum : ℚ)) * ‖ψ‖ := by ring

/-- The full 1-D nearest-neighbor 2-local Hamiltonian `H = ∑_{j=0}^{n-2} H_j` of `inst`. -/
noncomputable def evalOneDHam {d : ℕ} (inst : OneDLocalHamInst d) :
    Qudits inst.sites d →ₗ[ℂ] Qudits inst.sites d :=
  ∑ j : Fin inst.terms.length,
    evalTwoSiteTerm j.val (by unfold OneDLocalHamInst.sites; omega) inst.terms[j]

theorem evalOneDHam_eq_sum {d : ℕ} (inst : OneDLocalHamInst d) :
    evalOneDHam inst =
      ∑ j : Fin inst.terms.length,
        evalTwoSiteTerm j.val (by unfold OneDLocalHamInst.sites; omega) inst.terms[j] := by
  unfold evalOneDHam; rfl

theorem isSymmetric_evalOneDHam {d : ℕ} (inst : OneDLocalHamInst d) :
    (evalOneDHam inst).IsSymmetric := by
  unfold evalOneDHam
  refine Finset.sum_induction _ (fun T : Qudits inst.sites d →ₗ[ℂ] Qudits inst.sites d =>
      T.IsSymmetric) (fun _ _ h₁ h₂ => h₁.add h₂) (fun _ _ => by simp) fun j _ =>
    isSymmetric_evalTwoSiteTerm j.val _ _

theorem norm_evalOneDHam_le {d : ℕ} (inst : OneDLocalHamInst d)
    (hcap : ∀ j : Fin inst.terms.length, termNormBound inst.terms[j] ≤ inst.normCap)
    (ψ : Qudits inst.sites d) :
    ‖evalOneDHam inst ψ‖ ≤ (inst.terms.length : ℝ) * (inst.normCap : ℝ) * ‖ψ‖ := by
  unfold evalOneDHam
  rw [LinearMap.sum_apply]
  calc ‖∑ j : Fin inst.terms.length,
          evalTwoSiteTerm j.val (by unfold OneDLocalHamInst.sites; omega) inst.terms[j] ψ‖
      ≤ ∑ j : Fin inst.terms.length,
          ‖evalTwoSiteTerm j.val (by unfold OneDLocalHamInst.sites; omega) inst.terms[j] ψ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j : Fin inst.terms.length, (inst.normCap : ℝ) * ‖ψ‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 := norm_evalTwoSiteTerm_le j.val (by unfold OneDLocalHamInst.sites; omega)
          inst.terms[j] ψ
        have h2 : (termNormBound inst.terms[j] : ℝ) ≤ (inst.normCap : ℝ) := by
          exact_mod_cast hcap j
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    _ = (inst.terms.length : ℝ) * (inst.normCap : ℝ) * ‖ψ‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-! ### Ascending Sorted Eigenvalues and the Generalized Projection Lemma -/

section SpectralTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
private theorem isSymmetric_neg {H : V →ₗ[ℂ] V} (hH : H.IsSymmetric) : (-H).IsSymmetric :=
  fun x y => by simp [hH x y]

/-- The `k`-th smallest (ascending) eigenvalue `λ_k(H)` of a symmetric operator `H` on an
`N`-dimensional complex inner product space: `λ_0 ≤ λ_1 ≤ ⋯ ≤ λ_{N-1}`. -/
noncomputable def nthMinEigenvalue {H : V →ₗ[ℂ] V} {N : ℕ} (hH : H.IsSymmetric)
    (hN : Module.finrank ℂ V = N) (k : Fin N) : ℝ :=
  -((isSymmetric_neg hH).eigenvalues hN k)

/-- `nthMinEigenvalue hH hN k` equals the negation of the `k`-th descending eigenvalue of `-H`. -/
theorem nthMinEigenvalue_eq_neg_eigenvalues {H : V →ₗ[ℂ] V} {N : ℕ} (hH : H.IsSymmetric)
    (hneg : (-H).IsSymmetric) (hN : Module.finrank ℂ V = N) (k : Fin N) :
    nthMinEigenvalue hH hN k = -(hneg.eigenvalues hN k) := by
  unfold nthMinEigenvalue; rfl

/-- The smallest (ground-state) eigenvalue `λ_0(H)`. -/
@[expose] noncomputable def minEigenvalue {H : V →ₗ[ℂ] V} {N : ℕ} (hH : H.IsSymmetric)
    (hN : Module.finrank ℂ V = N) (hNpos : 0 < N) : ℝ :=
  nthMinEigenvalue hH hN ⟨0, hNpos⟩

/-- `minEigenvalue` is the index-`0` ascending eigenvalue. -/
theorem minEigenvalue_eq {H : V →ₗ[ℂ] V} {N : ℕ} (hH : H.IsSymmetric)
    (hN : Module.finrank ℂ V = N) (hNpos : 0 < N) :
    minEigenvalue hH hN hNpos = nthMinEigenvalue hH hN ⟨0, hNpos⟩ := rfl

/-- The second smallest (first excited) eigenvalue `λ_1(H)`. -/
@[expose] noncomputable def secondMinEigenvalue {H : V →ₗ[ℂ] V} {N : ℕ} (hH : H.IsSymmetric)
    (hN : Module.finrank ℂ V = N) (hN2 : 1 < N) : ℝ :=
  nthMinEigenvalue hH hN ⟨1, hN2⟩

/-- `secondMinEigenvalue` is the index-`1` ascending eigenvalue. -/
theorem secondMinEigenvalue_eq {H : V →ₗ[ℂ] V} {N : ℕ} (hH : H.IsSymmetric)
    (hN : Module.finrank ℂ V = N) (hN2 : 1 < N) :
    secondMinEigenvalue hH hN hN2 = nthMinEigenvalue hH hN ⟨1, hN2⟩ := rfl

/-- Operator-norm bound on every ascending eigenvalue of a symmetric operator. -/
theorem abs_nthMinEigenvalue_le {H : V →ₗ[ℂ] V} {N : ℕ} (hH : H.IsSymmetric)
    (hN : Module.finrank ℂ V = N) {K : ℝ} (hnorm : ∀ v : V, ‖H v‖ ≤ K * ‖v‖) (k : Fin N) :
    |nthMinEigenvalue hH hN k| ≤ K := by
  have hneg := isSymmetric_neg hH
  let b := hneg.eigenvectorBasis hN
  have hbn : ‖b k‖ = 1 := b.orthonormal.1 k
  have heig : (-H) (b k) = ((hneg.eigenvalues hN k : ℝ) : ℂ) • b k :=
    hneg.apply_eigenvectorBasis hN k
  have h1 : ‖(-H) (b k)‖ = |nthMinEigenvalue hH hN k| := by
    rw [heig, norm_smul, Complex.norm_real, Real.norm_eq_abs, hbn, mul_one,
      nthMinEigenvalue_eq_neg_eigenvalues hH hneg hN k, abs_neg]
  rw [← h1, LinearMap.neg_apply, norm_neg]
  simpa [hbn] using hnorm (b k)

theorem nthMinEigenvalue_mono {H : V →ₗ[ℂ] V} {N : ℕ} (hH : H.IsSymmetric)
    (hN : Module.finrank ℂ V = N) : Monotone (nthMinEigenvalue hH hN) := fun _ _ hij =>
  neg_le_neg ((isSymmetric_neg hH).eigenvalues_antitone hN hij)

theorem nthMinEigenvalue_eq_of_eigenbasis {H : V →ₗ[ℂ] V} {N : ℕ} (hH : H.IsSymmetric)
    (hN : Module.finrank ℂ V = N) (w : OrthonormalBasis (Fin N) ℂ V) {E : Fin N → ℝ}
    (hE : Monotone E) (hw : ∀ i, H (w i) = ((E i : ℝ) : ℂ) • w i) :
    nthMinEigenvalue hH hN = E := by
  have hneg_anti : Antitone (fun i => -E i) := fun _ _ hij => neg_le_neg (hE hij)
  have hneg_eig : ∀ i, (-H) (w i) = (((-E i : ℝ) : ℂ)) • w i := fun i => by
    simp only [LinearMap.neg_apply, hw i, Complex.ofReal_neg, neg_smul]
  have h := (isSymmetric_neg hH).eigenvalues_eq_of_eigenbasis hN w hneg_anti hneg_eig
  funext k
  unfold nthMinEigenvalue
  rw [h, neg_neg]

theorem nthMinEigenvalue_le_of_le {H₁ H₂ : V →ₗ[ℂ] V} {N : ℕ} (h₁ : H₁.IsSymmetric)
    (h₂ : H₂.IsSymmetric) (hN : Module.finrank ℂ V = N)
    (hle : ∀ x : V, RCLike.re ⟪H₁ x, x⟫_ℂ ≤ RCLike.re ⟪H₂ x, x⟫_ℂ) (k : Fin N) :
    nthMinEigenvalue h₁ hN k ≤ nthMinEigenvalue h₂ hN k := by
  unfold nthMinEigenvalue
  refine neg_le_neg ((isSymmetric_neg h₂).eigenvalue_mono (isSymmetric_neg h₁) hN (fun x => ?_) k)
  simp only [LinearMap.neg_apply, inner_neg_left, map_neg, neg_le_neg_iff]
  exact hle x

theorem abs_nthMinEigenvalue_sub_le {H₁ H₂ : V →ₗ[ℂ] V} {N : ℕ} (h₁ : H₁.IsSymmetric)
    (h₂ : H₂.IsSymmetric) (hN : Module.finrank ℂ V = N) {ε : ℝ}
    (hε : ∀ x : V, ‖(H₁ - H₂) x‖ ≤ ε * ‖x‖) (k : Fin N) :
    |nthMinEigenvalue h₁ hN k - nthMinEigenvalue h₂ hN k| ≤ ε := by
  unfold nthMinEigenvalue
  rw [show -((isSymmetric_neg h₁).eigenvalues hN k) - -((isSymmetric_neg h₂).eigenvalues hN k) =
      -((isSymmetric_neg h₁).eigenvalues hN k - (isSymmetric_neg h₂).eigenvalues hN k) by ring,
    abs_neg]
  refine (isSymmetric_neg h₁).abs_eigenvalue_sub_eigenvalue_le (isSymmetric_neg h₂) hN
    (fun x => ?_) k
  have hneg : (-H₁ - -H₂) x = -((H₁ - H₂) x) := by
    simp only [LinearMap.sub_apply, LinearMap.neg_apply]; abel
  rw [hneg, norm_neg]
  exact hε x

theorem minEigenvalue_le_re_inner {H : V →ₗ[ℂ] V} {N : ℕ} (hH : H.IsSymmetric)
    (hN : Module.finrank ℂ V = N) (hNpos : 0 < N) (x : V) :
    minEigenvalue hH hN hNpos * ‖x‖ ^ 2 ≤ RCLike.re ⟪H x, x⟫_ℂ := by
  have hneg : RCLike.re ⟪(-H) x, x⟫_ℂ ≤
      (isSymmetric_neg hH).eigenvalues hN ⟨0, hNpos⟩ * ‖x‖ ^ 2 := by
    rw [(isSymmetric_neg hH).re_inner_apply_self_eq_sum_eigenvalues_mul_sq hN x]
    have hnorm : (isSymmetric_neg hH).eigenvalues hN ⟨0, hNpos⟩ * ‖x‖ ^ 2 =
        ∑ i : Fin N, (isSymmetric_neg hH).eigenvalues hN ⟨0, hNpos⟩ *
          ‖((isSymmetric_neg hH).eigenvectorBasis hN).repr x i‖ ^ 2 := by
      rw [← Finset.mul_sum]
      congr 1
      have := ((isSymmetric_neg hH).eigenvectorBasis hN).sum_sq_norm_inner_right x
      simpa only [OrthonormalBasis.repr_apply_apply] using this.symm
    rw [hnorm]
    refine Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right
        ((isSymmetric_neg hH).eigenvalues_antitone hN (by rw [Fin.le_def]; exact Nat.zero_le _))
        (sq_nonneg _)
  simp only [LinearMap.neg_apply, inner_neg_left, map_neg] at hneg
  unfold minEigenvalue nthMinEigenvalue
  linarith

theorem exists_unit_re_inner_eq_minEigenvalue {H : V →ₗ[ℂ] V} {N : ℕ} (hH : H.IsSymmetric)
    (hN : Module.finrank ℂ V = N) (hNpos : 0 < N) :
    ∃ x : V, ‖x‖ = 1 ∧ RCLike.re ⟪H x, x⟫_ℂ = minEigenvalue hH hN hNpos := by
  let v := (isSymmetric_neg hH).eigenvectorBasis hN ⟨0, hNpos⟩
  refine ⟨v, ((isSymmetric_neg hH).eigenvectorBasis hN).orthonormal.1 ⟨0, hNpos⟩, ?_⟩
  have heig : (-H) v = (((isSymmetric_neg hH).eigenvalues hN ⟨0, hNpos⟩ : ℝ) : ℂ) • v :=
    (isSymmetric_neg hH).apply_eigenvectorBasis hN ⟨0, hNpos⟩
  have hHv : H v = ((-((isSymmetric_neg hH).eigenvalues hN ⟨0, hNpos⟩) : ℝ) : ℂ) • v := by
    have h1 := congrArg Neg.neg heig
    simp only [LinearMap.neg_apply, neg_neg] at h1
    rw [h1, Complex.ofReal_neg, neg_smul]
  rw [hHv, inner_smul_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
    show ‖v‖ = 1 from ((isSymmetric_neg hH).eigenvectorBasis hN).orthonormal.1 ⟨0, hNpos⟩]
  simp [minEigenvalue, nthMinEigenvalue]

/-- Block-diagonal lower bound for all `N` eigenvalues in the Projection Lemma. -/
private theorem projectionLemma_lower_all [CompleteSpace V] {H₁ H₂ : V →ₗ[ℂ] V} {N M : ℕ}
    (h₁ : H₁.IsSymmetric) (h₂ : H₂.IsSymmetric)
    (hN : Module.finrank ℂ V = N)
    (S : Submodule ℂ V) (hM : Module.finrank ℂ S = M)
    (hS_ker : ∀ u ∈ S, H₂ u = 0)
    {Δ K J ε : ℝ} (hJ : 0 < J) (hε : 0 < ε)
    (hgap : ∀ w ∈ Sᗮ, Δ * ‖w‖ ^ 2 ≤ RCLike.re ⟪H₂ w, w⟫_ℂ)
    (hnorm : ∀ v : V, ‖H₁ v‖ ≤ K * ‖v‖)
    (hcond : 2 * K + K ^ 2 / ε ≤ J * Δ) :
    let ι : S →ₗᵢ[ℂ] V := S.subtypeₗᵢ
    let H_eff : S →ₗ[ℂ] S := ι.toLinearMap.adjoint ∘ₗ H₁ ∘ₗ ι.toLinearMap
    have hHeff : H_eff.IsSymmetric := fun a b => by
      change ⟪ι.toLinearMap.adjoint (H₁ (ι a)), b⟫_ℂ = ⟪a, ι.toLinearMap.adjoint (H₁ (ι b))⟫_ℂ
      rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
      exact h₁ (ι a) (ι b)
    have hHtot : (H₁ + ((J : ℝ) : ℂ) • H₂).IsSymmetric := by
      refine h₁.add fun a b => ?_
      simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, h₂ a b]
    ∀ i : Fin N,
      (if h : i.val < M then nthMinEigenvalue hHeff hM ⟨i.val, h⟩ - ε else K) ≤
        nthMinEigenvalue hHtot hN i := by
  intro ι H_eff hHeff hHtot
  have hMN : M ≤ N := hM ▸ hN ▸ Submodule.finrank_le S
  -- Lower bound via block-diagonal operator `B = (H_eff - ε I_S) ⊕ (K I_{Sᗮ}) ≤ H₁ + J H₂`.
  let P_S : V →ₗ[ℂ] S := S.orthogonalProjectionOnto.toLinearMap
  let P_O : V →ₗ[ℂ] Sᗮ := Sᗮ.orthogonalProjectionOnto.toLinearMap
  let ι_O : Sᗮ →ₗᵢ[ℂ] V := Sᗮ.subtypeₗᵢ
  let B : V →ₗ[ℂ] V :=
    ι.toLinearMap ∘ₗ (H_eff - ((ε : ℝ) : ℂ) • LinearMap.id) ∘ₗ P_S +
      ((K : ℝ) : ℂ) • (ι_O.toLinearMap ∘ₗ P_O)
  have hPS_adj (x : V) (s : S) : ⟪P_S x, s⟫_ℂ = ⟪x, ι s⟫_ℂ := by
    change ⟪S.orthogonalProjectionOnto x, s⟫_ℂ = ⟪x, S.subtypeL s⟫_ℂ
    rw [← Submodule.adjoint_orthogonalProjectionOnto S]
    exact (ContinuousLinearMap.adjoint_inner_right S.orthogonalProjectionOnto x s).symm
  have hPO_adj (x : V) (w : Sᗮ) : ⟪P_O x, w⟫_ℂ = ⟪x, ι_O w⟫_ℂ := by
    change ⟪Sᗮ.orthogonalProjectionOnto x, w⟫_ℂ = ⟪x, Sᗮ.subtypeL w⟫_ℂ
    rw [← Submodule.adjoint_orthogonalProjectionOnto Sᗮ]
    exact (ContinuousLinearMap.adjoint_inner_right Sᗮ.orthogonalProjectionOnto x w).symm
  have hPS_adj_left (s : S) (x : V) : ⟪ι s, x⟫_ℂ = ⟪s, P_S x⟫_ℂ := by
    rw [← inner_conj_symm (ι s) x, ← hPS_adj x s, inner_conj_symm]
  have hPO_adj_left (w : Sᗮ) (x : V) : ⟪ι_O w, x⟫_ℂ = ⟪w, P_O x⟫_ℂ := by
    rw [← inner_conj_symm (ι_O w) x, ← hPO_adj x w, inner_conj_symm]
  have hPS_self (s : S) : P_S (ι s) = s := S.orthogonalProjectionOnto_mem_subspace_eq_self s
  have hPO_self (w : Sᗮ) : P_O (ι_O w) = w := Sᗮ.orthogonalProjectionOnto_mem_subspace_eq_self w
  have hPS_orth (w : Sᗮ) : P_S (ι_O w) = 0 :=
    S.orthogonalProjectionOnto_apply_of_mem_orthogonal w.2
  have hPO_orth (s : S) : P_O (ι s) = 0 :=
    S.orthogonalProjectionOnto_orthogonal_apply_eq_zero s.2
  have hdecomp (v : V) : v = ι (P_S v) + ι_O (P_O v) := by
    have h1 : (ι (P_S v) : V) = S.starProjection v :=
      Submodule.coe_orthogonalProjectionOnto_apply S v
    have h2 : (ι_O (P_O v) : V) = Sᗮ.starProjection v :=
      Submodule.coe_orthogonalProjectionOnto_apply Sᗮ v
    rw [h1, h2, Submodule.starProjection_add_starProjection_orthogonal]
  have hB_symm : B.IsSymmetric := by
    intro x y
    have h1 : (ι.toLinearMap ∘ₗ (H_eff - ((ε : ℝ) : ℂ) • LinearMap.id) ∘ₗ P_S).IsSymmetric := by
      intro a b
      change ⟪ι (H_eff (P_S a) - ((ε : ℝ) : ℂ) • P_S a), b⟫_ℂ =
        ⟪a, ι (H_eff (P_S b) - ((ε : ℝ) : ℂ) • P_S b)⟫_ℂ
      rw [hPS_adj_left, ← hPS_adj, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, hHeff (P_S a) (P_S b)]
    have h2 : (((K : ℝ) : ℂ) • (ι_O.toLinearMap ∘ₗ P_O)).IsSymmetric := by
      intro a b
      change ⟪((K : ℝ) : ℂ) • ι_O (P_O a), b⟫_ℂ = ⟪a, ((K : ℝ) : ℂ) • ι_O (P_O b)⟫_ℂ
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hPO_adj_left, hPO_adj]
    exact (h1.add h2) x y
  have hB_le (v : V) : RCLike.re ⟪B v, v⟫_ℂ ≤ RCLike.re ⟪(H₁ + ((J : ℝ) : ℂ) • H₂) v, v⟫_ℂ := by
    set u : S := P_S v
    set w : Sᗮ := P_O v
    have hv : v = ι u + ι_O w := hdecomp v
    have hBv : RCLike.re ⟪B v, v⟫_ℂ =
        RCLike.re ⟪H₁ (ι u), ι u⟫_ℂ - ε * ‖(u : V)‖ ^ 2 + K * ‖(w : V)‖ ^ 2 := by
      have h1 : ⟪ι (H_eff u - ((ε : ℝ) : ℂ) • u), v⟫_ℂ =
          ⟪H₁ (ι u), ι u⟫_ℂ - ((ε : ℝ) : ℂ) * ((‖(u : V)‖ ^ 2 : ℝ) : ℂ) := by
        rw [hPS_adj_left, inner_sub_left, inner_smul_left, Complex.conj_ofReal]
        congr 1
        · change ⟪ι.toLinearMap.adjoint (H₁ (ι u)), u⟫_ℂ = ⟪H₁ (ι u), ι u⟫_ℂ
          rw [LinearMap.adjoint_inner_left]; rfl
        · rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
      have h2 : ⟪((K : ℝ) : ℂ) • ι_O w, v⟫_ℂ =
          ((K : ℝ) : ℂ) * ((‖(w : V)‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_smul_left, Complex.conj_ofReal, hPO_adj_left,
          inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        push_cast; rfl
      simp only [B, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.id_apply, inner_add_left, map_add]
      change RCLike.re ⟪ι (H_eff u - ((ε : ℝ) : ℂ) • u), v⟫_ℂ +
          RCLike.re ⟪((K : ℝ) : ℂ) • ι_O w, v⟫_ℂ = _
      rw [h1, h2, map_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      simp only [RCLike.re_to_complex, Complex.ofReal_re]
    have hHv : RCLike.re ⟪(H₁ + ((J : ℝ) : ℂ) • H₂) v, v⟫_ℂ =
        RCLike.re ⟪H₁ (ι u), ι u⟫_ℂ + 2 * RCLike.re ⟪H₁ (ι u), ι_O w⟫_ℂ +
          RCLike.re ⟪H₁ (ι_O w), ι_O w⟫_ℂ + J * RCLike.re ⟪H₂ (ι_O w), ι_O w⟫_ℂ := by
      have hH2v : H₂ v = H₂ (ι_O w) := by
        conv_lhs => rw [hv]
        rw [map_add, hS_ker (ι u) u.2, zero_add]
      have hH2_uw : ⟪H₂ (ι_O w), ι u⟫_ℂ = 0 := by
        rw [h₂ (ι_O w) (ι u), hS_ker (ι u) u.2, inner_zero_right]
      have hH1_symm : RCLike.re ⟪H₁ (ι_O w), ι u⟫_ℂ = RCLike.re ⟪H₁ (ι u), ι_O w⟫_ℂ := by
        rw [h₁ (ι_O w) (ι u), ← inner_conj_symm (H₁ (ι u)) (ι_O w), RCLike.conj_re]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_smul_left,
        Complex.conj_ofReal, map_add]
      rw [hH2v]
      conv_lhs => rw [hv]
      simp only [map_add, inner_add_left, inner_add_right, hH2_uw, zero_add, hH1_symm,
        RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      ring
    have hcross : -ε * ‖(u : V)‖ ^ 2 - (K ^ 2 / ε) * ‖(w : V)‖ ^ 2 ≤
        2 * RCLike.re ⟪H₁ (ι u), ι_O w⟫_ℂ := by
      have hcs : |RCLike.re ⟪H₁ (ι u), ι_O w⟫_ℂ| ≤ K * ‖(u : V)‖ * ‖(w : V)‖ := by
        calc |RCLike.re ⟪H₁ (ι u), ι_O w⟫_ℂ|
            ≤ ‖⟪H₁ (ι u), ι_O w⟫_ℂ‖ := RCLike.abs_re_le_norm _
          _ ≤ ‖H₁ (ι u)‖ * ‖(w : V)‖ := norm_inner_le_norm _ _
          _ ≤ (K * ‖(u : V)‖) * ‖(w : V)‖ :=
              mul_le_mul_of_nonneg_right (hnorm (ι u)) (norm_nonneg _)
      have hneg_cs : -(2 * K * ‖(u : V)‖ * ‖(w : V)‖) ≤ 2 * RCLike.re ⟪H₁ (ι u), ι_O w⟫_ℂ := by
        linarith [(abs_le.mp hcs).1]
      have hsq : 0 ≤ (Real.sqrt ε * ‖(u : V)‖ - (K / Real.sqrt ε) * ‖(w : V)‖) ^ 2 := sq_nonneg _
      have hsq_exp : (Real.sqrt ε * ‖(u : V)‖ - (K / Real.sqrt ε) * ‖(w : V)‖) ^ 2 =
          ε * ‖(u : V)‖ ^ 2 - 2 * K * ‖(u : V)‖ * ‖(w : V)‖ + (K ^ 2 / ε) * ‖(w : V)‖ ^ 2 := by
        have hsqε : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
        have hsqrt_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
        field_simp [hsqrt_ne]
        rw [hsqε]
        ring
      linarith
    have hww : -(K * ‖(w : V)‖ ^ 2) ≤ RCLike.re ⟪H₁ (ι_O w), ι_O w⟫_ℂ := by
      have hcs : |RCLike.re ⟪H₁ (ι_O w), ι_O w⟫_ℂ| ≤ K * ‖(w : V)‖ ^ 2 := by
        calc |RCLike.re ⟪H₁ (ι_O w), ι_O w⟫_ℂ|
            ≤ ‖⟪H₁ (ι_O w), ι_O w⟫_ℂ‖ := RCLike.abs_re_le_norm _
          _ ≤ ‖H₁ (ι_O w)‖ * ‖(w : V)‖ := norm_inner_le_norm _ _
          _ ≤ (K * ‖(w : V)‖) * ‖(w : V)‖ :=
              mul_le_mul_of_nonneg_right (hnorm (ι_O w)) (norm_nonneg _)
          _ = K * ‖(w : V)‖ ^ 2 := by ring
      linarith [(abs_le.mp hcs).1]
    have hH2w : J * Δ * ‖(w : V)‖ ^ 2 ≤ J * RCLike.re ⟪H₂ (ι_O w), ι_O w⟫_ℂ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hgap (ι_O w) w.2) hJ.le
    have hcoeff : (2 * K + K ^ 2 / ε) * ‖(w : V)‖ ^ 2 ≤ J * Δ * ‖(w : V)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcond (sq_nonneg _)
    rw [hBv, hHv]
    linarith
  -- Compute the ascending eigenvalues of the block-diagonal operator `B`.
  have hB_eq : ∀ i : Fin N,
      nthMinEigenvalue hB_symm hN i =
        if h : i.val < M then nthMinEigenvalue hHeff hM ⟨i.val, h⟩ - ε else K := by
    let bS := (isSymmetric_neg hHeff).eigenvectorBasis hM
    let E_S : Fin M → ℝ := nthMinEigenvalue hHeff hM
    have hES_mono : Monotone E_S := nthMinEigenvalue_mono hHeff hM
    have hES_le_K (i : Fin M) : E_S i ≤ K := by
      have heig : H_eff (bS i) = ((E_S i : ℝ) : ℂ) • bS i := by
        have h := (isSymmetric_neg hHeff).apply_eigenvectorBasis hM i
        have h1 := congrArg Neg.neg h
        simp only [LinearMap.neg_apply, neg_neg] at h1
        rw [h1, ← neg_smul, ← RCLike.ofReal_neg]
        rfl
      have hnorm_b : ‖bS i‖ = 1 := bS.orthonormal.1 i
      have h1 : E_S i = RCLike.re ⟪H₁ (ι (bS i)), ι (bS i)⟫_ℂ := by
        have : ⟪H_eff (bS i), bS i⟫_ℂ = ((E_S i : ℝ) : ℂ) := by
          rw [heig, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
            hnorm_b]; simp
        have hre := congrArg RCLike.re this
        simp only [RCLike.re_to_complex, Complex.ofReal_re] at hre
        rw [← hre]
        change RCLike.re ⟪ι.toLinearMap.adjoint (H₁ (ι (bS i))), bS i⟫_ℂ = _
        rw [LinearMap.adjoint_inner_left]; rfl
      rw [h1]
      calc RCLike.re ⟪H₁ (ι (bS i)), ι (bS i)⟫_ℂ
          ≤ ‖⟪H₁ (ι (bS i)), ι (bS i)⟫_ℂ‖ := RCLike.re_le_norm _
        _ ≤ ‖H₁ (ι (bS i))‖ * ‖ι (bS i)‖ := norm_inner_le_norm _ _
        _ ≤ (K * ‖ι (bS i)‖) * ‖ι (bS i)‖ :=
            mul_le_mul_of_nonneg_right (hnorm _) (norm_nonneg _)
        _ = K := by rw [ι.norm_map, hnorm_b]; ring
    have hO_dim : Module.finrank ℂ Sᗮ = N - M := by
      have hsum := Submodule.finrank_add_finrank_orthogonal S
      omega
    let bO : OrthonormalBasis (Fin (N - M)) ℂ Sᗮ := stdOrthonormalBasis ℂ Sᗮ |>.reindex
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_fin, hO_dim]))
    let vec : Fin N → V := fun i =>
      if h : i.val < M then ι (bS ⟨i.val, h⟩) else ι_O (bO ⟨i.val - M, by omega⟩)
    let val : Fin N → ℝ := fun i =>
      if h : i.val < M then E_S ⟨i.val, h⟩ - ε else K
    have horth : Orthonormal ℂ vec := by
      rw [orthonormal_iff_ite]; intro i j
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl]; dsimp only [vec]
        split_ifs with hi
        · rw [ι.inner_map_map, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), bS.orthonormal.1]; simp
        · rw [ι_O.inner_map_map, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), bO.orthonormal.1]; simp
      · rw [ite_eq_right hij]
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        dsimp only [vec]
        split_ifs with hi hj hj'
        · rw [ι.inner_map_map]
          exact bS.orthonormal.2 (by simp only [ne_eq, Fin.mk.injEq]; exact hne)
        · exact (Submodule.mem_orthogonal _ _).mp (bO _).2 _ (bS _).2
        · rw [← inner_conj_symm]
          have h0 : ⟪ι (bS ⟨j.val, hj'⟩), ι_O (bO ⟨i.val - M, by omega⟩)⟫_ℂ = 0 :=
            (Submodule.mem_orthogonal _ _).mp (bO _).2 _ (bS _).2
          rw [h0, map_zero]
        · rw [ι_O.inner_map_map]
          exact bO.orthonormal.2 (by simp only [ne_eq, Fin.mk.injEq]; omega)
    let wBasis : OrthonormalBasis (Fin N) ℂ V :=
      OrthonormalBasis.mkOfOrthogonalEqBot horth (by
        rw [Submodule.orthogonal_eq_bot_iff]
        exact Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin, hN]))
    have hval_mono : Monotone val := by
      intro i j hij
      have hle : i.val ≤ j.val := hij
      dsimp only [val]
      by_cases hi : i.val < M
      · rw [dite_eq_left hi]
        by_cases hj : j.val < M
        · rw [dite_eq_left hj]
          exact sub_le_sub_right (hES_mono (by rw [Fin.le_def]; exact hle)) ε
        · rw [dite_eq_right hj]
          linarith [hES_le_K ⟨i.val, hi⟩]
      · rw [dite_eq_right hi, dite_eq_right (by omega)]
    have hBeig (i : Fin N) : B (wBasis i) = ((val i : ℝ) : ℂ) • wBasis i := by
      have hw : wBasis i = vec i := by simp [wBasis]
      rw [hw]; dsimp only [vec, val]
      by_cases hi : i.val < M
      · rw [dite_eq_left hi, dite_eq_left hi]
        have hHeff_b : H_eff (bS ⟨i.val, hi⟩) = ((E_S ⟨i.val, hi⟩ : ℝ) : ℂ) • bS ⟨i.val, hi⟩ := by
          have h := (isSymmetric_neg hHeff).apply_eigenvectorBasis hM ⟨i.val, hi⟩
          have h1 := congrArg Neg.neg h
          simp only [LinearMap.neg_apply, neg_neg] at h1
          rw [h1, ← neg_smul, ← RCLike.ofReal_neg]
          rfl
        simp only [B, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, LinearMap.id_apply, hPS_self, hPO_orth, map_zero, smul_zero,
          add_zero, hHeff_b, Complex.ofReal_sub, sub_smul, map_sub, map_smul]; rfl
      · rw [dite_eq_right hi, dite_eq_right hi]
        simp only [B, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.smul_apply, hPS_orth, map_zero, zero_add, hPO_self]; rfl
    have hBevals := nthMinEigenvalue_eq_of_eigenbasis hB_symm hN wBasis hval_mono hBeig
    intro i
    rw [hBevals]
  intro i
  rw [← hB_eq i]
  exact nthMinEigenvalue_le_of_le hB_symm hHtot hN hB_le i

/-- **Generalized Eigenvalue Projection Lemma** (Kempe–Kitaev–Regev / Kitaev Lemma 14.3, extended
to every low-lying eigenvalue `λ_k`, `k < dim S`):
Let `H₁, H₂ : V →ₗ[ℂ] V` be symmetric with `S = ker H₂`, spectral gap `Δ > 0` of `H₂` on `Sᗮ`,
norm bound `‖H₁ v‖ ≤ K ‖v‖`, and coupling `J > 0` satisfying `2 K + K² / ε ≤ J Δ` (`ε > 0`).
Then for every `k : Fin M` (`M = finrank ℂ S`),
`λ_k(H₁|_S) - ε ≤ λ_k(H₁ + J H₂) ≤ λ_k(H₁|_S)`. -/
theorem projectionLemma_nthMinEigenvalue [CompleteSpace V] {H₁ H₂ : V →ₗ[ℂ] V} {N M : ℕ}
    (h₁ : H₁.IsSymmetric) (h₂ : H₂.IsSymmetric)
    (hN : Module.finrank ℂ V = N)
    (S : Submodule ℂ V) (hM : Module.finrank ℂ S = M)
    (hS_ker : ∀ u ∈ S, H₂ u = 0)
    {Δ K J ε : ℝ} (hJ : 0 < J) (hε : 0 < ε)
    (hgap : ∀ w ∈ Sᗮ, Δ * ‖w‖ ^ 2 ≤ RCLike.re ⟪H₂ w, w⟫_ℂ)
    (hnorm : ∀ v : V, ‖H₁ v‖ ≤ K * ‖v‖)
    (hcond : 2 * K + K ^ 2 / ε ≤ J * Δ) :
    let ι : S →ₗᵢ[ℂ] V := S.subtypeₗᵢ
    let H_eff : S →ₗ[ℂ] S := ι.toLinearMap.adjoint ∘ₗ H₁ ∘ₗ ι.toLinearMap
    have hHeff : H_eff.IsSymmetric := fun a b => by
      change ⟪ι.toLinearMap.adjoint (H₁ (ι a)), b⟫_ℂ = ⟪a, ι.toLinearMap.adjoint (H₁ (ι b))⟫_ℂ
      rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
      exact h₁ (ι a) (ι b)
    have hHtot : (H₁ + ((J : ℝ) : ℂ) • H₂).IsSymmetric := by
      refine h₁.add fun a b => ?_
      simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, h₂ a b]
    have hMN : M ≤ N := hM ▸ hN ▸ Submodule.finrank_le S
    ∀ k : Fin M,
      nthMinEigenvalue hHeff hM k - ε ≤
        nthMinEigenvalue hHtot hN (Fin.castLE hMN k) ∧
      nthMinEigenvalue hHtot hN (Fin.castLE hMN k) ≤
        nthMinEigenvalue hHeff hM k := by
  intro ι H_eff hHeff hHtot hMN k
  have hlower := projectionLemma_lower_all h₁ h₂ hN S hM hS_ker hJ hε hgap hnorm hcond
    (Fin.castLE hMN k)
  simp only [Fin.val_castLE, k.isLt, ↓reduceDIte] at hlower
  have hupper : nthMinEigenvalue hHtot hN (Fin.castLE hMN k) ≤ nthMinEigenvalue hHeff hM k := by
    unfold nthMinEigenvalue
    refine neg_le_neg ((isSymmetric_neg hHtot).eigenvalues_le_eigenvalues_of_isometry
      (isSymmetric_neg hHeff) hN hM ι (fun x => ?_) hMN k)
    simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, inner_neg_left,
      inner_add_left, inner_smul_left, hS_ker (ι x) x.2, inner_zero_left, mul_zero, add_zero]
    change -⟪ι.toLinearMap.adjoint (H₁ (ι x)), x⟫_ℂ = -⟪H₁ (ι x), ι x⟫_ℂ
    rw [LinearMap.adjoint_inner_left]; rfl
  exact ⟨hlower, hupper⟩

/-- **Projection Lemma lower bound above `dim S`**: under the same hypotheses as
`projectionLemma_nthMinEigenvalue`, every eigenvalue `λ_i(H₁ + J H₂)` with `dim S ≤ i` satisfies
`K ≤ λ_i(H₁ + J H₂)`. -/
theorem projectionLemma_ge_of_le [CompleteSpace V] {H₁ H₂ : V →ₗ[ℂ] V} {N M : ℕ}
    (h₁ : H₁.IsSymmetric) (h₂ : H₂.IsSymmetric)
    (hN : Module.finrank ℂ V = N)
    (S : Submodule ℂ V) (hM : Module.finrank ℂ S = M)
    (hS_ker : ∀ u ∈ S, H₂ u = 0)
    {Δ K J ε : ℝ} (hJ : 0 < J) (hε : 0 < ε)
    (hgap : ∀ w ∈ Sᗮ, Δ * ‖w‖ ^ 2 ≤ RCLike.re ⟪H₂ w, w⟫_ℂ)
    (hnorm : ∀ v : V, ‖H₁ v‖ ≤ K * ‖v‖)
    (hcond : 2 * K + K ^ 2 / ε ≤ J * Δ) :
    have hHtot : (H₁ + ((J : ℝ) : ℂ) • H₂).IsSymmetric := by
      refine h₁.add fun a b => ?_
      simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, h₂ a b]
    ∀ i : Fin N, M ≤ i.val → K ≤ nthMinEigenvalue hHtot hN i := by
  intro hHtot i hi
  have hlower := projectionLemma_lower_all h₁ h₂ hN S hM hS_ker hJ hε hgap hnorm hcond i
  rwa [dite_eq_right (by omega : ¬i.val < M)] at hlower

end SpectralTheory

/-! ### 1-D Unique and Poly-Gapped Local Hamiltonian Promise Problems -/

/-- Well-formedness and promise-scale validity of a `OneDLocalHamInst d`. -/
@[expose] def OneDLocalHamInst.IsValid {d : ℕ} (inst : OneDLocalHamInst d) : Prop :=
  1 ≤ inst.terms.length ∧
  0 < inst.invGap ∧
  (1 : ℝ) / (inst.invGap : ℝ) ≤ (inst.b : ℝ) - (inst.a : ℝ) ∧
  ∀ j : Fin inst.terms.length, termNormBound inst.terms[j] ≤ (inst.normCap : ℚ)

theorem OneDLocalHamInst.two_le_sites {d : ℕ} {inst : OneDLocalHamInst d}
    (hv : inst.IsValid) : 2 ≤ inst.sites := by
  have := hv.1; unfold OneDLocalHamInst.sites; omega

theorem OneDLocalHamInst.one_lt_dim {d : ℕ} (hd : 2 ≤ d) {inst : OneDLocalHamInst d}
    (hv : inst.IsValid) : 1 < d ^ inst.sites := by
  have hs := inst.two_le_sites hv
  have h2 : 2 ^ 2 ≤ d ^ inst.sites :=
    (Nat.pow_le_pow_left hd 2).trans (Nat.pow_le_pow_right (by omega) hs)
  omega

/-- **Definition (`unique_qma.tex:976-978`)**: The 1-D Unique Local Hamiltonian problem `OneDULH d`
for `d ≥ 2`. -/
@[expose] noncomputable def OneDULH (d : ℕ) (hd : 2 ≤ d) : PromiseProblem (OneDLocalHamInst d) where
  yes := { inst | ∃ hv : inst.IsValid,
    let hH := isSymmetric_evalOneDHam inst
    let hN := finrank_qudits inst.sites d
    let hdim := inst.one_lt_dim hd hv
    minEigenvalue hH hN (by omega) ≤ (inst.a : ℝ) ∧
    (inst.b : ℝ) < secondMinEigenvalue hH hN hdim }
  no := { inst | ∃ hv : inst.IsValid,
    let hH := isSymmetric_evalOneDHam inst
    let hN := finrank_qudits inst.sites d
    let hdim := inst.one_lt_dim hd hv
    (inst.b : ℝ) < minEigenvalue hH hN (by omega) }
  disjoint := by
    rw [Set.disjoint_left]
    rintro inst ⟨hv, ha, _⟩ ⟨_, hb⟩
    have hg : (0 : ℝ) < 1 / (inst.invGap : ℝ) :=
      div_pos zero_lt_one (Nat.cast_pos.mpr hv.2.1)
    have hab : (inst.a : ℝ) < (inst.b : ℝ) := by linarith [hv.2.2.1]
    linarith

/-- Well-formedness and promise-scale validity of a `OneDPGLHInst d`. -/
@[expose] def OneDPGLHInst.IsValid {d : ℕ} (inst : OneDPGLHInst d) : Prop :=
  inst.ham.IsValid ∧ (1 : ℝ) / (inst.ham.invGap : ℝ) ≤ (inst.delta : ℝ)

/-- **Definition (`unique_qma.tex:1001-1003`)**: The 1-D Poly-Gapped Local Hamiltonian problem
`OneDPGLH d` for `d ≥ 2`. -/
@[expose] noncomputable def OneDPGLH (d : ℕ) (hd : 2 ≤ d) : PromiseProblem (OneDPGLHInst d) where
  yes := { inst | ∃ hv : inst.IsValid,
    let hH := isSymmetric_evalOneDHam inst.ham
    let hN := finrank_qudits inst.ham.sites d
    let hdim := inst.ham.one_lt_dim hd hv.1
    minEigenvalue hH hN (by omega) ≤ (inst.ham.a : ℝ) ∧
    (inst.delta : ℝ) <
      secondMinEigenvalue hH hN hdim - minEigenvalue hH hN (by omega) }
  no := { inst | ∃ hv : inst.IsValid,
    let hH := isSymmetric_evalOneDHam inst.ham
    let hN := finrank_qudits inst.ham.sites d
    let hdim := inst.ham.one_lt_dim hd hv.1
    (inst.ham.b : ℝ) < minEigenvalue hH hN (by omega) ∧
    (inst.delta : ℝ) <
      secondMinEigenvalue hH hN hdim - minEigenvalue hH hN (by omega) }
  disjoint := by
    rw [Set.disjoint_left]
    rintro inst ⟨hv, ha, _⟩ ⟨_, hb, _⟩
    have hg : (0 : ℝ) < 1 / (inst.ham.invGap : ℝ) :=
      div_pos zero_lt_one (Nat.cast_pos.mpr hv.1.2.1)
    have hab : (inst.ham.a : ℝ) < (inst.ham.b : ℝ) := by linarith [hv.1.2.2.1]
    linarith

end Papers.arxiv_0810_4840
