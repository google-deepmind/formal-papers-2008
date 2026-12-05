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

public import Papers.arxiv_0810_4840.Defs
public import Papers.arxiv_0810_4840.MarriottWatrous
public import Papers.arxiv_0810_4840.MarriottWatrousBase

import CslibFrontier.Computability.Circuit.Quantum.Basic
import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Code
import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
import CslibFrontier.Computability.Circuit.Quantum.PhaseCode.Relabel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.UniformNat
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_0810_4840.Binomial
import Papers.arxiv_0810_4840.QCMABase
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Robustness of `UQMA`, Gap Amplification, and `PGQMA ⊆_R UQMA`

This module formalizes Section 6.1 (`unique_qma.tex:916-966`) and the randomized reduction
`PromisePGQMA ⊆_R PromiseUQMA` of Section 6.2 (`unique_qma.tex:1026-1027`) of Aharonov, Ben-Or,
Brandao, and Sattath (`arXiv:0810.4840`):

1. **Equivalence of `UQMA` definitions** (`unique_qma.tex:957-966`): the orthogonal-complement
   definition (`PromiseUQMA`) coincides with the Marriott–Watrous spectral definition
   (`PromiseUQMASpectral`).
2. **Marriott–Watrous gap amplification for `UQMA`** (`unique_qma.tex:1021, 1026`): any
   inverse-polynomial rational threshold separation `(a₂ / q, a₁ / q)` amplifies without increasing
   witness length to `(1 - 1 / (2 K), 1 / (2 K))` and in particular `(2/3, 1/3)`.
3. **`PromisePGQMA ⊆_R PromiseUQMA`** (`unique_qma.tex:1026`): uniform sampling over a `4 p(n)`-bin
   threshold grid starting at `1/3`, length-indexed query padding, and black-box
   `marriottWatrousVerifier`, together with the compiling counterexample `pgqma_grid_counterexample`
   for the source paper's unshifted `2/3 + j δ / 2` threshold grid at `λ₁ = 2/3`.

## Main definitions

- `PGQMAQuery`, `encPGQMAQuery`, `pgPadVerifier`: length-indexed padded queries and verifier for
  the `PromisePGQMA ⊆_R PromiseUQMA` randomized reduction.

## Main results

- `isUQMAVerifier_iff_isUQMASpectralVerifier`, `PromiseUQMA_eq_PromiseUQMASpectral`:
  Lemma (`unique_qma.tex:957-966`).
- `marriottWatrous_amplify_bounds`, `PromiseUQMAWith_subset_PromiseUQMA`:
  witness-preserving spectral gap amplification for `UQMA`.
- `PromisePGQMA_rpReducible_PromiseUQMA`, `PromisePGQMA_classRPReducible_PromiseUQMA`:
  randomized reduction `PromisePGQMA ⊆_R PromiseUQMA` (`unique_qma.tex:1026`).
- `pgqma_grid_counterexample`: compiling counterexample to the unshifted `2/3 + j δ / 2` grid.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Complexity Cslib.Probability Cslib.BitString Cslib.Quantum
  Turing.MultiTapeTM Finset
open scoped BigOperators

/-! ### Lemma (`unique_qma.tex:957-966`): Equivalence of `UQMA` Definitions -/

section UQMAEquiv

/-- Eigenvalue bounds `[0, 1]` for every eigenvalue of `V.acceptOp x`. -/
theorem eigenvalues_acceptOp_bounds (V : UniformPhaseVerifierFamily) (x : List Bool)
    (i : Fin (2 ^ V.witnessLength x.length)) :
    0 ≤ (V.isSymmetric_acceptOp x).eigenvalues (finrank_qubits (V.witnessLength x.length)) i ∧
    (V.isSymmetric_acceptOp x).eigenvalues (finrank_qubits (V.witnessLength x.length)) i ≤ 1 := by
  let l := V.witnessLength x.length
  let hQ := V.isSymmetric_acceptOp x
  let b := hQ.eigenvectorBasis (finrank_qubits l)
  have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
  have heq : hQ.eigenvalues (finrank_qubits l) i = V.acceptProb x (b i) := by
    rw [← V.re_inner_acceptOp x (b i), hQ.apply_eigenvectorBasis (finrank_qubits l) i,
      inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hnorm, RCLike.ofReal_one, one_pow,
      mul_one, RCLike.ofReal_re]
  rw [heq]
  exact ⟨V.acceptProb_nonneg x (b i), by simpa [hnorm] using V.acceptProb_le x (b i)⟩

/-- `topEigenvalue` of `V.acceptOp x` lies in `[0, 1]`. -/
theorem topEigenvalue_acceptOp_bounds (V : UniformPhaseVerifierFamily) (x : List Bool) :
    0 ≤ topEigenvalue (V.isSymmetric_acceptOp x) ∧
    topEigenvalue (V.isSymmetric_acceptOp x) ≤ 1 :=
  eigenvalues_acceptOp_bounds V x ⟨0, Nat.two_pow_pos _⟩

/-- `secondEigenvalue` of `V.acceptOp x` lies in `[0, 1]`. -/
theorem secondEigenvalue_acceptOp_bounds (V : UniformPhaseVerifierFamily) (x : List Bool) :
    0 ≤ secondEigenvalue (V.isSymmetric_acceptOp x) ∧
    secondEigenvalue (V.isSymmetric_acceptOp x) ≤ 1 := by
  by_cases h : 1 < 2 ^ V.witnessLength x.length
  · rw [secondEigenvalue_eq_of_one_lt _ h]
    exact eigenvalues_acceptOp_bounds V x ⟨1, h⟩
  · rw [secondEigenvalue_eq_zero_of_not_one_lt _ h]; norm_num

/-- Spectral expansion of `V.acceptProb x φ` in the eigenbasis of `V.acceptOp x`
(`unique_qma.tex:937-942`). -/
theorem acceptProb_eq_sum_eigenvalues (V : UniformPhaseVerifierFamily) (x : List Bool)
    (φ : Qubits (V.witnessLength x.length)) :
    V.acceptProb x φ =
      ∑ i : Fin (2 ^ V.witnessLength x.length),
        (V.isSymmetric_acceptOp x).eigenvalues (finrank_qubits (V.witnessLength x.length)) i *
          ‖((V.isSymmetric_acceptOp x).eigenvectorBasis
            (finrank_qubits (V.witnessLength x.length))).repr φ i‖ ^ 2 := by
  let hQ := V.isSymmetric_acceptOp x
  rw [← V.re_inner_acceptOp x φ, ← hQ φ φ]
  exact hQ.re_inner_apply_self_eq_sum_eigenvalues_mul_sq (finrank_qubits _) φ

/-- **Lemma (`unique_qma.tex:957-966`)**: for any nonnegative soundness threshold `s`,
`IsUQMAVerifier` (orthogonal-complement definition `def:uqma`) is equivalent to
`IsUQMASpectralVerifier` (Marriott–Watrous spectral definition `def:uqma_watrous`). -/
theorem isUQMAVerifier_iff_isUQMASpectralVerifier {α : Type} {enc : α ↪ List Bool}
    {c s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n)
    {V : UniformPhaseVerifierFamily} {Q : PromiseProblem α} :
    IsUQMAVerifier enc c s V Q ↔ IsUQMASpectralVerifier enc c s V Q := by
  constructor
  · intro hU a
    let x := enc a
    let l := V.witnessLength x.length
    let hQ := V.isSymmetric_acceptOp x
    let b := hQ.eigenvectorBasis (finrank_qubits l)
    let μ := hQ.eigenvalues (finrank_qubits l)
    have hparseval (φ : Qubits l) : ∑ i : Fin (2 ^ l), ‖b.repr φ i‖ ^ 2 = ‖φ‖ ^ 2 := by
      simp_rw [b.repr_apply_apply]
      exact b.sum_sq_norm_inner_right φ
    have hb_self (j : Fin (2 ^ l)) : inner ℂ (b j) (b j) = 1 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), b.orthonormal.1 j]; simp
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · obtain ⟨ψ, hψ_norm, hψ_acc, hψ_perp⟩ := (hU a).1 ha
      refine ⟨?_, ?_⟩
      · have hle : V.acceptProb x ψ ≤ topEigenvalue hQ := by
          rw [acceptProb_eq_sum_eigenvalues]
          calc ∑ i : Fin (2 ^ l), μ i * ‖b.repr ψ i‖ ^ 2
              ≤ ∑ i : Fin (2 ^ l), μ ⟨0, Nat.two_pow_pos l⟩ * ‖b.repr ψ i‖ ^ 2 := by
                refine Finset.sum_le_sum fun i _ =>
                  mul_le_mul_of_nonneg_right
                    (hQ.eigenvalues_antitone (finrank_qubits l) (Fin.zero_le i)) (sq_nonneg _)
            _ = μ ⟨0, Nat.two_pow_pos l⟩ * ∑ i : Fin (2 ^ l), ‖b.repr ψ i‖ ^ 2 :=
                (Finset.mul_sum _ _ _).symm
            _ = topEigenvalue hQ := by rw [hparseval ψ, hψ_norm, one_pow, mul_one]; rfl
        exact hψ_acc.trans hle
      · by_cases h1 : 1 < 2 ^ l
        · rw [secondEigenvalue_eq_of_one_lt _ h1]
          by_contra hgt
          push Not at hgt
          let i₀ : Fin (2 ^ l) := ⟨0, Nat.two_pow_pos l⟩
          let i₁ : Fin (2 ^ l) := ⟨1, h1⟩
          have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
          let α₀ : ℂ := inner ℂ ψ (b i₁)
          let α₁ : ℂ := inner ℂ ψ (b i₀)
          let w : Qubits l := α₀ • b i₀ - α₁ • b i₁
          have hw_perp : inner ℂ ψ w = 0 := by
            simp only [w, α₀, α₁, inner_sub_right, inner_smul_right]
            ring
          by_cases hw0 : w = 0
          · have hα0 : α₀ = 0 := by
              have h := congrArg (fun v => inner ℂ (b i₀) v) hw0
              simp only [w, inner_zero_right, inner_sub_right, inner_smul_right,
                hb_self i₀, b.orthonormal.2 hi01, mul_one, mul_zero, sub_zero] at h
              exact h
            have hbi1_acc : V.acceptProb x (b i₁) = μ i₁ := by
              rw [← V.re_inner_acceptOp x (b i₁), hQ.apply_eigenvectorBasis (finrank_qubits l) i₁,
                inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), b.orthonormal.1 i₁,
                RCLike.ofReal_one, one_pow, mul_one, RCLike.ofReal_re]
            have hle := hψ_perp (b i₁) (b.orthonormal.1 i₁) hα0
            linarith
          · have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
            let φ : Qubits l := ((‖w‖⁻¹ : ℝ) : ℂ) • w
            have hφ_norm : ‖φ‖ = 1 := by
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hwnorm_pos.le),
                inv_mul_cancel₀ hwnorm_pos.ne']
            have hφ_perp : inner ℂ ψ φ = 0 := by
              simp only [φ, inner_smul_right, hw_perp, mul_zero]
            have hw_repr (i : Fin (2 ^ l)) :
                b.repr w i = if i = i₀ then α₀ else if i = i₁ then -α₁ else 0 := by
              rw [b.repr_apply_apply]
              simp only [w, inner_sub_right, inner_smul_right]
              by_cases h0 : i = i₀
              · subst h0
                rw [ite_eq_left rfl, hb_self i₀, b.orthonormal.2 hi01,
                  mul_one, mul_zero, sub_zero]
              · rw [ite_eq_right h0]
                by_cases h1' : i = i₁
                · subst h1'
                  rw [ite_eq_left rfl, b.orthonormal.2 hi01.symm, hb_self i₁,
                    mul_zero, mul_one, zero_sub]
                · rw [ite_eq_right h1', b.orthonormal.2 h0, b.orthonormal.2 h1',
                    mul_zero, mul_zero, sub_self]
            have hw_acc : μ i₁ * ‖w‖ ^ 2 ≤ V.acceptProb x w := by
              rw [acceptProb_eq_sum_eigenvalues, ← hparseval w, Finset.mul_sum]
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases h0 : i = i₀
              · subst h0
                exact mul_le_mul_of_nonneg_right
                  (hQ.eigenvalues_antitone (finrank_qubits l) (Fin.zero_le i₁)) (sq_nonneg _)
              · by_cases h1' : i = i₁
                · subst h1'; exact le_rfl
                · rw [hw_repr i, ite_eq_right h0, ite_eq_right h1', norm_zero, zero_pow two_ne_zero,
                    mul_zero, mul_zero]
            have hφ_acc : μ i₁ ≤ V.acceptProb x φ := by
              rw [show φ = ((‖w‖⁻¹ : ℝ) : ℂ) • w from rfl, V.acceptProb_smul, Complex.norm_real,
                Real.norm_of_nonneg (inv_nonneg.mpr hwnorm_pos.le), inv_pow]
              have hsq : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hwnorm_pos
              rw [← div_eq_inv_mul, le_div_iff₀ hsq]
              exact hw_acc
            have hle := hψ_perp φ hφ_norm hφ_perp
            linarith
        · rw [secondEigenvalue_eq_zero_of_not_one_lt _ h1]; exact hs x.length
    · have htop : topEigenvalue hQ = V.acceptProb x (b ⟨0, Nat.two_pow_pos l⟩) := by
        rw [topEigenvalue_eq_eigenvalues_zero, ← V.re_inner_acceptOp x (b ⟨0, Nat.two_pow_pos l⟩),
          hQ.apply_eigenvectorBasis (finrank_qubits l) ⟨0, Nat.two_pow_pos l⟩,
          inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), b.orthonormal.1 _,
          RCLike.ofReal_one, one_pow, mul_one, RCLike.ofReal_re]
      rw [htop]
      exact (hU a).2 ha (b ⟨0, Nat.two_pow_pos l⟩) (b.orthonormal.1 _)
  · intro hS a
    let x := enc a
    let l := V.witnessLength x.length
    let hQ := V.isSymmetric_acceptOp x
    let b := hQ.eigenvectorBasis (finrank_qubits l)
    let μ := hQ.eigenvalues (finrank_qubits l)
    have hparseval (φ : Qubits l) : ∑ i : Fin (2 ^ l), ‖b.repr φ i‖ ^ 2 = ‖φ‖ ^ 2 := by
      simp_rw [b.repr_apply_apply]
      exact b.sum_sq_norm_inner_right φ
    refine ⟨fun ha => ?_, fun ha ψ hψ => ?_⟩
    · obtain ⟨htop, hsec⟩ := (hS a).1 ha
      let i₀ : Fin (2 ^ l) := ⟨0, Nat.two_pow_pos l⟩
      refine ⟨b i₀, b.orthonormal.1 i₀, ?_, fun φ hφ hperp => ?_⟩
      · have hacc : V.acceptProb x (b i₀) = topEigenvalue hQ := by
          rw [topEigenvalue_eq_eigenvalues_zero, ← V.re_inner_acceptOp x (b i₀),
            hQ.apply_eigenvectorBasis (finrank_qubits l) i₀,
            inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), b.orthonormal.1 i₀,
            RCLike.ofReal_one, one_pow, mul_one, RCLike.ofReal_re]
        rwa [hacc]
      · have hrepr0 : b.repr φ i₀ = 0 := by
          rw [b.repr_apply_apply]; exact hperp
        by_cases h1 : 1 < 2 ^ l
        · have hsec_eq : secondEigenvalue hQ = μ ⟨1, h1⟩ :=
            secondEigenvalue_eq_of_one_lt hQ h1
          rw [acceptProb_eq_sum_eigenvalues]
          calc ∑ i : Fin (2 ^ l), μ i * ‖b.repr φ i‖ ^ 2
              ≤ ∑ i : Fin (2 ^ l), secondEigenvalue hQ * ‖b.repr φ i‖ ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                by_cases hi0 : i = i₀
                · subst hi0; simp [hrepr0]
                · have hi1 : (⟨1, h1⟩ : Fin (2 ^ l)) ≤ i := by
                    rw [Fin.le_def]; change 1 ≤ i.val
                    have : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
                    omega
                  rw [hsec_eq]
                  exact mul_le_mul_of_nonneg_right
                    (hQ.eigenvalues_antitone (finrank_qubits l) hi1) (sq_nonneg _)
            _ = secondEigenvalue hQ * ∑ i : Fin (2 ^ l), ‖b.repr φ i‖ ^ 2 :=
                (Finset.mul_sum _ _ _).symm
            _ = secondEigenvalue hQ := by rw [hparseval φ, hφ, one_pow, mul_one]
            _ ≤ s x.length := hsec
        · have hnorm0 : ‖φ‖ ^ 2 = 0 := by
            rw [← hparseval φ]
            refine Finset.sum_eq_zero fun i _ => ?_
            have hi : i = i₀ := Fin.ext (by have := i.isLt; omega)
            subst hi; simp [hrepr0]
          rw [hφ, one_pow] at hnorm0
          norm_num at hnorm0
    · have htop := (hS a).2 ha
      rw [acceptProb_eq_sum_eigenvalues]
      calc ∑ i : Fin (2 ^ l), μ i * ‖b.repr ψ i‖ ^ 2
          ≤ ∑ i : Fin (2 ^ l), topEigenvalue hQ * ‖b.repr ψ i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right
                (hQ.eigenvalues_antitone (finrank_qubits l) (Fin.zero_le i)) (sq_nonneg _)
        _ = topEigenvalue hQ * ∑ i : Fin (2 ^ l), ‖b.repr ψ i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = topEigenvalue hQ := by rw [hparseval ψ, hψ, one_pow, mul_one]
        _ ≤ s x.length := htop

/-- **`PromiseUQMAWith c s = PromiseUQMASpectralWith c s`** for any nonnegative `s`. -/
theorem PromiseUQMAWith_eq_PromiseUQMASpectralWith {α : Type} {enc : α ↪ List Bool}
    {c s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) :
    PromiseUQMAWith c s enc = PromiseUQMASpectralWith c s enc := by
  ext Q
  exact exists_congr fun _ => isUQMAVerifier_iff_isUQMASpectralVerifier hs

/-- **Lemma (`unique_qma.tex:957-966`)**: `PromiseUQMA = PromiseUQMASpectral`. -/
theorem PromiseUQMA_eq_PromiseUQMASpectral {α : Type} {enc : α ↪ List Bool} :
    PromiseUQMA enc = PromiseUQMASpectral enc :=
  PromiseUQMAWith_eq_PromiseUQMASpectralWith fun _ => by norm_num

end UQMAEquiv

/-! ### Witness-Preserving Marriott–Watrous Gap Amplification for `UQMA` -/

section UQMAAmplification

/-- Integer-parameterized spectral amplification bounds for `marriottWatrousVerifier`: with
`m(n) = 2 * K(n) * q(n)^2` and `τ(n) = K(n) * q(n) * (a₁(n) + a₂(n))`, eigenvalues `≥ a₂ / q` are
amplified to `≥ 1 - 1 / (2 K)` while eigenvalues `≤ a₁ / q` are pushed down to `≤ 1 / (2 K)`. -/
theorem marriottWatrous_amplify_bounds (V : UniformPhaseVerifierFamily)
    (a₁ a₂ q K : ℕ → ℕ)
    (ha₁ : ComputableInPolyTime a₁ encUnary encUnary)
    (ha₂ : ComputableInPolyTime a₂ encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hK : ComputableInPolyTime K encUnary encUnary)
    (hK_pos : ∀ n, 0 < K n) (ha_lt : ∀ n, a₁ n < a₂ n) (hq_pos : ∀ n, 0 < q n) :
    let m : ℕ → ℕ := fun n => 2 * K n * (q n) ^ 2
    let τ : ℕ → ℕ := fun n => K n * q n * (a₁ n + a₂ n)
    ∃ (hm : ComputableInPolyTime m encUnary encUnary)
      (hτ : ComputableInPolyTime τ encUnary encUnary),
      let V' := marriottWatrousVerifier V m τ hm hτ
      ∀ x : List Bool,
        (((a₂ x.length : ℝ) / (q x.length : ℝ) ≤ topEigenvalue (V.isSymmetric_acceptOp x)) →
          1 - (2 * (K x.length : ℝ))⁻¹ ≤ topEigenvalue (V'.isSymmetric_acceptOp x)) ∧
        ((topEigenvalue (V.isSymmetric_acceptOp x) ≤ (a₁ x.length : ℝ) / (q x.length : ℝ)) →
          topEigenvalue (V'.isSymmetric_acceptOp x) ≤ (2 * (K x.length : ℝ))⁻¹) ∧
        ((secondEigenvalue (V.isSymmetric_acceptOp x) ≤ (a₁ x.length : ℝ) / (q x.length : ℝ)) →
          secondEigenvalue (V'.isSymmetric_acceptOp x) ≤ (2 * (K x.length : ℝ))⁻¹) := by
  intro m τ
  have hm : ComputableInPolyTime m encUnary encUnary := by unfold m; fun_prop
  have hτ : ComputableInPolyTime τ encUnary encUnary := by unfold τ; fun_prop
  refine ⟨hm, hτ, fun x => ⟨fun htop_ge => ?_, fun htop_le => ?_, fun hsec_le => ?_⟩⟩
  · rw [topEigenvalue_marriottWatrous]
    have hb := topEigenvalue_acceptOp_bounds V x
    exact one_sub_le_binomTail_of_div_le (hK_pos x.length) (ha_lt x.length) (hq_pos x.length)
      hb.1 hb.2 htop_ge
  · rw [topEigenvalue_marriottWatrous]
    have hb := topEigenvalue_acceptOp_bounds V x
    exact binomTail_le_of_le_div (hK_pos x.length) (ha_lt x.length) (hq_pos x.length)
      hb.1 hb.2 htop_le
  · rw [secondEigenvalue_marriottWatrous]
    split_ifs with h1
    · have hb := secondEigenvalue_acceptOp_bounds V x
      exact binomTail_le_of_le_div (hK_pos x.length) (ha_lt x.length) (hq_pos x.length)
        hb.1 hb.2 hsec_le
    · positivity

/-- **Witness-preserving gap amplification for `UQMA`** (`unique_qma.tex:1026`): any `UQMA` verifier
with unary polynomial-time rational thresholds `a₁ / q < a₂ / q` amplifies to `(2/3, 1/3)`. -/
theorem PromiseUQMAWith_subset_PromiseUQMA {α : Type} {enc : α ↪ List Bool}
    (a₁ a₂ q : ℕ → ℕ)
    (ha₁ : ComputableInPolyTime a₁ encUnary encUnary)
    (ha₂ : ComputableInPolyTime a₂ encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (ha_lt : ∀ n, a₁ n < a₂ n) (hq_pos : ∀ n, 0 < q n) :
    PromiseUQMAWith (fun n => (a₂ n : ℝ) / (q n : ℝ))
      (fun n => (a₁ n : ℝ) / (q n : ℝ)) enc ⊆ PromiseUQMA enc := by
  rw [PromiseUQMAWith_eq_PromiseUQMASpectralWith (fun n => by positivity),
    PromiseUQMA_eq_PromiseUQMASpectral]
  rintro Q ⟨V, hV⟩
  obtain ⟨hm, hτ, hamp⟩ := marriottWatrous_amplify_bounds V a₁ a₂ q (fun _ => 2)
    ha₁ ha₂ hq (ComputableInPolyTime.const 2) (fun _ => by omega) ha_lt hq_pos
  refine ⟨marriottWatrousVerifier V _ _ hm hτ, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := (hV a).1 ha
    obtain ⟨hhi, _, hlo⟩ := hamp (enc a)
    have h23 : (2 / 3 : ℝ) ≤ 1 - (2 * ((2 : ℕ) : ℝ))⁻¹ := by norm_num
    have h13 : (2 * ((2 : ℕ) : ℝ))⁻¹ ≤ 1 / 3 := by norm_num
    exact ⟨h23.trans (hhi h1), (hlo h2).trans h13⟩
  · obtain ⟨_, hlo, _⟩ := hamp (enc a)
    have h13 : (2 * ((2 : ℕ) : ℝ))⁻¹ ≤ 1 / 3 := by norm_num
    exact (hlo ((hV a).2 ha)).trans h13

end UQMAAmplification

/-! ### Randomized Reduction `PromisePGQMA ⊆_R PromiseUQMA` (`unique_qma.tex:1026`) -/

section PGQMAToUQMA

private theorem eval_poly_mono (p : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) :
    p.eval m ≤ p.eval n := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- Disjoint base offset `pgBaseLen p n = n * (4 * p(n) + n + 1)` indexing `PGQMA → UQMA`
padded queries by their exact bitstring length. -/
@[expose] def pgBaseLen (p : Polynomial ℕ) (n : ℕ) : ℕ :=
  n * (4 * p.eval n + n + 1)

/-- Exact length `pgBaseLen p n + n + j` of a padded query `(a, j)` with `|enc a| = n` and
`0 ≤ j < 4 * p(n)`. -/
@[expose] def pgQueryLen (p : Polynomial ℕ) (n j : ℕ) : ℕ :=
  pgBaseLen p n + n + j

private theorem pgBaseLen_strictMono (p : Polynomial ℕ) : StrictMono (pgBaseLen p) := by
  intro m n hmn
  have h1 : m + 1 ≤ n := hmn
  have hp : p.eval m ≤ p.eval n := eval_poly_mono p hmn.le
  unfold pgBaseLen
  nlinarith

private theorem pgQueryLen_lt_pgBaseLen_succ (p : Polynomial ℕ) {n j : ℕ}
    (hj : j < 4 * p.eval n) :
    pgQueryLen p n j < pgBaseLen p (n + 1) := by
  have hp : p.eval n ≤ p.eval (n + 1) := eval_poly_mono p (Nat.le_succ n)
  unfold pgQueryLen pgBaseLen
  nlinarith

/-- Recover the unique base input length `n` from `N = pgQueryLen p n j` in unary polytime. -/
@[expose] def pgRecoverN (p : Polynomial ℕ) (N : ℕ) : ℕ :=
  (List.range (N + 1)).countP fun k => decide (pgBaseLen p (k + 1) ≤ N)

/-- Recover the unique grid slot `j` from `N = pgQueryLen p n j` in unary polytime. -/
@[expose] def pgRecoverJ (p : Polynomial ℕ) (N : ℕ) : ℕ :=
  N - (pgBaseLen p (pgRecoverN p N) + pgRecoverN p N)

private theorem pgRecoverN_le (p : Polynomial ℕ) (N : ℕ) : pgRecoverN p N ≤ N := by
  unfold pgRecoverN
  have hN : decide (pgBaseLen p (N + 1) ≤ N) = false :=
    decide_eq_false (by unfold pgBaseLen; nlinarith)
  rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, hN]
  change (List.range N).countP _ + 0 ≤ N
  rw [Nat.add_zero]
  exact List.countP_le_length.trans_eq List.length_range

private theorem pgRecoverN_pgQueryLen (p : Polynomial ℕ) {n j : ℕ} (hj : j < 4 * p.eval n) :
    pgRecoverN p (pgQueryLen p n j) = n := by
  unfold pgRecoverN
  set N := pgQueryLen p n j
  have hn_le : n ≤ N := by unfold N pgQueryLen; omega
  have hiff : ∀ k ∈ List.range (N + 1),
      decide (pgBaseLen p (k + 1) ≤ N) = true ↔ decide (k < n) = true := by
    intro k _
    simp only [decide_eq_true_eq]
    constructor
    · intro hle
      by_contra hge
      push Not at hge
      have h1 : pgBaseLen p (n + 1) ≤ pgBaseLen p (k + 1) :=
        (pgBaseLen_strictMono p).monotone (by omega)
      have h2 := pgQueryLen_lt_pgBaseLen_succ p hj
      omega
    · intro hlt
      have h1 : pgBaseLen p (k + 1) ≤ pgBaseLen p n :=
        (pgBaseLen_strictMono p).monotone (by omega)
      unfold N pgQueryLen; omega
  rw [List.countP_congr hiff, List.countP_eq_length_filter]
  have hnd : (List.range (N + 1)).Nodup := List.nodup_range
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  have hsub : ((List.range (N + 1)).filter fun k => decide (k < n)).toFinset = Finset.range n := by
    ext k; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Finset.mem_range]; omega
  rw [hsub, Finset.card_range]

private theorem pgRecoverJ_pgQueryLen (p : Polynomial ℕ) {n j : ℕ} (hj : j < 4 * p.eval n) :
    pgRecoverJ p (pgQueryLen p n j) = j := by
  unfold pgRecoverJ
  rw [pgRecoverN_pgQueryLen p hj]
  unfold pgQueryLen; omega

theorem computableInPolyTime_pgBaseLen (p : Polynomial ℕ) :
    ComputableInPolyTime (pgBaseLen p) encUnary encUnary := by
  have := ComputableInPolyTime.unary_eval p
  unfold pgBaseLen; fun_prop

theorem computableInPolyTime_pgRecoverN (p : Polynomial ℕ) :
    ComputableInPolyTime (pgRecoverN p) encUnary encUnary := by
  unfold pgRecoverN
  have hle : ComputableInPolyTime (fun z : ℕ × ℕ => decide (pgBaseLen p (z.2 + 1) ≤ z.1))
      (encPair encUnary encUnary) encBool := by
    have h1 := (computableInPolyTime_pgBaseLen p).comp
      (ComputableInPolyTime.unary_succ.comp (ComputableInPolyTime.snd encUnary encUnary))
    have h2 := ComputableInPolyTime.fst encUnary encUnary
    exact ComputableInPolyTime.unary_le.comp (h1.prod h2)
  exact ComputableInPolyTime.countPWithInput
    (ComputableInPolyTime.range.comp ComputableInPolyTime.unary_succ) hle

theorem computableInPolyTime_pgRecoverJ (p : Polynomial ℕ) :
    ComputableInPolyTime (pgRecoverJ p) encUnary encUnary := by
  have hN := computableInPolyTime_pgRecoverN p
  have hB := (computableInPolyTime_pgBaseLen p).comp hN
  unfold pgRecoverJ; fun_prop

/-- Query `(inst, slot)` for the `PromisePGQMA ⊆_R PromiseUQMA` threshold-guessing reduction. -/
@[ext]
structure PGQMAQuery {α : Type} (encA : α ↪ List Bool) (p : Polynomial ℕ) where
  /-- Original `PGQMA` instance. -/
  inst : α
  /-- Guessed threshold slot `0 ≤ slot < 4 * p(|encA inst|)`. -/
  slot : ℕ
  /-- Upper bound ensuring disjoint length blocks. -/
  slot_lt : slot < 4 * p.eval (encA inst).length

/-- Length-indexed bitstring encoding of `PGQMAQuery`: appends `pgQueryLen - n` false padding
bits to `encA inst` so that the exact bitstring length uniquely determines both `|encA inst|` and
`slot`. -/
@[expose] def encPGQMAQuery {α : Type} (encA : α ↪ List Bool) (p : Polynomial ℕ) :
    PGQMAQuery encA p ↪ List Bool where
  toFun q := encA q.inst ++
    List.replicate (pgQueryLen p (encA q.inst).length q.slot - (encA q.inst).length) false
  inj' q₁ q₂ h := by
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_replicate] at hlen
    have hle1 : (encA q₁.inst).length ≤ pgQueryLen p (encA q₁.inst).length q₁.slot := by
      unfold pgQueryLen; omega
    have hle2 : (encA q₂.inst).length ≤ pgQueryLen p (encA q₂.inst).length q₂.slot := by
      unfold pgQueryLen; omega
    rw [Nat.add_sub_of_le hle1, Nat.add_sub_of_le hle2] at hlen
    have hn : (encA q₁.inst).length = (encA q₂.inst).length := by
      have := congrArg (pgRecoverN p) hlen
      rwa [pgRecoverN_pgQueryLen p q₁.slot_lt, pgRecoverN_pgQueryLen p q₂.slot_lt] at this
    have hj : q₁.slot = q₂.slot := by
      have := congrArg (pgRecoverJ p) hlen
      rwa [pgRecoverJ_pgQueryLen p q₁.slot_lt, pgRecoverJ_pgQueryLen p q₂.slot_lt] at this
    have htake := congrArg (List.take (encA q₁.inst).length) h
    rw [List.take_left, hn, List.take_left] at htake
    exact PGQMAQuery.ext (encA.injective htake) hj

private theorem length_encPGQMAQuery {α : Type} (encA : α ↪ List Bool) (p : Polynomial ℕ)
    (q : PGQMAQuery encA p) :
    (encPGQMAQuery encA p q).length = pgQueryLen p (encA q.inst).length q.slot := by
  change (encA q.inst ++
    List.replicate
      (pgQueryLen p (encA q.inst).length q.slot - (encA q.inst).length) false).length = _
  simp only [List.length_append, List.length_replicate]
  unfold pgQueryLen; omega

/-- Wire relabeling embedding `V`'s `w`-qubit register onto `[0, n) ∪ [N, N + w - n)` inside
`N + w` qubits: input wires `0..n-1` stay in place, while witness and ancilla wires `n..w-1` shift
to `N..N + w - n - 1` so `V`'s witness occupies `[N, N + l)`. -/
@[expose] def pgPadWire (N n i : ℕ) : ℕ :=
  if i < n then i else N + (i - n)

private theorem pgPadWire_lt {N n w i : ℕ} (hi : i < w) : pgPadWire N n i < N + w := by
  unfold pgPadWire; split_ifs <;> omega

private theorem pgPadWire_inj {N n i j : ℕ} (hnN : n ≤ N)
    (h : pgPadWire N n i = pgPadWire N n j) : i = j := by
  unfold pgPadWire at h; split_ifs at h <;> omega

private def pgPadEmb {N n w : ℕ} (hnN : n ≤ N) : Fin w ↪ Fin (N + w) where
  toFun i := ⟨pgPadWire N n i.val, pgPadWire_lt i.isLt⟩
  inj' _ _ h := Fin.ext (pgPadWire_inj hnN (congrArg Fin.val h))

private theorem pgPadEmb_apply_val {N n w : ℕ} (hnN : n ≤ N) (i : Fin w) :
    ((pgPadEmb (w := w) hnN i : Fin (N + w)) : ℕ) = pgPadWire N n i.val := rfl

/-- Padded quantum verifier `pgPadVerifier p V` ignoring the trailing false-padding suffix of
`encPGQMAQuery encA p q` and running `V` on `encA q.inst` with identical acceptance operator. -/
def pgPadVerifier (p : Polynomial ℕ) (V : UniformPhaseVerifierFamily) :
    UniformPhaseVerifierFamily where
  width N := N + V.width (pgRecoverN p N)
  gates N :=
    let n := pgRecoverN p N
    (V.gates n).map (PhaseGateCode.relabel (pgPadWire N n)) ++
    if n = 0 ∧ 0 < N then (GateCode.swapCodes N).map fun g => (false, g) else []
  witnessLength N := V.witnessLength (pgRecoverN p N)
  computableInPolyTime_width := by
    have hN := computableInPolyTime_pgRecoverN p
    have hw := V.computableInPolyTime_width.comp hN
    fun_prop
  computableInPolyTime_gates := by
    have hN := computableInPolyTime_pgRecoverN p
    have hgs := V.computableInPolyTime_gates.comp hN
    have hrel : ComputableInPolyTime
        (fun N => (V.gates (pgRecoverN p N)).map
          (PhaseGateCode.relabel (pgPadWire N (pgRecoverN p N))))
        encUnary (encList encPhaseGateCode) := by
      have hr : ComputableInPolyTime
          (fun z : ℕ × PhaseGateCode =>
            PhaseGateCode.relabel (pgPadWire z.1 (pgRecoverN p z.1)) z.2)
          (encPair encUnary encPhaseGateCode) encPhaseGateCode := by
        have hp1 := ComputableInPolyTime.fst encUnary encPhaseGateCode
        have hp2 := ComputableInPolyTime.snd encUnary encPhaseGateCode
        have hb := (ComputableInPolyTime.fst encBool encGateCode).comp hp2
        have hg := (ComputableInPolyTime.snd encBool encGateCode).comp hp2
        have hkind :=
          (ComputableInPolyTime.fst encBool (encPair encUnary (encList encUnary))).comp hg
        have htgt := (ComputableInPolyTime.fst encUnary (encList encUnary)).comp
          ((ComputableInPolyTime.snd encBool (encPair encUnary (encList encUnary))).comp hg)
        have hctrls := (ComputableInPolyTime.snd encUnary (encList encUnary)).comp
          ((ComputableInPolyTime.snd encBool (encPair encUnary (encList encUnary))).comp hg)
        have hwire : ∀ {δ : Type} {eδ : δ ↪ List Bool} {fN fi : δ → ℕ},
            ComputableInPolyTime fN eδ encUnary → ComputableInPolyTime fi eδ encUnary →
            ComputableInPolyTime (fun z => pgPadWire (fN z) (pgRecoverN p (fN z)) (fi z))
              eδ encUnary := by
          intro δ eδ fN fi hfN hfi
          have := hN.comp hfN
          unfold pgPadWire; fun_prop
        have htgt' := hwire hp1 htgt
        have hctrls' : ComputableInPolyTime
            (fun z : ℕ × PhaseGateCode =>
              z.2.2.2.2.map (pgPadWire z.1 (pgRecoverN p z.1)))
            (encPair encUnary encPhaseGateCode) (encList encUnary) := by
          have hq1 := ComputableInPolyTime.fst (encPair encUnary encPhaseGateCode) encUnary
          have hq2 := ComputableInPolyTime.snd (encPair encUnary encPhaseGateCode) encUnary
          exact ComputableInPolyTime.mapWithInput hctrls (hwire (hp1.comp hq1) hq2)
        have hprod := hb.prod (hkind.prod (htgt'.prod hctrls'))
        convert hprod using 1
        funext z; rcases z with ⟨N, b, k, t, cs⟩; rfl
      exact ComputableInPolyTime.mapWithInput hgs hr
    have hcond : ComputableInPolyTime (fun N => decide (pgRecoverN p N = 0 ∧ 0 < N))
        encUnary encBool := by
      have h0 : ComputableInPolyTime (fun N => decide (pgRecoverN p N = 0)) encUnary encBool := by
        have hle := ComputableInPolyTime.unary_le.comp (hN.prod (ComputableInPolyTime.const 0))
        convert hle using 1; funext N; simp
      have hpos : ComputableInPolyTime (fun N => decide (0 < N)) encUnary encBool := by fun_prop
      have hand : ComputableInPolyTime (fun N => decide (pgRecoverN p N = 0) && decide (0 < N))
          encUnary encBool := by fun_prop
      convert hand using 1
    have hsw : ComputableInPolyTime
        (fun N => (GateCode.swapCodes N).map fun g => (false, g))
        encUnary (encList encPhaseGateCode) := by
      simp only [GateCode.swapCodes, GateCode.swapWireCodes]; fun_prop
    have hite := ComputableInPolyTime.ite' hcond hsw (ComputableInPolyTime.const [])
    have htail : ComputableInPolyTime
        (fun N => if pgRecoverN p N = 0 ∧ 0 < N then
          (GateCode.swapCodes N).map fun g => (false, g) else [])
        encUnary (encList encPhaseGateCode) := by
      convert hite using 1; funext N; by_cases h : pgRecoverN p N = 0 ∧ 0 < N <;> simp [h]
    exact ComputableInPolyTime.listAppend' hrel htail
  computableInPolyTime_witnessLength :=
    V.computableInPolyTime_witnessLength.comp (computableInPolyTime_pgRecoverN p)
  le_width N := Nat.le_add_right _ _
  width_pos N := Nat.lt_of_lt_of_le (V.width_pos _) (Nat.le_add_left _ _)
  add_witnessLength_le N := by
    have := V.add_witnessLength_le (pgRecoverN p N); omega
  wellFormed N c hc := by
    have hnN : pgRecoverN p N ≤ N := pgRecoverN_le p N
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      rw [← PhaseGateCode.isSome_toPlacedGate?_iff,
        PhaseGateCode.toPlacedGate?_relabel (pgPadEmb hnN) (pgPadWire N (pgRecoverN p N))
          (fun _ => rfl) (V.wellFormed _ c' hc')]
      simp [PhaseGateCode.isSome_toPlacedGate?_iff.mpr (V.wellFormed _ c' hc')]
    · split_ifs at hc with h0
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
        exact (GateCode.isClassical_swapCodes (N := N + V.width (pgRecoverN p N)) h0.2
          (by have := V.width_pos (pgRecoverN p N); omega) g hg).2
      · simp at hc

private noncomputable def qubitsCast {a b : ℕ} (h : a = b) : Qubits a ≃ₗᵢ[ℂ] Qubits b :=
  h ▸ LinearIsometryEquiv.refl ℂ (Qubits a)

/-- `pgPadVerifier p V` has the exact same acceptance probability as `V` on every `PGQMAQuery`. -/
private theorem acceptProb_pgPadVerifier {α : Type} (encA : α ↪ List Bool) (p : Polynomial ℕ)
    (V : UniformPhaseVerifierFamily) (q : PGQMAQuery encA p)
    (hEq : V.witnessLength (encA q.inst).length =
      (pgPadVerifier p V).witnessLength (encPGQMAQuery encA p q).length)
    (ψ : Qubits (V.witnessLength (encA q.inst).length)) :
    (pgPadVerifier p V).acceptProb (encPGQMAQuery encA p q) (qubitsCast hEq ψ) =
      V.acceptProb (encA q.inst) ψ := by
  let x := encA q.inst
  let n := x.length
  let N := (encPGQMAQuery encA p q).length
  have hN_eq : N = pgQueryLen p n q.slot := length_encPGQMAQuery encA p q
  have hrecN : pgRecoverN p N = n := hN_eq ▸ pgRecoverN_pgQueryLen p q.slot_lt
  have hnN : n ≤ N := by rw [hN_eq]; unfold pgQueryLen; omega
  let w := V.width n
  let l := V.witnessLength n
  have hw : 0 < w := V.width_pos n
  have hnl : n + l ≤ w := V.add_witnessLength_le n
  have hW0 : 0 < N + w := by omega
  let e : Fin w ↪ Fin (N + w) := pgPadEmb hnN
  let X0 : Fin (N + w) → Bool := inputState (N + w) (encPGQMAQuery encA p q)
  have hX0_comp : X0 ∘ e = inputState w x := by
    funext i
    rw [Function.comp_apply, ← readBit_fin X0, ← readBit_fin (inputState w x)]
    by_cases hi : i.val < n
    · have hval : (e i : ℕ) = i.val := by simp [e, pgPadEmb_apply_val, pgPadWire, hi]
      rw [hval, readBit_inputState (show N ≤ N + w by omega),
        readBit_inputState (V.le_width n)]
      change (encA q.inst ++
        List.replicate (pgQueryLen p n q.slot - n) false).getD i.val false = x.getD i.val false
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hi]
    · have hval : (e i : ℕ) = N + (i.val - n) := by simp [e, pgPadEmb_apply_val, pgPadWire, hi]
      rw [hval, readBit_inputState_of_le (show N ≤ N + (i.val - n) by omega),
        readBit_inputState_of_le (show n ≤ i.val by omega)]
  have hembed :
      embedState (blockEmb N (show N + l ≤ N + w by omega)) X0 ψ =
      embedState e X0 (embedState (V.witnessQubits n) (inputState w x) ψ) := by
    ext Y
    simp only [embedState_apply]
    by_cases hA1 : AgreeOff (blockEmb N (show N + l ≤ N + w by omega)) Y X0
    · have hA2 : AgreeOff e Y X0 := fun j hj => hA1 j fun k hk =>
        hj (V.witnessQubits n k) (Fin.ext (by
          rw [pgPadEmb_apply_val, pgPadWire]
          have hge : ¬ ((V.witnessQubits n k : Fin w) : ℕ) < n := by
            simp only [UniformPhaseVerifierFamily.witnessQubits_apply_val]; omega
          rw [ite_eq_right hge]
          simp only [UniformPhaseVerifierFamily.witnessQubits_apply_val] at hk ⊢
          have := congrArg Fin.val hk; simp only [blockEmb_apply_val] at this; omega))
      have hA3 : AgreeOff (V.witnessQubits n) (Y ∘ e) (inputState w x) := fun i hi => by
        rw [Function.comp_apply, ← hX0_comp, Function.comp_apply]
        refine hA1 (e i) fun k hk => hi k (Fin.ext ?_)
        have hval := congrArg Fin.val hk
        rw [pgPadEmb_apply_val, pgPadWire] at hval
        simp only [UniformPhaseVerifierFamily.witnessQubits_apply_val,
          blockEmb_apply_val] at hval ⊢
        split_ifs at hval <;> omega
      rw [ite_eq_left hA1, ite_eq_left hA2, ite_eq_left hA3]
      refine congrArg ψ.ofLp (funext fun k => ?_)
      simp only [Function.comp_apply]
      congr 1; apply Fin.ext
      rw [pgPadEmb_apply_val, pgPadWire]
      have hge : ¬ ((V.witnessQubits n k : Fin w) : ℕ) < n := by
        simp only [UniformPhaseVerifierFamily.witnessQubits_apply_val]; omega
      rw [ite_eq_right hge]
      simp only [UniformPhaseVerifierFamily.witnessQubits_apply_val, blockEmb_apply_val]; omega
    · rw [ite_eq_right hA1]
      by_cases hA2 : AgreeOff e Y X0
      · rw [ite_eq_left hA2, ite_eq_right]
        intro hA3
        apply hA1
        intro j hj
        by_cases hje : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hje
          have hi : ∀ k : Fin l, V.witnessQubits n k ≠ i := fun k hk => hj k (Fin.ext (by
            rw [← hk, pgPadEmb_apply_val, pgPadWire]
            have hge : ¬ ((V.witnessQubits n k : Fin w) : ℕ) < n := by
              simp only [UniformPhaseVerifierFamily.witnessQubits_apply_val]; omega
            rw [ite_eq_right hge]
            simp only [UniformPhaseVerifierFamily.witnessQubits_apply_val,
              blockEmb_apply_val]; omega))
          have := hA3 i hi
          rwa [Function.comp_apply, ← hX0_comp, Function.comp_apply] at this
        · push Not at hje
          exact hA2 j hje
      · rw [ite_eq_right hA2]
  have hcast_aux : ∀ (m : ℕ) (hm : m = n) (hEq' : V.witnessLength n = V.witnessLength m)
      (hnl' : N + V.witnessLength m ≤ N + V.width m),
      measureProb (Circuit.eval
        (Circuit.ofPhaseCodes (N + V.width m)
          ((V.gates m).map (PhaseGateCode.relabel (pgPadWire N m)) ++
            if m = 0 ∧ 0 < N then (GateCode.swapCodes N).map fun g => (false, g) else []))
        (embedState (blockEmb N hnl')
          (inputState (N + V.width m) (encPGQMAQuery encA p q))
          (qubitsCast hEq' ψ))) (accepting (N + V.width m)) =
      measureProb (Circuit.eval
        (Circuit.ofPhaseCodes (N + w)
          ((V.gates n).map (PhaseGateCode.relabel (pgPadWire N n)) ++
            if n = 0 ∧ 0 < N then (GateCode.swapCodes N).map fun g => (false, g) else []))
        (embedState (blockEmb N (show N + l ≤ N + w by omega)) X0 ψ)) (accepting (N + w)) := by
    intro m hm hEq' hnl'
    subst hm
    rfl
  have hcast_eq :
      (pgPadVerifier p V).acceptProb (encPGQMAQuery encA p q) (qubitsCast hEq ψ) =
      measureProb (Circuit.eval
        (Circuit.ofPhaseCodes (N + w)
          ((V.gates n).map (PhaseGateCode.relabel (pgPadWire N n)) ++
            if n = 0 ∧ 0 < N then (GateCode.swapCodes N).map fun g => (false, g) else []))
        (embedState (blockEmb N (show N + l ≤ N + w by omega)) X0 ψ)) (accepting (N + w)) :=
    hcast_aux (pgRecoverN p N) hrecN hEq _
  rw [hcast_eq, hembed]
  have hof_app : ∀ gs₁ gs₂ : List PhaseGateCode,
      Circuit.ofPhaseCodes (N + w) (gs₁ ++ gs₂) =
        Circuit.ofPhaseCodes (N + w) gs₁ ++ Circuit.ofPhaseCodes (N + w) gs₂ :=
    fun _ _ => List.filterMap_append
  have hrel :
      Circuit.ofPhaseCodes (N + w) ((V.gates n).map (PhaseGateCode.relabel (pgPadWire N n))) =
      (Circuit.ofPhaseCodes w (V.gates n)).mapWires e :=
    Circuit.ofPhaseCodes_map_relabel e (pgPadWire N n) (fun _ => rfl) (V.wellFormed n)
  rw [hof_app, Circuit.eval_append, hrel, Circuit.eval_mapWires_embedState]
  let Φ : Qubits w := Circuit.eval (Circuit.ofPhaseCodes w (V.gates n))
    (embedState (V.witnessQubits n) (inputState w x) ψ)
  by_cases h0 : n = 0 ∧ 0 < N
  · rw [ite_eq_left h0, Circuit.ofPhaseCodes_map]
    have hcl : GateCode.IsClassical (N + w) (GateCode.swapCodes N) :=
      GateCode.isClassical_swapCodes h0.2 (by omega)
    let σ : Equiv.Perm (Fin (N + w) → Bool) :=
      { toFun := GateCode.classicalRun (GateCode.swapCodes N)
        invFun := GateCode.classicalUnrun (GateCode.swapCodes N)
        left_inv := GateCode.classicalUnrun_classicalRun hcl
        right_inv := GateCode.classicalRun_classicalUnrun hcl }
    unfold measureProb
    have hcl_app (Y : Fin (N + w) → Bool) :
        (Circuit.eval (Circuit.ofCodes (N + w) (GateCode.swapCodes N))
          (embedState e X0 Φ)).ofLp Y = (embedState e X0 Φ).ofLp (σ.symm Y) :=
      Circuit.eval_ofCodes_apply hcl _ Y
    change ∑ Y ∈ accepting (N + w),
        ‖(Circuit.eval (Circuit.ofCodes (N + w) (GateCode.swapCodes N))
          (embedState e X0 Φ)).ofLp Y‖ ^ 2 = _
    simp_rw [hcl_app]
    rw [← Finset.univ_inter (accepting (N + w)), ← Finset.sum_ite_mem,
      Fintype.sum_equiv σ.symm
        (fun Y => if Y ∈ accepting (N + w) then ‖(embedState e X0 Φ).ofLp (σ.symm Y)‖ ^ 2 else 0)
        (fun Z => if σ Z ∈ accepting (N + w) then ‖(embedState e X0 Φ).ofLp Z‖ ^ 2 else 0)
        (fun Y => by simp)]
    have hterm (Z : Fin (N + w) → Bool) :
        (if σ Z ∈ accepting (N + w) then ‖(embedState e X0 Φ).ofLp Z‖ ^ 2 else 0) =
        if AgreeOff e Z X0 then
          if (Z ∘ e) ⟨0, hw⟩ = true then ‖Φ.ofLp (Z ∘ e)‖ ^ 2 else 0
        else 0 := by
      have hsig : σ Z ∈ accepting (N + w) ↔ (Z ∘ e) ⟨0, hw⟩ = true := by
        rw [mem_accepting hW0, ← readBit_of_lt (σ Z) hW0]
        change readBit (GateCode.classicalRun (GateCode.swapCodes N) Z) 0 = true ↔ _
        rw [GateCode.readBit_classicalRun_swapCodes h0.2 (by omega) Z,
          readBit_of_lt _ (show N < N + w by omega)]
        have he0 : (⟨N, by omega⟩ : Fin (N + w)) = e ⟨0, hw⟩ := by
          ext; rw [pgPadEmb_apply_val, pgPadWire, h0.1]; simp
        rw [he0]; rfl
      simp only [embedState_apply, hsig]
      by_cases hA : AgreeOff e Z X0 <;> simp [hA]
    simp_rw [hterm]
    rw [sum_agreeOff_comp e X0 (fun u => if u ⟨0, hw⟩ = true then ‖Φ.ofLp u‖ ^ 2 else 0)]
    change _ = ∑ u ∈ accepting w, ‖Φ.ofLp u‖ ^ 2
    rw [← Finset.univ_inter (accepting w), ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun u _ => by simp only [mem_accepting hw]
  · rw [ite_eq_right h0, Circuit.ofPhaseCodes, List.filterMap_nil, Circuit.eval_nil]
    have he0 : (⟨0, hW0⟩ : Fin (N + w)) = e ⟨0, hw⟩ := by
      ext; rw [pgPadEmb_apply_val, pgPadWire]
      by_cases hn0 : 0 < n
      · rw [ite_eq_left hn0]
      · have hn_eq : n = 0 := by omega
        have hN_eq0 : N = 0 := by omega
        simp [hn_eq, hN_eq0]
    change ∑ Y ∈ accepting (N + w), ‖(embedState e X0 Φ).ofLp Y‖ ^ 2 =
      ∑ u ∈ accepting w, ‖Φ.ofLp u‖ ^ 2
    rw [← Finset.univ_inter (accepting (N + w)), ← Finset.sum_ite_mem,
      ← Finset.univ_inter (accepting w), ← Finset.sum_ite_mem]
    have hterm (Z : Fin (N + w) → Bool) :
        (if Z ∈ accepting (N + w) then ‖(embedState e X0 Φ).ofLp Z‖ ^ 2 else 0) =
        if AgreeOff e Z X0 then
          if (Z ∘ e) ∈ accepting w then ‖Φ.ofLp (Z ∘ e)‖ ^ 2 else 0
        else 0 := by
      simp only [embedState_apply, mem_accepting hW0, mem_accepting hw, he0]
      by_cases hA : AgreeOff e Z X0 <;> simp [hA]
    simp_rw [hterm]
    exact sum_agreeOff_comp e X0 (fun u => if u ∈ accepting w then ‖Φ.ofLp u‖ ^ 2 else 0)

/-- `pgPadVerifier p V` has the exact same top and second eigenvalues as `V` on every `PGQMAQuery`.
-/
private theorem eigenvalues_pgPadVerifier {α : Type} (encA : α ↪ List Bool) (p : Polynomial ℕ)
    (V : UniformPhaseVerifierFamily) (q : PGQMAQuery encA p) :
    topEigenvalue ((pgPadVerifier p V).isSymmetric_acceptOp (encPGQMAQuery encA p q)) =
      topEigenvalue (V.isSymmetric_acceptOp (encA q.inst)) ∧
    secondEigenvalue ((pgPadVerifier p V).isSymmetric_acceptOp (encPGQMAQuery encA p q)) =
      secondEigenvalue (V.isSymmetric_acceptOp (encA q.inst)) := by
  have hlen : V.witnessLength (encA q.inst).length =
      (pgPadVerifier p V).witnessLength (encPGQMAQuery encA p q).length := by
    change V.witnessLength (encA q.inst).length =
      V.witnessLength (pgRecoverN p (encPGQMAQuery encA p q).length)
    rw [length_encPGQMAQuery, pgRecoverN_pgQueryLen p q.slot_lt]
  let l := V.witnessLength (encA q.inst).length
  let l' := (pgPadVerifier p V).witnessLength (encPGQMAQuery encA p q).length
  let hQ := V.isSymmetric_acceptOp (encA q.inst)
  let hQ' := (pgPadVerifier p V).isSymmetric_acceptOp (encPGQMAQuery encA p q)
  let ι : Qubits l ≃ₗᵢ[ℂ] Qubits l' := qubitsCast hlen
  have hquad (ψ : Qubits l) :
      inner ℂ (V.acceptOp (encA q.inst) ψ) ψ =
        inner ℂ ((pgPadVerifier p V).acceptOp (encPGQMAQuery encA p q) (ι ψ)) (ι ψ) := by
    have hre : RCLike.re (inner ℂ (V.acceptOp (encA q.inst) ψ) ψ) =
        RCLike.re
          (inner ℂ ((pgPadVerifier p V).acceptOp (encPGQMAQuery encA p q) (ι ψ)) (ι ψ)) := by
      rw [hQ ψ ψ, hQ' (ι ψ) (ι ψ), V.re_inner_acceptOp, (pgPadVerifier p V).re_inner_acceptOp]
      exact (acceptProb_pgPadVerifier encA p V q hlen ψ).symm
    have him1 : (inner ℂ (V.acceptOp (encA q.inst) ψ) ψ).im = 0 := by
      have hc : (starRingEnd ℂ) (inner ℂ (V.acceptOp (encA q.inst) ψ) ψ) =
          inner ℂ (V.acceptOp (encA q.inst) ψ) ψ := by rw [inner_conj_symm, hQ ψ ψ]
      have := congrArg Complex.im hc; simp only [Complex.conj_im] at this; linarith
    have him2 : (inner ℂ ((pgPadVerifier p V).acceptOp (encPGQMAQuery encA p q) (ι ψ)) (ι ψ)).im =
        0 := by
      have hc : (starRingEnd ℂ)
          (inner ℂ ((pgPadVerifier p V).acceptOp (encPGQMAQuery encA p q) (ι ψ)) (ι ψ)) =
          inner ℂ ((pgPadVerifier p V).acceptOp (encPGQMAQuery encA p q) (ι ψ)) (ι ψ) := by
        rw [inner_conj_symm, hQ' (ι ψ) (ι ψ)]
      have := congrArg Complex.im hc; simp only [Complex.conj_im] at this; linarith
    exact Complex.ext hre (by rw [him1, him2])
  have hll' : l = l' := hlen
  have hev (k : Fin (2 ^ l)) :
      hQ'.eigenvalues (finrank_qubits l') (Fin.cast (by rw [hll']) k) =
        hQ.eigenvalues (finrank_qubits l) k := by
    have hle1 := hQ'.eigenvalues_le_eigenvalues_of_isometry hQ (finrank_qubits l')
      (finrank_qubits l) ι.toLinearIsometry (fun ψ => hquad ψ) (by rw [hll']) k
    have hle2 := hQ'.eigenvalues_le_eigenvalues_of_isometry' hQ (finrank_qubits l')
      (finrank_qubits l) ι.toLinearIsometry (fun ψ => hquad ψ) (by rw [hll']) k
    have hsub0 : 2 ^ l' - 2 ^ l = 0 := by rw [hll', Nat.sub_self]
    have hcast1 : Fin.castLE (show 2 ^ l ≤ 2 ^ l' by rw [hll']) k = Fin.cast (by rw [hll']) k := by
      ext; rfl
    have hcast2 : Fin.cast (Nat.add_sub_of_le (show 2 ^ l ≤ 2 ^ l' by rw [hll']))
        (k.addNat (2 ^ l' - 2 ^ l)) = Fin.cast (by rw [hll']) k := by
      ext; simp [hsub0]
    rw [hcast1] at hle1; rw [hcast2] at hle2
    exact le_antisymm hle2 hle1
  refine ⟨?_, ?_⟩
  · simpa [topEigenvalue_eq_eigenvalues_zero] using hev ⟨0, Nat.two_pow_pos l⟩
  · by_cases h1 : 1 < 2 ^ l
    · have h1' : 1 < 2 ^ l' := by rwa [← hll']
      rw [secondEigenvalue_eq_of_one_lt _ h1', secondEigenvalue_eq_of_one_lt _ h1]
      simpa using hev ⟨1, h1⟩
    · have h1' : ¬ 1 < 2 ^ l' := by rwa [← hll']
      rw [secondEigenvalue_eq_zero_of_not_one_lt _ h1',
        secondEigenvalue_eq_zero_of_not_one_lt _ h1]

/-- **Lemma (`unique_qma.tex:1026`)**: `PromisePGQMA ⊆_R PromiseUQMA`. -/
theorem PromisePGQMA_rpReducible_PromiseUQMA {α : Type} {encA : α ↪ List Bool}
    {Q : PromiseProblem α} (hQ : Q ∈ PromisePGQMA encA) :
    ∃ (β : Type) (encB : β ↪ List Bool) (Q' : PromiseProblem β),
      Q' ∈ PromiseUQMA encB ∧ PolyRPReducible encA encB Q Q' := by
  obtain ⟨p, V, hp_pos, hV⟩ := hQ
  let Vpad := pgPadVerifier p V
  let a₁ : ℕ → ℕ := fun N => 2 * p.eval (pgRecoverN p N) + pgRecoverJ p N
  let a₂ : ℕ → ℕ := fun N => 2 * p.eval (pgRecoverN p N) + pgRecoverJ p N + 1
  let qDen : ℕ → ℕ := fun N => 6 * p.eval (pgRecoverN p N)
  have hrecN := computableInPolyTime_pgRecoverN p
  have hrecJ := computableInPolyTime_pgRecoverJ p
  have hp_pt := (ComputableInPolyTime.unary_eval p).comp hrecN
  have ha₁_pt : ComputableInPolyTime a₁ encUnary encUnary := by unfold a₁; fun_prop
  have ha₂_pt : ComputableInPolyTime a₂ encUnary encUnary := by unfold a₂; fun_prop
  have hqDen_pt : ComputableInPolyTime qDen encUnary encUnary := by unfold qDen; fun_prop
  obtain ⟨hm, hτ, hamp⟩ := marriottWatrous_amplify_bounds Vpad a₁ a₂ qDen (fun _ => 2)
    ha₁_pt ha₂_pt hqDen_pt (ComputableInPolyTime.const 2)
    (fun _ => by omega) (fun _ => by unfold a₁ a₂; omega)
    (fun N => by have := hp_pos (pgRecoverN p N); unfold qDen; omega)
  let V' := marriottWatrousVerifier Vpad _ _ hm hτ
  let encQ := encPGQMAQuery encA p
  let Q' : PromiseProblem (PGQMAQuery encA p) :=
    { yes := {q | (2 / 3 : ℝ) ≤ topEigenvalue (V'.isSymmetric_acceptOp (encQ q)) ∧
        secondEigenvalue (V'.isSymmetric_acceptOp (encQ q)) ≤ (1 / 3 : ℝ)}
      no := {q | topEigenvalue (V'.isSymmetric_acceptOp (encQ q)) ≤ (1 / 3 : ℝ)}
      disjoint := Set.disjoint_left.mpr fun q ⟨htop, _⟩ hno => by
        change topEigenvalue (V'.isSymmetric_acceptOp (encQ q)) ≤ (1 / 3 : ℝ) at hno
        linarith }
  have hQ'_mem : Q' ∈ PromiseUQMA encQ := by
    rw [PromiseUQMA_eq_PromiseUQMASpectral]
    exact ⟨V', fun q => ⟨id, id⟩⟩
  let mkQuery : α → ℕ → PGQMAQuery encA p := fun a j =>
    let bound := 4 * p.eval (encA a).length - 1
    ⟨a, min j bound, by have := hp_pos (encA a).length; omega⟩
  let R : α → ProbComp (PGQMAQuery encA p) := fun a => do
    let j ← ProbComp.sampleBoundedIndex (4 * p.eval (encA a).length - 1)
    return mkQuery a j
  have hR_ppt : IsPPTOn encA encQ R := by
    have hpn : ComputableInPolyTime (fun a => p.eval (encA a).length) encA encUnary :=
      (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length encA)
    have hbound : ComputableInPolyTime (fun a => 4 * p.eval (encA a).length - 1) encA encUnary := by
      fun_prop
    have hsamp : IsPPTOn encA encUnary
        (fun a => ProbComp.sampleBoundedIndex (4 * p.eval (encA a).length - 1)) :=
      isPPTOn_sampleBoundedIndex hbound
    have hmk : ComputableInPolyTime (fun z : α × ℕ => mkQuery z.1 z.2)
        (encPair encA encUnary) encQ := by
      have hp1 := ComputableInPolyTime.fst encA encUnary
      have hp2 := ComputableInPolyTime.snd encA encUnary
      have hencA_bits : ComputableInPolyTime (fun z : α × ℕ => encA z.1)
          (encPair encA encUnary) encBits :=
        (ComputableInPolyTime.id' (encIn := encA)).comp hp1
      have hn_pt : ComputableInPolyTime (fun z : α × ℕ => (encA z.1).length)
          (encPair encA encUnary) encUnary :=
        ComputableInPolyTime.length_bits_comp hencA_bits
      have hb_pt : ComputableInPolyTime (fun z : α × ℕ => 4 * p.eval (encA z.1).length - 1)
          (encPair encA encUnary) encUnary := hbound.comp hp1
      have hmin_pt : ComputableInPolyTime (fun z : ℕ × ℕ => min z.1 z.2)
          (encPair encUnary encUnary) encUnary := by
        have hcond : ComputableInPolyTime (fun z : ℕ × ℕ => decide (z.1 ≤ z.2))
            (encPair encUnary encUnary) encBool := by fun_prop
        exact (ComputableInPolyTime.ite' hcond (ComputableInPolyTime.fst encUnary encUnary)
          (ComputableInPolyTime.snd encUnary encUnary)).of_enc_eq fun z => by
          by_cases h : z.1 ≤ z.2 <;> simp [h, Nat.le_of_not_ge]
      have hslot : ComputableInPolyTime
          (fun z : α × ℕ => min z.2 (4 * p.eval (encA z.1).length - 1))
          (encPair encA encUnary) encUnary := hmin_pt.comp (hp2.prod hb_pt)
      have hpad_len : ComputableInPolyTime
          (fun z : α × ℕ =>
            pgQueryLen p (encA z.1).length (min z.2 (4 * p.eval (encA z.1).length - 1)) -
              (encA z.1).length)
          (encPair encA encUnary) encUnary := by
        have hB := (computableInPolyTime_pgBaseLen p).comp hn_pt
        unfold pgQueryLen; fun_prop
      have hpad := computableInPolyTime_replicate_false.comp hpad_len
      exact (ComputableInPolyTime.bitsAppend hencA_bits hpad).of_enc_eq fun _ => rfl
    simpa only [R, bind_pure_comp] using hsamp.map_with hmk
  let pRed : Polynomial ℕ := Polynomial.C 8 * p
  refine ⟨PGQMAQuery encA p, encQ, Q', hQ'_mem, polyRPReducible_iff.mpr
    ⟨pRed, R, fun n => by
      simp only [pRed, Polynomial.eval_mul, Polynomial.eval_C]
      exact Nat.mul_pos (by omega) (hp_pos n),
      hR_ppt, fun a ha q hq => ?_, fun a ha => ?_⟩⟩
  · -- Soundness on `a ∈ Q.no`
    simp only [R, ProbComp.eval_bind, ProbComp.eval_pure] at hq
    supp_cases hq with ⟨j, _, rfl⟩
    let q' := mkQuery a j
    have hN_len : (encQ q').length = pgQueryLen p (encA a).length q'.slot :=
      length_encPGQMAQuery encA p q'
    have hrecN_q : pgRecoverN p (encQ q').length = (encA a).length :=
      hN_len ▸ pgRecoverN_pgQueryLen p q'.slot_lt
    have hrecJ_q : pgRecoverJ p (encQ q').length = q'.slot :=
      hN_len ▸ pgRecoverJ_pgQueryLen p q'.slot_lt
    obtain ⟨_, htop_lo, _⟩ := hamp (encQ q')
    have hpad_eig := eigenvalues_pgPadVerifier encA p V q'
    have htop_le : topEigenvalue (Vpad.isSymmetric_acceptOp (encQ q')) ≤
        (a₁ (encQ q').length : ℝ) / (qDen (encQ q').length : ℝ) := by
      rw [hpad_eig.1]
      refine ((hV a).2 ha).1.trans ?_
      simp only [a₁, qDen, hrecN_q, hrecJ_q]
      rw [div_le_div_iff₀ (by norm_num)
        (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (hp_pos (encA a).length)))]
      push_cast
      have : (0 : ℝ) ≤ (q'.slot : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h13 : (2 * ((2 : ℕ) : ℝ))⁻¹ ≤ (1 / 3 : ℝ) := by norm_num
    exact (htop_lo htop_le).trans h13
  · -- Completeness on `a ∈ Q.yes`
    let n := (encA a).length
    let P := p.eval n
    have hP_pos : 0 < P := hp_pos n
    have hP_posR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
    obtain ⟨hlam1_ge, hgap⟩ := (hV a).1 ha
    let lam₁ := topEigenvalue (V.isSymmetric_acceptOp (encA a))
    let lam₂ := secondEigenvalue (V.isSymmetric_acceptOp (encA a))
    have hlam1_le1 : lam₁ ≤ 1 := (topEigenvalue_acceptOp_bounds V (encA a)).2
    let k : ℕ := ⌊6 * (P : ℝ) * lam₁⌋₊
    have hk_ge : 4 * P ≤ k := by
      refine Nat.le_floor ?_
      push_cast; nlinarith
    have hk_le : k ≤ 6 * P := by
      have h1 : (k : ℝ) ≤ 6 * (P : ℝ) * lam₁ := Nat.floor_le (by positivity)
      have h2 : (k : ℝ) ≤ ((6 * P : ℕ) : ℝ) := by push_cast; nlinarith
      exact_mod_cast h2
    let j₀ : ℕ := k - 2 * P - 1
    have hj₀_le : j₀ ≤ 4 * P - 1 := by omega
    have hj₀_lt : j₀ < 4 * P := by omega
    have hq₀_yes : mkQuery a j₀ ∈ Q'.yes := by
      let q₀ := mkQuery a j₀
      have hslot : q₀.slot = j₀ := Nat.min_eq_left hj₀_le
      have hN_len : (encQ q₀).length = pgQueryLen p n j₀ := by
        simpa [hslot] using length_encPGQMAQuery encA p q₀
      have hrecN_q : pgRecoverN p (encQ q₀).length = n :=
        hN_len ▸ pgRecoverN_pgQueryLen p hj₀_lt
      have hrecJ_q : pgRecoverJ p (encQ q₀).length = j₀ :=
        hN_len ▸ pgRecoverJ_pgQueryLen p hj₀_lt
      have hpad_eig := eigenvalues_pgPadVerifier encA p V q₀
      obtain ⟨htop_hi, _, hsec_lo⟩ := hamp (encQ q₀)
      have ha2_eq : a₂ (encQ q₀).length = k := by
        simp only [a₂, hrecN_q, hrecJ_q, j₀, P]; omega
      have ha1_eq : a₁ (encQ q₀).length = k - 1 := by
        simp only [a₁, hrecN_q, hrecJ_q, j₀, P]; omega
      have hqDen_eq : qDen (encQ q₀).length = 6 * P := by
        simp only [qDen, hrecN_q, P]
      have htop_ge : (a₂ (encQ q₀).length : ℝ) / (qDen (encQ q₀).length : ℝ) ≤
          topEigenvalue (Vpad.isSymmetric_acceptOp (encQ q₀)) := by
        rw [ha2_eq, hqDen_eq, hpad_eig.1, div_le_iff₀ (by positivity)]
        push_cast
        have hfl : (k : ℝ) ≤ 6 * (P : ℝ) * lam₁ := Nat.floor_le (by positivity)
        linarith
      have hsec_le : secondEigenvalue (Vpad.isSymmetric_acceptOp (encQ q₀)) ≤
          (a₁ (encQ q₀).length : ℝ) / (qDen (encQ q₀).length : ℝ) := by
        rw [ha1_eq, hqDen_eq, hpad_eig.2, le_div_iff₀ (by positivity)]
        have hfl_lt : 6 * (P : ℝ) * lam₁ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        have h1k : 1 ≤ k := by omega
        rw [Nat.cast_sub h1k, Nat.cast_one]
        have hgap' : 1 ≤ (P : ℝ) * (lam₁ - lam₂) := by
          have := mul_le_mul_of_nonneg_left hgap hP_posR.le
          rwa [mul_inv_cancel₀ hP_posR.ne'] at this
        push_cast
        nlinarith
      have h23 : (2 / 3 : ℝ) ≤ 1 - (2 * ((2 : ℕ) : ℝ))⁻¹ := by norm_num
      have h13 : (2 * ((2 : ℕ) : ℝ))⁻¹ ≤ (1 / 3 : ℝ) := by norm_num
      exact ⟨h23.trans (htop_hi htop_ge), (hsec_lo hsec_le).trans h13⟩
    have hj₀_lt_dyad : j₀ < dyadicSize (4 * P - 1) :=
      lt_of_le_of_lt hj₀_le (lt_dyadicSize (4 * P - 1))
    have hprob_j₀ : ((dyadicSize (4 * P - 1) : ℝ))⁻¹ ≤
        ((ProbComp.eval (R a)).toOuterMeasure Q'.yes).toReal := by
      simp only [R, bind_pure_comp, ProbComp.eval_map, PMF.toOuterMeasure_map_apply,
        ProbComp.eval_sampleBoundedIndex]
      have hsub : ({⟨j₀, hj₀_lt_dyad⟩} : Set (Fin (dyadicSize (4 * P - 1)))) ⊆
          (fun idx : Fin (dyadicSize (4 * P - 1)) => min (4 * P - 1) idx.val) ⁻¹'
            (mkQuery a ⁻¹' Q'.yes) := by
        intro idx hidx
        rw [Set.mem_singleton_iff] at hidx; subst hidx
        simp only [Set.mem_preimage, Nat.min_eq_right hj₀_le]
        exact hq₀_yes
      have hne_top :
          (PMF.uniformOfFintype (Fin (dyadicSize (4 * P - 1)))).toOuterMeasure
            ((fun idx : Fin (dyadicSize (4 * P - 1)) => min (4 * P - 1) idx.val) ⁻¹'
              (mkQuery a ⁻¹' Q'.yes)) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (by
          rw [PMF.toOuterMeasure_apply]
          exact (tsum_le_tsum (Set.indicator_le_self _ _)).trans_eq (PMF.tsum_coe _))
      have hmono := ENNReal.toReal_mono hne_top (MeasureTheory.OuterMeasure.mono _ hsub)
      refine le_trans ?_ hmono
      change _ ≤
        ((PMF.uniformOfFintype (Fin (dyadicSize (4 * P - 1)))).toOuterMeasure
          {⟨j₀, hj₀_lt_dyad⟩}).toReal
      rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    refine le_trans ?_ hprob_j₀
    have hdyad_le : dyadicSize (4 * P - 1) ≤ 8 * P := by
      have := dyadicSize_le (4 * P - 1); omega
    have hdyad_pos : (0 : ℝ) < dyadicSize (4 * P - 1) :=
      Nat.cast_pos.mpr (dyadicSize_pos _)
    have hpRed_val : ((pRed.eval n : ℕ) : ℝ) = (8 * P : ℕ) := by
      simp [pRed, P]
    rw [hpRed_val]
    exact inv_anti₀ hdyad_pos (Nat.cast_le.mpr hdyad_le)

/-- **`PromisePGQMA ⊆_R PromiseUQMA`** in class-reducibility form. -/
theorem PromisePGQMA_classRPReducible_PromiseUQMA :
    PromiseClassRPReducible PromisePGQMA PromiseUQMA :=
  fun {_} _ _ hQ => PromisePGQMA_rpReducible_PromiseUQMA hQ

/-- **Compiling counterexample (`unique_qma.tex:1026`)**: the source paper's unshifted threshold
grid `2/3 + j δ / 2` (`j ≥ 1`, or even `j ≥ 0`) misses the valid `PGQMA` yes-instance
`lam₁ = 2/3, lam₂ = 2/3 - δ` for every `δ > 0`, because `2/3 + (j + 1) δ / 2 > 2/3 = lam₁`.
Shifting the grid down to start at `1/3` (as in `PromisePGQMA_rpReducible_PromiseUQMA`) repairs the
boundary cleanly. -/
theorem pgqma_grid_counterexample (δ : ℝ) (hδ : 0 < δ) :
    let lam₁ : ℝ := 2 / 3
    let lam₂ : ℝ := 2 / 3 - δ
    (2 / 3 ≤ lam₁ ∧ δ ≤ lam₁ - lam₂) ∧
    ∀ j : ℕ, ¬ (2 / 3 + ((j + 1 : ℕ) : ℝ) * (δ / 2) ≤ lam₁) := by
  refine ⟨⟨le_rfl, by linarith⟩, fun j hle => ?_⟩
  have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
  nlinarith

end PGQMAToUQMA

end Papers.arxiv_0810_4840
