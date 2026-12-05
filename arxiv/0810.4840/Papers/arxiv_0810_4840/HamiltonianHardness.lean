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

public import Papers.arxiv_0810_4840.HamiltonianHardnessEval
public import Papers.arxiv_0810_4840.PGQMA
public import Papers.arxiv_0810_4840.UQMA

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1-D `UQMA`-Hardness of `OneDULH 12` and `PGQMA`-Hardness of `OneDPGLH 12`

This module completes the 12-state (`d = 12`) 1-D nearest-neighbor 2-local Hamiltonian hardness
reductions for Aharonov, Ben-Or, Brandao, and Sattath (`arXiv:0810.4840`, Section 6,
`unique_qma.tex:982, 1007-1011`):

1. **Three-stage Projection Lemma** (`agikHamInst_eigenvalues`): combines `H_clk` (`Δ_1 = 1`),
   `H_prop + H_width` (`Δ_2 = 1 / (16 M^4)`), and `H_in` (`Δ_3 = 1 / L_tot`) to bound `λ_0` and
   `λ_1` of `evalOneDHam (agikHamInst V P x)` to accuracy `3 ε = 1 / (8 P L_tot)` (handling both
   `l ≥ 1` and `l = 0`).
2. **Hardness theorems** (`OneDULH_UQMA_hard`, `OneDPGLH_PGQMA_hard`): deterministic
   polynomial-time promise reductions from every problem in `PromiseUQMA` to `OneDULH 12` and from
   every problem in `PromisePGQMA` to `OneDPGLH 12`.

## Main results

- `agikHamInst_eigenvalues`: tight two-sided bounds on `λ_0` and `λ_1` of `agikHamInst V P x`.
- `OneDULH_UQMA_hard`: `OneDULH 12` is `PromiseUQMA`-hard under deterministic polytime reductions.
- `OneDPGLH_PGQMA_hard`: `OneDPGLH 12` is `PromisePGQMA`-hard under deterministic polytime
  reductions.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Complexity Cslib.Quantum Turing.MultiTapeTM Finset
open scoped BigOperators InnerProductSpace

/-! ### Section 4: Three-Stage Projection Lemma and Eigenvalue Bounds -/

section SpectralReduction

private theorem norm_adjoint_isometry_le {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] (ι : E →ₗᵢ[ℂ] F) (v : F) :
    ‖ι.toLinearMap.adjoint v‖ ≤ ‖v‖ := by
  have hsq : ‖ι.toLinearMap.adjoint v‖ ^ 2 ≤ ‖v‖ * ‖ι.toLinearMap.adjoint v‖ := by
    have h1 : ‖ι.toLinearMap.adjoint v‖ ^ 2 =
        RCLike.re ⟪ι.toLinearMap.adjoint v, ι.toLinearMap.adjoint v⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← map_pow, RCLike.ofReal_re]
    rw [h1, LinearMap.adjoint_inner_left]
    calc RCLike.re ⟪v, ι (ι.toLinearMap.adjoint v)⟫_ℂ
        ≤ ‖⟪v, ι (ι.toLinearMap.adjoint v)⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖v‖ * ‖ι (ι.toLinearMap.adjoint v)‖ := norm_inner_le_norm _ _
      _ = ‖v‖ * ‖ι.toLinearMap.adjoint v‖ := by rw [ι.norm_map]
  by_cases h0 : ‖ι.toLinearMap.adjoint v‖ = 0
  · rw [h0]; exact norm_nonneg v
  · have hpos : 0 < ‖ι.toLinearMap.adjoint v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

private theorem isSymmetric_compress {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] (ι : E →ₗᵢ[ℂ] F)
    {H : F →ₗ[ℂ] F} (hH : H.IsSymmetric) :
    (ι.toLinearMap.adjoint ∘ₗ H ∘ₗ ι.toLinearMap).IsSymmetric := fun a b => by
  change ⟪ι.toLinearMap.adjoint (H (ι a)), b⟫_ℂ = ⟪a, ι.toLinearMap.adjoint (H (ι b))⟫_ℂ
  rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  exact hH (ι a) (ι b)

private theorem isSymmetric_add_real_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {A B : E →ₗ[ℂ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric) (c : ℝ) :
    (A + (c : ℂ) • B).IsSymmetric :=
  hA.add fun a b => by
    simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hB a b]

private theorem norm_le_of_isSymmetric_re_inner_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ u : E, 0 ≤ RCLike.re ⟪T u, u⟫_ℂ ∧ RCLike.re ⟪T u, u⟫_ℂ ≤ c * ‖u‖ ^ 2)
    (u : E) : ‖T u‖ ≤ c * ‖u‖ := by
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℂ E = Module.finrank ℂ E)
  let μ := hT.eigenvalues (rfl : Module.finrank ℂ E = Module.finrank ℂ E)
  have hμ (i : Fin (Module.finrank ℂ E)) : 0 ≤ μ i ∧ μ i ≤ c := by
    have hbn : ‖b i‖ = 1 := b.orthonormal.1 i
    have hre : RCLike.re ⟪T (b i), b i⟫_ℂ = μ i := by
      rw [hT.apply_eigenvectorBasis rfl i, inner_smul_left, RCLike.conj_ofReal,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hbn]; simp [μ]
    have hbi := hb (b i)
    rw [hre, hbn] at hbi
    simpa using hbi
  have hsq : ‖T u‖ ^ 2 ≤ (c * ‖u‖) ^ 2 := by
    rw [← b.sum_sq_norm_inner_right (T u), mul_pow, ← b.sum_sq_norm_inner_right u, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hinner : ⟪b i, T u⟫_ℂ = ((μ i : ℝ) : ℂ) * ⟪b i, u⟫_ℂ := by
      rw [← hT (b i) u, hT.apply_eigenvectorBasis rfl i, inner_smul_left, RCLike.conj_ofReal]
      rfl
    rw [hinner, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ i).1, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hμ i).1 (hμ i).2 2) (sq_nonneg _)
  nlinarith [norm_nonneg (T u), mul_nonneg hc (norm_nonneg u)]

private theorem nthMinEigenvalue_congr_equiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂] {N : ℕ}
    (e : E₁ ≃ₗᵢ[ℂ] E₂) {H₁ : E₁ →ₗ[ℂ] E₁} {H₂ : E₂ →ₗ[ℂ] E₂}
    (h₁ : H₁.IsSymmetric) (h₂ : H₂.IsSymmetric)
    (hN₁ : Module.finrank ℂ E₁ = N) (hN₂ : Module.finrank ℂ E₂ = N)
    (heq : ∀ v : E₁, H₂ (e v) = e (H₁ v)) (k : Fin N) :
    nthMinEigenvalue h₂ hN₂ k = nthMinEigenvalue h₁ hN₁ k := by
  have hneg₁ : (-H₁).IsSymmetric := fun a b => by simp [h₁ a b]
  let b₁ := hneg₁.eigenvectorBasis hN₁
  let b₂ : OrthonormalBasis (Fin N) ℂ E₂ := b₁.map e
  have hE : Monotone (nthMinEigenvalue h₁ hN₁) := nthMinEigenvalue_mono h₁ hN₁
  have hbeig (i : Fin N) : H₂ (b₂ i) = ((nthMinEigenvalue h₁ hN₁ i : ℝ) : ℂ) • b₂ i := by
    change H₂ (e (b₁ i)) = _
    rw [heq (b₁ i)]
    have h1 := hneg₁.apply_eigenvectorBasis hN₁ i
    have h2 : H₁ (b₁ i) = ((nthMinEigenvalue h₁ hN₁ i : ℝ) : ℂ) • b₁ i := by
      have hneg := congrArg Neg.neg h1
      simp only [LinearMap.neg_apply, neg_neg] at hneg
      rw [hneg, ← neg_smul, ← RCLike.ofReal_neg, nthMinEigenvalue_eq_neg_eigenvalues h₁ hneg₁]
      rfl
    rw [h2, map_smul]; rfl
  exact congrFun (nthMinEigenvalue_eq_of_eigenbasis h₂ hN₂ b₂ hE hbeig) k

private theorem nthMinEigenvalue_fin_cast {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {N₁ N₂ : ℕ} {H : E →ₗ[ℂ] E}
    (hH : H.IsSymmetric) (hN₁ : Module.finrank ℂ E = N₁) (hN₂ : Module.finrank ℂ E = N₂)
    (hEq : N₁ = N₂) (k : Fin N₁) :
    nthMinEigenvalue hH hN₂ ⟨k.val, hEq ▸ k.isLt⟩ = nthMinEigenvalue hH hN₁ k := by
  subst hEq; rfl

private noncomputable def quditsCast {n₁ n₂ d : ℕ} (h : n₁ = n₂) :
    Qudits n₁ d ≃ₗᵢ[ℂ] Qudits n₂ d :=
  h ▸ LinearIsometryEquiv.refl ℂ (Qudits n₁ d)

private theorem quditsCast_apply_eq_cast {n₁ n₂ d : ℕ} (h : n₁ = n₂) (ψ : Qudits n₁ d) :
    quditsCast h ψ = cast (by rw [h]) ψ := by
  subst h; rfl

private theorem inner_eq_of_re_inner_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {A B : E →ₗ[ℂ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hre : ∀ v : E, RCLike.re ⟪A v, v⟫_ℂ = RCLike.re ⟪B v, v⟫_ℂ) :
    A = B := by
  have hsub0 (v : E) : ⟪v, (A - B) v⟫_ℂ = 0 := by
    have him (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric) : (⟪v, T v⟫_ℂ).im = 0 := by
      have hc : (starRingEnd ℂ) ⟪v, T v⟫_ℂ = ⟪v, T v⟫_ℂ := by rw [inner_conj_symm, hT v v]
      have := congrArg Complex.im hc; simp only [Complex.conj_im] at this; linarith
    have hre' : (⟪v, A v⟫_ℂ).re = (⟪v, B v⟫_ℂ).re := by
      have h1 := hre v
      rw [hA v v, hB v v] at h1
      simpa only [RCLike.re_to_complex] using h1
    have heq : ⟪v, A v⟫_ℂ = ⟪v, B v⟫_ℂ := Complex.ext hre' (by rw [him A hA, him B hB])
    simp [LinearMap.sub_apply, inner_sub_right, heq]
  set D := A - B
  have hpol (u v : E) : ⟪u, D v⟫_ℂ = 0 := by
    have h1 := hsub0 (u + v); have h2 := hsub0 (u - v)
    have h3 := hsub0 (u + Complex.I • v); have h4 := hsub0 (u - Complex.I • v)
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I] at h1 h2 h3 h4
    have h4eq : (4 : ℂ) * ⟪u, D v⟫_ℂ = 0 := by
      linear_combination h1 - h2 - Complex.I * h3 + Complex.I * h4 +
        (2 * ⟪u, D v⟫_ℂ - 2 * ⟪v, D u⟫_ℂ) * Complex.I_sq
    exact (mul_eq_zero.mp h4eq).resolve_left (by norm_num)
  apply LinearMap.ext; intro v
  have hv := hpol (D v) v
  rw [inner_self_eq_zero] at hv
  exact sub_eq_zero.mp hv

private theorem projectionLemma_nthMinEigenvalue_via_iso {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {H₁ H₂ : E →ₗ[ℂ] E} {G : F →ₗ[ℂ] F} {N M : ℕ}
    (h₁ : H₁.IsSymmetric) (h₂ : H₂.IsSymmetric) (hG : G.IsSymmetric)
    (hN : Module.finrank ℂ E = N) (hMF : Module.finrank ℂ F = M)
    (S : Submodule ℂ E) (ι : F →ₗᵢ[ℂ] E) (hRange : LinearMap.range ι.toLinearMap = S)
    (hS_ker : ∀ u ∈ S, H₂ u = 0)
    {Δ K J ε : ℝ} (hJ : 0 < J) (hε : 0 < ε)
    (hgap : ∀ w ∈ Sᗮ, Δ * ‖w‖ ^ 2 ≤ RCLike.re ⟪H₂ w, w⟫_ℂ)
    (hnorm : ∀ v : E, ‖H₁ v‖ ≤ K * ‖v‖)
    (hcond : 2 * K + K ^ 2 / ε ≤ J * Δ)
    (hG_re : ∀ v : F, RCLike.re ⟪H₁ (ι v), ι v⟫_ℂ = RCLike.re ⟪G v, v⟫_ℂ)
    (hMN : M ≤ N) (k : Fin M) :
    nthMinEigenvalue hG hMF k - ε ≤
      nthMinEigenvalue (isSymmetric_add_real_smul h₁ h₂ J) hN
        ⟨k.val, lt_of_lt_of_le k.isLt hMN⟩ ∧
    nthMinEigenvalue (isSymmetric_add_real_smul h₁ h₂ J) hN
      ⟨k.val, lt_of_lt_of_le k.isLt hMN⟩ ≤
      nthMinEigenvalue hG hMF k := by
  let fS : F →ₗᵢ[ℂ] S :=
    { toLinearMap := ι.toLinearMap.codRestrict S fun v => hRange ▸ ⟨v, rfl⟩
      norm_map' := ι.norm_map }
  have hfS_surj : Function.Surjective fS := fun ⟨u, hu⟩ => by
    rw [← hRange] at hu
    obtain ⟨v, rfl⟩ := hu
    exact ⟨v, Subtype.ext rfl⟩
  let e : F ≃ₗᵢ[ℂ] S :=
    { toLinearEquiv := LinearEquiv.ofBijective fS.toLinearMap ⟨fS.injective, hfS_surj⟩
      norm_map' := fS.norm_map }
  have hM : Module.finrank ℂ S = M := by
    rw [← hRange, LinearMap.finrank_range_of_inj ι.injective, hMF]
  have hraw := projectionLemma_nthMinEigenvalue h₁ h₂ hN S hM hS_ker hJ hε hgap hnorm hcond k
  let H_eff : S →ₗ[ℂ] S := S.subtypeₗᵢ.toLinearMap.adjoint ∘ₗ H₁ ∘ₗ S.subtypeₗᵢ.toLinearMap
  have hHeff : H_eff.IsSymmetric := isSymmetric_compress S.subtypeₗᵢ h₁
  have hpull_eq : e.toLinearMap.adjoint ∘ₗ H_eff ∘ₗ e.toLinearMap = G := by
    refine inner_eq_of_re_inner_eq (isSymmetric_compress e.toLinearIsometry hHeff) hG fun v => ?_
    change RCLike.re ⟪e.toLinearMap.adjoint (H_eff (e v)), v⟫_ℂ = RCLike.re ⟪G v, v⟫_ℂ
    rw [LinearMap.adjoint_inner_left]
    change RCLike.re ⟪S.subtypeₗᵢ.toLinearMap.adjoint (H₁ (S.subtypeₗᵢ (e v))), e v⟫_ℂ = _
    rw [LinearMap.adjoint_inner_left]
    exact hG_re v
  have hHeff_eigs : nthMinEigenvalue hHeff hM k = nthMinEigenvalue hG hMF k := by
    refine nthMinEigenvalue_congr_equiv e hG hHeff hMF hM (fun v => ?_) k
    have h1 := congrArg (fun f => e (f v)) hpull_eq
    have hadj (w : S) : e (e.toLinearMap.adjoint w) = w := by
      apply ext_inner_right ℂ; intro y
      rw [← e.symm.inner_map_map]
      have hsym : e.symm (e (e.toLinearMap.adjoint w)) = e.toLinearMap.adjoint w :=
        e.symm_apply_apply _
      rw [hsym, LinearMap.adjoint_inner_left]
      exact congrArg (inner ℂ w) (e.apply_symm_apply y)
    simpa [hadj] using h1
  rw [hHeff_eigs] at hraw
  exact hraw

/-- Stage 3 projection lemma: restricts `H_out + J_in • H_in` pulled back to `Qubits N` via
`histEmb` onto the valid-input subspace `S₃ ≅ Qubits l` and evaluates `H_out|_{S₃}` exactly. -/
private theorem agikHamInst_stage3_bounds (V : UniformPhaseVerifierFamily) {P : ℕ} (hP : 1 ≤ P)
    (x : List Bool) :
    let n := x.length
    let N := max 2 (V.width n)
    let l := V.witnessLength n
    let ops := compilePhaseCodes N (V.gates n)
    let w0 := schedWire0 N ops
    let bd := schedBonds N ops
    let S := w0.length
    let L := S * (2 * N + 3)
    let ε : ℝ := (1 : ℝ) / (24 * (P : ℝ) * (L : ℝ))
    have hN : 2 ≤ N := Nat.le_max_left 2 _
    have hS1 : 1 ≤ S := le_trans (Nat.le_add_right 1 _) (agikHamInst_S_ge V x)
    let ι_hist : Qubits N →ₗᵢ[ℂ] Qudits (S + N + 2) 12 :=
      (clkKernelSubspace N S).subtypeₗᵢ.comp (histEmb hN hS1 w0 bd)
    let Hout_N : Qubits N →ₗ[ℂ] Qubits N :=
      ι_hist.toLinearMap.adjoint ∘ₗ evalHOut N S ∘ₗ ι_hist.toLinearMap
    let Hin_N : Qubits N →ₗ[ℂ] Qubits N :=
      ι_hist.toLinearMap.adjoint ∘ₗ evalHIn N S l x ∘ₗ ι_hist.toLinearMap
    have hSym : (Hout_N + ((agikJin P : ℝ) : ℂ) • Hin_N).IsSymmetric :=
      isSymmetric_add_real_smul
        (isSymmetric_compress ι_hist (isSymmetric_evalHOut N S))
        (isSymmetric_compress ι_hist (isSymmetric_evalHIn N S l x)) (agikJin P)
    (∀ k : Fin (2 ^ l),
      (1 - (V.isSymmetric_acceptOp x).eigenvalues (finrank_qubits l) k) / (L : ℝ) - ε ≤
        nthMinEigenvalue hSym (finrank_qubits N)
          ⟨k.val, lt_of_lt_of_le k.isLt
            (Nat.pow_le_pow_right (by omega)
              (le_trans (le_trans (Nat.le_add_left l n) (V.add_witnessLength_le n))
                (Nat.le_max_right 2 _)))⟩ ∧
      nthMinEigenvalue hSym (finrank_qubits N)
          ⟨k.val, lt_of_lt_of_le k.isLt
            (Nat.pow_le_pow_right (by omega)
              (le_trans (le_trans (Nat.le_add_left l n) (V.add_witnessLength_le n))
                (Nat.le_max_right 2 _)))⟩ ≤
        (1 - (V.isSymmetric_acceptOp x).eigenvalues (finrank_qubits l) k) / (L : ℝ)) ∧
    (l = 0 → ∀ (h2N : 1 < 2 ^ N),
      (L : ℝ)⁻¹ ≤ nthMinEigenvalue hSym (finrank_qubits N) ⟨1, h2N⟩) := by
  intro n N l ops w0 bd S L ε hN hS1 ι_hist Hout_N Hin_N hSym
  have hL_pos : 0 < L := by dsimp only [L]; nlinarith
  have hL_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hP_r : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hHout_N_sym : Hout_N.IsSymmetric := isSymmetric_compress ι_hist (isSymmetric_evalHOut N S)
  have hHin_N_sym : Hin_N.IsSymmetric := isSymmetric_compress ι_hist (isSymmetric_evalHIn N S l x)
  let eWit : Fin l ↪ Fin N := blockEmb n (by have := V.add_witnessLength_le n; omega)
  let padEmb : Qubits l →ₗᵢ[ℂ] Qubits N := embedState eWit (inputState N x)
  let S₃ : Submodule ℂ (Qubits N) := LinearMap.range padEmb.toLinearMap
  have hM₃ : Module.finrank ℂ S₃ = 2 ^ l := by
    rw [LinearMap.finrank_range_of_inj padEmb.injective, finrank_qubits]
  have hbad_zero_iff (z : Fin N → Bool) :
      badInitCount N l x z = 0 ↔ AgreeOff eWit z (inputState N x) := by
    rw [badInitCount_eq]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h j hj
      have hj' := h (Finset.mem_univ j)
      have hnot_wit : j.val < n ∨ n + l ≤ j.val := by
        by_contra hmid; push Not at hmid
        apply hj ⟨j.val - n, by omega⟩
        exact Fin.ext (show (j.val - n) + n = j.val by omega)
      rcases hnot_wit with hlt | hge
      · have : ¬(z j ≠ x.getD j.val false) := fun hne => hj' (Or.inl ⟨hlt, hne⟩)
        push Not at this; exact this
      · have hzf : z j ≠ true := fun ht => hj' (Or.inr ⟨hge, ht⟩)
        have hfalse : z j = false := by cases hzv : z j <;> simp_all
        rw [hfalse]; unfold inputState; symm
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    · intro h j _
      rintro (⟨hlt, hne⟩ | ⟨hge, ht⟩)
      · have hnw : ∀ k : Fin l, eWit k ≠ j := by
          intro k hk; have hv : k.val + n = j.val := congrArg Fin.val hk; omega
        exact hne (h j hnw)
      · have hnw : ∀ k : Fin l, eWit k ≠ j := by
          intro k hk; have := k.isLt; have hv : k.val + n = j.val := congrArg Fin.val hk; omega
        have hj0 : z j = false := by
          rw [h j hnw]; unfold inputState
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rw [hj0] at ht; cases ht
  have hHin_re (φ : Qubits N) :
      RCLike.re ⟪Hin_N φ, φ⟫_ℂ =
        (L : ℝ)⁻¹ * ∑ z : Fin N → Bool, (badInitCount N l x z : ℝ) * ‖φ.ofLp z‖ ^ 2 := by
    change RCLike.re ⟪ι_hist.toLinearMap.adjoint (evalHIn N S l x (ι_hist φ)), φ⟫_ℂ = _
    rw [LinearMap.adjoint_inner_left]
    exact re_inner_evalHIn_histEmb V x φ
  have hHin_pos : Hin_N.IsPositive := ⟨hHin_N_sym, fun φ => by rw [hHin_re φ]; positivity⟩
  have hS₃_ker (u : Qubits N) (hu : u ∈ S₃) : Hin_N u = 0 := by
    obtain ⟨ψ, rfl⟩ := hu
    refine eq_zero_of_isPositive_re_inner_eq_zero hHin_pos ?_
    rw [hHin_re, mul_eq_zero]; right
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hb : badInitCount N l x z = 0
    · simp [hb]
    · have hna : ¬AgreeOff eWit z (inputState N x) := fun h => hb ((hbad_zero_iff z).mpr h)
      have hz0 : (padEmb ψ).ofLp z = 0 := by simp [padEmb, embedState_apply, hna]
      simp [hz0]
  have hS₃_gap (w : Qubits N) (hw : w ∈ S₃ᗮ) :
      (L : ℝ)⁻¹ * ‖w‖ ^ 2 ≤ RCLike.re ⟪Hin_N w, w⟫_ℂ := by
    rw [hHin_re, EuclideanSpace.norm_sq_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (inv_nonneg.mpr hL_r.le)
    by_cases hb : badInitCount N l x z = 0
    · have hag : AgreeOff eWit z (inputState N x) := (hbad_zero_iff z).mp hb
      have hz_eq : padEmb (ket (z ∘ eWit)) = ket z := by
        ext y
        simp only [padEmb, embedState_apply, ket_apply]
        by_cases hy : y = z
        · subst hy; rw [ite_eq_left hag, ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right hy]
          by_cases hya : AgreeOff eWit y (inputState N x)
          · rw [ite_eq_left hya]
            have hne : y ∘ eWit ≠ z ∘ eWit := fun heq => hy (by
              funext i
              by_cases hi : ∃ k : Fin l, eWit k = i
              · obtain ⟨k, rfl⟩ := hi; exact congrFun heq k
              · have hni : ∀ k : Fin l, eWit k ≠ i := fun k hk => hi ⟨k, hk⟩
                rw [hya i hni, hag i hni])
            rw [ite_eq_right hne]
          · rw [ite_eq_right hya]
      have hinner0 : ⟪ket z, w⟫_ℂ = 0 := by
        rw [← hz_eq]
        exact (Submodule.mem_orthogonal _ _).mp hw _ ⟨ket (z ∘ eWit), rfl⟩
      have hwz : w.ofLp z = 0 := by
        simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, ket_apply,
          apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte] using hinner0
      simp [hwz]
    · have h1 : (1 : ℝ) ≤ (badInitCount N l x z : ℝ) := by exact_mod_cast (by omega : 1 ≤ _)
      nlinarith [sq_nonneg ‖w.ofLp z‖]
  have hHout_re (φ : Qubits N) :
      RCLike.re ⟪Hout_N φ, φ⟫_ℂ =
        (L : ℝ)⁻¹ *
          (‖φ‖ ^ 2 -
            measureProb ((Circuit.ofPhaseCodes N (V.gates x.length)).eval φ) (accepting N)) := by
    change RCLike.re ⟪ι_hist.toLinearMap.adjoint (evalHOut N S (ι_hist φ)), φ⟫_ℂ = _
    rw [LinearMap.adjoint_inner_left]
    exact re_inner_evalHOut_histEmb V x φ
  have hnorm3 (u : Qubits N) : ‖Hout_N u‖ ≤ (L : ℝ)⁻¹ * ‖u‖ := by
    refine norm_le_of_isSymmetric_re_inner_bounds hHout_N_sym (inv_nonneg.mpr hL_r.le)
      (fun φ => ?_) u
    rw [hHout_re]
    have hmp_nn : 0 ≤ measureProb ((Circuit.ofPhaseCodes N (V.gates n)).eval φ) (accepting N) :=
      measureProb_nonneg _ _
    have hmp_le : measureProb ((Circuit.ofPhaseCodes N (V.gates n)).eval φ) (accepting N) ≤
        ‖φ‖ ^ 2 := by
      refine (measureProb_le_measureProb_univ _ _).trans_eq ?_
      rw [measureProb_univ, LinearIsometryEquiv.norm_map]
    exact ⟨mul_nonneg (inv_nonneg.mpr hL_r.le) (by linarith),
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hL_r.le)⟩
  have hJin_pos : (0 : ℝ) < (agikJin P : ℝ) := by rw [agikJin_eq]; positivity
  have hcond3 : 2 * (L : ℝ)⁻¹ + ((L : ℝ)⁻¹) ^ 2 / ε ≤ (agikJin P : ℝ) * (L : ℝ)⁻¹ := by
    have hval : (agikJin P : ℝ) = 2 + 24 * (P : ℝ) := by rw [agikJin_eq]; push_cast; ring
    rw [hval]; dsimp only [ε]; field_simp; exact le_rfl
  let T_acc : Qubits l →ₗ[ℂ] Qubits l :=
    (((L : ℝ)⁻¹ : ℝ) : ℂ) • (LinearMap.id - V.acceptOp x)
  have hT_sym : T_acc.IsSymmetric := fun a b => by
    simp only [T_acc, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_sub_left, inner_sub_right,
      V.isSymmetric_acceptOp x a b]
  have hT_re (ψ : Qubits l) : RCLike.re ⟪Hout_N (padEmb ψ), padEmb ψ⟫_ℂ =
      RCLike.re ⟪T_acc ψ, ψ⟫_ℂ := by
    rw [hHout_re, padEmb.norm_map, acceptProb_padWidth V x ψ, hT_sym ψ ψ]
    simp only [T_acc, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      inner_smul_right, inner_sub_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
      RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.sub_re]
    have hacc := V.re_inner_acceptOp x ψ
    simp only [RCLike.re_to_complex] at hacc
    rw [hacc, ← map_pow, ← RCLike.re_to_complex, RCLike.ofReal_re]
  have hT_eigs (k : Fin (2 ^ l)) :
      nthMinEigenvalue hT_sym (finrank_qubits l) k =
        (1 - (V.isSymmetric_acceptOp x).eigenvalues (finrank_qubits l) k) / (L : ℝ) := by
    let hQ := V.isSymmetric_acceptOp x
    let bQ := hQ.eigenvectorBasis (finrank_qubits l)
    let E : Fin (2 ^ l) → ℝ := fun i => (1 - hQ.eigenvalues (finrank_qubits l) i) / (L : ℝ)
    have hE_mono : Monotone E := fun i j hij =>
      div_le_div_of_nonneg_right
        (sub_le_sub_left (hQ.eigenvalues_antitone (finrank_qubits l) hij) 1) hL_r.le
    have hTeig (i : Fin (2 ^ l)) : T_acc (bQ i) = ((E i : ℝ) : ℂ) • bQ i := by
      have hv : V.acceptOp x (bQ i) = ((hQ.eigenvalues (finrank_qubits l) i : ℝ) : ℂ) • bQ i :=
        hQ.apply_eigenvectorBasis (finrank_qubits l) i
      simp only [T_acc, E, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, hv]
      rw [show bQ i - ((hQ.eigenvalues (finrank_qubits l) i : ℝ) : ℂ) • bQ i =
            (1 - ((hQ.eigenvalues (finrank_qubits l) i : ℝ) : ℂ)) • bQ i by rw [sub_smul, one_smul],
        smul_smul, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    exact congrFun (nthMinEigenvalue_eq_of_eigenbasis hT_sym (finrank_qubits l) bQ hE_mono hTeig) k
  have hMN23 : 2 ^ l ≤ 2 ^ N :=
    Nat.pow_le_pow_right (by omega)
      (le_trans (le_trans (Nat.le_add_left l n) (V.add_witnessLength_le n)) (Nat.le_max_right 2 _))
  refine ⟨fun k => ?_, fun hl0 h2N => ?_⟩
  · have ⟨hlo, hhi⟩ := projectionLemma_nthMinEigenvalue_via_iso hHout_N_sym hHin_N_sym hT_sym
      (finrank_qubits N) (finrank_qubits l) S₃ padEmb rfl hS₃_ker hJin_pos hε_pos hS₃_gap hnorm3
      hcond3 hT_re hMN23 k
    rw [hT_eigs k] at hlo hhi
    exact ⟨hlo, hhi⟩
  · exact projectionLemma_ge_of_le hHout_N_sym hHin_N_sym (finrank_qubits N) S₃ hM₃ hS₃_ker
      hJin_pos hε_pos hS₃_gap hnorm3 hcond3 ⟨1, h2N⟩ (by rw [hl0]; norm_num)

/-- **Main Eigenvalue Approximation Theorem for the 12-State 1-D Clock Hamiltonian**:
for any `UniformPhaseVerifierFamily` `V`, scale `P ≥ 1`, and input `x`, letting `L = S (2 N + 3)`
and `ε = 1 / (24 P L)`:
1. `(1 - λ_1(Q_x)) / L - 3 ε ≤ λ_0(H) ≤ (1 - λ_1(Q_x)) / L`;
2. If `1 ≤ witnessLength |x|`, `(1 - λ_2(Q_x)) / L - 3 ε ≤ λ_1(H) ≤ (1 - λ_2(Q_x)) / L`;
3. If `witnessLength |x| = 0`, `1 / L - 2 ε ≤ λ_1(H)`. -/
theorem agikHamInst_eigenvalues (V : UniformPhaseVerifierFamily) {P : ℕ} (hP : 1 ≤ P)
    (x : List Bool) :
    let n := x.length
    let N := max 2 (V.width n)
    let l := V.witnessLength n
    let ops := compilePhaseCodes N (V.gates n)
    let S := (schedWire0 N ops).length
    let L := S * (2 * N + 3)
    let ε : ℝ := (1 : ℝ) / (24 * (P : ℝ) * (L : ℝ))
    let inst := agikHamInst V P x
    let hH := isSymmetric_evalOneDHam inst
    let hDim := finrank_qudits inst.sites 12
    let hDim2 := inst.one_lt_dim (by omega) (isValid_agikHamInst V hP x)
    let top := topEigenvalue (V.isSymmetric_acceptOp x)
    let sec := secondEigenvalue (V.isSymmetric_acceptOp x)
    ((1 - top) / (L : ℝ) - 3 * ε ≤ minEigenvalue hH hDim (by omega) ∧
      minEigenvalue hH hDim (by omega) ≤ (1 - top) / (L : ℝ)) ∧
    (1 ≤ l →
      (1 - sec) / (L : ℝ) - 3 * ε ≤ secondMinEigenvalue hH hDim hDim2 ∧
      secondMinEigenvalue hH hDim hDim2 ≤ (1 - sec) / (L : ℝ)) ∧
    (l = 0 → (1 : ℝ) / (L : ℝ) - 2 * ε ≤ secondMinEigenvalue hH hDim hDim2) := by
  intro n N l ops S L ε inst hH hDim hDim2 top sec
  let w0 := schedWire0 N ops
  let bd := schedBonds N ops
  have hN : 2 ≤ N := Nat.le_max_left 2 _
  have hS_ge : 1 + N * (N + 1) ≤ S := agikHamInst_S_ge V x
  have hS1 : 1 ≤ S := le_trans (Nat.le_add_right 1 _) hS_ge
  have hL_pos : 0 < L := by dsimp only [L]; nlinarith
  have hL_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hP_r : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  -- Identify `evalOneDHam inst` with the 5-term operator `Htot` on `Qudits (S + N + 2) 12`.
  let Hrem2 := evalHOut N S + ((agikJin P : ℝ) : ℂ) • evalHIn N S l x
  let Hpw := evalHProp N S w0 bd + evalHWidth N S
  let Hrem1 := Hrem2 + ((agikJ2 N S P : ℝ) : ℂ) • Hpw
  let Htot := Hrem1 + ((agikJ1 N S P : ℝ) : ℂ) • evalHClk N S
  have hHrem2_sym : Hrem2.IsSymmetric :=
    isSymmetric_add_real_smul (isSymmetric_evalHOut N S) (isSymmetric_evalHIn N S l x) (agikJin P)
  have hHpw_sym : Hpw.IsSymmetric :=
    (isSymmetric_evalHProp N S w0 bd).add (isSymmetric_evalHWidth N S)
  have hHrem1_sym : Hrem1.IsSymmetric :=
    isSymmetric_add_real_smul hHrem2_sym hHpw_sym (agikJ2 N S P)
  have hHtot_sym : Htot.IsSymmetric :=
    isSymmetric_add_real_smul hHrem1_sym (isSymmetric_evalHClk N S) (agikJ1 N S P)
  have hsites : S + N + 2 = inst.sites := (agikHamInst_sites V P x).symm
  have hcongr (k : Fin (12 ^ (S + N + 2))) :
      nthMinEigenvalue hH hDim ⟨k.val, hsites ▸ k.isLt⟩ =
        nthMinEigenvalue hHtot_sym (finrank_qudits (S + N + 2) 12) k := by
    have hcast_eq := nthMinEigenvalue_congr_equiv (quditsCast hsites) hHtot_sym hH
      (finrank_qudits (S + N + 2) 12) (by rw [finrank_qudits, hsites])
      (fun ψ => by
        rw [quditsCast_apply_eq_cast, quditsCast_apply_eq_cast]
        exact evalOneDHam_agikHamInst V P x ψ) k
    exact (nthMinEigenvalue_fin_cast hH (by rw [finrank_qudits, hsites]) hDim
      (by rw [hsites]) k).trans hcast_eq
  -- Set up the flat Stage-1 (`S₁`) and Stage-2 (`Qubits N`) effective operators.
  let S₁ := clkKernelSubspace N S
  let ι₁ : S₁ →ₗᵢ[ℂ] Qudits (S + N + 2) 12 := S₁.subtypeₗᵢ
  let M₁ := Module.finrank ℂ S₁
  let Hrem2_1 : S₁ →ₗ[ℂ] S₁ := ι₁.toLinearMap.adjoint ∘ₗ Hrem2 ∘ₗ ι₁.toLinearMap
  let Hpw_1 : S₁ →ₗ[ℂ] S₁ := evalHPWClk N S w0 bd
  have hHrem2_1_sym : Hrem2_1.IsSymmetric := isSymmetric_compress ι₁ hHrem2_sym
  have hHpw_1_sym : Hpw_1.IsSymmetric := (isPositive_evalHPWClk N S w0 bd).isSymmetric
  let G₁ : S₁ →ₗ[ℂ] S₁ := Hrem2_1 + ((agikJ2 N S P : ℝ) : ℂ) • Hpw_1
  have hG₁_sym : G₁.IsSymmetric := isSymmetric_add_real_smul hHrem2_1_sym hHpw_1_sym (agikJ2 N S P)
  let S₂ := histSubspace hN hS1 w0 bd
  have hM₂ : Module.finrank ℂ S₂ = 2 ^ N := finrank_histSubspace hN hS1 w0 bd
  let ι_hist : Qubits N →ₗᵢ[ℂ] Qudits (S + N + 2) 12 := ι₁.comp (histEmb hN hS1 w0 bd)
  let Hout_N : Qubits N →ₗ[ℂ] Qubits N :=
    ι_hist.toLinearMap.adjoint ∘ₗ evalHOut N S ∘ₗ ι_hist.toLinearMap
  let Hin_N : Qubits N →ₗ[ℂ] Qubits N :=
    ι_hist.toLinearMap.adjoint ∘ₗ evalHIn N S l x ∘ₗ ι_hist.toLinearMap
  have hHout_N_sym : Hout_N.IsSymmetric := isSymmetric_compress ι_hist (isSymmetric_evalHOut N S)
  have hHin_N_sym : Hin_N.IsSymmetric := isSymmetric_compress ι_hist (isSymmetric_evalHIn N S l x)
  let G₂ : Qubits N →ₗ[ℂ] Qubits N := Hout_N + ((agikJin P : ℝ) : ℂ) • Hin_N
  have hG₂_sym : G₂.IsSymmetric := isSymmetric_add_real_smul hHout_N_sym hHin_N_sym (agikJin P)
  have hMN01 : M₁ ≤ 12 ^ (S + N + 2) := (finrank_qudits (S + N + 2) 12) ▸ Submodule.finrank_le S₁
  have hMN12 : 2 ^ N ≤ M₁ := hM₂ ▸ Submodule.finrank_le S₂
  have hMN23 : 2 ^ l ≤ 2 ^ N :=
    Nat.pow_le_pow_right (by omega)
      (le_trans (le_trans (Nat.le_add_left l n) (V.add_witnessLength_le n)) (Nat.le_max_right 2 _))
  -- Stage 1: `Htot = Hrem1 + J_1 • evalHClk` onto `S₁` with effective operator `G₁`.
  have hJ1_pos : (0 : ℝ) < (agikJ1 N S P : ℝ) := by
    have hK1_pos : 0 < agikK1 N S P := by rw [agikK1_eq, agikK2_eq]; omega
    have : 0 < agikJ1 N S P := by rw [agikJ1_eq]; positivity
    exact Nat.cast_pos.mpr this
  have hcond1 : 2 * (agikK1 N S P : ℝ) + (agikK1 N S P : ℝ) ^ 2 / ε ≤
      (agikJ1 N S P : ℝ) * 1 := by
    have hval : (agikJ1 N S P : ℝ) =
        2 * (agikK1 N S P : ℝ) + 24 * (P : ℝ) * (L : ℝ) * (agikK1 N S P : ℝ) ^ 2 := by
      rw [agikJ1_eq]; dsimp only [L]; push_cast; ring
    rw [mul_one, hval]; dsimp only [ε]; field_simp; exact le_rfl
  have hG₁_re (u : S₁) : RCLike.re ⟪Hrem1 (ι₁ u), ι₁ u⟫_ℂ = RCLike.re ⟪G₁ u, u⟫_ℂ := by
    have h1 : ⟪Hrem2_1 u, u⟫_ℂ = ⟪Hrem2 (ι₁ u), ι₁ u⟫_ℂ := by
      change ⟪ι₁.toLinearMap.adjoint (Hrem2 (ι₁ u)), u⟫_ℂ = _
      rw [LinearMap.adjoint_inner_left]; rfl
    have h2 : ⟪Hpw_1 u, u⟫_ℂ = ⟪Hpw (ι₁ u), ι₁ u⟫_ℂ := by
      dsimp only [Hpw_1, Hpw]
      rw [evalHPWClk_eq]
      change ⟪ι₁.toLinearMap.adjoint ((evalHProp N S w0 bd + evalHWidth N S) (ι₁ u)), u⟫_ℂ = _
      rw [LinearMap.adjoint_inner_left]; rfl
    simp only [Hrem1, G₁, LinearMap.add_apply, LinearMap.smul_apply, inner_add_left,
      inner_smul_left, h1, h2]
  have hstage1 (k : Fin M₁) := projectionLemma_nthMinEigenvalue_via_iso hHrem1_sym
    (isSymmetric_evalHClk N S) hG₁_sym (finrank_qudits (S + N + 2) 12) rfl S₁ ι₁
    (Submodule.range_subtype S₁) (fun _ hu => evalHClk_eq_zero_of_mem hu) hJ1_pos hε_pos
    (fun _ hw => re_inner_evalHClk_ge_of_mem_orthogonal hw)
    (fun ψ => norm_evalHRem1_le hS_ge P x w0 bd ψ) hcond1 hG₁_re hMN01 k
  -- Stage 2: `G₁ = Hrem2_1 + J_2 • Hpw_1` onto `S₂ ≅ Qubits N` with effective operator `G₂`.
  have hJ2_pos : (0 : ℝ) < (agikJ2 N S P : ℝ) := by
    have hK2_pos : 0 < agikK2 N P := by rw [agikK2_eq]; omega
    have hM_pos : 0 < S + N + 2 := by omega
    have : 0 < agikJ2 N S P := by rw [agikJ2_eq]; positivity
    exact Nat.cast_pos.mpr this
  have hcond2 : 2 * (agikK2 N P : ℝ) + (agikK2 N P : ℝ) ^ 2 / ε ≤
      (agikJ2 N S P : ℝ) * ((1 : ℝ) / (16 * ((S + N + 2 : ℕ) : ℝ) ^ 4)) := by
    have hval : (agikJ2 N S P : ℝ) =
        16 * ((S + N + 2 : ℕ) : ℝ) ^ 4 *
          (2 * (agikK2 N P : ℝ) + 24 * (P : ℝ) * (L : ℝ) * (agikK2 N P : ℝ) ^ 2) := by
      rw [agikJ2_eq]; dsimp only [L]; push_cast; ring
    rw [hval]; dsimp only [ε]
    have hM_ne : ((S + N + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hM_ne]; exact le_rfl
  have hnorm2 (u : S₁) : ‖Hrem2_1 u‖ ≤ (agikK2 N P : ℝ) * ‖u‖ :=
    (norm_adjoint_isometry_le ι₁ _).trans (norm_evalHRem2_le hS_ge P x u.1)
  have hRange2 : LinearMap.range (histEmb hN hS1 w0 bd).toLinearMap = S₂ := by
    ext u; exact (mem_histSubspace_iff hN hS1 w0 bd u).symm
  have hG₂_re (φ : Qubits N) :
      RCLike.re ⟪Hrem2_1 (histEmb hN hS1 w0 bd φ), histEmb hN hS1 w0 bd φ⟫_ℂ =
        RCLike.re ⟪G₂ φ, φ⟫_ℂ := by
    have hL : ⟪Hrem2_1 (histEmb hN hS1 w0 bd φ), histEmb hN hS1 w0 bd φ⟫_ℂ =
        ⟪Hrem2 (ι_hist φ), ι_hist φ⟫_ℂ := by
      change ⟪ι₁.toLinearMap.adjoint (Hrem2 (ι₁ (histEmb hN hS1 w0 bd φ))),
        histEmb hN hS1 w0 bd φ⟫_ℂ = _
      rw [LinearMap.adjoint_inner_left]; rfl
    have hOut : ⟪Hout_N φ, φ⟫_ℂ = ⟪evalHOut N S (ι_hist φ), ι_hist φ⟫_ℂ := by
      change ⟪ι_hist.toLinearMap.adjoint (evalHOut N S (ι_hist φ)), φ⟫_ℂ = _
      rw [LinearMap.adjoint_inner_left]; rfl
    have hIn : ⟪Hin_N φ, φ⟫_ℂ = ⟪evalHIn N S l x (ι_hist φ), ι_hist φ⟫_ℂ := by
      change ⟪ι_hist.toLinearMap.adjoint (evalHIn N S l x (ι_hist φ)), φ⟫_ℂ = _
      rw [LinearMap.adjoint_inner_left]; rfl
    rw [hL]
    simp only [Hrem2, G₂, LinearMap.add_apply, LinearMap.smul_apply, inner_add_left,
      inner_smul_left, hOut, hIn]
  have hstage2 (k : Fin (2 ^ N)) := projectionLemma_nthMinEigenvalue_via_iso hHrem2_1_sym hHpw_1_sym
    hG₂_sym rfl (finrank_qubits N) S₂ (histEmb hN hS1 w0 bd) hRange2
    (fun _ hu => evalHPWClk_eq_zero_of_mem_hist hN hS1 w0 bd hu) hJ2_pos hε_pos
    (fun _ hw => re_inner_evalHPWClk_ge hN hS1 w0 bd hw) hnorm2 hcond2 hG₂_re hMN12 k
  -- Stage 3: `G₂ = Hout_N + J_in • Hin_N` on `Qubits N` via `agikHamInst_stage3_bounds`.
  obtain ⟨hstage3, hstage3_zero⟩ := agikHamInst_stage3_bounds V hP x
  have hcomb (k : Fin (2 ^ l)) :
      (1 - (V.isSymmetric_acceptOp x).eigenvalues (finrank_qubits l) k) / (L : ℝ) - 3 * ε ≤
        nthMinEigenvalue hH hDim
          ⟨k.val, hsites ▸ lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le k.isLt hMN23) hMN12)
            hMN01⟩ ∧
      nthMinEigenvalue hH hDim
          ⟨k.val, hsites ▸ lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le k.isLt hMN23) hMN12)
            hMN01⟩ ≤
        (1 - (V.isSymmetric_acceptOp x).eigenvalues (finrank_qubits l) k) / (L : ℝ) := by
    have hkN : k.val < 2 ^ N := lt_of_lt_of_le k.isLt hMN23
    have hk1 : k.val < M₁ := lt_of_lt_of_le hkN hMN12
    have hk0 : k.val < 12 ^ (S + N + 2) := lt_of_lt_of_le hk1 hMN01
    have hk_tot := hcongr ⟨k.val, hk0⟩
    have ⟨h1lo, h1hi⟩ := hstage1 ⟨k.val, hk1⟩
    have ⟨h2lo, h2hi⟩ := hstage2 ⟨k.val, hkN⟩
    have ⟨h3lo, h3hi⟩ := hstage3 k
    rw [hk_tot]
    constructor <;> linarith
  refine ⟨?_, fun hl1 => ?_, fun hl0 => ?_⟩
  · exact hcomb ⟨0, Nat.two_pow_pos l⟩
  · have h1lt : 1 < 2 ^ l := by
      have : 2 ^ 1 ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) hl1; omega
    have hsec_eq : sec = (V.isSymmetric_acceptOp x).eigenvalues (finrank_qubits l) ⟨1, h1lt⟩ :=
      secondEigenvalue_eq_of_one_lt _ h1lt
    rw [hsec_eq]
    exact hcomb ⟨1, h1lt⟩
  · have h2N : 1 < 2 ^ N := by
      have : 2 ^ 2 ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) hN; omega
    have h1ltM₁ : 1 < M₁ := lt_of_lt_of_le h2N hMN12
    have h1lt0 : 1 < 12 ^ (S + N + 2) := lt_of_lt_of_le h1ltM₁ hMN01
    have ⟨h1lo, _⟩ := hstage1 ⟨1, h1ltM₁⟩
    have ⟨h2lo, _⟩ := hstage2 ⟨1, h2N⟩
    have h3ge := hstage3_zero hl0 h2N
    have hk_tot := hcongr ⟨1, h1lt0⟩
    rw [secondMinEigenvalue_eq, hk_tot, one_div]
    linarith

/-! ### Section 5: `UQMA`-Hardness of `OneDULH 12` and `PGQMA`-Hardness of `OneDPGLH 12` -/

/-- **Hardness direction of Lemma `ULHcomplete` (`unique_qma.tex:323-326, 982`)**:
`OneDULH 12` is `PromiseUQMA`-hard under deterministic polynomial-time promise reductions. -/
theorem OneDULH_UQMA_hard {α : Type} (enc : α ↪ List Bool) (Q : PromiseProblem α)
    (hQ : Q ∈ PromiseUQMA enc) :
    PromiseProblem.PolyTimeReducible enc (encOneDLocalHamInst 12) Q (OneDULH 12 (by omega)) := by
  rw [PromiseUQMA_eq_PromiseUQMASpectral] at hQ
  obtain ⟨V, hV⟩ := hQ
  refine ⟨fun a => agikHamInst V 1 (enc a),
    computableInPolyTime_agikHamInst V (fun _ => 1) (ComputableInPolyTime.const 1),
    fun {a} ha => ?_, fun {a} ha => ?_⟩
  · let n := (enc a).length
    let N := max 2 (V.width n)
    let S := (schedWire0 N (compilePhaseCodes N (V.gates n))).length
    let L := S * (2 * N + 3)
    have hS : 1 + N * (N + 1) ≤ S := agikHamInst_S_ge V (enc a)
    have hN : 2 ≤ N := Nat.le_max_left 2 _
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by dsimp only [L]; nlinarith)
    obtain ⟨h0, h1_ge1, h1_eq0⟩ := agikHamInst_eigenvalues V le_rfl (enc a)
    obtain ⟨htop, hsec⟩ := (hV a).1 ha
    dsimp only at htop hsec
    refine ⟨isValid_agikHamInst V le_rfl (enc a), ?_, ?_⟩
    · refine h0.2.trans ?_
      change (1 - topEigenvalue (V.isSymmetric_acceptOp (enc a))) / (L : ℝ) ≤
        (((1 : ℚ) / ((3 * L : ℕ) : ℚ) : ℚ) : ℝ)
      push_cast
      rw [div_le_div_iff₀ hL_pos (by positivity)]; nlinarith
    · change (((11 : ℚ) / ((24 * L : ℕ) : ℚ) : ℚ) : ℝ) < _
      push_cast
      by_cases hl : 1 ≤ V.witnessLength n
      · have hlo := (h1_ge1 hl).1
        have hstep : (11 : ℝ) / (24 * (L : ℝ)) <
            (1 - secondEigenvalue (V.isSymmetric_acceptOp (enc a))) / (L : ℝ) -
              3 * ((1 : ℝ) / (24 * ((1 : ℕ) : ℝ) * (L : ℝ))) := by
          have h1 : (1 - secondEigenvalue (V.isSymmetric_acceptOp (enc a))) / (L : ℝ) -
              3 * ((1 : ℝ) / (24 * ((1 : ℕ) : ℝ) * (L : ℝ))) ≥
              (13 : ℝ) / (24 * (L : ℝ)) := by
            have h2 : (2 / 3 : ℝ) ≤ 1 - secondEigenvalue (V.isSymmetric_acceptOp (enc a)) := by
              linarith
            have h3 : (2 / 3 : ℝ) / (L : ℝ) ≤
                (1 - secondEigenvalue (V.isSymmetric_acceptOp (enc a))) / (L : ℝ) :=
              div_le_div_of_nonneg_right h2 hL_pos.le
            have h4 : (2 / 3 : ℝ) / (L : ℝ) -
                3 * ((1 : ℝ) / (24 * ((1 : ℕ) : ℝ) * (L : ℝ))) = (13 : ℝ) / (24 * (L : ℝ)) := by
              field_simp; ring
            linarith
          have h5 : (11 : ℝ) / (24 * (L : ℝ)) < (13 : ℝ) / (24 * (L : ℝ)) :=
            div_lt_div_of_pos_right (by norm_num) (by positivity)
          linarith
        exact hstep.trans_le hlo
      · have hl0 : V.witnessLength n = 0 := by omega
        have hlo := h1_eq0 hl0
        have hstep : (11 : ℝ) / (24 * (L : ℝ)) <
            (1 : ℝ) / (L : ℝ) - 2 * ((1 : ℝ) / (24 * ((1 : ℕ) : ℝ) * (L : ℝ))) := by
          rw [show (1 : ℝ) / (L : ℝ) - 2 * ((1 : ℝ) / (24 * ((1 : ℕ) : ℝ) * (L : ℝ))) =
              (22 : ℝ) / (24 * (L : ℝ)) by field_simp; ring]
          exact div_lt_div_of_pos_right (by norm_num) (by positivity)
        exact hstep.trans_le hlo
  · let n := (enc a).length
    let N := max 2 (V.width n)
    let S := (schedWire0 N (compilePhaseCodes N (V.gates n))).length
    let L := S * (2 * N + 3)
    have hS : 1 + N * (N + 1) ≤ S := agikHamInst_S_ge V (enc a)
    have hN : 2 ≤ N := Nat.le_max_left 2 _
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by dsimp only [L]; nlinarith)
    obtain ⟨h0, _, _⟩ := agikHamInst_eigenvalues V le_rfl (enc a)
    have htop := (hV a).2 ha
    refine ⟨isValid_agikHamInst V le_rfl (enc a), ?_⟩
    change (((11 : ℚ) / ((24 * L : ℕ) : ℚ) : ℚ) : ℝ) < _
    push_cast
    have hstep : (11 : ℝ) / (24 * (L : ℝ)) <
        (1 - topEigenvalue (V.isSymmetric_acceptOp (enc a))) / (L : ℝ) -
          3 * ((1 : ℝ) / (24 * ((1 : ℕ) : ℝ) * (L : ℝ))) := by
      have h2 : (2 / 3 : ℝ) ≤ 1 - topEigenvalue (V.isSymmetric_acceptOp (enc a)) := by linarith
      have h3 : (2 / 3 : ℝ) / (L : ℝ) ≤
          (1 - topEigenvalue (V.isSymmetric_acceptOp (enc a))) / (L : ℝ) :=
        div_le_div_of_nonneg_right h2 hL_pos.le
      have h4 : (2 / 3 : ℝ) / (L : ℝ) -
          3 * ((1 : ℝ) / (24 * ((1 : ℕ) : ℝ) * (L : ℝ))) = (13 : ℝ) / (24 * (L : ℝ)) := by
        field_simp; ring
      have h5 : (11 : ℝ) / (24 * (L : ℝ)) < (13 : ℝ) / (24 * (L : ℝ)) :=
        div_lt_div_of_pos_right (by norm_num) (by positivity)
      linarith
    exact hstep.trans_le h0.1

/-- **Hardness direction of Lemma (`unique_qma.tex:1007-1011`)**:
`OneDPGLH 12` is `PromisePGQMA`-hard under deterministic polynomial-time promise reductions. -/
theorem OneDPGLH_PGQMA_hard {α : Type} (enc : α ↪ List Bool) (Q : PromiseProblem α)
    (hQ : Q ∈ PromisePGQMA enc) :
    PromiseProblem.PolyTimeReducible enc (encOneDPGLHInst 12) Q (OneDPGLH 12 (by omega)) := by
  obtain ⟨p, V, hp_pos, hV⟩ := hQ
  let Pfn : α → ℕ := fun a => p.eval (enc a).length
  have hPfn_pt : ComputableInPolyTime Pfn enc encUnary :=
    (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length enc)
  refine ⟨fun a => agikPGLHInst V (Pfn a) (enc a),
    computableInPolyTime_agikPGLHInst V Pfn hPfn_pt,
    fun {a} ha => ?_, fun {a} ha => ?_⟩
  · let n := (enc a).length
    let P := Pfn a
    let N := max 2 (V.width n)
    let S := (schedWire0 N (compilePhaseCodes N (V.gates n))).length
    let L := S * (2 * N + 3)
    have hP1 : 1 ≤ P := hp_pos n
    have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP1
    have hS : 1 + N * (N + 1) ≤ S := agikHamInst_S_ge V (enc a)
    have hN : 2 ≤ N := Nat.le_max_left 2 _
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by dsimp only [L]; nlinarith)
    obtain ⟨h0, h1_ge1, h1_eq0⟩ := agikHamInst_eigenvalues V hP1 (enc a)
    obtain ⟨htop, hgap⟩ := (hV a).1 ha
    dsimp only at htop hgap
    have h0' : (1 - topEigenvalue (V.isSymmetric_acceptOp (enc a))) / (L : ℝ) -
          3 * ((1 : ℝ) / (24 * (P : ℝ) * (L : ℝ))) ≤ _ ∧
        _ ≤ (1 - topEigenvalue (V.isSymmetric_acceptOp (enc a))) / (L : ℝ) := h0
    refine ⟨isValid_agikPGLHInst V hP1 (enc a), ?_, ?_⟩
    · refine h0'.2.trans ?_
      change (1 - topEigenvalue (V.isSymmetric_acceptOp (enc a))) / (L : ℝ) ≤
        (((1 : ℚ) / ((3 * L : ℕ) : ℚ) : ℚ) : ℝ)
      push_cast; rw [div_le_div_iff₀ hL_pos (by positivity)]; nlinarith
    · change (((1 : ℚ) / ((2 * P * L : ℕ) : ℚ) : ℚ) : ℝ) < _
      push_cast
      by_cases hl : 1 ≤ V.witnessLength n
      · have hlo : (1 - secondEigenvalue (V.isSymmetric_acceptOp (enc a))) / (L : ℝ) -
            3 * ((1 : ℝ) / (24 * (P : ℝ) * (L : ℝ))) ≤ _ := (h1_ge1 hl).1
        have hdiff : ((P : ℝ)⁻¹) / (L : ℝ) -
            3 * ((1 : ℝ) / (24 * (P : ℝ) * (L : ℝ))) = (7 : ℝ) / (8 * (P : ℝ) * (L : ℝ)) := by
          field_simp; ring
        have hge : ((P : ℝ)⁻¹) / (L : ℝ) ≤
            (1 - secondEigenvalue (V.isSymmetric_acceptOp (enc a))) / (L : ℝ) -
              (1 - topEigenvalue (V.isSymmetric_acceptOp (enc a))) / (L : ℝ) := by
          rw [← sub_div]; refine div_le_div_of_nonneg_right ?_ hL_pos.le; linarith
        have hlt : (1 : ℝ) / (2 * (P : ℝ) * (L : ℝ)) < (7 : ℝ) / (8 * (P : ℝ) * (L : ℝ)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
        exact (show (1 : ℝ) / (2 * (P : ℝ) * (L : ℝ)) < _ by linarith).trans_le
          (sub_le_sub hlo h0'.2)
      · have hl0 : V.witnessLength n = 0 := by omega
        have hlo : (1 : ℝ) / (L : ℝ) - 2 * ((1 : ℝ) / (24 * (P : ℝ) * (L : ℝ))) ≤ _ := h1_eq0 hl0
        have hsec0 : secondEigenvalue (V.isSymmetric_acceptOp (enc a)) = 0 :=
          secondEigenvalue_eq_zero_of_not_one_lt _ (by rw [hl0]; norm_num)
        rw [hsec0, sub_zero] at hgap
        have hge : ((P : ℝ)⁻¹) / (L : ℝ) ≤
            (1 : ℝ) / (L : ℝ) - (1 - topEigenvalue (V.isSymmetric_acceptOp (enc a))) / (L : ℝ) := by
          rw [← sub_div]; refine div_le_div_of_nonneg_right ?_ hL_pos.le; linarith
        have hdiff : ((P : ℝ)⁻¹) / (L : ℝ) -
            2 * ((1 : ℝ) / (24 * (P : ℝ) * (L : ℝ))) = (11 : ℝ) / (12 * (P : ℝ) * (L : ℝ)) := by
          field_simp; ring
        have hlt : (1 : ℝ) / (2 * (P : ℝ) * (L : ℝ)) < (11 : ℝ) / (12 * (P : ℝ) * (L : ℝ)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
        exact (show (1 : ℝ) / (2 * (P : ℝ) * (L : ℝ)) < _ by linarith).trans_le
          (sub_le_sub hlo h0'.2)
  · let n := (enc a).length
    let P := Pfn a
    let N := max 2 (V.width n)
    let S := (schedWire0 N (compilePhaseCodes N (V.gates n))).length
    let L := S * (2 * N + 3)
    have hP1 : 1 ≤ P := hp_pos n
    have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP1
    have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1
    have hS : 1 + N * (N + 1) ≤ S := agikHamInst_S_ge V (enc a)
    have hN : 2 ≤ N := Nat.le_max_left 2 _
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by dsimp only [L]; nlinarith)
    obtain ⟨h0, h1_ge1, h1_eq0⟩ := agikHamInst_eigenvalues V hP1 (enc a)
    obtain ⟨htop, hgap⟩ := (hV a).2 ha
    dsimp only at htop hgap
    have h0' : (1 - topEigenvalue (V.isSymmetric_acceptOp (enc a))) / (L : ℝ) -
          3 * ((1 : ℝ) / (24 * (P : ℝ) * (L : ℝ))) ≤ _ ∧
        _ ≤ (1 - topEigenvalue (V.isSymmetric_acceptOp (enc a))) / (L : ℝ) := h0
    refine ⟨isValid_agikPGLHInst V hP1 (enc a), ?_, ?_⟩
    · change (((11 : ℚ) / ((24 * L : ℕ) : ℚ) : ℚ) : ℝ) < _
      push_cast
      have h2 : (2 / 3 : ℝ) ≤ 1 - topEigenvalue (V.isSymmetric_acceptOp (enc a)) := by linarith
      have h3 : (2 / 3 : ℝ) / (L : ℝ) ≤
          (1 - topEigenvalue (V.isSymmetric_acceptOp (enc a))) / (L : ℝ) :=
        div_le_div_of_nonneg_right h2 hL_pos.le
      have h4 : 3 * ((1 : ℝ) / (24 * (P : ℝ) * (L : ℝ))) ≤ 3 * ((1 : ℝ) / (24 * (L : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      have h5 : (2 / 3 : ℝ) / (L : ℝ) - 3 * ((1 : ℝ) / (24 * (L : ℝ))) =
          (13 : ℝ) / (24 * (L : ℝ)) := by field_simp; ring
      have h6 : (11 : ℝ) / (24 * (L : ℝ)) < (13 : ℝ) / (24 * (L : ℝ)) :=
        div_lt_div_of_pos_right (by norm_num) (by positivity)
      exact (show (11 : ℝ) / (24 * (L : ℝ)) < _ by linarith).trans_le h0'.1
    · change (((1 : ℚ) / ((2 * P * L : ℕ) : ℚ) : ℚ) : ℝ) < _
      push_cast
      by_cases hl : 1 ≤ V.witnessLength n
      · have hlo : (1 - secondEigenvalue (V.isSymmetric_acceptOp (enc a))) / (L : ℝ) -
            3 * ((1 : ℝ) / (24 * (P : ℝ) * (L : ℝ))) ≤ _ := (h1_ge1 hl).1
        have hdiff : ((P : ℝ)⁻¹) / (L : ℝ) -
            3 * ((1 : ℝ) / (24 * (P : ℝ) * (L : ℝ))) = (7 : ℝ) / (8 * (P : ℝ) * (L : ℝ)) := by
          field_simp; ring
        have hge : ((P : ℝ)⁻¹) / (L : ℝ) ≤
            (1 - secondEigenvalue (V.isSymmetric_acceptOp (enc a))) / (L : ℝ) -
              (1 - topEigenvalue (V.isSymmetric_acceptOp (enc a))) / (L : ℝ) := by
          rw [← sub_div]; refine div_le_div_of_nonneg_right ?_ hL_pos.le; linarith
        have hlt : (1 : ℝ) / (2 * (P : ℝ) * (L : ℝ)) < (7 : ℝ) / (8 * (P : ℝ) * (L : ℝ)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
        exact (show (1 : ℝ) / (2 * (P : ℝ) * (L : ℝ)) < _ by linarith).trans_le
          (sub_le_sub hlo h0'.2)
      · have hl0 : V.witnessLength n = 0 := by omega
        have hlo : (1 : ℝ) / (L : ℝ) - 2 * ((1 : ℝ) / (24 * (P : ℝ) * (L : ℝ))) ≤ _ := h1_eq0 hl0
        have hsec0 : secondEigenvalue (V.isSymmetric_acceptOp (enc a)) = 0 :=
          secondEigenvalue_eq_zero_of_not_one_lt _ (by rw [hl0]; norm_num)
        rw [hsec0, sub_zero] at hgap
        have hge : ((P : ℝ)⁻¹) / (L : ℝ) ≤
            (1 : ℝ) / (L : ℝ) - (1 - topEigenvalue (V.isSymmetric_acceptOp (enc a))) / (L : ℝ) := by
          rw [← sub_div]; refine div_le_div_of_nonneg_right ?_ hL_pos.le; linarith
        have hdiff : ((P : ℝ)⁻¹) / (L : ℝ) -
            2 * ((1 : ℝ) / (24 * (P : ℝ) * (L : ℝ))) = (11 : ℝ) / (12 * (P : ℝ) * (L : ℝ)) := by
          field_simp; ring
        have hlt : (1 : ℝ) / (2 * (P : ℝ) * (L : ℝ)) < (11 : ℝ) / (12 * (P : ℝ) * (L : ℝ)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
        exact (show (1 : ℝ) / (2 * (P : ℝ) * (L : ℝ)) < _ by linarith).trans_le
          (sub_le_sub hlo h0'.2)

end SpectralReduction

end Papers.arxiv_0810_4840
