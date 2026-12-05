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

public import Papers.arxiv_0810_4840.HamiltonianHardnessGap
public import Papers.arxiv_0810_4840.UQMA

import CslibFrontier.Computability.Circuit.Quantum.Basic
import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
import CslibFrontier.Computability.Circuit.Quantum.PhaseCode.Relabel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# History-State Alignment and `H_in` / `H_out` Spectra for the 12-State 1-D Clock Hamiltonian

This module aligns the valid clock-path gauge unitary `validUnitary` with `evalShiftRounds` and
computes the exact quadratic forms of `H_in` and `H_out` on `histSubspace` for the 12-state 1-D
Hamiltonian construction.

## Main definitions

- `badInitCount`: number of input/ancilla qubits violating the initialization constraints.

## Main results

- `validUnitary_eq`, `validUnitary_round_start`, `validUnitary_last`: gauge-unitary alignment with
  the compiled shift-round schedule.
- `re_inner_evalHIn_histEmb`: exact `H_in` expectation formula on `histSubspace`.
- `acceptProb_padWidth`: invariance of verifier acceptance probability under width padding.
- `re_inner_evalHOut_histEmb`: exact `H_out` expectation formula on `histSubspace`.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Complexity Cslib.Quantum Turing.MultiTapeTM Finset
open scoped BigOperators InnerProductSpace

/-! ### Section 1: Alignment of `validUnitary` with `evalShiftRounds` -/

section ValidUnitaryAlignment

private theorem qubitsCast_refl_conj {q N : ℕ} (hq : q = N) :
    (qubitsCast hq.symm).trans
      ((LinearIsometryEquiv.refl ℂ (Qubits q)).trans (qubitsCast hq)) =
    LinearIsometryEquiv.refl ℂ (Qubits N) := by
  subst hq; ext ψ x; simp [qubitsCast_apply]

private theorem qubitsCast_applyBond2_conj {q N : ℕ} (hq : q = N) (k : ℕ) (hk : k + 1 < q)
    (u : Bond2Op) :
    (qubitsCast hq.symm).trans ((applyBond2 q k hk u).trans (qubitsCast hq)) =
      applyBond2 N k (hq ▸ hk) u := by
  subst hq; ext ψ x
  have hrfl : qubitsCast (rfl : q = q) ψ = ψ := by ext y; simp [qubitsCast_apply]
  simp [qubitsCast_apply, hrfl]

private theorem qubitsCast_applyWire0_conj {q N : ℕ} (hq : q = N) (hN : 2 ≤ N) (h0 : 0 < q)
    (v : Gate1Op) :
    (qubitsCast hq.symm).trans ((applyWire q 0 h0 v).trans (qubitsCast hq)) =
      applyWire0 N hN v := by
  subst hq; ext ψ x
  have hrfl : qubitsCast (rfl : q = q) ψ = ψ := by ext y; simp [qubitsCast_apply]
  simp [qubitsCast_apply, applyWire0_eq, hrfl]

/-- Exact unitary executed by `validUnitary` at every step `t = s * (2 N + 3) + r`. -/
theorem validUnitary_eq {N S : ℕ} (hN : 2 ≤ N) (w0 : List Gate1Op) (bd : List Bond2Op)
    (t : ℕ) (ht : t < S * (2 * N + 3)) :
    let per := 2 * N + 3
    let s := t / per
    let r := t % per
    validUnitary hN w0 bd ⟨t, ht⟩ =
      if hr : r < N - 1 then
        (evalShiftRounds N hN w0 bd s).trans
          ((if 1 ≤ s then applyWire0 N hN (w0.getD s .id) else LinearIsometryEquiv.refl ℂ _).trans
            (evalSweepAux N hN bd s r (by omega)))
      else
        evalShiftRounds N hN w0 bd (s + 1) := by
  induction t with
  | zero =>
    dsimp only
    simp only [Nat.zero_div, Nat.zero_mod, show (0 : ℕ) < N - 1 by omega, ↓reduceDIte,
      show ¬(1 ≤ 0) by omega, ↓reduceIte, evalShiftRounds_zero, evalSweepAux_zero,
      LinearIsometryEquiv.refl_trans]
    rfl
  | succ t ih =>
    let per := 2 * N + 3
    have hper : 0 < per := by omega
    let s := t / per
    let r := t % per
    have hr_lt : r < per := Nat.mod_lt t hper
    have hs_lt : s < S := Nat.div_lt_of_lt_mul (by dsimp only [per]; nlinarith)
    have ht' : t < S * (2 * N + 3) := by omega
    have ht'' : t < compLen N S .valid := ht'
    have hih := ih ht'
    dsimp only [per] at hih ⊢
    set c := compPath hN .valid ⟨t, ht''⟩
    have hc_eq : c = roundConfig (M := S + N + 2) (1 + s) N r (Nat.le_add_right 1 _) (by omega)
        (by split_ifs <;> omega) := rfl
    have hq : c.q = N := compPath_q hN .valid ⟨t, ht''⟩
    change (validUnitary hN w0 bd ⟨t, ht'⟩).trans
      ((qubitsCast hq.symm).trans ((clkStepEquiv S w0 bd c).trans (qubitsCast hq))) = _
    rw [hih]
    by_cases hwrap : r + 1 < per
    · have hdiv : (t + 1) / per = s := by
        have h1 := Nat.div_add_mod t per
        have h2 : t + 1 = (r + 1) + per * s := by dsimp only [s, r]; omega
        rw [h2, Nat.add_mul_div_left _ _ hper, Nat.div_eq_of_lt hwrap, zero_add]
      have hmod : (t + 1) % per = r + 1 := by
        have h1 := Nat.div_add_mod t per
        have h2 : t + 1 = (r + 1) + per * s := by dsimp only [s, r]; omega
        rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwrap]
      dsimp only [per] at hdiv hmod
      simp only [hdiv, hmod]
      by_cases hr1 : r < N - 1
      · have hc_A : c.h = .A := by rw [hc_eq, roundConfig_eq]; rw [dite_eq_left (by omega)]
        have hc_a : c.a = 1 + s := by rw [hc_eq]; exact roundConfig_a ..
        have hc_k : c.k = r := by rw [hc_eq, roundConfig_eq]; rw [dite_eq_left (by omega)]
        have hc_m : c.m = N - 1 - r := by
          rw [hc_eq, roundConfig_eq]; rw [dite_eq_left (by omega)]
        have hstep : clkStepEquiv S w0 bd c =
            applyBond2 c.q c.k (by rw [ClkConfig.q_eq]; simp [hc_A]; omega)
              (bd.getD (c.a + c.k) .id) :=
          clkStepEquiv_eq_of_A_pos w0 bd c hc_A (by omega)
        have hconj :
            (qubitsCast hq.symm).trans ((clkStepEquiv S w0 bd c).trans (qubitsCast hq)) =
              applyBond2 N r (by omega) (bd.getD (s + 1 + r) .id) := by
          rw [hstep, qubitsCast_applyBond2_conj hq]
          simp only [hc_a, hc_k, Nat.add_comm 1 s]
        rw [dite_eq_left hr1, hconj, ← LinearIsometryEquiv.trans_assoc,
          ← LinearIsometryEquiv.trans_assoc, ← evalSweepAux_succ N hN bd s r (by omega)]
        by_cases hr2 : r + 1 < N - 1
        · rw [dite_eq_left hr2]
        · rw [dite_eq_right hr2]
          have hreq : r + 1 = N - 1 := by omega
          rw [evalShiftRounds_succ, evalShiftRound_eq]
          congr 1; congr 1; simp only [hreq]
      · have hstep : clkStepEquiv S w0 bd c = LinearIsometryEquiv.refl ℂ (Qubits c.q) := by
          by_cases hrN : r < N
          · have hc_A : c.h = .A := by rw [hc_eq, roundConfig_eq]; rw [dite_eq_left hrN]
            have hc_m : c.m = 0 := by
              rw [hc_eq, roundConfig_eq]; rw [dite_eq_left hrN]; dsimp only; omega
            exact clkStepEquiv_eq_of_A_zero w0 bd c hc_A hc_m
          · by_cases hrEq : r = N
            · have hc_E : c.h = .E := by
                rw [hc_eq, roundConfig_eq]; rw [dite_eq_right hrN, dite_eq_left hrEq]
              exact clkStepEquiv_eq_of_E w0 bd c hc_E
            · have hc_L : c.h = .L := by
                rw [hc_eq, roundConfig_eq]
                rw [dite_eq_right hrN, dite_eq_right hrEq, dite_eq_left (by omega)]
              exact clkStepEquiv_eq_of_L w0 bd c hc_L
        rw [dite_eq_right hr1, dite_eq_right (by omega), hstep, qubitsCast_refl_conj hq,
          LinearIsometryEquiv.trans_refl]
    · have hrmax : r = 2 * N + 2 := by dsimp only [per] at hwrap hr_lt; omega
      have hdiv : (t + 1) / per = s + 1 := by
        have h1 := Nat.div_add_mod t per
        have h2 : t + 1 = per * (s + 1) := by dsimp only [s, r, per] at h1 hrmax ⊢; nlinarith
        rw [h2, Nat.mul_div_right _ hper]
      have hmod : (t + 1) % per = 0 := by
        have h1 := Nat.div_add_mod t per
        have h2 : t + 1 = per * (s + 1) := by dsimp only [s, r, per] at h1 hrmax ⊢; nlinarith
        rw [h2, Nat.mul_mod_right]
      have hs1_lt : 1 + s < S := by
        have h1 := Nat.div_add_mod t per; dsimp only [s, r, per] at h1 hrmax ⊢; nlinarith
      have hc_W : c.h = .W := by
        rw [hc_eq, roundConfig_eq]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
      have hc_a : c.a = 1 + s := by rw [hc_eq]; exact roundConfig_a ..
      have hc_m : c.m = N := by
        rw [hc_eq, roundConfig_eq]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
      have hstep : clkStepEquiv S w0 bd c =
          applyWire c.q 0 (by rw [ClkConfig.q_eq]; simp [hc_W]; omega) (w0.getD c.a .id) :=
        clkStepEquiv_eq_of_W_pos w0 bd c hc_W (by omega) (by omega)
      have hconj :
          (qubitsCast hq.symm).trans ((clkStepEquiv S w0 bd c).trans (qubitsCast hq)) =
            applyWire0 N hN (w0.getD (s + 1) .id) := by
        rw [hstep, qubitsCast_applyWire0_conj hq hN, hc_a, Nat.add_comm 1 s]
      dsimp only [per, s] at hdiv hmod hconj ⊢
      have hnr : ¬(t % (2 * N + 3) < N - 1) := by dsimp only [r, per] at hrmax; omega
      simp only [hdiv, hmod, hnr, show (0 : ℕ) < N - 1 by omega, ↓reduceDIte,
        Nat.le_add_left 1 _, ↓reduceIte, evalSweepAux_zero, LinearIsometryEquiv.trans_refl, hconj]

theorem validUnitary_round_start {N S : ℕ} (hN : 2 ≤ N) (w0 : List Gate1Op) (bd : List Bond2Op)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s < S) :
    validUnitary (S := S) hN w0 bd ⟨s * (2 * N + 3), by nlinarith⟩ =
      (evalShiftRounds N hN w0 bd s).trans (applyWire0 N hN (w0.getD s .id)) := by
  have h := validUnitary_eq (S := S) hN w0 bd (s * (2 * N + 3)) (by nlinarith)
  dsimp only at h
  simp only [Nat.mul_div_cancel s (by omega : 0 < 2 * N + 3), Nat.mul_mod_left,
    show (0 : ℕ) < N - 1 by omega, ↓reduceDIte, hs1, ↓reduceIte, evalSweepAux_zero,
    LinearIsometryEquiv.trans_refl] at h
  exact h

theorem validUnitary_last {N S : ℕ} (hN : 2 ≤ N) (hS : 1 ≤ S) (w0 : List Gate1Op)
    (bd : List Bond2Op) :
    validUnitary (S := S) hN w0 bd ⟨S * (2 * N + 3) - 1, Nat.sub_lt (by nlinarith) Nat.one_pos⟩ =
      evalShiftRounds N hN w0 bd S := by
  have h := validUnitary_eq (S := S) hN w0 bd (S * (2 * N + 3) - 1)
    (Nat.sub_lt (by nlinarith) Nat.one_pos)
  dsimp only at h
  have hsplit : S * (2 * N + 3) - 1 = (2 * N + 2) + (2 * N + 3) * (S - 1) := by
    cases S with
    | zero => omega
    | succ s => rw [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_comm s]; omega
  have hdiv : (S * (2 * N + 3) - 1) / (2 * N + 3) = S - 1 := by
    rw [hsplit, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have hmod : (S * (2 * N + 3) - 1) % (2 * N + 3) = 2 * N + 2 := by
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  simp only [hdiv, hmod, show ¬(2 * N + 2 < N - 1) by omega, ↓reduceDIte,
    show S - 1 + 1 = S by omega] at h
  exact h

end ValidUnitaryAlignment

/-! ### Section 2: `H_in` Spectrum on `histSubspace` -/

section InputPenaltySpectrum

/-- Number of non-witness qubits of `z : Fin N → Bool` disagreeing with the expected input `x`
or ancilla `0`. -/
@[expose] def badInitCount (N l : ℕ) (x : List Bool) (z : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin N =>
    (i.val < x.length ∧ z i ≠ x.getD i.val false) ∨ (x.length + l ≤ i.val ∧ z i = true)).card

/-- Explicit cardinality formula for `badInitCount`. -/
theorem badInitCount_eq (N l : ℕ) (x : List Bool) (z : Fin N → Bool) :
    badInitCount N l x z =
      (Finset.univ.filter fun i : Fin N =>
        (i.val < x.length ∧ z i ≠ x.getD i.val false) ∨
          (x.length + l ≤ i.val ∧ z i = true)).card :=
  rfl

private theorem encodeClkConfig_head_A {M : ℕ} (c : ClkConfig M) (z : Fin c.q → Bool)
    (i : Fin M) (hi : i.val = c.a + c.k) (hA : c.h = .A) :
    encodeClkConfig c z i = stA (z ⟨c.k, by rw [ClkConfig.q_eq]; simp [hA]⟩) :=
  (encodeClkConfig_head c z i hi).1 hA

private theorem encodeClkConfig_head_W {M : ℕ} (c : ClkConfig M) (z : Fin c.q → Bool)
    (i : Fin M) (hi : i.val = c.a + c.k) (hW' : c.h = .W) :
    encodeClkConfig c z i = stW :=
  (encodeClkConfig_head c z i hi).2.2.2 hW'

private theorem sum_clkKernel_eq_sum_valid {N S : ℕ} (hN : 2 ≤ N)
    (f : (Fin (S + N + 2) → Fin 12) → ℝ) (hf0 : ∀ s, ¬IsClkLegal (S + N + 2) s → f s = 0)
    (hsupp : ∀ k : CompId N S, k ≠ .valid → ∀ t z, f (encodeClkConfig (compPath hN k t) z) = 0) :
    ∑ y : Fin (S + N + 2) → Fin 12, f y =
      ∑ t : Fin (compLen N S .valid), ∑ z : Fin N → Bool,
        f (encodeClkConfig (compPath hN .valid t)
          (fun i => z ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (compPath_q hN .valid t)⟩)) := by
  have hfilt : ∑ y : Fin (S + N + 2) → Fin 12, f y =
      ∑ y ∈ Finset.univ.filter (fun y => IsClkLegal (S + N + 2) y), f y := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hl : IsClkLegal (S + N + 2) y
    · rw [ite_eq_left hl]
    · rw [ite_eq_right hl, hf0 y hl]
  rw [hfilt]
  have hbij : ∑ y ∈ Finset.univ.filter (fun y => IsClkLegal (S + N + 2) y), f y =
      ∑ c : ClkConfig (S + N + 2), ∑ z : Fin c.q → Bool, f (encodeClkConfig c z) := by
    rw [← Fintype.sum_sigma']
    symm
    refine Finset.sum_bij (fun p _ => encodeClkConfig p.1 p.2)
      (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, isClkLegal_encodeClkConfig _ _⟩)
      (fun _ _ _ _ h => encodeClkConfig_injective h)
      (fun y hy => by
        obtain ⟨c, z, rfl⟩ := exists_encodeClkConfig_of_isClkLegal (by omega)
          (Finset.mem_filter.mp hy).2
        exact ⟨⟨c, z⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hbij, ← Fintype.sum_equiv (Equiv.ofBijective _ (compPath_bijective hN))
    (fun p : Σ k : CompId N S, Fin (compLen N S k) =>
      ∑ z : Fin (compPath hN p.1 p.2).q → Bool, f (encodeClkConfig (compPath hN p.1 p.2) z))
    _ (fun _ => rfl), Fintype.sum_sigma]
  rw [Finset.sum_eq_single CompId.valid]
  · refine Finset.sum_congr rfl fun t _ => ?_
    let e : (Fin N → Bool) ≃ (Fin (compPath hN .valid t).q → Bool) :=
      Equiv.arrowCongr (finCongr (compPath_q hN .valid t).symm) (Equiv.refl Bool)
    exact (Fintype.sum_equiv e (fun z => f (encodeClkConfig (compPath hN .valid t) (e z)))
      (fun z => f (encodeClkConfig (compPath hN .valid t) z)) (fun _ => rfl)).symm
  · intro k _ hk
    exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun z _ => hsupp k hk t z
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem norm_sq_histEmb_encode_valid {N S : ℕ} (hN : 2 ≤ N) (hS : 1 ≤ S)
    (w0 : List Gate1Op) (bd : List Bond2Op) (φ : Qubits N)
    (t : Fin (compLen N S .valid)) (z : Fin N → Bool) :
    ‖(histEmb hN hS w0 bd φ).1.ofLp (encodeClkConfig (compPath hN .valid t)
        (fun i => z ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (compPath_q hN .valid t)⟩))‖ ^ 2 =
      ((S * (2 * N + 3) : ℕ) : ℝ)⁻¹ *
        ‖(validUnitary (S := S) hN w0 bd ⟨t.val, t.isLt⟩ φ).ofLp z‖ ^ 2 := by
  have h1 : (histEmb hN hS w0 bd φ).1.ofLp (encodeClkConfig (compPath hN .valid t)
      (fun i => z ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (compPath_q hN .valid t)⟩)) =
      (clkSlice (histEmb hN hS w0 bd φ).1 (compPath hN .valid t)).ofLp
        (fun i => z ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (compPath_q hN .valid t)⟩) := rfl
  rw [h1, clkSlice_histEmb hN hS w0 bd φ .valid t, dite_eq_left rfl]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, qubitsCast_apply, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

private theorem histEmb_encode_ne_valid {N S : ℕ} (hN : 2 ≤ N) (hS : 1 ≤ S)
    (w0 : List Gate1Op) (bd : List Bond2Op) (φ : Qubits N)
    {k : CompId N S} (hk : k ≠ .valid) (t : Fin (compLen N S k))
    (z : Fin (compPath hN k t).q → Bool) :
    (histEmb hN hS w0 bd φ).1.ofLp (encodeClkConfig (compPath hN k t) z) = 0 := by
  have h1 : (histEmb hN hS w0 bd φ).1.ofLp (encodeClkConfig (compPath hN k t) z) =
      (clkSlice (histEmb hN hS w0 bd φ).1 (compPath hN k t)).ofLp z := rfl
  rw [h1, clkSlice_histEmb, dite_eq_right hk]; rfl

private theorem valid_encode_stX_stA_iff {N S : ℕ} (hN : 2 ≤ N) {s : ℕ} (hs : s < S)
    (b : Bool) (t : Fin (compLen N S .valid)) (z : Fin N → Bool) :
    (encodeClkConfig (compPath hN .valid t)
        (fun i => z ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (compPath_q hN .valid t)⟩) ⟨s, by omega⟩ =
          stX ∧
     encodeClkConfig (compPath hN .valid t)
        (fun i => z ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (compPath_q hN .valid t)⟩)
        ⟨s + 1, by omega⟩ = stA b) ↔
    (t = ⟨s * (2 * N + 3), by dsimp only [compLen]; nlinarith⟩ ∧ z ⟨0, by omega⟩ = b) := by
  set c := compPath hN .valid t
  set z' : Fin c.q → Bool :=
    fun i => z ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (compPath_q hN .valid t)⟩
  constructor
  · rintro ⟨hX, hA⟩
    have hshX := congrArg shapeOf hX
    have hshA := congrArg shapeOf hA
    rw [shapeOf_encodeClkConfig] at hshX hshA
    rw [show shapeOf stX = .X from rfl] at hshX
    rw [shapeOf_stA] at hshA
    have hnotX (h : HeadKind) : h.toShape ≠ .X := by cases h <;> decide
    have eq_of_A {h : HeadKind} : h.toShape = .A → h = .A := by cases h <;> decide
    have hs_lt : s < c.a := by
      dsimp only at hshX; split_ifs at hshX with h1 h2 h3
      · exact h1
      · exact (hnotX c.h hshX).elim
    have hpos : s + 1 = c.a + c.k ∧ c.h = .A := by
      dsimp only at hshA; split_ifs at hshA with h1 h2 h3
      exact ⟨h3, eq_of_A hshA⟩
    have hca : c.a = s + 1 := by omega
    have hck : c.k = 0 := by omega
    have hdiv : t.val / (2 * N + 3) = s := by
      have ha : c.a = 1 + t.val / (2 * N + 3) := by
        dsimp only [c]; rw [compPath_valid, roundConfig_a]
      omega
    have hmod : t.val % (2 * N + 3) = 0 := by
      have hst : roundStep c = t.val % (2 * N + 3) := by
        dsimp only [c]; rw [compPath_valid, roundStep_roundConfig]
      rw [roundStep_of_A hpos.2, hck] at hst; exact hst.symm
    have hteq : t = ⟨s * (2 * N + 3), by rw [compLen_valid]; nlinarith⟩ := by
      apply Fin.ext; dsimp only
      have hdm := Nat.div_add_mod t.val (2 * N + 3)
      rw [hdiv, hmod] at hdm; linarith
    refine ⟨hteq, ?_⟩
    have hA_eq : encodeClkConfig c z' ⟨s + 1, by omega⟩ = stA b := hA
    rw [encodeClkConfig_head_A c z' ⟨s + 1, by omega⟩ (by dsimp only; omega) hpos.2] at hA_eq
    have hbit := congrArg bitOf hA_eq
    rw [bitOf_stA, bitOf_stA] at hbit
    simpa [z', hck] using hbit
  · rintro ⟨rfl, hzb⟩
    have hdiv : (s * (2 * N + 3)) / (2 * N + 3) = s := Nat.mul_div_cancel s (by omega)
    have hmod : (s * (2 * N + 3)) % (2 * N + 3) = 0 := Nat.mul_mod_left s (2 * N + 3)
    have hca : c.a = 1 + s := by dsimp only [c]; rw [compPath_valid, roundConfig_a, hdiv]
    have hck : c.k = 0 := by
      dsimp only [c]; rw [compPath_valid, roundConfig_eq]
      simp only [hmod, show (0 : ℕ) < N by omega, ↓reduceDIte]
    have hcA : c.h = .A := by
      dsimp only [c]; rw [compPath_valid, roundConfig_eq]
      simp only [hmod, show (0 : ℕ) < N by omega, ↓reduceDIte]
    constructor
    · change encodeClkConfig c z' ⟨s, by omega⟩ = stX
      rw [encodeClkConfig_apply, dite_eq_left (by dsimp only; omega)]
    · change encodeClkConfig c z' ⟨s + 1, by omega⟩ = stA b
      rw [encodeClkConfig_head_A c z' ⟨s + 1, by omega⟩ (by dsimp only; omega) hcA]
      simp only [z', hck, hzb]

private theorem re_inner_diagProj_stX_stA_histEmb {N S : ℕ} (hN : 2 ≤ N) (hS : 1 ≤ S)
    (w0 : List Gate1Op) (bd : List Bond2Op) (φ : Qubits N)
    {s : ℕ} (hs : s < S) (b : Bool) :
    RCLike.re ⟪evalTwoSiteEntry s (by omega) (diagProj 1 stX (stA b)) (histEmb hN hS w0 bd φ).1,
        (histEmb hN hS w0 bd φ).1⟫_ℂ =
      ((S * (2 * N + 3) : ℕ) : ℝ)⁻¹ *
        ∑ z : Fin N → Bool,
          if z ⟨0, by omega⟩ = b then
            ‖(validUnitary (S := S) hN w0 bd ⟨s * (2 * N + 3), by nlinarith⟩ φ).ofLp z‖ ^ 2
          else 0 := by
  rw [isSymmetric_evalTwoSiteEntry s (by omega) (diagProj 1 stX (stA b)),
    re_inner_evalTwoSiteEntry_diagProj, Rat.cast_one, one_mul]
  rw [sum_clkKernel_eq_sum_valid hN
    (fun y => if y ⟨s, by omega⟩ = stX ∧ y ⟨s + 1, by omega⟩ = stA b then
      ‖(histEmb hN hS w0 bd φ).1.ofLp y‖ ^ 2 else 0)
    (fun y hy => by rw [(histEmb hN hS w0 bd φ).2 y hy]; simp)
    (fun k hk t z => by rw [histEmb_encode_ne_valid hN hS w0 bd φ hk t z]; simp)]
  rw [Finset.sum_eq_single
    (⟨s * (2 * N + 3), by rw [compLen_valid]; nlinarith⟩ : Fin (compLen N S .valid))]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [if_congr (valid_encode_stX_stA_iff hN hs b _ z) rfl rfl]
    simp only [true_and, norm_sq_histEmb_encode_valid]
    split_ifs <;> ring
  · intro t _ ht
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [if_congr (valid_encode_stX_stA_iff hN hs b t z) rfl rfl]
    rw [ite_eq_right (fun h => ht h.1)]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem schedWire0_compilePhaseCodes_prefix_id {N : ℕ}
    (gs : List PhaseGateCode) {j : ℕ} (hj : j < 1 + N * (N + 1)) :
    (schedWire0 N (compilePhaseCodes N gs)).getD j .id = .id := by
  rw [schedWire0_eq, compilePhaseCodes_eq, cycPowOps_eq]
  simp only [List.flatMap_append]
  have hpref : ([Gate1Op.id] ++ (List.replicate N MacroOp.cyc).flatMap (opWire0 N)) =
      List.replicate (1 + N * (N + 1)) Gate1Op.id := by
    have hfm : ∀ k : ℕ, (List.replicate k MacroOp.cyc).flatMap (opWire0 N) =
        List.replicate (k * (N + 1)) Gate1Op.id := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.replicate_succ, List.flatMap_cons, ih, opWire0_cyc]
        simp only [← List.replicate_add]
        congr 1; ring
    rw [hfm N, List.replicate_add, List.replicate_one]
  rw [← List.singleton_append, ← List.append_assoc, hpref, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [hj])]
  simp [hj]

private theorem sum_cycPowOps_wire0 {N : ℕ} (hN : 2 ≤ N) (r : Fin N) (b : Bool) (φ : Qubits N) :
    ∑ z : Fin N → Bool,
      (if z ⟨0, by omega⟩ = b then ‖(evalMacroOps N hN (cycPowOps r.val) φ).ofLp z‖ ^ 2 else 0) =
    ∑ u : Fin N → Bool,
      if u ⟨if r.val = 0 then 0 else N - r.val, by have := r.isLt; split_ifs <;> omega⟩ = b then
        ‖φ.ofLp u‖ ^ 2
      else 0 := by
  let σ : Equiv.Perm (Fin N) :=
    { toFun := fun i => ⟨(i.val + N - r.val) % N, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.val + r.val) % N, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => Fin.ext (by
        dsimp only; have hi := i.isLt; have hr := r.isLt
        by_cases h : r.val ≤ i.val
        · rw [show i.val + N - r.val = (i.val - r.val) + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : i.val - r.val < N), show i.val - r.val + r.val = i.val
              by omega, Nat.mod_eq_of_lt hi]
        · rw [Nat.mod_eq_of_lt (by omega : i.val + N - r.val < N),
            show i.val + N - r.val + r.val = i.val + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hi])
      right_inv := fun i => Fin.ext (by
        dsimp only; have hi := i.isLt; have hr := r.isLt
        by_cases h : i.val + r.val < N
        · rw [Nat.mod_eq_of_lt h, show i.val + r.val + N - r.val = i.val + N by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · rw [show i.val + r.val = (i.val + r.val - N) + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : i.val + r.val - N < N),
            show i.val + r.val - N + N - r.val = i.val by omega, Nat.mod_eq_of_lt hi]) }
  have hket (u : Fin N → Bool) : evalMacroOps N hN (cycPowOps r.val) (ket u) = ket (u ∘ σ) := by
    rw [evalMacroOps_cycPowOps_ket]
    congr 1; funext i; congr 1; apply Fin.ext
    simp [σ, Nat.mod_eq_of_lt r.isLt]
  have happ (z : Fin N → Bool) :
      (evalMacroOps N hN (cycPowOps r.val) φ).ofLp z = φ.ofLp (z ∘ σ.symm) := by
    have hdecomp : φ = ∑ u : Fin N → Bool, φ.ofLp u • ket u := by
      ext v; simp [WithLp.ofLp_sum, ket_apply]
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul, hket, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, ket_apply]
    rw [Finset.sum_eq_single (z ∘ σ.symm)]
    · have h1 : (z ∘ σ.symm) ∘ σ = z := by funext i; simp
      rw [h1, ite_eq_left rfl, mul_one]
    · intro u _ hu
      have hne : z ≠ u ∘ σ := fun h => hu (by funext i; rw [h]; simp)
      rw [ite_eq_right hne, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [happ]
  let e : (Fin N → Bool) ≃ (Fin N → Bool) := Equiv.arrowCongr σ (Equiv.refl Bool)
  refine Fintype.sum_equiv e _ _ fun z => ?_
  have he0 : (e z) ⟨if r.val = 0 then 0 else N - r.val, by have := r.isLt; split_ifs <;> omega⟩ =
      z ⟨0, by omega⟩ := by
    change z (σ.symm ⟨if r.val = 0 then 0 else N - r.val, _⟩) = z ⟨0, by omega⟩
    congr 1; apply Fin.ext; dsimp only [σ, Equiv.coe_fn_symm_mk]
    by_cases hr0 : r.val = 0
    · simp [hr0]
    · rw [ite_eq_right hr0, show N - r.val + r.val = N by omega, Nat.mod_self]
  rw [he0]; rfl

/-- Exact evaluation of `H_in` on any history state `histEmb φ`: equals `(1 / L) * ∑_z badInit(z)
|φ_z|²`. -/
theorem re_inner_evalHIn_histEmb (V : UniformPhaseVerifierFamily) (x : List Bool)
    (φ : Qubits (max 2 (V.width x.length))) :
    let N := max 2 (V.width x.length)
    let l := V.witnessLength x.length
    let ops := compilePhaseCodes N (V.gates x.length)
    let w0 := schedWire0 N ops
    let bd := schedBonds N ops
    let S := w0.length
    have hN : 2 ≤ N := Nat.le_max_left 2 _
    have hS : 1 ≤ S := le_trans (Nat.le_add_right 1 _) (agikHamInst_S_ge V x)
    RCLike.re ⟪evalHIn N S l x (histEmb hN hS w0 bd φ).1, (histEmb hN hS w0 bd φ).1⟫_ℂ =
      ((S * (2 * N + 3) : ℕ) : ℝ)⁻¹ *
        ∑ z : Fin N → Bool, (badInitCount N l x z : ℝ) * ‖φ.ofLp z‖ ^ 2 := by
  intro N l ops w0 bd S hN hS
  have hS_ge : 1 + N * (N + 1) ≤ S := agikHamInst_S_ge V x
  have hsum_in : evalHIn N S l x =
      ∑ r : Fin N, evalTwoSiteTerm (n := S + N + 2) (1 + r.val * (N + 1))
        (by have := r.isLt; nlinarith)
        (let wire := if r.val == 0 then 0 else N - r.val
         if wire < x.length then [diagProj 1 stX (stA (!(x.getD wire false)))]
         else if wire < x.length + l then []
         else [diagProj 1 stX (stA true)]) := by
    rw [evalHIn_eq_sum]
    let active : Finset (Fin (S + N + 1)) :=
      Finset.univ.image fun r : Fin N => ⟨1 + r.val * (N + 1), by have := r.isLt; nlinarith⟩
    have hzero : ∀ j : Fin (S + N + 1), j ∉ active →
        evalTwoSiteTerm (n := S + N + 2) j.val (by omega) (inTerm N l x j.val) = 0 := by
      intro j hj
      have hnone : ∀ r ∈ List.range N, (j.val == 1 + r * (N + 1)) = false := by
        intro r hr
        rw [beq_eq_false_iff_ne]; intro heq; apply hj
        rw [Finset.mem_image]
        exact ⟨⟨r, List.mem_range.mp hr⟩, Finset.mem_univ _, Fin.ext heq.symm⟩
      have hemp : inTerm N l x j.val = [] := by
        rw [inTerm_eq, List.flatMap_eq_nil_iff]; intro r hr; rw [hnone r hr]; rfl
      simp [hemp, evalTwoSiteTerm_eq_sum]
    rw [← Finset.sum_subset (Finset.subset_univ active) (fun j _ hj => hzero j hj)]
    rw [Finset.sum_image (by
      intro a _ b _ hab
      have hval := congrArg Fin.val hab; dsimp only at hval
      apply Fin.ext; nlinarith)]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1; rw [inTerm_eq]
    have hflat : ∀ k : ℕ, (r.val < k →
        ((List.range k).flatMap fun r' =>
          if 1 + r.val * (N + 1) == 1 + r' * (N + 1) then
            let wire := if r' == 0 then 0 else N - r'
            if wire < x.length then [diagProj 1 stX (stA (!(x.getD wire false)))]
            else if wire < x.length + l then []
            else [diagProj 1 stX (stA true)]
          else []) =
        (let wire := if r.val == 0 then 0 else N - r.val
         if wire < x.length then [diagProj 1 stX (stA (!(x.getD wire false)))]
         else if wire < x.length + l then []
         else [diagProj 1 stX (stA true)])) ∧
      (k ≤ r.val →
        ((List.range k).flatMap fun r' =>
          if 1 + r.val * (N + 1) == 1 + r' * (N + 1) then
            let wire := if r' == 0 then 0 else N - r'
            if wire < x.length then [diagProj 1 stX (stA (!(x.getD wire false)))]
            else if wire < x.length + l then []
            else [diagProj 1 stX (stA true)]
          else []) = []) := by
      intro k
      induction k with
      | zero => exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
      | succ k ih =>
        constructor
        · intro hk
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
          by_cases heq : r.val = k
          · subst heq; rw [ih.2 le_rfl, List.nil_append]; simp
          · rw [ih.1 (by omega)]; simp [heq]
        · intro hk
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih.2 (by omega)]
          have hne : r.val ≠ k := by omega
          simp [hne]
    exact (hflat N).1 r.isLt
  rw [hsum_in, LinearMap.sum_apply, sum_inner, map_sum]
  have hterm (r : Fin N) :
      RCLike.re ⟪evalTwoSiteTerm (n := S + N + 2) (1 + r.val * (N + 1))
          (by have := r.isLt; nlinarith)
          (let wire := if r.val == 0 then 0 else N - r.val
           if wire < x.length then [diagProj 1 stX (stA (!(x.getD wire false)))]
           else if wire < x.length + l then []
           else [diagProj 1 stX (stA true)]) (histEmb hN hS w0 bd φ).1,
        (histEmb hN hS w0 bd φ).1⟫_ℂ =
      ((S * (2 * N + 3) : ℕ) : ℝ)⁻¹ *
        ∑ z : Fin N → Bool,
          let wIdx : Fin N :=
            ⟨if r.val = 0 then 0 else N - r.val, by have := r.isLt; split_ifs <;> omega⟩
          if (wIdx.val < x.length ∧ z wIdx ≠ x.getD wIdx.val false) ∨
              (x.length + l ≤ wIdx.val ∧ z wIdx = true) then
            ‖φ.ofLp z‖ ^ 2
          else 0 := by
    let sr := 1 + r.val * (N + 1)
    have hsr1 : 1 ≤ sr := by omega
    have hsr_lt : sr < S := by have := r.isLt; dsimp only [sr]; nlinarith
    have hU_sr : validUnitary (S := S) hN w0 bd ⟨sr * (2 * N + 3), by nlinarith⟩ =
        evalMacroOps N hN (cycPowOps r.val) := by
      rw [validUnitary_round_start hN w0 bd hsr1 hsr_lt]
      have hwid : w0.getD sr .id = .id :=
        schedWire0_compilePhaseCodes_prefix_id (V.gates x.length)
          (by have := r.isLt; dsimp only [sr]; nlinarith)
      rw [hwid, applyWire0_id, LinearIsometryEquiv.trans_refl]
      have hops_split : ops = cycPowOps r.val ++
          (cycPowOps (N - r.val) ++ (V.gates x.length).flatMap (compilePhaseCode N)) := by
        dsimp only [ops]; rw [compilePhaseCodes_eq, cycPowOps_eq, cycPowOps_eq, cycPowOps_eq]
        rw [← List.append_assoc, ← List.replicate_add, show r.val + (N - r.val) = N by omega]
      have hsr_eq : sr = schedRounds N (cycPowOps r.val) := by
        rw [schedRounds_eq, cycPowOps_eq]
        simp [sr, opRounds_cyc]
      dsimp only [w0, bd]
      rw [hops_split, hsr_eq]
      exact evalShiftRounds_sched_prefix hN (cycPowOps r.val) _
    have hwire_eq : (if (r.val == 0) = true then 0 else N - r.val) =
        if r.val = 0 then 0 else N - r.val := by simp
    dsimp only
    rw [hwire_eq]
    let wVal := if r.val = 0 then 0 else N - r.val
    let wIdx : Fin N := ⟨wVal, by have := r.isLt; dsimp only [wVal]; split_ifs <;> omega⟩
    by_cases h1 : wVal < x.length
    · rw [ite_eq_left h1, evalTwoSiteTerm_eq_sum]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [re_inner_diagProj_stX_stA_histEmb hN hS w0 bd φ hsr_lt, hU_sr,
        sum_cycPowOps_wire0 hN r _ φ]
      congr 1; refine Finset.sum_congr rfl fun z _ => ?_
      have hiff : (z wIdx = !(x.getD wVal false)) ↔
          ((wIdx.val < x.length ∧ z wIdx ≠ x.getD wIdx.val false) ∨
            (x.length + l ≤ wIdx.val ∧ z wIdx = true)) := by
        have hnot : ¬x.length + l ≤ wIdx.val := by dsimp only [wIdx]; omega
        simp only [hnot, false_and, or_false, show wIdx.val < x.length from h1, true_and]
        cases z wIdx <;> cases x.getD wVal false <;> decide
      exact if_congr hiff rfl rfl
    · rw [ite_eq_right h1]
      by_cases h2 : wVal < x.length + l
      · rw [ite_eq_left h2, evalTwoSiteTerm_eq_sum]
        simp only [List.map_nil, List.sum_nil, LinearMap.zero_apply, inner_zero_left, map_zero]
        symm; rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun z _ => ?_
        have hf : ¬((wIdx.val < x.length ∧ z wIdx ≠ x.getD wIdx.val false) ∨
            (x.length + l ≤ wIdx.val ∧ z wIdx = true)) := by dsimp only [wIdx]; omega
        rw [ite_eq_right hf]
      · rw [ite_eq_right h2, evalTwoSiteTerm_eq_sum]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [re_inner_diagProj_stX_stA_histEmb hN hS w0 bd φ hsr_lt, hU_sr,
          sum_cycPowOps_wire0 hN r _ φ]
        congr 1; refine Finset.sum_congr rfl fun z _ => ?_
        have hiff : (z wIdx = true) ↔
            ((wIdx.val < x.length ∧ z wIdx ≠ x.getD wIdx.val false) ∨
              (x.length + l ≤ wIdx.val ∧ z wIdx = true)) := by
          have hge : x.length + l ≤ wIdx.val := by dsimp only [wIdx]; omega
          have hnot : ¬wIdx.val < x.length := by dsimp only [wIdx]; omega
          simp [hnot, hge]
        exact if_congr hiff rfl rfl
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  let inv : Fin N ≃ Fin N :=
    { toFun := fun r => ⟨if r.val = 0 then 0 else N - r.val, by have := r.isLt; split_ifs <;> omega⟩
      invFun := fun r =>
        ⟨if r.val = 0 then 0 else N - r.val, by have := r.isLt; split_ifs <;> omega⟩
      left_inv := fun r => Fin.ext (by
        dsimp only; have hr := r.isLt
        by_cases h0 : r.val = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte, show N - r.val ≠ 0 by omega]; omega)
      right_inv := fun r => Fin.ext (by
        dsimp only; have hr := r.isLt
        by_cases h0 : r.val = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte, show N - r.val ≠ 0 by omega]; omega) }
  refine (Fintype.sum_equiv inv _
    (fun i : Fin N =>
      if (i.val < x.length ∧ z i ≠ x.getD i.val false) ∨ (x.length + l ≤ i.val ∧ z i = true) then
        ‖φ.ofLp z‖ ^ 2
      else 0) (fun _ => rfl)).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl

end InputPenaltySpectrum

/-! ### Section 3: Width-Padding Invariance and `H_out` on `validInSubspace` -/

section OutputPenaltySpectrum

private theorem phaseGateCode_relabel_id (c : PhaseGateCode) :
    c.relabel id = c := by
  rcases c with ⟨p, k, t, cs⟩
  simp [PhaseGateCode.relabel]

/-- Running `V.gates n` on a padded register of width `N ≥ V.width n` with extra qubits in `|0⟩`
produces the exact same acceptance probability as `V.acceptProb x ψ`. -/
theorem acceptProb_padWidth (V : UniformPhaseVerifierFamily) (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) :
    let n := x.length
    let N := max 2 (V.width n)
    let eWit : Fin (V.witnessLength n) ↪ Fin N :=
      blockEmb n (by have := V.add_witnessLength_le n; omega)
    measureProb
      ((Circuit.ofPhaseCodes N (V.gates n)).eval (embedState eWit (inputState N x) ψ))
      (accepting N) = V.acceptProb x ψ := by
  intro n N eWit
  let w := V.width n
  have hw_pos : 0 < w := V.width_pos n
  have hwN : w ≤ N := Nat.le_max_right 2 w
  let ePad : Fin w ↪ Fin N := blockEmb 0 (by omega)
  have hcirc : Circuit.ofPhaseCodes N (V.gates n) =
      (Circuit.ofPhaseCodes w (V.gates n)).mapWires ePad := by
    have hmap : (V.gates n).map (PhaseGateCode.relabel id) = V.gates n := by
      rw [show PhaseGateCode.relabel id = id from funext phaseGateCode_relabel_id, List.map_id]
    conv_lhs => rw [← hmap]
    exact Circuit.ofPhaseCodes_map_relabel ePad id (fun i => by simp [ePad, blockEmb])
      (V.wellFormed n)
  have hpad_state : embedState eWit (inputState N x) ψ =
      embedState ePad (fun _ => false)
        (embedState (V.witnessQubits n) (inputState w x) ψ) := by
    ext z
    simp only [embedState_apply]
    have hagree : AgreeOff eWit z (inputState N x) ↔
        (AgreeOff ePad z (fun _ => false) ∧
          AgreeOff (V.witnessQubits n) (z ∘ ePad) (inputState w x)) := by
      constructor
      · intro h
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · have hge : w ≤ j.val := by
            by_contra hlt; push Not at hlt
            exact hj ⟨j.val, hlt⟩ (Fin.ext (by simp [ePad, blockEmb]))
          have hnw : ∀ k : Fin (V.witnessLength n), eWit k ≠ j := by
            intro k hk; have := V.add_witnessLength_le n; have := k.isLt
            have hv : k.val + n = j.val := congrArg Fin.val hk
            omega
          rw [h j hnw]; unfold inputState
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by have := V.le_width n; omega)]
          rfl
        · have hnw : ∀ k : Fin (V.witnessLength n), eWit k ≠ ePad j := by
            intro k hk; apply hj k; apply Fin.ext
            have hval : k.val + n = j.val + 0 := congrArg Fin.val hk
            change k.val + n = j.val; omega
          have := h (ePad j) hnw
          simpa [ePad, inputState, blockEmb] using this
      · rintro ⟨h1, h2⟩ j hj
        by_cases hjw : j.val < w
        · have hj_eq : j = ePad ⟨j.val, hjw⟩ := Fin.ext (by simp [ePad, blockEmb])
          rw [hj_eq]
          have hnw : ∀ k : Fin (V.witnessLength n), V.witnessQubits n k ≠ ⟨j.val, hjw⟩ := by
            intro k hk; apply hj k; apply Fin.ext
            have hval : k.val + n = j.val := congrArg Fin.val hk
            change k.val + n = j.val + 0; omega
          have := h2 ⟨j.val, hjw⟩ hnw
          simpa [ePad, inputState, blockEmb] using this
        · have hnp : ∀ k : Fin w, ePad k ≠ j := by
            intro k hk; have := k.isLt
            have hv : k.val + 0 = j.val := congrArg Fin.val hk
            omega
          rw [h1 j hnp]; unfold inputState
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by have := V.le_width n; omega)]
          rfl
    by_cases ha : AgreeOff eWit z (inputState N x)
    · have ⟨h1, h2⟩ := hagree.mp ha
      rw [ite_eq_left ha, ite_eq_left h1, ite_eq_left h2]
      exact congrArg ψ.ofLp (funext fun k => congrArg z
        (Fin.ext (show k.val + n = (k.val + n) + 0 by omega)))
    · rw [ite_eq_right ha]
      by_cases h1 : AgreeOff ePad z (fun _ => false)
      · have h2 : ¬AgreeOff (V.witnessQubits n) (z ∘ ePad) (inputState w x) :=
          fun h2 => ha (hagree.mpr ⟨h1, h2⟩)
        rw [ite_eq_left h1, ite_eq_right h2]
      · rw [ite_eq_right h1]
  rw [hcirc, hpad_state, Circuit.eval_mapWires_embedState,
    UniformPhaseVerifierFamily.acceptProb_eq_measureProb]
  unfold measureProb
  set φ₀ := (Circuit.ofPhaseCodes w (V.gates n)).eval
    (embedState (V.witnessQubits n) (inputState w x) ψ)
  have hterm (z : Fin N → Bool) :
      (if z ∈ accepting N then ‖(embedState ePad (fun _ => false) φ₀).ofLp z‖ ^ 2 else 0) =
      if AgreeOff ePad z (fun _ => false) then
        (if z ∘ ePad ∈ accepting w then ‖φ₀.ofLp (z ∘ ePad)‖ ^ 2 else 0)
      else 0 := by
    have hacc : z ∈ accepting N ↔ z ∘ ePad ∈ accepting w := by
      rw [mem_accepting (by omega), mem_accepting hw_pos]
      simp [ePad, blockEmb]
    rw [embedState_apply, if_congr hacc rfl rfl]
    split_ifs <;> simp
  have h1 : ∑ z ∈ accepting N, ‖(embedState ePad (fun _ => false) φ₀).ofLp z‖ ^ 2 =
      ∑ z : Fin N → Bool,
        if z ∈ accepting N then ‖(embedState ePad (fun _ => false) φ₀).ofLp z‖ ^ 2 else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [h1]
  simp_rw [hterm]
  rw [sum_agreeOff_comp ePad (fun _ => false)
    (fun y => if y ∈ accepting w then ‖φ₀.ofLp y‖ ^ 2 else 0)]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem valid_encode_stW_stQ_iff {N S : ℕ} (hN : 2 ≤ N) (hS : 1 ≤ S)
    (t : Fin (compLen N S .valid)) (z : Fin N → Bool) :
    (encodeClkConfig (compPath hN .valid t)
        (fun i => z ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (compPath_q hN .valid t)⟩) ⟨S, by omega⟩ =
          stW ∧
     encodeClkConfig (compPath hN .valid t)
        (fun i => z ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (compPath_q hN .valid t)⟩) ⟨S + 1, by omega⟩ =
          stQ false) ↔
    (t = ⟨S * (2 * N + 3) - 1,
        by dsimp only [compLen]; exact Nat.sub_lt (by nlinarith) Nat.one_pos⟩ ∧
      z ⟨0, by omega⟩ = false) := by
  set c := compPath hN .valid t
  set z' : Fin c.q → Bool :=
    fun i => z ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (compPath_q hN .valid t)⟩
  constructor
  · rintro ⟨hW, hQ⟩
    have hshW := congrArg shapeOf hW
    rw [shapeOf_encodeClkConfig, show shapeOf stW = .W from rfl] at hshW
    have eq_of_W {h : HeadKind} : h.toShape = .W → h = .W := by cases h <;> decide
    have hpos : S = c.a + c.k ∧ c.h = .W := by
      dsimp only at hshW; split_ifs at hshW with h1 h2 h3
      exact ⟨h3, eq_of_W hshW⟩
    have hck : c.k = 0 := c.hW hpos.2
    have hca : c.a = S := by omega
    have hdiv : t.val / (2 * N + 3) = S - 1 := by
      have ha : c.a = 1 + t.val / (2 * N + 3) := by
        dsimp only [c]; rw [compPath_valid, roundConfig_a]
      omega
    have hmod : t.val % (2 * N + 3) = 2 * N + 2 := by
      have hst : roundStep c = t.val % (2 * N + 3) := by
        dsimp only [c]; rw [compPath_valid, roundStep_roundConfig]
      have hcq : c.q = N := compPath_q hN .valid t
      rw [roundStep_of_W hpos.2, hcq] at hst; exact hst.symm
    have hteq : t = ⟨S * (2 * N + 3) - 1,
        by rw [compLen_valid]; exact Nat.sub_lt (by nlinarith) Nat.one_pos⟩ := by
      apply Fin.ext; dsimp only
      have hdm := Nat.div_add_mod t.val (2 * N + 3)
      rw [hdiv, hmod] at hdm
      cases S with
      | zero => omega
      | succ s => rw [Nat.add_sub_cancel] at hdm; rw [Nat.succ_mul, Nat.mul_comm s]; omega
    refine ⟨hteq, ?_⟩
    have hQ' : encodeClkConfig c z' ⟨S + 1, by omega⟩ = stQ false := hQ
    have hbit := congrArg bitOf hQ'
    rw [bitOf_stQ] at hbit
    rw [encodeClkConfig_apply] at hbit
    have hcm : c.m = N := by
      have hcq : c.q = N := compPath_q hN .valid t
      rw [ClkConfig.q_eq, hck, hpos.2] at hcq
      simp only [reduceCtorEq, ↓reduceIte, zero_add] at hcq; exact hcq
    rw [dite_eq_right (by dsimp only; omega), dite_eq_right (by dsimp only; omega),
      dite_eq_right (by dsimp only; omega), dite_eq_left (by dsimp only; omega), bitOf_stQ] at hbit
    have hidx : (⟨S + 1 - c.a - (if c.h = .A then 0 else 1), by
        rw [ClkConfig.q_eq, hck, hcm, hpos.2]; simp; omega⟩ : Fin c.q) =
        ⟨0, by have := compPath_q hN .valid t; rw [compQ_valid] at this; dsimp only [c] at this ⊢
               omega⟩ := by
      apply Fin.ext; simp [hca, hpos.2]
    simpa [z', hidx] using hbit
  · rintro ⟨rfl, hz0⟩
    have hsplit : S * (2 * N + 3) - 1 = (2 * N + 2) + (2 * N + 3) * (S - 1) := by
      cases S with
      | zero => omega
      | succ s => rw [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_comm s]; omega
    have hdiv : (S * (2 * N + 3) - 1) / (2 * N + 3) = S - 1 := by
      rw [hsplit, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    have hmod : (S * (2 * N + 3) - 1) % (2 * N + 3) = 2 * N + 2 := by
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hca : c.a = S := by dsimp only [c]; rw [compPath_valid, roundConfig_a, hdiv]; omega
    have hcW : c.h = .W := by
      dsimp only [c]; rw [compPath_valid, roundConfig_eq]
      simp only [hmod, show ¬(2 * N + 2 < N) by omega, show ¬(2 * N + 2 = N) by omega,
        show ¬(2 * N + 2 < 2 * N + 2) by omega, ↓reduceDIte]
    have hck : c.k = 0 := c.hW hcW
    have hcm : c.m = N := by
      have hcq : c.q = N := compPath_q hN .valid _
      rw [ClkConfig.q_eq, hck, hcW] at hcq
      simp only [reduceCtorEq, ↓reduceIte, zero_add] at hcq; exact hcq
    constructor
    · change encodeClkConfig c z' ⟨S, by omega⟩ = stW
      exact encodeClkConfig_head_W c z' ⟨S, by omega⟩ (by dsimp only; omega) hcW
    · change encodeClkConfig c z' ⟨S + 1, by omega⟩ = stQ false
      rw [encodeClkConfig_apply]
      rw [dite_eq_right (by dsimp only; omega), dite_eq_right (by dsimp only; omega),
        dite_eq_right (by dsimp only; omega), dite_eq_left (by dsimp only; omega)]
      congr 1
      have hidx : (⟨S + 1 - c.a - (if c.h = .A then 0 else 1), by
          rw [ClkConfig.q_eq, hck, hcm, hcW]; simp; omega⟩ : Fin c.q) =
          ⟨0, by
            have := compPath_q hN .valid
              ⟨S * (2 * N + 3) - 1,
                by rw [compLen_valid]; exact Nat.sub_lt (by nlinarith) Nat.one_pos⟩
            rw [compQ_valid] at this; dsimp only [c] at this ⊢; omega⟩ := by
        apply Fin.ext; simp [hca, hcW]
      simpa [z', hidx] using hz0

/-- Exact evaluation of `H_out` on any history state `histEmb φ`: equals `(1 / L) * (‖φ‖² -
Pr[accept U_N φ])`. -/
theorem re_inner_evalHOut_histEmb (V : UniformPhaseVerifierFamily) (x : List Bool)
    (φ : Qubits (max 2 (V.width x.length))) :
    let N := max 2 (V.width x.length)
    let ops := compilePhaseCodes N (V.gates x.length)
    let w0 := schedWire0 N ops
    let bd := schedBonds N ops
    let S := w0.length
    have hN : 2 ≤ N := Nat.le_max_left 2 _
    have hS : 1 ≤ S := le_trans (Nat.le_add_right 1 _) (agikHamInst_S_ge V x)
    RCLike.re ⟪evalHOut N S (histEmb hN hS w0 bd φ).1, (histEmb hN hS w0 bd φ).1⟫_ℂ =
      ((S * (2 * N + 3) : ℕ) : ℝ)⁻¹ *
        (‖φ‖ ^ 2 -
          measureProb ((Circuit.ofPhaseCodes N (V.gates x.length)).eval φ) (accepting N)) := by
  intro N ops w0 bd S hN hS
  rw [evalHOut_eq_single, isSymmetric_evalTwoSiteEntry S (by omega) _,
    re_inner_evalTwoSiteEntry_diagProj, Rat.cast_one, one_mul]
  rw [sum_clkKernel_eq_sum_valid hN
    (fun y => if y ⟨S, by omega⟩ = stW ∧ y ⟨S + 1, by omega⟩ = stQ false then
      ‖(histEmb hN hS w0 bd φ).1.ofLp y‖ ^ 2 else 0)
    (fun y hy => by rw [(histEmb hN hS w0 bd φ).2 y hy]; simp)
    (fun k hk t z => by rw [histEmb_encode_ne_valid hN hS w0 bd φ hk t z]; simp)]
  have hlast : S * (2 * N + 3) - 1 < compLen N S .valid := by
    rw [compLen_valid]; exact Nat.sub_lt (by nlinarith) Nat.one_pos
  let tlast : Fin (compLen N S .valid) := ⟨S * (2 * N + 3) - 1, hlast⟩
  rw [Finset.sum_eq_single tlast]
  · have hU_last : validUnitary (S := S) hN w0 bd ⟨tlast.val, tlast.isLt⟩ =
        (Circuit.ofPhaseCodes N (V.gates x.length)).eval := by
      rw [validUnitary_last hN hS w0 bd]
      have hS_eq : S = schedRounds N ops := length_schedWire0 hN ops
      dsimp only [w0, bd]
      rw [hS_eq, evalShiftRounds_sched_total hN ops]
      exact evalMacroOps_compilePhaseCodes (V.wellFormed x.length)
    set ψ := (Circuit.ofPhaseCodes N (V.gates x.length)).eval φ
    have hsplit_sum :
        (∑ z : Fin N → Bool,
          if encodeClkConfig (compPath hN .valid tlast)
                (fun i => z ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (compPath_q hN .valid tlast)⟩)
                ⟨S, by omega⟩ = stW ∧
             encodeClkConfig (compPath hN .valid tlast)
                (fun i => z ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (compPath_q hN .valid tlast)⟩)
                ⟨S + 1, by omega⟩ = stQ false then
            ‖(histEmb hN hS w0 bd φ).1.ofLp
              (encodeClkConfig (compPath hN .valid tlast)
                (fun i => z ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (compPath_q hN .valid tlast)⟩))‖ ^ 2
          else 0) =
        ((S * (2 * N + 3) : ℕ) : ℝ)⁻¹ *
          ∑ z : Fin N → Bool, if z ⟨0, by omega⟩ = false then ‖ψ.ofLp z‖ ^ 2 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [if_congr (valid_encode_stW_stQ_iff hN hS tlast z) rfl rfl]
      simp only [tlast, true_and, norm_sq_histEmb_encode_valid, hU_last]
      split_ifs
      · rfl
      · simp
    rw [hsplit_sum]
    congr 1
    have htot : ∑ z : Fin N → Bool, ‖ψ.ofLp z‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]
    have hacc : measureProb ψ (accepting N) =
        ∑ z : Fin N → Bool, if z ⟨0, by omega⟩ = true then ‖ψ.ofLp z‖ ^ 2 else 0 := by
      unfold measureProb
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext z; simp [mem_accepting (by linarith : 0 < N)]) fun _ _ => rfl
    have hadd :
        (∑ z : Fin N → Bool, if z ⟨0, by omega⟩ = false then ‖ψ.ofLp z‖ ^ 2 else 0) +
        (∑ z : Fin N → Bool, if z ⟨0, by omega⟩ = true then ‖ψ.ofLp z‖ ^ 2 else 0) =
        ∑ z : Fin N → Bool, ‖ψ.ofLp z‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      cases z ⟨0, by omega⟩ <;> simp
    linarith
  · intro t _ ht
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [if_congr (valid_encode_stW_stQ_iff hN hS t z) rfl rfl]
    rw [ite_eq_right (fun h => ht h.1)]
  · intro h; exact (h (Finset.mem_univ _)).elim

end OutputPenaltySpectrum

end Papers.arxiv_0810_4840
