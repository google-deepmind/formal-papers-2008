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

public import Papers.arxiv_0810_4840.HamiltonianContainment
public import Papers.arxiv_0810_4840.HamiltonianHardness
public import Papers.arxiv_0810_4840.PGQMA
public import Papers.arxiv_0810_4840.QCMA
public import Papers.arxiv_0810_4840.QCMABase

import CslibFrontier.Computability.Circuit.Quantum.Basic
import CslibFrontier.Computability.Complexity.Classes.QMA.NP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Data.List.OfFnGetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1-D Unique & Poly-Gapped Local Hamiltonian Completeness, `QCMA`-Hardness, and Ground-State No-Go

This module proves the headline Hamiltonian complexity and ground-state approximation theorems of
Section 1.2 and Section 6 (`unique_qma.tex:323-360, 974-1011`):

1. **Completeness**: `OneDULH 12` is `PromiseUQMA`-complete (`OneDULH_PromiseComplete_UQMA`,
   Lemma `ULHcomplete` / `le:onedulh_is_uqmac`), and `OneDPGLH 12` is `PromisePGQMA`-complete
   (`OneDPGLH_PromiseComplete_PGQMA`).
2. **`QCMA`-hardness under randomized reductions**: both `OneDULH 12`
   (`OneDULH_PromiseHardUnderRP_QCMA`, Theorem `thm:onedulh_is_qcma_hard`) and `OneDPGLH 12`
   (`OneDPGLH_PromiseHardUnderRP_QCMA`, Theorem `polygappedQCMAhard`) are `PromiseQCMA`-hard under
   one-sided randomized polynomial-time reductions.
3. **Ground-state approximation no-go** (`corapprox_qcma_rpEquiv_np`, Theorem `corapprox`): if any
   classically parameterized family of quantum states (`ClassicalStateFamily 12`) with polynomial
   description length and polytime local-energy evaluation approximates ground states of 1-D
   poly-gapped local Hamiltonians to inverse-polynomial accuracy, then `OneDULH 12 ∈ PromiseNP` and
   `PromiseQCMA =_R PromiseNP`.
4. **Non-vacuity witnesses**: an explicit computational-basis `ClassicalStateFamily 12` witness
   (`computationalBasisFamily`) and concrete non-degenerate YES/NO instances of `OneDULH 12` and
   `OneDPGLH 12` on `Qudits 2 12`.

## Main definitions

- `ClassicalStateFamily`: classically parameterized family of normalized qudit states supporting
  polynomial-time local-Hamiltonian energy estimation.
- `ApproximatesPolyGappedGroundStates`: inverse-polynomial ground-state energy approximation for
  poly-gapped 1-D local Hamiltonians.

## Main results

- `OneDULH_PromiseComplete_UQMA`, `OneDPGLH_PromiseComplete_PGQMA`.
- `OneDULH_PromiseHardUnderRP_QCMA`, `OneDPGLH_PromiseHardUnderRP_QCMA`.
- `PromiseNP_subset_PromiseQCMA`, `OneDULH_mem_PromiseNP_of_approximates`,
  `corapprox_qcma_rpEquiv_np`.
- `computationalBasisFamily`, `oneDULH_yes_witness`, `oneDULH_no_witness`,
  `oneDPGLH_yes_witness`, `oneDPGLH_no_witness`.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Complexity Cslib.Quantum Turing.MultiTapeTM Finset
open scoped BigOperators InnerProductSpace

/-! ### Completeness and `QCMA`-Hardness of `OneDULH 12` and `OneDPGLH 12` -/

section CompletenessAndHardness

/-- **Lemma `ULHcomplete` / `le:onedulh_is_uqmac` (`unique_qma.tex:323-326, 974-982`)**:
`OneDULH 12` is `PromiseUQMA`-complete under deterministic polynomial-time promise reductions. -/
theorem OneDULH_PromiseComplete_UQMA :
    PromiseComplete PromiseUQMA (encOneDLocalHamInst 12) (OneDULH 12 (by omega)) :=
  ⟨OneDULH_mem_PromiseUQMA 12 (by omega), fun enc Q hQ => OneDULH_UQMA_hard enc Q hQ⟩

/-- **Lemma (`unique_qma.tex:1007-1011`)**: `OneDPGLH 12` is `PromisePGQMA`-complete under
deterministic polynomial-time promise reductions. -/
theorem OneDPGLH_PromiseComplete_PGQMA :
    PromiseComplete PromisePGQMA (encOneDPGLHInst 12) (OneDPGLH 12 (by omega)) :=
  ⟨OneDPGLH_mem_PromisePGQMA 12 (by omega), fun enc Q hQ => OneDPGLH_PGQMA_hard enc Q hQ⟩

/-- **Theorem `thm:onedulh_is_qcma_hard` (`unique_qma.tex:332-335`)**: `OneDULH 12` is
`PromiseQCMA`-hard under one-sided randomized polynomial-time reductions. -/
theorem OneDULH_PromiseHardUnderRP_QCMA :
    PromiseHardUnderRP PromiseQCMA (encOneDLocalHamInst 12) (OneDULH 12 (by omega)) :=
  PromiseHardUnderRP.of_classRPReducible_of_complete
    (PromiseQCMA_classRPReducible_PromiseUQCMA.trans
      (PromiseClassRPReducible.of_subset (C₁ := PromiseUQCMA) (C₂ := PromiseUQMA)
        (fun {_} _ => PromiseUQCMA_subset_PromiseUQMA)))
    OneDULH_PromiseComplete_UQMA

/-- **Theorem `polygappedQCMAhard` / `thm:onedplh_is_qcma_hard` (`unique_qma.tex:357-360`)**:
`OneDPGLH 12` is `PromiseQCMA`-hard under one-sided randomized polynomial-time reductions. -/
theorem OneDPGLH_PromiseHardUnderRP_QCMA :
    PromiseHardUnderRP PromiseQCMA (encOneDPGLHInst 12) (OneDPGLH 12 (by omega)) :=
  PromiseHardUnderRP.of_classRPReducible_of_complete
    (PromiseClassRPReducible.trans
      (PromiseQCMA_classRPReducible_PromiseUQCMA.trans
        (PromiseClassRPReducible.of_subset (C₁ := PromiseUQCMA) (C₂ := PromiseUQMA)
          (fun {_} _ => PromiseUQCMA_subset_PromiseUQMA)))
      (PromiseClassRPReducible.of_subset (C₁ := PromiseUQMA) (C₂ := PromisePGQMA)
        (fun {_} _ => PromiseUQMA_subset_PromisePGQMA)))
    OneDPGLH_PromiseComplete_PGQMA

/-- **`PromiseNP ⊆ PromiseQCMA`**: every classical NP verifier embeds into a `QCMA` verifier with
completeness `1 ≥ 2/3` and soundness `0 ≤ 1/3` via `UniformVerifierFamily.ofNP`. -/
theorem PromiseNP_subset_PromiseQCMA {α : Type} {enc : α ↪ List Bool} :
    PromiseNP enc ⊆ PromiseQCMA enc := by
  intro Q hQ
  obtain ⟨p, V, hV, hyes, hno⟩ := mem_PromiseNP_iff.mp hQ
  obtain ⟨F, hF⟩ := exists_uniformCircuitFamily hV
  have hket (a : α)
      (z : Fin ((UniformVerifierFamily.ofNP F p).witnessLength (enc a).length) → Bool) :
      (UniformVerifierFamily.ofNP F p).acceptProb (enc a) (ket z) =
        if V (a, List.ofFn z) then 1 else 0 := by
    rw [UniformVerifierFamily.acceptProb_ofNP_ket, ← hF (a, List.ofFn z)]
    rfl
  refine ⟨UniformVerifierFamily.ofNP F p, fun a => ⟨fun ha => ?_, fun ha z => ?_⟩⟩
  · obtain ⟨w, hw, hVw⟩ := hyes a ha
    have hofFn : List.ofFn (fun i : Fin ((UniformVerifierFamily.ofNP F p).witnessLength
        (enc a).length) => w.getD i false) = w := List.ofFn_getD_eq_of_length false hw
    refine ⟨fun i => w.getD i false, ?_⟩
    rw [hket, hofFn, hVw]
    norm_num
  · have hlen : (List.ofFn z).length = p.eval (enc a).length := List.length_ofFn ..
    rw [hket, hno a ha _ hlen]
    norm_num

end CompletenessAndHardness

/-! ### Ground-State Approximation No-Go Theorem (`corapprox`) -/

section GroundStateApproximation

/-- A family of `n`-site `d`-dimensional quantum states satisfying properties (i) and (ii) of
Theorem `corapprox` (`unique_qma.tex:337-347`):
(i) each state is described by `paramPoly(|inst|)` classical bits;
(ii) local-Hamiltonian expectation values `⟨ψ(w)| H |ψ(w)⟩` can be estimated in deterministic
polynomial time to inverse-polynomial accuracy `1 / (4 * invGap)`. -/
structure ClassicalStateFamily (d : ℕ) where
  /-- Polynomial parameter description length. -/
  paramPoly : Polynomial ℕ
  /-- Normalized quantum state `|ψ(w)⟩ ∈ (ℂ^d)^{⊗ n}` specified by parameter string `w`. -/
  state : (n : ℕ) → List Bool → Qudits n d
  /-- Every parameter string specifies a unit vector. -/
  norm_state : ∀ n w, ‖state n w‖ = 1
  /-- Deterministic polynomial-time estimator of `Re ⟨H ψ(w), ψ(w)⟩`. -/
  evalEnergy : OneDLocalHamInst d × List Bool → ℚ
  /-- `evalEnergy` is computable in deterministic polynomial time. -/
  computableInPolyTime_evalEnergy :
    ComputableInPolyTime evalEnergy (encPair (encOneDLocalHamInst d) encBits) encRat
  /-- On every valid instance `inst`, `evalEnergy` approximates `Re ⟨H ψ(w), ψ(w)⟩` within
  `1 / (4 * inst.invGap)`. -/
  evalEnergy_approx : ∀ (inst : OneDLocalHamInst d) (w : List Bool), inst.IsValid →
    |(evalEnergy (inst, w) : ℝ) -
      RCLike.re ⟪evalOneDHam inst (state inst.sites w), state inst.sites w⟫_ℂ| ≤
      (1 : ℝ) / (4 * (inst.invGap : ℝ))

/-- Ground states of valid 1-D poly-gapped local Hamiltonians (spectral gap `> 1 / invGap`) can
be approximated to inverse-polynomial energy accuracy `1 / (4 * invGap)` by states in `F`. -/
@[expose] def ApproximatesPolyGappedGroundStates (d : ℕ) (hd : 2 ≤ d)
    (F : ClassicalStateFamily d) : Prop :=
  ∀ (inst : OneDLocalHamInst d) (hv : inst.IsValid),
    let hH := isSymmetric_evalOneDHam inst
    let hN := finrank_qudits inst.sites d
    let hdim := inst.one_lt_dim hd hv
    (1 : ℝ) / (inst.invGap : ℝ) <
      secondMinEigenvalue hH hN hdim - minEigenvalue hH hN (by omega) →
    ∃ w : List Bool, w.length = F.paramPoly.eval (encOneDLocalHamInst d inst).length ∧
      RCLike.re ⟪evalOneDHam inst (F.state inst.sites w), F.state inst.sites w⟫_ℂ ≤
        minEigenvalue hH hN (by omega) + (1 : ℝ) / (4 * (inst.invGap : ℝ))

private theorem computableInPolyTime_oneDLocalHamInst_raw :
    ComputableInPolyTime
      (fun inst : OneDLocalHamInst 12 =>
        (inst.terms, (inst.a, (inst.b, (inst.invGap, inst.normCap)))))
      (encOneDLocalHamInst 12)
      (encPair (encList (encTwoSiteTerm 12))
        (encPair encRat (encPair encRat (encPair encUnary encUnary)))) :=
  ComputableInPolyTime.id'.of_enc_eq fun inst => encOneDLocalHamInst_apply inst

/-- If a `ClassicalStateFamily 12` approximates ground states of 1-D poly-gapped local Hamiltonians
to inverse-polynomial accuracy, then `OneDULH 12 ∈ PromiseNP` (`unique_qma.tex:349`). -/
theorem OneDULH_mem_PromiseNP_of_approximates (F : ClassicalStateFamily 12)
    (happrox : ApproximatesPolyGappedGroundStates 12 (by omega) F) :
    OneDULH 12 (by omega) ∈ PromiseNP (encOneDLocalHamInst 12) := by
  let V : OneDLocalHamInst 12 × List Bool → Bool :=
    fun p => decide (2 * F.evalEnergy p ≤ p.1.a + p.1.b)
  have hV : ComputableInPolyTime V (encPair (encOneDLocalHamInst 12) encBits) encBool := by
    have hinst : ComputableInPolyTime (fun p : OneDLocalHamInst 12 × List Bool => p.1)
        (encPair (encOneDLocalHamInst 12) encBits) (encOneDLocalHamInst 12) :=
      ComputableInPolyTime.fst _ _
    have htail := (ComputableInPolyTime.snd _ _).comp
      (computableInPolyTime_oneDLocalHamInst_raw.comp hinst)
    have ha : ComputableInPolyTime (fun p : OneDLocalHamInst 12 × List Bool => p.1.a)
        (encPair (encOneDLocalHamInst 12) encBits) encRat :=
      (ComputableInPolyTime.fst _ _).comp htail
    have hb : ComputableInPolyTime (fun p : OneDLocalHamInst 12 × List Bool => p.1.b)
        (encPair (encOneDLocalHamInst 12) encBits) encRat :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp htail)
    have h2e : ComputableInPolyTime (fun p : OneDLocalHamInst 12 × List Bool => 2 * F.evalEnergy p)
        (encPair (encOneDLocalHamInst 12) encBits) encRat :=
      ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (2 : ℚ))
        F.computableInPolyTime_evalEnergy
    have hab : ComputableInPolyTime (fun p : OneDLocalHamInst 12 × List Bool => p.1.a + p.1.b)
        (encPair (encOneDLocalHamInst 12) encBits) encRat :=
      ComputableInPolyTime.rat_add' ha hb
    exact ComputableInPolyTime.rat_le' h2e hab
  refine mem_PromiseNP_iff.mpr ⟨F.paramPoly, V, hV, fun inst hinst => ?_, fun inst hinst w _ => ?_⟩
  · rcases hinst with ⟨hv, hlow, hhigh⟩
    have hg : (1 : ℝ) / (inst.invGap : ℝ) ≤ (inst.b : ℝ) - (inst.a : ℝ) := hv.2.2.1
    have hgap : (1 : ℝ) / (inst.invGap : ℝ) <
        secondMinEigenvalue (isSymmetric_evalOneDHam inst) (finrank_qudits inst.sites 12)
          (inst.one_lt_dim (by omega) hv) -
        minEigenvalue (isSymmetric_evalOneDHam inst) (finrank_qudits inst.sites 12) (by
          have := inst.one_lt_dim (by omega) hv; omega) := by linarith
    obtain ⟨w, hwlen, hwen⟩ := happrox inst hv hgap
    refine ⟨w, hwlen, ?_⟩
    have herr := (abs_le.mp (F.evalEnergy_approx inst w hv)).2
    have hreal : 2 * (F.evalEnergy (inst, w) : ℝ) ≤ (inst.a : ℝ) + (inst.b : ℝ) := by
      have hdiv : (1 : ℝ) / (4 * (inst.invGap : ℝ)) + (1 : ℝ) / (4 * (inst.invGap : ℝ)) =
          (1 : ℝ) / (2 * (inst.invGap : ℝ)) := by ring
      have h2div : 2 * ((1 : ℝ) / (2 * (inst.invGap : ℝ))) = (1 : ℝ) / (inst.invGap : ℝ) := by
        ring
      linarith
    have hq : 2 * F.evalEnergy (inst, w) ≤ inst.a + inst.b := by exact_mod_cast hreal
    simp [V, hq]
  · rcases hinst with ⟨hv, hlow⟩
    have hg_pos : (0 : ℝ) < (1 : ℝ) / (inst.invGap : ℝ) :=
      div_pos zero_lt_one (Nat.cast_pos.mpr hv.2.1)
    have hg : (1 : ℝ) / (inst.invGap : ℝ) ≤ (inst.b : ℝ) - (inst.a : ℝ) := hv.2.2.1
    have hray := minEigenvalue_le_re_inner (isSymmetric_evalOneDHam inst)
      (finrank_qudits inst.sites 12) (by have := inst.one_lt_dim (by omega) hv; omega)
      (F.state inst.sites w)
    rw [F.norm_state inst.sites w, one_pow, mul_one] at hray
    have herr := (abs_le.mp (F.evalEnergy_approx inst w hv)).1
    have hreal : (inst.a : ℝ) + (inst.b : ℝ) < 2 * (F.evalEnergy (inst, w) : ℝ) := by
      have h2div : 2 * ((1 : ℝ) / (4 * (inst.invGap : ℝ))) =
          (1 : ℝ) / (2 * (inst.invGap : ℝ)) := by ring
      have hhalf : (1 : ℝ) / (2 * (inst.invGap : ℝ)) < (1 : ℝ) / (inst.invGap : ℝ) := by
        have hpos : (0 : ℝ) < (inst.invGap : ℝ) := Nat.cast_pos.mpr hv.2.1
        rw [div_lt_div_iff₀ (by positivity) hpos]; linarith
      linarith
    have hnot : ¬ (2 * F.evalEnergy (inst, w) ≤ inst.a + inst.b) := by
      intro hq
      have hqR : 2 * (F.evalEnergy (inst, w) : ℝ) ≤ (inst.a : ℝ) + (inst.b : ℝ) := by
        exact_mod_cast hq
      linarith
    simp [V, hnot]

/-- **Theorem `corapprox` (`unique_qma.tex:344-350`)**: if ground states of 1-D poly-gapped local
Hamiltonians can be approximated to inverse-polynomial accuracy by a classically parameterized
family of states with polynomial description length and polytime local-energy evaluation, then
`PromiseQCMA =_R PromiseNP`. -/
theorem corapprox_qcma_rpEquiv_np
    (h : ∃ F : ClassicalStateFamily 12, ApproximatesPolyGappedGroundStates 12 (by omega) F) :
    PromiseClassRPEquiv PromiseQCMA PromiseNP := by
  obtain ⟨F, hF⟩ := h
  refine ⟨fun {_} enc Q hQ => ?_,
    PromiseClassRPReducible.of_subset (C₁ := PromiseNP) (C₂ := PromiseQCMA)
      (fun {_} _ => PromiseNP_subset_PromiseQCMA)⟩
  exact ⟨OneDLocalHamInst 12, encOneDLocalHamInst 12, OneDULH 12 (by omega),
    OneDULH_mem_PromiseNP_of_approximates F hF, OneDULH_PromiseHardUnderRP_QCMA enc Q hQ⟩

end GroundStateApproximation

/-! ### Unconditional Non-Degenerate Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Computational-basis configuration `Fin n → Fin 12` read from the first `n` bits of `w`. -/
private def basisCfg (n : ℕ) (w : List Bool) : Fin n → Fin 12 :=
  fun j => ⟨if w.getD j.val false then 1 else 0, by split_ifs <;> omega⟩

/-- Flattened list of `(bondIndex, entry)` pairs of a 1-D local Hamiltonian instance. -/
private def flatBondEntries (inst : OneDLocalHamInst 12) : List (ℕ × TwoSiteEntry 12) :=
  inst.terms.zipIdx.flatMap fun p => p.1.map fun e => (p.2, e)

private theorem length_flatBondEntries (inst : OneDLocalHamInst 12) :
    (flatBondEntries inst).length = (inst.terms.map List.length).sum := by
  unfold flatBondEntries
  have haux : ∀ (L : List (TwoSiteTerm 12)) (k : ℕ),
      ((L.zipIdx k).flatMap fun p => p.1.map fun e => (p.2, e)).length =
        (L.map List.length).sum := by
    intro L
    induction L with
    | nil => intro k; simp
    | cons t ts ih =>
      intro k
      simp [List.zipIdx_cons, ih (k + 1)]
  exact haux inst.terms 0

private def basisEntryInt (P : ℕ) (w : List Bool) (je : ℕ × TwoSiteEntry 12) : ℤ :=
  let s0 : Fin 12 := ⟨if w.getD je.1 false then 1 else 0, by split_ifs <;> omega⟩
  let s1 : Fin 12 := ⟨if w.getD (je.1 + 1) false then 1 else 0, by split_ifs <;> omega⟩
  if je.2.1.1 == s0 && je.2.1.2 == s1 && je.2.2.1.1 == s0 && je.2.2.1.2 == s1 then
    approxQSqrt2 P (2 * je.2.2.2.1) (2 * je.2.2.2.2.1)
  else 0

private def basisPrec (inst : OneDLocalHamInst 12) : ℕ :=
  (flatBondEntries inst).length + inst.normCap + inst.invGap + 4

private def basisTotal (p : OneDLocalHamInst 12 × List Bool) : ℤ :=
  ((flatBondEntries p.1).map (basisEntryInt (basisPrec p.1) p.2)).sum

private def basisEvalEnergy (p : OneDLocalHamInst 12 × List Bool) : ℚ :=
  Rat.divInt (basisTotal p) ((2 ^ basisPrec p.1 : ℕ) : ℤ)

private theorem re_inner_evalTwoSiteEntry_quditKet {n : ℕ} (j : ℕ) (hj : j + 1 < n)
    (e : TwoSiteEntry 12) (s : Fin n → Fin 12) :
    RCLike.re ⟪evalTwoSiteEntry j hj e (quditKet s), quditKet s⟫_ℂ =
      if e.1.1 = s ⟨j, by omega⟩ ∧ e.1.2 = s ⟨j + 1, hj⟩ ∧
          e.2.1.1 = s ⟨j, by omega⟩ ∧ e.2.1.2 = s ⟨j + 1, hj⟩ then
        2 * ((e.2.2.1 : ℝ) + (e.2.2.2.1 : ℝ) * Real.sqrt 2)
      else 0 := by
  have hinner : ⟪evalTwoSiteEntry j hj e (quditKet s), quditKet s⟫_ℂ =
      star ((evalTwoSiteEntry j hj e (quditKet s)).ofLp s) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
    rw [Finset.sum_eq_single s]
    · simp [quditKet_apply]
    · intro y _ hy; simp [quditKet_apply, hy]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hinner, RCLike.re_to_complex, Complex.star_def, Complex.conj_re, evalTwoSiteEntry_apply]
  have hupd (a b : Fin 12) :
      updatePair j hj s a b = s ↔ a = s ⟨j, by omega⟩ ∧ b = s ⟨j + 1, hj⟩ := by
    constructor
    · intro h
      have h1 := congrFun h ⟨j, by omega⟩
      have h2 := congrFun h ⟨j + 1, hj⟩
      rw [updatePair_left] at h1
      rw [updatePair_right] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨rfl, rfl⟩
      exact updatePair_self j hj s
  simp only [quditKet_apply, hupd]
  by_cases h : e.1.1 = s ⟨j, by omega⟩ ∧ e.1.2 = s ⟨j + 1, hj⟩ ∧
      e.2.1.1 = s ⟨j, by omega⟩ ∧ e.2.1.2 = s ⟨j + 1, hj⟩
  · rcases h with ⟨h1, h2, h3, h4⟩
    rw [ite_eq_left ⟨h1.symm, h2.symm⟩, ite_eq_left ⟨h3, h4⟩, ite_eq_left ⟨h3.symm, h4.symm⟩,
      ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h1, h2, h3, h4⟩]
    simp [evalQSqrt2I_eq]; ring
  · rw [ite_eq_right h]
    by_cases h12 : s ⟨j, by omega⟩ = e.1.1 ∧ s ⟨j + 1, hj⟩ = e.1.2
    · have h34 : ¬ (e.2.1.1 = s ⟨j, by omega⟩ ∧ e.2.1.2 = s ⟨j + 1, hj⟩) :=
        fun h' => h ⟨h12.1.symm, h12.2.symm, h'.1, h'.2⟩
      have h34' : ¬ (s ⟨j, by omega⟩ = e.2.1.1 ∧ s ⟨j + 1, hj⟩ = e.2.1.2) :=
        fun h' => h34 ⟨h'.1.symm, h'.2.symm⟩
      rw [ite_eq_left h12, ite_eq_right h34, ite_eq_right h34']; simp
    · have h12' : ¬ (e.1.1 = s ⟨j, by omega⟩ ∧ e.1.2 = s ⟨j + 1, hj⟩) :=
        fun h' => h12 ⟨h'.1.symm, h'.2.symm⟩
      rw [ite_eq_right h12, ite_eq_right h12']; simp

private theorem computableInPolyTime_basisEntryInt :
    ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (ℕ × TwoSiteEntry 12) => basisEntryInt q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encBits) (encPair encUnary (encTwoSiteEntry 12))) encIntBin := by
  let encQ := encPair (encPair encUnary encBits) (encPair encUnary (encTwoSiteEntry 12))
  have hq1 := ComputableInPolyTime.fst (encPair encUnary encBits)
    (encPair encUnary (encTwoSiteEntry 12))
  have hq2 := ComputableInPolyTime.snd (encPair encUnary encBits)
    (encPair encUnary (encTwoSiteEntry 12))
  have hP' := (ComputableInPolyTime.fst encUnary encBits).comp hq1
  have hw' := (ComputableInPolyTime.snd encUnary encBits).comp hq1
  have hj' := (ComputableInPolyTime.fst encUnary (encTwoSiteEntry 12)).comp hq2
  have he' := (ComputableInPolyTime.snd encUnary (encTwoSiteEntry 12)).comp hq2
  have hb0 : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (ℕ × TwoSiteEntry 12) => q.1.2.getD q.2.1 false)
      encQ encBool :=
    ComputableInPolyTime.bitsGetDWithInput hw' hj' false
  have hj1 : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (ℕ × TwoSiteEntry 12) => q.2.1 + 1) encQ encUnary :=
    (ComputableInPolyTime.unary_add.comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1))).comp hj'
  have hb1 : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (ℕ × TwoSiteEntry 12) => q.1.2.getD (q.2.1 + 1) false)
      encQ encBool :=
    ComputableInPolyTime.bitsGetDWithInput hw' hj1 false
  have hbitEq : ComputableInPolyTime
      (fun t : Fin 12 × Bool => t.1 == (⟨if t.2 then 1 else 0, by split_ifs <;> omega⟩ : Fin 12))
      (encPair (encFin 12) encBool) encBool := ComputableInPolyTime.of_finite _
  have he1 := (ComputableInPolyTime.fst (encPair (encFin 12) (encFin 12))
    (encPair (encPair (encFin 12) (encFin 12)) encQSqrt2I)).comp he'
  have he2 := (ComputableInPolyTime.snd (encPair (encFin 12) (encFin 12))
    (encPair (encPair (encFin 12) (encFin 12)) encQSqrt2I)).comp he'
  have he21 := (ComputableInPolyTime.fst (encPair (encFin 12) (encFin 12)) encQSqrt2I).comp he2
  have hz := (ComputableInPolyTime.snd (encPair (encFin 12) (encFin 12)) encQSqrt2I).comp he2
  have hc1 := hbitEq.comp (((ComputableInPolyTime.fst (encFin 12) (encFin 12)).comp he1).prod hb0)
  have hc2 := hbitEq.comp (((ComputableInPolyTime.snd (encFin 12) (encFin 12)).comp he1).prod hb1)
  have hc3 := hbitEq.comp (((ComputableInPolyTime.fst (encFin 12) (encFin 12)).comp he21).prod hb0)
  have hc4 := hbitEq.comp (((ComputableInPolyTime.snd (encFin 12) (encFin 12)).comp he21).prod hb1)
  have hand : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
      (encPair encBool encBool) encBool := ComputableInPolyTime.of_finite _
  have hcond := hand.comp ((hand.comp ((hand.comp (hc1.prod hc2)).prod hc3)).prod hc4)
  have hza : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (ℕ × TwoSiteEntry 12) => 2 * q.2.2.2.2.1) encQ encRat :=
    ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (2 : ℚ))
      ((ComputableInPolyTime.fst encRat (encPair encRat (encPair encRat encRat))).comp hz)
  have hzb : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (ℕ × TwoSiteEntry 12) => 2 * q.2.2.2.2.2.1) encQ encRat :=
    ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (2 : ℚ))
      ((ComputableInPolyTime.fst encRat (encPair encRat encRat)).comp
        ((ComputableInPolyTime.snd encRat (encPair encRat (encPair encRat encRat))).comp hz))
  have hval := computableInPolyTime_approxQSqrt2.comp (hP'.prod (hza.prod hzb))
  exact (ComputableInPolyTime.ite' hcond hval (ComputableInPolyTime.const (0 : ℤ))).of_enc_eq
    fun q => congrArg encIntBin rfl

private theorem computableInPolyTime_flatBondEntries :
    ComputableInPolyTime flatBondEntries (encOneDLocalHamInst 12)
      (encList (encPair encUnary (encTwoSiteEntry 12))) := by
  have hterms : ComputableInPolyTime (fun inst : OneDLocalHamInst 12 => inst.terms)
      (encOneDLocalHamInst 12) (encList (encTwoSiteTerm 12)) :=
    (ComputableInPolyTime.fst _ _).comp computableInPolyTime_oneDLocalHamInst_raw
  have hzip : ComputableInPolyTime (fun inst : OneDLocalHamInst 12 => inst.terms.zipIdx)
      (encOneDLocalHamInst 12) (encList (encPair (encTwoSiteTerm 12) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encTwoSiteTerm 12)).comp hterms
  have htag_step : ComputableInPolyTime
      (fun q : (TwoSiteTerm 12 × ℕ) × TwoSiteEntry 12 => (q.1.2, q.2))
      (encPair (encPair (encTwoSiteTerm 12) encUnary) (encTwoSiteEntry 12))
      (encPair encUnary (encTwoSiteEntry 12)) :=
    ((ComputableInPolyTime.snd (encTwoSiteTerm 12) encUnary).comp
      (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)
  have htag : ComputableInPolyTime
      (fun q : TwoSiteTerm 12 × ℕ => q.1.map fun e => (q.2, e))
      (encPair (encTwoSiteTerm 12) encUnary)
      (encList (encPair encUnary (encTwoSiteEntry 12))) :=
    ComputableInPolyTime.mapWith htag_step ComputableInPolyTime.id'
      (ComputableInPolyTime.fst _ _)
  exact ComputableInPolyTime.flatMapWith
    (htag.comp (ComputableInPolyTime.snd (encOneDLocalHamInst 12)
      (encPair (encTwoSiteTerm 12) encUnary)))
    ComputableInPolyTime.id' hzip

private theorem computableInPolyTime_basisPrec :
    ComputableInPolyTime basisPrec (encOneDLocalHamInst 12) encUnary := by
  have hraw := computableInPolyTime_oneDLocalHamInst_raw
  have htail3 := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hraw))
  have hinv : ComputableInPolyTime (fun inst : OneDLocalHamInst 12 => inst.invGap)
      (encOneDLocalHamInst 12) encUnary := (ComputableInPolyTime.fst _ _).comp htail3
  have hcap : ComputableInPolyTime (fun inst : OneDLocalHamInst 12 => inst.normCap)
      (encOneDLocalHamInst 12) encUnary := (ComputableInPolyTime.snd _ _).comp htail3
  have hflatLen : ComputableInPolyTime
      (fun inst : OneDLocalHamInst 12 => (flatBondEntries inst).length)
      (encOneDLocalHamInst 12) encUnary :=
    (ComputableInPolyTime.length_list (encPair encUnary (encTwoSiteEntry 12))).comp
      computableInPolyTime_flatBondEntries
  exact ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp (hflatLen.prod hcap)).prod hinv)).prod
      (ComputableInPolyTime.const 4))

private theorem computableInPolyTime_basisTotal :
    ComputableInPolyTime basisTotal (encPair (encOneDLocalHamInst 12) encBits) encIntBin := by
  let encP := encPair (encOneDLocalHamInst 12) encBits
  have hinst : ComputableInPolyTime (fun p : OneDLocalHamInst 12 × List Bool => p.1)
      encP (encOneDLocalHamInst 12) := ComputableInPolyTime.fst _ _
  have hw : ComputableInPolyTime (fun p : OneDLocalHamInst 12 × List Bool => p.2)
      encP encBits := ComputableInPolyTime.snd _ _
  have hP := computableInPolyTime_basisPrec.comp hinst
  have hflat := computableInPolyTime_flatBondEntries.comp hinst
  have hlistInt := ComputableInPolyTime.mapWith computableInPolyTime_basisEntryInt
    (hP.prod hw) hflat
  exact ComputableInPolyTime.intBin_sum.comp hlistInt

private theorem computableInPolyTime_basisEvalEnergy :
    ComputableInPolyTime basisEvalEnergy (encPair (encOneDLocalHamInst 12) encBits) encRat := by
  let encP := encPair (encOneDLocalHamInst 12) encBits
  have hinst : ComputableInPolyTime (fun p : OneDLocalHamInst 12 × List Bool => p.1)
      encP (encOneDLocalHamInst 12) := ComputableInPolyTime.fst _ _
  have hP := computableInPolyTime_basisPrec.comp hinst
  have hden := ComputableInPolyTime.intBin_natCast.comp
    (ComputableInPolyTime.binary_two_pow.comp hP)
  exact ComputableInPolyTime.rat_divInt' computableInPolyTime_basisTotal hden

private theorem nat_add_one_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

/-- **Unconditional non-degenerate `ClassicalStateFamily 12` witness**: computational-basis
product states on `(ℂ^12)^{⊗ n}` with `paramPoly = X` and polynomial-time energy evaluation
approximating `Re ⟨H |s(w)⟩, |s(w)⟩⟩` to within `1 / (4 * invGap)` on every valid 1-D local
Hamiltonian instance. -/
noncomputable def computationalBasisFamily : ClassicalStateFamily 12 where
  paramPoly := Polynomial.X
  state n w := quditKet (basisCfg n w)
  norm_state n w := norm_quditKet (basisCfg n w)
  evalEnergy := basisEvalEnergy
  computableInPolyTime_evalEnergy := computableInPolyTime_basisEvalEnergy
  evalEnergy_approx inst w hv := by
    let flat := flatBondEntries inst
    let P := flat.length + inst.normCap + inst.invGap + 4
    have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
    have hcast_div : (basisEvalEnergy (inst, w) : ℝ) =
        (((flat.map (basisEntryInt P w)).sum : ℤ) : ℝ) / (2 : ℝ) ^ P := by
      unfold basisEvalEnergy basisTotal basisPrec
      change ((Rat.divInt ((flat.map (basisEntryInt P w)).sum) ((2 ^ P : ℕ) : ℤ) : ℚ) : ℝ) = _
      rw [Rat.divInt_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, Int.cast_natCast,
        Nat.cast_pow, Nat.cast_ofNat]
    have hexact : RCLike.re ⟪evalOneDHam inst (quditKet (basisCfg inst.sites w)),
          quditKet (basisCfg inst.sites w)⟫_ℂ =
        (flat.map fun je : ℕ × TwoSiteEntry 12 =>
          let s0 : Fin 12 := ⟨if w.getD je.1 false then 1 else 0, by split_ifs <;> omega⟩
          let s1 : Fin 12 := ⟨if w.getD (je.1 + 1) false then 1 else 0, by split_ifs <;> omega⟩
          if je.2.1.1 = s0 ∧ je.2.1.2 = s1 ∧ je.2.2.1.1 = s0 ∧ je.2.2.1.2 = s1 then
            2 * ((je.2.2.2.1 : ℝ) + (je.2.2.2.2.1 : ℝ) * Real.sqrt 2)
          else 0).sum := by
      rw [evalOneDHam_eq_sum, LinearMap.sum_apply, sum_inner, map_sum]
      have hterm_eq (j : Fin inst.terms.length) :
          RCLike.re ⟪evalTwoSiteTerm j.val (by rw [OneDLocalHamInst.sites_eq]; omega)
              inst.terms[j] (quditKet (basisCfg inst.sites w)),
              quditKet (basisCfg inst.sites w)⟫_ℂ =
          (inst.terms[j].map fun e : TwoSiteEntry 12 =>
            let s0 : Fin 12 := ⟨if w.getD j.val false then 1 else 0, by split_ifs <;> omega⟩
            let s1 : Fin 12 := ⟨if w.getD (j.val + 1) false then 1 else 0, by split_ifs <;> omega⟩
            if e.1.1 = s0 ∧ e.1.2 = s1 ∧ e.2.1.1 = s0 ∧ e.2.1.2 = s1 then
              2 * ((e.2.2.1 : ℝ) + (e.2.2.2.1 : ℝ) * Real.sqrt 2)
            else 0).sum := by
        rw [evalTwoSiteTerm_eq_sum]
        have hsum_list : ∀ L : List (TwoSiteEntry 12),
            RCLike.re ⟪(L.map (evalTwoSiteEntry j.val
                (by rw [OneDLocalHamInst.sites_eq]; omega))).sum
                (quditKet (basisCfg inst.sites w)), quditKet (basisCfg inst.sites w)⟫_ℂ =
            (L.map fun e : TwoSiteEntry 12 =>
              let s0 : Fin 12 := ⟨if w.getD j.val false then 1 else 0, by split_ifs <;> omega⟩
              let s1 : Fin 12 :=
                ⟨if w.getD (j.val + 1) false then 1 else 0, by split_ifs <;> omega⟩
              if e.1.1 = s0 ∧ e.1.2 = s1 ∧ e.2.1.1 = s0 ∧ e.2.1.2 = s1 then
                2 * ((e.2.2.1 : ℝ) + (e.2.2.2.1 : ℝ) * Real.sqrt 2)
              else 0).sum := by
          intro L
          induction L with
          | nil => simp
          | cons e es ih =>
            simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, inner_add_left, map_add,
              ih]
            congr 1
            simpa [basisCfg] using re_inner_evalTwoSiteEntry_quditKet j.val
              (by rw [OneDLocalHamInst.sites_eq]; omega) e (basisCfg inst.sites w)
        exact hsum_list inst.terms[j]
      simp_rw [hterm_eq]
      have hzip_sum : ∀ (L : List (TwoSiteTerm 12)) (k : ℕ)
          (g : ℕ × TwoSiteEntry 12 → ℝ),
          (((L.zipIdx k).flatMap fun p => p.1.map fun e => (p.2, e)).map g).sum =
          ∑ j : Fin L.length, (L[j].map fun e => g (k + j.val, e)).sum := by
        intro L
        induction L with
        | nil => intro k g; simp
        | cons t ts ih =>
          intro k g
          rw [List.zipIdx_cons, List.flatMap_cons, List.map_append, List.sum_append,
            List.map_map, ih (k + 1) g]
          change _ = ∑ j : Fin (ts.length + 1), _
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, Function.comp_def]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          refine List.map_congr_left fun e _ => ?_
          congr 2; omega
      let g : ℕ × TwoSiteEntry 12 → ℝ := fun je =>
        let s0 : Fin 12 := ⟨if w.getD je.1 false then 1 else 0, by split_ifs <;> omega⟩
        let s1 : Fin 12 := ⟨if w.getD (je.1 + 1) false then 1 else 0, by split_ifs <;> omega⟩
        if je.2.1.1 = s0 ∧ je.2.1.2 = s1 ∧ je.2.2.1.1 = s0 ∧ je.2.2.1.2 = s1 then
          2 * ((je.2.2.2.1 : ℝ) + (je.2.2.2.2.1 : ℝ) * Real.sqrt 2)
        else 0
      simpa only [flat, flatBondEntries, Nat.zero_add, g] using
        (hzip_sum inst.terms 0 g).symm
    have hentry_err : ∀ je ∈ flat,
        |(basisEntryInt P w je : ℝ) / (2 : ℝ) ^ P -
          (let s0 : Fin 12 := ⟨if w.getD je.1 false then 1 else 0, by split_ifs <;> omega⟩
           let s1 : Fin 12 := ⟨if w.getD (je.1 + 1) false then 1 else 0, by split_ifs <;> omega⟩
           if je.2.1.1 = s0 ∧ je.2.1.2 = s1 ∧ je.2.2.1.1 = s0 ∧ je.2.2.1.2 = s1 then
             2 * ((je.2.2.2.1 : ℝ) + (je.2.2.2.2.1 : ℝ) * Real.sqrt 2)
           else 0)| ≤ (2 + (inst.normCap : ℝ)) / (2 : ℝ) ^ P := by
      intro je hje
      have hmem_cap : 2 * |(je.2.2.2.2.1 : ℝ)| ≤ (inst.normCap : ℝ) := by
        unfold flat flatBondEntries at hje
        rw [List.mem_flatMap] at hje
        obtain ⟨⟨t, j⟩, htj, hje'⟩ := hje
        have ⟨_, hj_lt, ht_eq⟩ := List.mem_zipIdx htj
        simp only [Nat.zero_add, Nat.sub_zero] at hj_lt ht_eq
        dsimp only at hje'
        rw [ht_eq, List.mem_map] at hje'
        obtain ⟨e, he_mem, rfl⟩ := hje'
        have hle_term : 2 * normBoundQSqrt2I e.2.2 ≤ termNormBound inst.terms[j] := by
          rw [termNormBound_eq_sum]
          have hmem_map : 2 * normBoundQSqrt2I e.2.2 ∈
              inst.terms[j].map (fun e' => 2 * normBoundQSqrt2I e'.2.2) :=
            List.mem_map.mpr ⟨e, he_mem, rfl⟩
          exact List.single_le_sum (fun x hx => by
            obtain ⟨e', _, rfl⟩ := List.mem_map.mp hx
            linarith [normBoundQSqrt2I_nonneg e'.2.2]) _ hmem_map
        have hle_cap : (2 * normBoundQSqrt2I e.2.2 : ℚ) ≤ (inst.normCap : ℚ) :=
          hle_term.trans (hv.2.2.2 ⟨j, hj_lt⟩)
        have hle_capR : 2 * (normBoundQSqrt2I e.2.2 : ℝ) ≤ (inst.normCap : ℝ) := by
          exact_mod_cast hle_cap
        have hb_le : 2 * |(e.2.2.2.1 : ℝ)| ≤ (normBoundQSqrt2I e.2.2 : ℝ) := by
          rw [normBoundQSqrt2I_eq]; push_cast
          linarith [abs_nonneg (e.2.2.1 : ℝ), abs_nonneg (e.2.2.2.2.1 : ℝ),
            abs_nonneg (e.2.2.2.2.2 : ℝ)]
        have hnn := abs_nonneg (e.2.2.2.1 : ℝ)
        linarith
      dsimp only [basisEntryInt]
      set s0 : Fin 12 := ⟨if w.getD je.1 false then 1 else 0, by split_ifs <;> omega⟩
      set s1 : Fin 12 := ⟨if w.getD (je.1 + 1) false then 1 else 0, by split_ifs <;> omega⟩
      by_cases hc : je.2.1.1 = s0 ∧ je.2.1.2 = s1 ∧ je.2.2.1.1 = s0 ∧ je.2.2.1.2 = s1
      · have hcb : (je.2.1.1 == s0 && je.2.1.2 == s1 && je.2.2.1.1 == s0 && je.2.2.1.2 == s1) =
            true := by simp [hc]
        rw [ite_eq_left hcb, ite_eq_left hc]
        have habs := abs_approxQSqrt2_div_sub_le P (2 * je.2.2.2.1) (2 * je.2.2.2.2.1)
        have hrew : ((2 * je.2.2.2.1 : ℚ) : ℝ) + ((2 * je.2.2.2.2.1 : ℚ) : ℝ) * Real.sqrt 2 =
            2 * ((je.2.2.2.1 : ℝ) + (je.2.2.2.2.1 : ℝ) * Real.sqrt 2) := by push_cast; ring
        rw [hrew] at habs
        refine habs.trans (div_le_div_of_nonneg_right ?_ h2P_pos.le)
        have h2b : |((2 * je.2.2.2.2.1 : ℚ) : ℝ)| = 2 * |(je.2.2.2.2.1 : ℝ)| := by
          push_cast; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [h2b]; linarith
      · have hcb : (je.2.1.1 == s0 && je.2.1.2 == s1 && je.2.2.1.1 == s0 && je.2.2.1.2 == s1) =
            false := by
          by_contra h
          simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at h
          exact hc ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
        rw [ite_eq_right (by simp [hcb]), ite_eq_right hc]
        simp only [Int.cast_zero, zero_div, sub_zero, abs_zero]
        positivity
    have hsum_err : ∀ (L : List (ℕ × TwoSiteEntry 12)) (f g : ℕ × TwoSiteEntry 12 → ℝ) (B : ℝ),
        0 ≤ B → (∀ x ∈ L, |f x - g x| ≤ B) →
        |(L.map f).sum - (L.map g).sum| ≤ (L.length : ℝ) * B := by
      intro L f g B hB hbd
      induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hsplit : (f x + (xs.map f).sum) - (g x + (xs.map g).sum) =
            (f x - g x) + ((xs.map f).sum - (xs.map g).sum) := by ring
        rw [hsplit]
        calc |(f x - g x) + ((xs.map f).sum - (xs.map g).sum)|
            ≤ |f x - g x| + |(xs.map f).sum - (xs.map g).sum| := abs_add_le _ _
          _ ≤ B + (xs.length : ℝ) * B :=
              add_le_add (hbd x List.mem_cons_self)
                (ih fun y hy => hbd y (List.mem_cons_of_mem _ hy))
          _ = ((xs.length : ℝ) + 1) * B := by ring
    have hmap_div : (((flat.map (basisEntryInt P w)).sum : ℤ) : ℝ) / (2 : ℝ) ^ P =
        (flat.map fun je => (basisEntryInt P w je : ℝ) / (2 : ℝ) ^ P).sum := by
      induction flat with
      | nil => simp
      | cons je jes ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih]
    rw [hcast_div, hexact, hmap_div]
    refine (hsum_err flat _ _ ((2 + (inst.normCap : ℝ)) / (2 : ℝ) ^ P) (by positivity)
      hentry_err).trans ?_
    have hpow_split : (2 : ℝ) ^ P =
        16 * (2 : ℝ) ^ flat.length * (2 : ℝ) ^ inst.normCap * (2 : ℝ) ^ inst.invGap := by
      dsimp only [P]
      rw [pow_add, pow_add, pow_add]
      norm_num; ring
    have hm1 : (flat.length : ℝ) + 1 ≤ (2 : ℝ) ^ flat.length := by
      exact_mod_cast nat_add_one_le_two_pow flat.length
    have hc1 : (inst.normCap : ℝ) + 1 ≤ (2 : ℝ) ^ inst.normCap := by
      exact_mod_cast nat_add_one_le_two_pow inst.normCap
    have hg1 : (inst.invGap : ℝ) ≤ (2 : ℝ) ^ inst.invGap := by
      have := nat_add_one_le_two_pow inst.invGap
      exact_mod_cast (show inst.invGap ≤ 2 ^ inst.invGap by omega)
    have hg_pos : (0 : ℝ) < (inst.invGap : ℝ) := Nat.cast_pos.mpr hv.2.1
    rw [mul_div_assoc', div_le_div_iff₀ h2P_pos (by positivity)]
    have hprod1 : ((flat.length : ℝ) + 1) * ((inst.normCap : ℝ) + 1) * (inst.invGap : ℝ) ≤
        (2 : ℝ) ^ flat.length * (2 : ℝ) ^ inst.normCap * (2 : ℝ) ^ inst.invGap := by
      have h1 : ((flat.length : ℝ) + 1) * ((inst.normCap : ℝ) + 1) ≤
          (2 : ℝ) ^ flat.length * (2 : ℝ) ^ inst.normCap :=
        mul_le_mul hm1 hc1 (by positivity) (by positivity)
      exact mul_le_mul h1 hg1 (by positivity) (by positivity)
    rw [hpow_split]
    have hnn_m : (0 : ℝ) ≤ (flat.length : ℝ) := Nat.cast_nonneg _
    have hnn_c : (0 : ℝ) ≤ (inst.normCap : ℝ) := Nat.cast_nonneg _
    have hmc : (flat.length : ℝ) * (2 + (inst.normCap : ℝ)) ≤
        4 * (((flat.length : ℝ) + 1) * ((inst.normCap : ℝ) + 1)) := by nlinarith
    have hstep : (flat.length : ℝ) * (2 + (inst.normCap : ℝ)) * (4 * (inst.invGap : ℝ)) ≤
        16 * (((flat.length : ℝ) + 1) * ((inst.normCap : ℝ) + 1) * (inst.invGap : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hmc (show (0 : ℝ) ≤ 4 * (inst.invGap : ℝ) by positivity)
      linarith
    linarith

/-- Non-degenerate 2-site 12-state Hermitian operator `H = -|0, 0⟩⟨0, 0|` on `(ℂ^12)^{⊗ 2}`
(dimension 144, ground energy `-1`, 143-fold excited energy `0`, spectral gap `1`). -/
@[expose] def negZeroZeroTerm : TwoSiteTerm 12 :=
  [((0, 0), (0, 0), (-1 / 2, (0, (0, 0))))]

private theorem termNormBound_negZeroZeroTerm : termNormBound negZeroZeroTerm = 1 := by
  unfold negZeroZeroTerm
  norm_num [termNormBound_eq_sum, normBoundQSqrt2I_eq]

private theorem eigenvalues_negZeroZero (a b : ℚ) (invGap normCap : ℕ) :
    let inst : OneDLocalHamInst 12 :=
      { terms := [negZeroZeroTerm], a := a, b := b, invGap := invGap, normCap := normCap }
    let hH := isSymmetric_evalOneDHam inst
    let hN := finrank_qudits inst.sites 12
    minEigenvalue hH hN (by positivity) = -1 ∧
    secondMinEigenvalue hH hN
      (one_lt_pow₀ (by norm_num) (by rw [OneDLocalHamInst.sites_eq]; omega)) = 0 := by
  intro inst hH hN
  have hsites : inst.sites = 2 := rfl
  let z0 : Fin inst.sites → Fin 12 := fun _ => 0
  have hcard_ne : Fintype.card {s : Fin inst.sites → Fin 12 // s ≠ z0} = 143 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, hsites]
    norm_num
  let eOther : Fin 143 ≃ {s : Fin inst.sites → Fin 12 // s ≠ z0} :=
    (Fintype.equivFinOfCardEq hcard_ne).symm
  let cfg : Fin (12 ^ inst.sites) → (Fin inst.sites → Fin 12) := fun k =>
    if h : k.val = 0 then z0
    else (eOther ⟨k.val - 1, by have hk : k.val < 12 ^ 2 := hsites ▸ k.isLt; omega⟩).1
  have hcfg_inj : Function.Injective cfg := by
    intro i j hij
    dsimp only [cfg] at hij
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (by omega)
    · rw [dite_eq_left hi, dite_eq_right hj] at hij
      exact ((eOther _).2 hij.symm).elim
    · rw [dite_eq_right hi, dite_eq_left hj] at hij
      exact ((eOther _).2 hij).elim
    · rw [dite_eq_right hi, dite_eq_right hj] at hij
      have h1 := congrArg Fin.val (eOther.injective (Subtype.ext hij))
      dsimp only at h1
      exact Fin.ext (by omega)
  have horth : Orthonormal ℂ (fun k : Fin (12 ^ inst.sites) => quditKet (cfg k)) := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    rw [inner_quditKet]
    exact if_congr ⟨fun h => hcfg_inj h, fun h => congrArg cfg h⟩ rfl rfl
  let wBasis : OrthonormalBasis (Fin (12 ^ inst.sites)) ℂ (Qudits inst.sites 12) :=
    OrthonormalBasis.mkOfOrthogonalEqBot horth (by
      rw [Submodule.orthogonal_eq_bot_iff]
      exact Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin, finrank_qudits]))
  let E : Fin (12 ^ inst.sites) → ℝ := fun k => if k.val = 0 then -1 else 0
  have hE_mono : Monotone E := by
    intro i j hij
    have hle : i.val ≤ j.val := hij
    dsimp only [E]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · simp [hi, hj]
    · simp [hi, hj]
    · omega
    · simp [hi, hj]
  have heig (k : Fin (12 ^ inst.sites)) :
      evalOneDHam inst (wBasis k) = ((E k : ℝ) : ℂ) • wBasis k := by
    have hwk : wBasis k = quditKet (cfg k) := by simp [wBasis]
    rw [hwk, evalOneDHam_eq_sum]
    have hsum1 : (∑ j : Fin inst.terms.length,
        evalTwoSiteTerm j.val (by rw [OneDLocalHamInst.sites_eq]; omega) inst.terms[j])
        (quditKet (cfg k)) =
      evalTwoSiteEntry 0 (by simp [inst, OneDLocalHamInst.sites_eq])
        ((0, 0), (0, 0), (-1 / 2, (0, (0, 0)))) (quditKet (cfg k)) := by
      have h1 : (∑ j : Fin inst.terms.length,
          evalTwoSiteTerm (n := inst.sites) j.val
            (by rw [OneDLocalHamInst.sites_eq]; omega) inst.terms[j]) =
        evalTwoSiteTerm (n := inst.sites) 0 (by simp [inst, OneDLocalHamInst.sites_eq])
          negZeroZeroTerm := by
        rw [Finset.sum_eq_single (⟨0, by simp [inst]⟩ : Fin inst.terms.length)]
        · rfl
        · intro j _ hj; exact (hj (Fin.ext (Nat.lt_one_iff.mp j.isLt))).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, evalTwoSiteTerm_eq_sum]
      simp [negZeroZeroTerm]
    rw [hsum1]
    ext y
    rw [evalTwoSiteEntry_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, quditKet_apply]
    have hval : evalQSqrt2I (-1 / 2, (0, (0, 0))) = (-1 / 2 : ℂ) := by
      apply Complex.ext <;> simp [evalQSqrt2I_eq]
    have hstar : star (-1 / 2 : ℂ) = (-1 / 2 : ℂ) := by simp
    rw [hval, hstar]
    have hy0 : (y ⟨0, by simp [inst, OneDLocalHamInst.sites_eq]⟩ = 0 ∧
        y ⟨1, by simp [inst, OneDLocalHamInst.sites_eq]⟩ = 0) ↔ y = z0 := by
      constructor
      · intro ⟨h0, h1⟩
        funext i
        have hi : i.val < 2 := hsites ▸ i.isLt
        have : i = ⟨0, by simp [inst, OneDLocalHamInst.sites_eq]⟩ ∨
            i = ⟨1, by simp [inst, OneDLocalHamInst.sites_eq]⟩ := by
          rcases i with ⟨v, hv⟩; simp only [Fin.mk.injEq]; omega
        rcases this with rfl | rfl <;> assumption
      · rintro rfl; exact ⟨rfl, rfl⟩
    by_cases hk : k.val = 0
    · have hcfg0 : cfg k = z0 := by dsimp only [cfg]; rw [dite_eq_left hk]
      rw [hcfg0]
      simp only [E, hk, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one]
      by_cases hy : y = z0
      · subst hy
        have hupd : updatePair 0 (by simp [inst, OneDLocalHamInst.sites_eq]) z0 0 0 = z0 :=
          updatePair_self 0 _ z0
        rw [ite_eq_left (hy0.mpr rfl), hupd, quditKet_apply, ite_eq_left rfl]
        ring
      · rw [ite_eq_right (fun h => hy (hy0.mp h)), quditKet_apply, ite_eq_right hy]; ring
    · have hcfg_ne : cfg k ≠ z0 := by
        dsimp only [cfg]; rw [dite_eq_right hk]; exact (eOther _).2
      simp only [E, hk, ↓reduceIte, Complex.ofReal_zero, zero_mul]
      by_cases hy : y = z0
      · subst hy
        have hupd : updatePair 0 (by simp [inst, OneDLocalHamInst.sites_eq]) z0 0 0 = z0 :=
          updatePair_self 0 _ z0
        rw [ite_eq_left (hy0.mpr rfl), hupd, ite_eq_right (Ne.symm hcfg_ne)]
        ring
      · rw [ite_eq_right (fun h => hy (hy0.mp h))]; ring
  have hevals := nthMinEigenvalue_eq_of_eigenbasis hH hN wBasis hE_mono heig
  constructor
  · rw [minEigenvalue_eq, hevals]; dsimp only [E]; norm_num
  · rw [secondMinEigenvalue_eq, hevals]; dsimp only [E]; norm_num

/-- **Non-degenerate YES witness for `OneDULH 12`** on `(ℂ^12)^{⊗ 2}` (`λ₀ = -1 ≤ -1`,
`λ₁ = 0 > -1/2`). -/
theorem oneDULH_yes_witness :
    ({ terms := [negZeroZeroTerm], a := -1, b := -1 / 2, invGap := 2, normCap := 1 } :
      OneDLocalHamInst 12) ∈ (OneDULH 12 (by omega)).yes := by
  have hv : ({ terms := [negZeroZeroTerm], a := -1, b := -1 / 2, invGap := 2, normCap := 1 } :
      OneDLocalHamInst 12).IsValid := by
    refine ⟨by simp, by norm_num, by norm_num, fun j => ?_⟩
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    subst hj
    simp [termNormBound_negZeroZeroTerm]
  obtain ⟨h0, h1⟩ := eigenvalues_negZeroZero (-1) (-1 / 2) 2 1
  exact ⟨hv, by dsimp only; rw [h0]; norm_num, by dsimp only; rw [h1]; norm_num⟩

/-- **Non-degenerate NO witness for `OneDULH 12`** on `(ℂ^12)^{⊗ 2}` (`λ₀ = -1 > -3/2`). -/
theorem oneDULH_no_witness :
    ({ terms := [negZeroZeroTerm], a := -2, b := -3 / 2, invGap := 2, normCap := 1 } :
      OneDLocalHamInst 12) ∈ (OneDULH 12 (by omega)).no := by
  have hv : ({ terms := [negZeroZeroTerm], a := -2, b := -3 / 2, invGap := 2, normCap := 1 } :
      OneDLocalHamInst 12).IsValid := by
    refine ⟨by simp, by norm_num, by norm_num, fun j => ?_⟩
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    subst hj
    simp [termNormBound_negZeroZeroTerm]
  obtain ⟨h0, _⟩ := eigenvalues_negZeroZero (-2) (-3 / 2) 2 1
  exact ⟨hv, by dsimp only; rw [h0]; norm_num⟩

/-- **Non-degenerate YES witness for `OneDPGLH 12`** on `(ℂ^12)^{⊗ 2}` (`λ₀ = -1 ≤ -1`,
`λ₁ - λ₀ = 1 > 1/2`). -/
theorem oneDPGLH_yes_witness :
    ({ ham := { terms := [negZeroZeroTerm], a := -1, b := -1 / 2, invGap := 2, normCap := 1 },
       delta := 1 / 2 } : OneDPGLHInst 12) ∈ (OneDPGLH 12 (by omega)).yes := by
  obtain ⟨hv, _, _⟩ := oneDULH_yes_witness
  obtain ⟨e0, e1⟩ := eigenvalues_negZeroZero (-1) (-1 / 2) 2 1
  exact ⟨⟨hv, by norm_num⟩, by dsimp only; rw [e0]; norm_num, by dsimp only; rw [e0, e1]; norm_num⟩

/-- **Non-degenerate NO witness for `OneDPGLH 12`** on `(ℂ^12)^{⊗ 2}` (`λ₀ = -1 > -3/2`,
`λ₁ - λ₀ = 1 > 1/2`). -/
theorem oneDPGLH_no_witness :
    ({ ham := { terms := [negZeroZeroTerm], a := -2, b := -3 / 2, invGap := 2, normCap := 1 },
       delta := 1 / 2 } : OneDPGLHInst 12) ∈ (OneDPGLH 12 (by omega)).no := by
  obtain ⟨hv, _⟩ := oneDULH_no_witness
  obtain ⟨e0, e1⟩ := eigenvalues_negZeroZero (-2) (-3 / 2) 2 1
  exact ⟨⟨hv, by norm_num⟩, by dsimp only; rw [e0]; norm_num, by dsimp only; rw [e0, e1]; norm_num⟩

end NonVacuityWitnesses

end Papers.arxiv_0810_4840
