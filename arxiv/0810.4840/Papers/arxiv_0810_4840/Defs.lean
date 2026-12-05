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

public import CslibFrontier.Computability.Circuit.Quantum.AcceptOperator
public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.Promise.Randomized
public import CslibFrontier.Computability.Complexity.Classes.QMA
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Complexity.Classes.UP
public import CslibFrontier.Probability.PairwiseIndependentHash
public import Mathlib.Analysis.InnerProductSpace.Spectrum

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Foundations.Quantum.Measurement.Restrict
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.SuppCases
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Extending Valiant–Vazirani to Probabilistic and Quantum Settings

This module establishes the shared definitions, complexity classes, randomized reduction relations,
quantum verifier operators, and combinatorial witness-partition notions for the formalization of
Aharonov, Ben-Or, Brandao, and Sattath, *The Pursuit of Uniqueness: Extending Valiant-Vazirani
Theorem to the Probabilistic and Quantum Settings* (`arXiv:0810.4840`, Quantum 6, 668 (2022)).

## Main definitions

- `PolyRPReducible`, `PromiseClassRPReducible`, `PromiseClassRPEquiv`, `PromiseHardUnderRP`,
  `PromiseComplete`: randomized one-sided reductions (`≤_R`), class inclusions (`⊆_R`), class
  equivalences (`=_R`), randomized hardness, and polynomial-time completeness on promise problems
  (Section 1.1 footnotes, `unique_qma.tex:202-235`).
- `PromiseUP`, `PromiseMAWith`, `PromiseMA`, `PromiseUMAWith`, `PromiseUMA`: promise versions of
  `UP`, `MA`, and `UMA` (Section 2, `unique_qma.tex:442-486`).
- `UniformPhaseVerifierFamily`, `PromiseQCMAWith`, `PromiseQCMA`, `PromiseUQCMAWith`,
  `PromiseUQCMA`, `PromiseQMAWith`, `PromiseUQMAWith`, `PromiseUQMA`, `PromiseUQMASpectralWith`,
  `PromiseUQMASpectral`, `PromisePGQMAWith`, `PromisePGQMA`: quantum verifier families over the
  complex universal gate set `PhaseGateCode` (with exact embedding of `UniformVerifierFamily`),
  acceptance operators `acceptOp`, ordered top two eigenvalues `topEigenvalue` / `secondEigenvalue`,
  and the classes `QCMA`, `UQCMA`, `QMA`, `UQMA` (both orthogonal-complement and Marriott–Watrous
  spectral forms), and `PGQMA` (Sections 2 & 6, `unique_qma.tex:458-507`, `928-996`).
- `rRestrict`, `witnessYes`, `witnessGap`, `witnessNo`, `IsLightweightGap`: `R`-restriction and
  lightweight-gap witness partition (Sections 3–4, `unique_qma.tex:545-552`, `705-752`).

## Main results

- `PolyRPReducible.refl`, `PolyRPReducible.trans`, `PolyRPReducible.of_polyTimeReducible`,
  `PolyRPReducible.mem_PromiseRP`: basic calculus and `PromiseRP` closure under inverse-polynomial
  one-sided randomized reductions.
- `ofSet_mem_PromiseUP_of_mem_UP`, `ofSet_mem_PromiseMA_iff`: bridges to upstream `Cslib.Complexity`
  decision classes `UP` and `MA`.
- `finrank_qubits`: Hilbert-space dimension `Module.finrank ℂ (Qubits l) = 2 ^ l`.
- `rRestrict_witnessYes`, `rRestrict_witnessGap`: Observation `ob:ftag` (`unique_qma.tex:714-728`).
- `witnessYes_mono_subinterval`, `witnessNo_mono_subinterval`: Observation `ob:devision`
  (`unique_qma.tex:766-773`).
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Complexity Cslib.Quantum Cslib.Probability Turing.MultiTapeTM Finset

/-! ### Randomized one-sided reductions (`≤_R`, `⊆_R`, `=_R`) -/

section RandomizedReductions

variable {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
  {X : PromiseProblem α} {Y Y' : PromiseProblem β} {Z : PromiseProblem γ}

/-- A promise problem `X` is reducible to `Y` by a one-sided randomized polynomial-time reduction
(`X ≤_R Y`, `unique_qma.tex:202-207`) if there exist a polynomial `p` (positive everywhere) and a
strict PPT program `R` such that:
- completeness: for every `a ∈ X.yes`, `Pr[R a ∈ Y.yes] ≥ 1 / p(|encA a|)`;
- perfect soundness: for every `a ∈ X.no`, every supported output of `R a` lies in `Y.no`. -/
def PolyRPReducible (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (X : PromiseProblem α) (Y : PromiseProblem β) : Prop :=
  ∃ p : Polynomial ℕ, (∀ n, 0 < p.eval n) ∧
    PromiseProblem.RPReducibleWithError encA encB
      (fun a => ((p.eval (encA a).length : ℕ) : ℝ)⁻¹) Xᶜ Yᶜ

/-- Unfolding `PolyRPReducible` into a positive polynomial, a strict PPT program, perfect soundness
on no-instances, and inverse-polynomial completeness on yes-instances. -/
theorem polyRPReducible_iff :
    PolyRPReducible encA encB X Y ↔
      ∃ (p : Polynomial ℕ) (R : α → ProbComp β),
        (∀ n, 0 < p.eval n) ∧
        IsPPTOn encA encB R ∧
        (∀ a ∈ X.no, ∀ b ∈ (ProbComp.eval (R a)).support, b ∈ Y.no) ∧
        (∀ a ∈ X.yes, ((p.eval (encA a).length : ℕ) : ℝ)⁻¹ ≤
          ((ProbComp.eval (R a)).toOuterMeasure Y.yes).toReal) := by
  unfold PolyRPReducible
  simp only [PromiseProblem.rpReducibleWithError_compl_iff]
  constructor
  · rintro ⟨p, hp, R, hR, hno, hyes⟩
    exact ⟨p, R, hp, hR, hno, hyes⟩
  · rintro ⟨p, R, hp, hR, hno, hyes⟩
    exact ⟨p, hp, R, hR, hno, hyes⟩

/-- Every deterministic polynomial-time promise reduction is a one-sided randomized reduction. -/
theorem PolyRPReducible.of_polyTimeReducible
    (h : PromiseProblem.PolyTimeReducible encA encB X Y) :
    PolyRPReducible encA encB X Y := by
  obtain ⟨f, hf, hyes, hno⟩ := h
  refine polyRPReducible_iff.mpr ⟨1, fun a => pure (f a), fun _ => by simp, hf.isPPTOn, ?_, ?_⟩
  · intro a ha b hb
    have hbf : b = f a := by simpa [ProbComp.eval_pure] using hb
    exact hbf ▸ hno ha
  · intro a ha
    simp [ProbComp.eval_pure, hyes ha]

/-- Every promise problem reduces to itself under randomized one-sided reductions. -/
theorem PolyRPReducible.refl (encA : α ↪ List Bool) (X : PromiseProblem α) :
    PolyRPReducible encA encA X X :=
  PolyRPReducible.of_polyTimeReducible (PromiseProblem.PolyTimeReducible.refl encA X)

/-- Enlarging the target promise preserves `PolyRPReducible`. -/
theorem PolyRPReducible.of_subset (h : PolyRPReducible encA encB X Y)
    (hyes : Y.yes ⊆ Y'.yes) (hno : Y.no ⊆ Y'.no) :
    PolyRPReducible encA encB X Y' := by
  obtain ⟨p, hp, hR⟩ := h
  exact ⟨p, hp, hR.of_subset hno hyes⟩

/-- A polynomial over `ℕ` is monotone. -/
private theorem eval_mono_nat (p : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) :
    p.eval m ≤ p.eval n := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- Precomposing a randomized reduction with a deterministic polynomial-time reduction. -/
theorem PolyRPReducible.comp_polyTimeReducible
    (hXY : PromiseProblem.PolyTimeReducible encA encB X Y)
    (hYZ : PolyRPReducible encB encC Y Z) :
    PolyRPReducible encA encC X Z := by
  obtain ⟨f, hf, fyes, fno⟩ := hXY
  obtain ⟨p, R, hp, hR, hRno, hRyes⟩ := polyRPReducible_iff.mp hYZ
  obtain ⟨c, d, hlen⟩ := hf.polyBounded_length.exists_le
  let q : Polynomial ℕ := p.comp (Polynomial.C c * (Polynomial.X + 1) ^ d)
  refine polyRPReducible_iff.mpr ⟨q, fun a => R (f a), fun n => ?_, hR.preprocess hf,
    fun a ha c' hc' => hRno (f a) (fno ha) c' hc', fun a ha => ?_⟩
  · simpa [q, Polynomial.eval_comp] using hp _
  · refine le_trans ?_ (hRyes (f a) (fyes ha))
    have hle : p.eval (encB (f a)).length ≤ q.eval (encA a).length := by
      simpa [q, Polynomial.eval_comp] using eval_mono_nat p (hlen a)
    have hppos : (0 : ℝ) < ((p.eval (encB (f a)).length : ℕ) : ℝ) := Nat.cast_pos.mpr (hp _)
    exact inv_anti₀ hppos (Nat.cast_le.mpr hle)

/-- Postcomposing a randomized reduction with a deterministic polynomial-time reduction. -/
theorem PolyRPReducible.trans_polyTimeReducible
    (hXY : PolyRPReducible encA encB X Y)
    (hYZ : PromiseProblem.PolyTimeReducible encB encC Y Z) :
    PolyRPReducible encA encC X Z := by
  obtain ⟨p, hp, hR⟩ := hXY
  obtain ⟨g, hg, gyes, gno⟩ := hYZ
  exact ⟨p, hp, hR.trans_polyTimeReducible ⟨g, hg, gno, gyes⟩⟩

/-- Composition of one-sided randomized polynomial-time reductions (`X ≤_R Y` and `Y ≤_R Z` imply
`X ≤_R Z`). -/
theorem PolyRPReducible.trans (hXY : PolyRPReducible encA encB X Y)
    (hYZ : PolyRPReducible encB encC Y Z) :
    PolyRPReducible encA encC X Z := by
  obtain ⟨p₁, R₁, hp₁, hR₁, hno₁, hyes₁⟩ := polyRPReducible_iff.mp hXY
  obtain ⟨p₂, R₂, hp₂, hR₂, hno₂, hyes₂⟩ := polyRPReducible_iff.mp hYZ
  obtain ⟨c, d, hlen⟩ := hR₁.length_le
  let q₂ : Polynomial ℕ := p₂.comp (Polynomial.C c * (Polynomial.X + 1) ^ d)
  let q : Polynomial ℕ := p₁ * q₂
  refine polyRPReducible_iff.mpr ⟨q, fun a => R₁ a >>= R₂, fun n => ?_, hR₁.bind hR₂, ?_, ?_⟩
  · have h1 : 0 < p₁.eval n := hp₁ n
    have h2 : 0 < q₂.eval n := by simpa [q₂, Polynomial.eval_comp] using hp₂ _
    rw [Polynomial.eval_mul]
    exact Nat.mul_pos h1 h2
  · intro a ha z hz
    supp_cases hz with ⟨b, hb, hz⟩
    exact hno₂ b (hno₁ a ha b hb) z hz
  · intro a ha
    rw [ProbComp.eval_bind]
    have hq₂pos : (0 : ℝ) < ((q₂.eval (encA a).length : ℕ) : ℝ) := by
      have : 0 < q₂.eval (encA a).length := by simpa [q₂, Polynomial.eval_comp] using hp₂ _
      exact Nat.cast_pos.mpr this
    have hmul : ((q.eval (encA a).length : ℕ) : ℝ)⁻¹ =
        ((p₁.eval (encA a).length : ℕ) : ℝ)⁻¹ * ((q₂.eval (encA a).length : ℕ) : ℝ)⁻¹ := by
      simp [q, Polynomial.eval_mul]
      ring
    rw [hmul]
    refine PMF.toOuterMeasure_bind_ge_mul (ProbComp.eval (R₁ a)) (fun b => ProbComp.eval (R₂ b))
      Y.yes Z.yes (by positivity) (hyes₁ a ha) fun b hb hbyes => ?_
    refine le_trans ?_ (hyes₂ b hbyes)
    have hle : p₂.eval (encB b).length ≤ q₂.eval (encA a).length := by
      simpa [q₂, Polynomial.eval_comp] using eval_mono_nat p₂ (hlen a b hb)
    have hp₂pos : (0 : ℝ) < ((p₂.eval (encB b).length : ℕ) : ℝ) := Nat.cast_pos.mpr (hp₂ _)
    exact inv_anti₀ hp₂pos (Nat.cast_le.mpr hle)

/-- Elementary inequality `(1 - 1 / m) ^ m ≤ 1 / 2` for `m ≥ 1` (in fact `≤ exp (-1) ≤ 1 / 2`). -/
private theorem one_sub_inv_pow_le_half {m : ℕ} (hm : 0 < m) :
    (1 - (m : ℝ)⁻¹) ^ m ≤ 1 / 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : 0 ≤ 1 - (m : ℝ)⁻¹ := by
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    rw [sub_nonneg]
    exact inv_le_one_of_one_le₀ this
  have hexp : 1 - (m : ℝ)⁻¹ ≤ Real.exp (-(m : ℝ)⁻¹) := by
    linarith [Real.add_one_le_exp (-(m : ℝ)⁻¹)]
  calc (1 - (m : ℝ)⁻¹) ^ m
      ≤ (Real.exp (-(m : ℝ)⁻¹)) ^ m := pow_le_pow_left₀ h1 hexp m
    _ = Real.exp ((m : ℝ) * -(m : ℝ)⁻¹) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (-1) := by congr 1; field_simp
    _ ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        linarith

/-- **`PromiseRP` is closed under inverse-polynomial one-sided randomized reductions**: if
`X ≤_R Y` and `Y ∈ PromiseRP encB`, then `X ∈ PromiseRP encA`. -/
theorem PolyRPReducible.mem_PromiseRP (hXY : PolyRPReducible encA encB X Y)
    (hY : Y ∈ PromiseRP encB) : X ∈ PromiseRP encA := by
  obtain ⟨p, R, hp, hR, hRno, hRyes⟩ := polyRPReducible_iff.mp hXY
  obtain ⟨M, hM, hMyes, hMno⟩ := mem_PromiseRP_iff_exists_isPPTOn.mp hY
  let T : α → ProbComp Bool := fun a => R a >>= M
  have hT : IsPPTOn encA encBool T := hR.bind hM
  let count : α → ℕ := fun a => 2 * p.eval (encA a).length
  have hcount : ComputableInPolyTime count encA encUnary := by
    have hp_poly : ComputableInPolyTime (fun a => p.eval (encA a).length) encA encUnary :=
      (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length encA)
    change ComputableInPolyTime (fun a => 2 * p.eval (encA a).length) encA encUnary
    fun_prop
  let A : α → ProbComp Bool := fun a =>
    (fun bits : List Bool => bits.any id) <$> OracleComp.replicate (count a) (T a)
  have hA : IsPPTOn encA encBool A := by
    have hrep : IsPPTOn encA encBits (fun a => OracleComp.replicate (count a) (T a)) :=
      hT.replicate_bool hcount
    have hany : ComputableInPolyTime (fun p : α × List Bool => p.2.any id)
        (encPair encA encBits) encBool := by
      have h1 : ComputableInPolyTime (fun bs : List Bool => bs.any id) encBits encBool := by
        have hid : ComputableInPolyTime (fun x : List Bool × Bool => x.2)
            (encPair encBits encBool) encBool := ComputableInPolyTime.snd encBits encBool
        change ComputableInPolyTime (fun bs : List Bool => bs.any (fun b => b)) encBits encBool
        exact ComputableInPolyTime.bitsAnyWithInput (input := encBits)
          (list := fun bs : List Bool => bs) (test := fun (_ : List Bool) b => b)
          ComputableInPolyTime.id' hid
      exact h1.comp (ComputableInPolyTime.snd encA encBits)
    exact hrep.map_with hany
  refine mem_PromiseRP_iff_exists_isPPTOn.mpr ⟨A, hA, fun a ha => ?_, fun a ha hmem => ?_⟩
  · have hTyes : (2 * ((p.eval (encA a).length : ℕ) : ℝ))⁻¹ ≤ Pr[T a] := by
      have h := PMF.toOuterMeasure_bind_ge_mul (ProbComp.eval (R a)) (fun b => ProbComp.eval (M b))
        Y.yes {true} (by norm_num : (0 : ℝ) ≤ 1 / 2) (hRyes a ha) fun b _ hbyes => by
          simpa only [PMF.toOuterMeasure_apply_singleton] using hMyes b hbyes
      rw [← ProbComp.eval_bind, PMF.toOuterMeasure_apply_singleton] at h
      have hcalc : (2 * ((p.eval (encA a).length : ℕ) : ℝ))⁻¹ =
          ((p.eval (encA a).length : ℕ) : ℝ)⁻¹ * (1 / 2) := by ring
      simpa [T, hcalc] using h
    have hTle : Pr[T a] ≤ 1 := by
      have hnot := ProbComp.probability_not (T a)
      have hnn : 0 ≤ Pr[Bool.not <$> T a] := ENNReal.toReal_nonneg
      linarith
    have hfail : ((ProbComp.eval (A a)) false).toReal ≤ 1 / 2 := by
      have hrep_false : (ProbComp.eval (A a)) false =
          (ProbComp.eval (OracleComp.replicate (count a) (T a))).toOuterMeasure
            {l | ∀ b ∈ l, (!b) = true} := by
        simp only [A, ProbComp.eval_map, ← PMF.toOuterMeasure_apply_singleton,
          PMF.toOuterMeasure_map_apply]
        congr 1
        ext l
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.any_eq_false,
          id_eq]
        constructor <;> intro h b hb <;> have := h b hb <;> cases b <;> simp_all
      rw [hrep_false, ProbComp.toOuterMeasure_replicate_forall (T a) Bool.not (count a)]
      have hsingle : ((ProbComp.eval (T a)).toOuterMeasure {b | (!b) = true}).toReal =
          1 - Pr[T a] := by
        have hset : {b : Bool | (!b) = true} = {false} := by ext b; cases b <;> simp
        rw [hset, PMF.toOuterMeasure_apply_singleton]
        have hnot := ProbComp.probability_not (T a)
        have hswap : (ProbComp.eval (Bool.not <$> T a) true) = (ProbComp.eval (T a) false) := by
          rw [ProbComp.eval_map, PMF.map_apply]
          rw [tsum_fintype, Fintype.sum_bool]
          simp
        rw [hswap] at hnot
        exact hnot
      rw [ENNReal.toReal_pow, hsingle]
      have hstep : 1 - Pr[T a] ≤ 1 - ((count a : ℝ))⁻¹ := by
        have hcast : (count a : ℝ) = 2 * ((p.eval (encA a).length : ℕ) : ℝ) := by
          simp [count]
        rw [hcast]
        linarith
      calc (1 - Pr[T a]) ^ count a
          ≤ (1 - ((count a : ℝ))⁻¹) ^ count a :=
            pow_le_pow_left₀ (by linarith) hstep (count a)
        _ ≤ 1 / 2 := one_sub_inv_pow_le_half (by have := hp (encA a).length; dsimp [count]; omega)
    have hsum : Pr[A a] + ((ProbComp.eval (A a)) false).toReal = 1 := by
      have hnot := ProbComp.probability_not (A a)
      have hswap : (ProbComp.eval (Bool.not <$> A a) true) = (ProbComp.eval (A a) false) := by
        rw [ProbComp.eval_map, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
        simp
      rw [hswap] at hnot
      linarith
    linarith
  · simp only [A, ProbComp.eval_map, PMF.mem_support_map_iff, List.any_eq_true, id_eq] at hmem
    obtain ⟨bits, hbits, ⟨b, hb_mem, rfl⟩⟩ := hmem
    have htrue : true ∈ (ProbComp.eval (T a)).support :=
      ((ProbComp.mem_support_replicate_iff _ _ _).mp hbits).2 true hb_mem
    supp_cases htrue [T] with ⟨y, hy, hMy⟩
    exact hMno y (hRno a ha y hy) hMy

/-- Class-level inclusion under one-sided randomized polynomial-time reductions (`C₁ ⊆_R C₂`,
`unique_qma.tex:234` footnote 2): every promise problem in `C₁` reduces via `PolyRPReducible` to
some promise problem in `C₂`. -/
@[expose] def PromiseClassRPReducible
    (C₁ C₂ : ∀ {γ : Type}, (γ ↪ List Bool) → Set (PromiseProblem γ)) : Prop :=
  ∀ {α : Type} (encA : α ↪ List Bool) (X : PromiseProblem α), X ∈ C₁ encA →
    ∃ (β : Type) (encB : β ↪ List Bool) (Y : PromiseProblem β),
      Y ∈ C₂ encB ∧ PolyRPReducible encA encB X Y

/-- Class-level equivalence under randomized reductions (`C₁ =_R C₂`, `unique_qma.tex:232-240`). -/
@[expose] def PromiseClassRPEquiv
    (C₁ C₂ : ∀ {γ : Type}, (γ ↪ List Bool) → Set (PromiseProblem γ)) : Prop :=
  PromiseClassRPReducible C₁ C₂ ∧ PromiseClassRPReducible C₂ C₁

/-- A promise problem `Y` is hard for a promise class `C` under randomized one-sided reductions. -/
@[expose] def PromiseHardUnderRP
    (C : ∀ {γ : Type}, (γ ↪ List Bool) → Set (PromiseProblem γ))
    (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  ∀ {α : Type} (encA : α ↪ List Bool) (X : PromiseProblem α), X ∈ C encA →
    PolyRPReducible encA encB X Y

/-- A promise problem `Y` is complete for a promise class `C` under deterministic polynomial-time
promise reductions. -/
@[expose] def PromiseComplete
    (C : ∀ {γ : Type}, (γ ↪ List Bool) → Set (PromiseProblem γ))
    (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  Y ∈ C encB ∧ ∀ {α : Type} (encA : α ↪ List Bool) (X : PromiseProblem α), X ∈ C encA →
    PromiseProblem.PolyTimeReducible encA encB X Y

/-- Ordinary class inclusion implies randomized class inclusion `C₁ ⊆_R C₂`. -/
theorem PromiseClassRPReducible.of_subset
    {C₁ C₂ : ∀ {γ : Type}, (γ ↪ List Bool) → Set (PromiseProblem γ)}
    (h : ∀ {α : Type} (encA : α ↪ List Bool), C₁ encA ⊆ C₂ encA) :
    PromiseClassRPReducible C₁ C₂ :=
  fun encA X hX => ⟨_, encA, X, h encA hX, PolyRPReducible.refl encA X⟩

/-- Transitivity of `⊆_R` on promise complexity classes. -/
theorem PromiseClassRPReducible.trans
    {C₁ C₂ C₃ : ∀ {γ : Type}, (γ ↪ List Bool) → Set (PromiseProblem γ)}
    (h₁₂ : PromiseClassRPReducible C₁ C₂) (h₂₃ : PromiseClassRPReducible C₂ C₃) :
    PromiseClassRPReducible C₁ C₃ := by
  intro α encA X hX
  obtain ⟨β, encB, Y, hY, hXY⟩ := h₁₂ encA X hX
  obtain ⟨γ, encC, Z, hZ, hYZ⟩ := h₂₃ encB Y hY
  exact ⟨γ, encC, Z, hZ, hXY.trans hYZ⟩

/-- If `C₁ ⊆_R C₂` and `C₂ ⊆ PromiseRP`, then `C₁ ⊆ PromiseRP`. -/
theorem PromiseClassRPReducible.subset_PromiseRP
    {C₁ C₂ : ∀ {γ : Type}, (γ ↪ List Bool) → Set (PromiseProblem γ)}
    (h₁₂ : PromiseClassRPReducible C₁ C₂)
    (h₂ : ∀ {β : Type} (encB : β ↪ List Bool), C₂ encB ⊆ PromiseRP encB)
    {α : Type} (encA : α ↪ List Bool) :
    C₁ encA ⊆ PromiseRP encA := by
  intro X hX
  obtain ⟨β, encB, Y, hY, hXY⟩ := h₁₂ encA X hX
  exact hXY.mem_PromiseRP (h₂ encB hY)

/-- If `C₁ ⊆_R C₂` and `Y` is `C₂`-complete, then `Y` is `C₁`-hard under randomized reductions. -/
theorem PromiseHardUnderRP.of_classRPReducible_of_complete
    {C₁ C₂ : ∀ {γ : Type}, (γ ↪ List Bool) → Set (PromiseProblem γ)}
    (h₁₂ : PromiseClassRPReducible C₁ C₂)
    (hY : PromiseComplete C₂ encB Y) :
    PromiseHardUnderRP C₁ encB Y := by
  intro α encA X hX
  obtain ⟨γ, encC, Z, hZ, hXZ⟩ := h₁₂ encA X hX
  exact hXZ.trans_polyTimeReducible (hY.2 encC Z hZ)

end RandomizedReductions

/-! ### Classical Promise Complexity Classes: `PromiseUP`, `PromiseMA`, `PromiseUMA` -/

section ClassicalClasses

variable {α : Type} {enc : α ↪ List Bool}

/-- **Unique Nondeterministic Polynomial Time** for promise problems (`unique_qma.tex:442-449`):
there exist a polynomial witness length `p` and a polynomial-time verifier `V` accepting a unique
witness on every yes-instance and no witness on any no-instance. -/
@[expose] def PromiseUP (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encPair enc encBits) encBool ∧
    (∀ a ∈ Q.yes, acceptCount V a (p.eval (enc a).length) = 1) ∧
    (∀ a ∈ Q.no, acceptCount V a (p.eval (enc a).length) = 0)}

/-- Every decision problem in `Cslib.Complexity.UP` embeds into `PromiseUP`. -/
theorem ofSet_mem_PromiseUP_of_mem_UP {A : Set α} (hA : A ∈ UP enc) :
    PromiseProblem.ofSet A ∈ PromiseUP enc := by
  obtain ⟨p, V, hV, hle, hiff⟩ := mem_UP.mp hA
  refine ⟨p, V, hV, fun a ha => (hiff a).mp ha, fun a ha => ?_⟩
  have h1 := hle a
  have hne : acceptCount V a (p.eval (enc a).length) ≠ 1 := fun h => ha ((hiff a).mpr h)
  omega

/-- `PromiseUP ⊆ PromiseNP`. -/
theorem PromiseUP_subset_PromiseNP : PromiseUP enc ⊆ PromiseNP enc := by
  rintro Q ⟨p, V, hV, hyes, hno⟩
  refine mem_PromiseNP_iff.mpr ⟨p, V, hV, fun a ha => ?_, fun a ha w hw => ?_⟩
  · have h := hyes a ha
    exact acceptCount_pos_iff.mp (by omega)
  · have hz := acceptCount_eq_zero_iff.mp (hno a ha)
    have hof : List.ofFn (fun i : Fin (p.eval (enc a).length) => w[i.val]'(by omega)) = w :=
      List.ext_getElem (by simp [hw]) fun i _ _ => by simp
    simpa [hof] using hz (fun i => w[i.val]'(by omega))

/-- Acceptance probability of a Merlin–Arthur verifier `V` on input `a`, classical proof `y`, and
`rLen` uniform random bits. -/
@[expose] noncomputable def merlinArthurProb (V : α × List Bool → Bool) (a : α) (rLen : ℕ)
    (y : List Bool) : ℝ :=
  (acceptCount (fun z => V (z.1, y ++ z.2)) a rLen : ℝ) / (2 : ℝ) ^ rLen

/-- `merlinArthurProb` equals `acceptCount` divided by `2 ^ rLen`. -/
theorem merlinArthurProb_eq_div (V : α × List Bool → Bool) (a : α) (rLen : ℕ) (y : List Bool) :
    merlinArthurProb V a rLen y =
      (acceptCount (fun z => V (z.1, y ++ z.2)) a rLen : ℝ) / (2 : ℝ) ^ rLen := rfl

/-- `merlinArthurProb` lies in `[0, 1]`. -/
theorem merlinArthurProb_nonneg (V : α × List Bool → Bool) (a : α) (rLen : ℕ) (y : List Bool) :
    0 ≤ merlinArthurProb V a rLen y := by
  unfold merlinArthurProb
  positivity

/-- `merlinArthurProb` is at most `1`. -/
theorem merlinArthurProb_le_one (V : α × List Bool → Bool) (a : α) (rLen : ℕ) (y : List Bool) :
    merlinArthurProb V a rLen y ≤ 1 := by
  unfold merlinArthurProb
  rw [div_le_one (by positivity)]
  exact_mod_cast (acceptCount_le_two_pow (V := fun z => V (z.1, y ++ z.2)) (a := a) (n := rLen))

/-- `V` is a promise-`MA(c, s)` verifier for `Q` with proof length `q` and coin length `p`
(`unique_qma.tex:450-456`). -/
@[expose] def IsMAVerifier (enc : α ↪ List Bool) (c s : ℕ → ℝ) (q p : Polynomial ℕ)
    (V : α × List Bool → Bool) (Q : PromiseProblem α) : Prop :=
  ∀ a,
    (a ∈ Q.yes → ∃ y : Fin (q.eval (enc a).length) → Bool,
      c (enc a).length ≤ merlinArthurProb V a (p.eval (enc a).length) (List.ofFn y)) ∧
    (a ∈ Q.no → ∀ y : Fin (q.eval (enc a).length) → Bool,
      merlinArthurProb V a (p.eval (enc a).length) (List.ofFn y) ≤ s (enc a).length)

/-- **`PromiseMA(c, s)`**: promise Merlin–Arthur with thresholds `(c, s)`. -/
@[expose] def PromiseMAWith (c s : ℕ → ℝ) (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ (q p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encPair enc encBits) encBool ∧ IsMAVerifier enc c s q p V Q}

/-- **`PromiseMA`** (`unique_qma.tex:450-456`): promise Merlin–Arthur with thresholds `(2/3, 1/3)`.
-/
@[expose] noncomputable def PromiseMA (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  PromiseMAWith (fun _ => 2 / 3) (fun _ => 1 / 3) enc

/-- A decision problem is in `PromiseMA` iff it is in `Cslib.Complexity.MA`. -/
theorem ofSet_mem_PromiseMA_iff {A : Set α} :
    PromiseProblem.ofSet A ∈ PromiseMA enc ↔ A ∈ MA enc := by
  constructor
  · rintro ⟨q, p, V, hV, hMA⟩
    refine ⟨q, p, V, hV, fun a => ⟨fun ha => ?_, fun ha y => ?_⟩⟩
    · obtain ⟨y, hy⟩ := (hMA a).1 ha
      refine ⟨y, ?_⟩
      unfold BoundedErrorAt
      unfold merlinArthurProb at hy
      rw [le_div_iff₀ (by positivity)] at hy
      have h' : (2 : ℝ) * 2 ^ p.eval (enc a).length ≤
          3 * (acceptCount (fun z => V (z.1, List.ofFn y ++ z.2)) a (p.eval (enc a).length) : ℝ) :=
        by linarith
      exact_mod_cast h'
    · have hy := (hMA a).2 ha y
      unfold BoundedErrorAt
      unfold merlinArthurProb at hy
      rw [div_le_iff₀ (by positivity)] at hy
      have hsum := acceptCount_add_card_filter_eq_false
        (V := fun z => V (z.1, List.ofFn y ++ z.2)) (a := a) (n := p.eval (enc a).length)
      have hsum' : (acceptCount (fun z => V (z.1, List.ofFn y ++ z.2)) a
          (p.eval (enc a).length) : ℝ) +
          ((Finset.univ.filter fun r : Fin (p.eval (enc a).length) → Bool =>
            V (a, List.ofFn y ++ List.ofFn r) = false).card : ℝ) =
          2 ^ p.eval (enc a).length := by exact_mod_cast hsum
      have h' : (2 : ℝ) * 2 ^ p.eval (enc a).length ≤
          3 * ((Finset.univ.filter fun r : Fin (p.eval (enc a).length) → Bool =>
            V (a, List.ofFn y ++ List.ofFn r) = false).card : ℝ) := by linarith
      exact_mod_cast h'
  · rintro ⟨q, p, V, hV, hMA⟩
    refine ⟨q, p, V, hV, fun a => ⟨fun ha => ?_, fun ha y => ?_⟩⟩
    · obtain ⟨y, hy⟩ := (hMA a).1 ha
      refine ⟨y, ?_⟩
      unfold merlinArthurProb
      rw [le_div_iff₀ (by positivity)]
      have hy' : (2 : ℝ) * 2 ^ p.eval (enc a).length ≤
          3 * (acceptCount (fun z => V (z.1, List.ofFn y ++ z.2)) a (p.eval (enc a).length) : ℝ) :=
        by exact_mod_cast hy
      linarith
    · have hy := (hMA a).2 ha y
      unfold merlinArthurProb
      rw [div_le_iff₀ (by positivity)]
      have hsum := acceptCount_add_card_filter_eq_false
        (V := fun z => V (z.1, List.ofFn y ++ z.2)) (a := a) (n := p.eval (enc a).length)
      have hsum' : (acceptCount (fun z => V (z.1, List.ofFn y ++ z.2)) a
          (p.eval (enc a).length) : ℝ) +
          ((Finset.univ.filter fun r : Fin (p.eval (enc a).length) → Bool =>
            V (a, List.ofFn y ++ List.ofFn r) = false).card : ℝ) =
          2 ^ p.eval (enc a).length := by exact_mod_cast hsum
      have hy' : (2 : ℝ) * 2 ^ p.eval (enc a).length ≤
          3 * ((Finset.univ.filter fun r : Fin (p.eval (enc a).length) → Bool =>
            V (a, List.ofFn y ++ List.ofFn r) = false).card : ℝ) := by exact_mod_cast hy
      linarith

/-- `V` is a promise-`UMA(c, s)` verifier for `Q` (`unique_qma.tex:480-486`): on a yes-instance
some proof `y` is accepted with probability at least `c` while every other proof `y' ≠ y` is
accepted with probability at most `s`; on a no-instance every proof is accepted with probability at
most `s`. -/
@[expose] def IsUMAVerifier (enc : α ↪ List Bool) (c s : ℕ → ℝ) (q p : Polynomial ℕ)
    (V : α × List Bool → Bool) (Q : PromiseProblem α) : Prop :=
  ∀ a,
    (a ∈ Q.yes → ∃ y : Fin (q.eval (enc a).length) → Bool,
      c (enc a).length ≤ merlinArthurProb V a (p.eval (enc a).length) (List.ofFn y) ∧
      ∀ y' : Fin (q.eval (enc a).length) → Bool, y' ≠ y →
        merlinArthurProb V a (p.eval (enc a).length) (List.ofFn y') ≤ s (enc a).length) ∧
    (a ∈ Q.no → ∀ y : Fin (q.eval (enc a).length) → Bool,
      merlinArthurProb V a (p.eval (enc a).length) (List.ofFn y) ≤ s (enc a).length)

/-- **`PromiseUMA(c, s)`**: Unique Merlin–Arthur with thresholds `(c, s)`. -/
@[expose] def PromiseUMAWith (c s : ℕ → ℝ) (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ (q p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encPair enc encBits) encBool ∧ IsUMAVerifier enc c s q p V Q}

/-- **`PromiseUMA`** (`unique_qma.tex:480-486`): Unique Merlin–Arthur with thresholds `(2/3, 1/3)`.
-/
@[expose] noncomputable def PromiseUMA (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  PromiseUMAWith (fun _ => 2 / 3) (fun _ => 1 / 3) enc

/-- `PromiseUMA ⊆ PromiseMA`. -/
theorem PromiseUMA_subset_PromiseMA : PromiseUMA enc ⊆ PromiseMA enc := by
  rintro Q ⟨q, p, V, hV, hU⟩
  exact ⟨q, p, V, hV, fun a => ⟨fun ha => let ⟨y, hy, _⟩ := (hU a).1 ha; ⟨y, hy⟩, (hU a).2⟩⟩

end ClassicalClasses

/-! ### Complex-Gate Quantum Verifiers & Quantum Promise Complexity Classes -/

section QuantumClasses

/-- A **polynomial-time uniform family of quantum verifiers over `PhaseGateCode`** (Hadamard,
NOT, CNOT, Toffoli, `S`, `Λ(S)`, and inverses): on inputs of length `n`, reads a witness state on
qubits `n, …, n + witnessLength n - 1` and ancillas initialized to `|0⟩` on the rest. -/
structure UniformPhaseVerifierFamily extends UniformPhaseCircuitFamily where
  /-- The number of witness qubits on inputs of length `n`. -/
  witnessLength : ℕ → ℕ
  /-- The witness length is computable in polynomial time in unary. -/
  computableInPolyTime_witnessLength : ComputableInPolyTime witnessLength encUnary encUnary
  /-- The register is wide enough to hold input and witness. -/
  add_witnessLength_le : ∀ n, n + witnessLength n ≤ width n

namespace UniformPhaseVerifierFamily

variable (V : UniformPhaseVerifierFamily)

/-- The witness qubits `n, …, n + witnessLength n - 1` on inputs of length `n`. -/
@[expose] def witnessQubits (n : ℕ) : Fin (V.witnessLength n) ↪ Fin (V.width n) :=
  blockEmb n (V.add_witnessLength_le n)

/-- Wire index of the `i`-th witness qubit is `n + i`. -/
@[simp]
theorem witnessQubits_apply_val (n : ℕ) (i : Fin (V.witnessLength n)) :
    ((V.witnessQubits n i : Fin (V.width n)) : ℕ) = n + i.val := by
  unfold witnessQubits
  exact (blockEmb_apply_val _ _ _).trans (Nat.add_comm _ _)

/-- The acceptance probability of `V` on input `x` and witness state `ψ`. -/
@[expose] noncomputable def acceptProb (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) :
    ℝ :=
  measureProb (Circuit.eval (Circuit.ofPhaseCodes (V.width x.length) (V.gates x.length))
    (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x) ψ))
    (accepting (V.width x.length))

/-- Acceptance probability expressed directly as a measurement probability of the verifier
circuit. -/
theorem acceptProb_eq_measureProb (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) :
    V.acceptProb x ψ =
      measureProb (Circuit.eval (Circuit.ofPhaseCodes (V.width x.length) (V.gates x.length))
        (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x) ψ))
        (accepting (V.width x.length)) := rfl

/-- The acceptance map `B_x = Π₁ U_x (|x⟩ ⊗ · ⊗ |0^m⟩)` of `V` on input `x`. -/
noncomputable def acceptMap (x : List Bool) :
    Qubits (V.witnessLength x.length) →ₗ[ℂ] EuclideanSpace ℂ (accepting (V.width x.length)) :=
  restrictOutcomes (accepting (V.width x.length)) ∘ₗ
    (Circuit.eval (Circuit.ofPhaseCodes (V.width x.length) (V.gates x.length))).toLinearMap ∘ₗ
    (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x)).toLinearMap

/-- The Marriott–Watrous acceptance operator `Q_x = B_x† B_x` (`unique_qma.tex:929`). -/
noncomputable def acceptOp (x : List Bool) :
    Qubits (V.witnessLength x.length) →ₗ[ℂ] Qubits (V.witnessLength x.length) :=
  (V.acceptMap x).adjoint ∘ₗ V.acceptMap x

/-- The squared norm of `acceptMap` is `acceptProb`. -/
theorem norm_acceptMap_sq (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) :
    ‖V.acceptMap x ψ‖ ^ 2 = V.acceptProb x ψ :=
  norm_restrictOutcomes_sq _ _

/-- The acceptance operator `Q_x` is positive semidefinite. -/
theorem isPositive_acceptOp (x : List Bool) : (V.acceptOp x).IsPositive :=
  LinearMap.isPositive_adjoint_comp_self _

/-- The acceptance operator `Q_x` is Hermitian (`IsSymmetric`). -/
theorem isSymmetric_acceptOp (x : List Bool) : (V.acceptOp x).IsSymmetric :=
  (V.isPositive_acceptOp x).isSymmetric

/-- Quadratic form identity `Re ⟨ψ, Q_x ψ⟩ = acceptProb x ψ` (`unique_qma.tex:934`). -/
theorem re_inner_acceptOp (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) :
    RCLike.re (inner ℂ ψ (V.acceptOp x ψ)) = V.acceptProb x ψ := by
  rw [acceptOp, LinearMap.re_inner_adjoint_comp_self_apply, norm_acceptMap_sq]

/-- Acceptance probability is nonnegative. -/
theorem acceptProb_nonneg (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) :
    0 ≤ V.acceptProb x ψ :=
  measureProb_nonneg _ _

/-- Acceptance probability is at most `‖ψ‖²`. -/
theorem acceptProb_le (x : List Bool) (ψ : Qubits (V.witnessLength x.length)) :
    V.acceptProb x ψ ≤ ‖ψ‖ ^ 2 := by
  refine (measureProb_le_measureProb_univ _ _).trans_eq ?_
  rw [measureProb_univ, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]

/-- Acceptance probability is homogeneous of degree two in `ψ`. -/
theorem acceptProb_smul (x : List Bool) (c : ℂ) (ψ : Qubits (V.witnessLength x.length)) :
    V.acceptProb x (c • ψ) = ‖c‖ ^ 2 * V.acceptProb x ψ := by
  rw [acceptProb, map_smul, map_smul, measureProb_smul, acceptProb]

/-- On a computational basis witness `|z⟩`, `acceptProb` equals running the circuit on `x ++ z`. -/
theorem acceptProb_ket (x : List Bool) (z : Fin (V.witnessLength x.length) → Bool) :
    V.acceptProb x (ket z) =
      measureProb (Circuit.run (Circuit.ofPhaseCodes (V.width x.length) (V.gates x.length))
        (inputState (V.width x.length) (x ++ List.ofFn z))) (accepting (V.width x.length)) := by
  rw [acceptProb, embedState_ket, witnessQubits, glue_blockEmb_inputState _ _ rfl]
  rfl

/-- Embed an ordinary `Cslib.Quantum.UniformVerifierFamily` (Hadamard + Toffoli) into
`UniformPhaseVerifierFamily` without changing any qubits or acceptance probabilities. -/
@[expose] def ofUniformVerifierFamily (V : UniformVerifierFamily) : UniformPhaseVerifierFamily where
  toUniformPhaseCircuitFamily := V.toUniformCircuitFamily.toPhaseFamily
  witnessLength := V.witnessLength
  computableInPolyTime_witnessLength := V.computableInPolyTime_witnessLength
  add_witnessLength_le := V.add_witnessLength_le

/-- Embedding a `UniformVerifierFamily` preserves `acceptProb` identically. -/
@[simp]
theorem acceptProb_ofUniformVerifierFamily (V : UniformVerifierFamily) (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) :
    (ofUniformVerifierFamily V).acceptProb x ψ = V.acceptProb x ψ := by
  unfold acceptProb ofUniformVerifierFamily UniformVerifierFamily.acceptProb
  simp [UniformCircuitFamily.toPhaseFamily, Circuit.ofPhaseCodes_map, witnessQubits,
    UniformVerifierFamily.witnessQubits]
  rfl

/-- Two Hermitian operators on a complex inner product space with the same real quadratic form are
equal. -/
private theorem eq_of_re_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A B : E →ₗ[ℂ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (h : ∀ ψ, RCLike.re (inner ℂ ψ (A ψ)) = RCLike.re (inner ℂ ψ (B ψ))) : A = B := by
  have hsub : ∀ ψ, inner ℂ ψ ((A - B) ψ) = 0 := by
    intro ψ
    have hA_im : (inner ℂ ψ (A ψ)).im = 0 := by
      have hconj : (starRingEnd ℂ) (inner ℂ ψ (A ψ)) = inner ℂ ψ (A ψ) := by
        rw [inner_conj_symm, hA ψ ψ]
      have him := congrArg Complex.im hconj
      simp only [Complex.conj_im] at him
      linarith
    have hB_im : (inner ℂ ψ (B ψ)).im = 0 := by
      have hconj : (starRingEnd ℂ) (inner ℂ ψ (B ψ)) = inner ℂ ψ (B ψ) := by
        rw [inner_conj_symm, hB ψ ψ]
      have him := congrArg Complex.im hconj
      simp only [Complex.conj_im] at him
      linarith
    have heq : inner ℂ ψ (A ψ) = inner ℂ ψ (B ψ) := by
      apply Complex.ext
      · exact h ψ
      · rw [hA_im, hB_im]
    simp [LinearMap.sub_apply, inner_sub_right, heq]
  have hpol : ∀ u v : E, inner ℂ u ((A - B) v) = 0 := by
    intro u v
    set T := A - B
    have h1 := hsub (u + v)
    have h2 := hsub (u - v)
    have h3 := hsub (u + Complex.I • v)
    have h4 := hsub (u - Complex.I • v)
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I] at h1 h2 h3 h4
    have h4eq : (4 : ℂ) * inner ℂ u (T v) = 0 := by
      linear_combination h1 - h2 - Complex.I * h3 + Complex.I * h4 +
        (2 * inner ℂ u (T v) - 2 * inner ℂ v (T u)) * Complex.I_sq
    exact (mul_eq_zero.mp h4eq).resolve_left (by norm_num)
  ext v
  have hv := hpol ((A - B) v) v
  rw [inner_self_eq_zero] at hv
  exact sub_eq_zero.mp hv

/-- Embedding a `UniformVerifierFamily` preserves `acceptOp` identically. -/
@[simp]
theorem acceptOp_ofUniformVerifierFamily (V : UniformVerifierFamily) (x : List Bool) :
    (ofUniformVerifierFamily V).acceptOp x = V.acceptOp x := by
  refine eq_of_re_inner_eq ((ofUniformVerifierFamily V).isSymmetric_acceptOp x)
    (V.isPositive_acceptOp x).isSymmetric fun ψ => ?_
  have h1 := (ofUniformVerifierFamily V).re_inner_acceptOp x ψ
  have h2 := V.re_inner_acceptOp x ψ
  have h3 := acceptProb_ofUniformVerifierFamily V x ψ
  exact h1.trans (h3.trans h2.symm)

end UniformPhaseVerifierFamily

/-- The Hilbert-space dimension of `l` qubits is `2 ^ l`. -/
theorem finrank_qubits (l : ℕ) : Module.finrank ℂ (Qubits l) = 2 ^ l := by
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The largest eigenvalue `λ₁(Q)` of a Hermitian operator `Q` on `Qubits l`. -/
@[expose] noncomputable def topEigenvalue {l : ℕ} {Q : Qubits l →ₗ[ℂ] Qubits l}
    (hQ : Q.IsSymmetric) : ℝ :=
  hQ.eigenvalues (finrank_qubits l) ⟨0, Nat.two_pow_pos l⟩

/-- `topEigenvalue` equals the `0`-th ordered eigenvalue. -/
theorem topEigenvalue_eq_eigenvalues_zero {l : ℕ} {Q : Qubits l →ₗ[ℂ] Qubits l}
    (hQ : Q.IsSymmetric) :
    topEigenvalue hQ = hQ.eigenvalues (finrank_qubits l) ⟨0, Nat.two_pow_pos l⟩ := rfl

/-- The second largest eigenvalue `λ₂(Q)` of a Hermitian operator `Q` on `Qubits l` (defined as `0`
when `l = 0`, where the Hilbert space is one-dimensional and has no orthogonal complement). -/
@[expose] noncomputable def secondEigenvalue {l : ℕ} {Q : Qubits l →ₗ[ℂ] Qubits l}
    (hQ : Q.IsSymmetric) : ℝ :=
  if h : 1 < 2 ^ l then hQ.eigenvalues (finrank_qubits l) ⟨1, h⟩ else 0

/-- For `1 < 2 ^ l`, `secondEigenvalue` equals the index-`1` ordered eigenvalue. -/
theorem secondEigenvalue_eq_of_one_lt {l : ℕ} {Q : Qubits l →ₗ[ℂ] Qubits l}
    (hQ : Q.IsSymmetric) (h : 1 < 2 ^ l) :
    secondEigenvalue hQ = hQ.eigenvalues (finrank_qubits l) ⟨1, h⟩ := by
  unfold secondEigenvalue; exact dite_eq_left h

/-- When `¬ 1 < 2 ^ l` (i.e., `l = 0`), `secondEigenvalue` is `0`. -/
theorem secondEigenvalue_eq_zero_of_not_one_lt {l : ℕ} {Q : Qubits l →ₗ[ℂ] Qubits l}
    (hQ : Q.IsSymmetric) (h : ¬ 1 < 2 ^ l) :
    secondEigenvalue hQ = 0 := by
  unfold secondEigenvalue; exact dite_eq_right h

/-- For `l ≥ 1`, `secondEigenvalue hQ ≤ topEigenvalue hQ`. -/
theorem secondEigenvalue_le_topEigenvalue {l : ℕ} {Q : Qubits l →ₗ[ℂ] Qubits l}
    (hQ : Q.IsSymmetric) (hQpos : Q.IsPositive) :
    secondEigenvalue hQ ≤ topEigenvalue hQ := by
  unfold secondEigenvalue topEigenvalue
  split_ifs with h
  · exact hQ.eigenvalues_antitone (finrank_qubits l) (by simp)
  · rw [LinearMap.IsSymmetric.eigenvalues_eq_re_inner]
    have hnn := hQpos.2 (hQ.eigenvectorBasis (finrank_qubits l) ⟨0, Nat.two_pow_pos l⟩)
    rw [← inner_conj_symm, RCLike.conj_re] at hnn
    exact hnn

variable {α : Type} {enc : α ↪ List Bool}

/-- `V` is a promise-`QCMA(c, s)` verifier for `Q` (`unique_qma.tex:458-465`): witnesses are
classical computational-basis strings `|y⟩`. -/
@[expose] def IsQCMAVerifier (enc : α ↪ List Bool) (c s : ℕ → ℝ)
    (V : UniformVerifierFamily) (Q : PromiseProblem α) : Prop :=
  ∀ a,
    (a ∈ Q.yes → ∃ y : Fin (V.witnessLength (enc a).length) → Bool,
      c (enc a).length ≤ V.acceptProb (enc a) (ket y)) ∧
    (a ∈ Q.no → ∀ y : Fin (V.witnessLength (enc a).length) → Bool,
      V.acceptProb (enc a) (ket y) ≤ s (enc a).length)

/-- **`PromiseQCMA(c, s)`**: Quantum-Classical Merlin–Arthur with thresholds `(c, s)`. -/
@[expose] def PromiseQCMAWith (c s : ℕ → ℝ) (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ V : UniformVerifierFamily, IsQCMAVerifier enc c s V Q}

/-- **`PromiseQCMA`** (`unique_qma.tex:458-465`): Quantum-Classical Merlin–Arthur `(2/3, 1/3)`. -/
@[expose] noncomputable def PromiseQCMA (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  PromiseQCMAWith (fun _ => 2 / 3) (fun _ => 1 / 3) enc

/-- `V` is a promise-`UQCMA(c, s)` verifier for `Q` (`unique_qma.tex:488-495`). -/
@[expose] def IsUQCMAVerifier (enc : α ↪ List Bool) (c s : ℕ → ℝ)
    (V : UniformVerifierFamily) (Q : PromiseProblem α) : Prop :=
  ∀ a,
    (a ∈ Q.yes → ∃ y : Fin (V.witnessLength (enc a).length) → Bool,
      c (enc a).length ≤ V.acceptProb (enc a) (ket y) ∧
      ∀ y' : Fin (V.witnessLength (enc a).length) → Bool, y' ≠ y →
        V.acceptProb (enc a) (ket y') ≤ s (enc a).length) ∧
    (a ∈ Q.no → ∀ y : Fin (V.witnessLength (enc a).length) → Bool,
      V.acceptProb (enc a) (ket y) ≤ s (enc a).length)

/-- **`PromiseUQCMA(c, s)`**: Unique Quantum-Classical Merlin–Arthur with thresholds `(c, s)`. -/
@[expose] def PromiseUQCMAWith (c s : ℕ → ℝ) (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ V : UniformVerifierFamily, IsUQCMAVerifier enc c s V Q}

/-- **`PromiseUQCMA`** (`unique_qma.tex:488-495`): Unique `QCMA` with thresholds `(2/3, 1/3)`. -/
@[expose] noncomputable def PromiseUQCMA (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  PromiseUQCMAWith (fun _ => 2 / 3) (fun _ => 1 / 3) enc

/-- `PromiseUQCMA ⊆ PromiseQCMA`. -/
theorem PromiseUQCMA_subset_PromiseQCMA : PromiseUQCMA enc ⊆ PromiseQCMA enc := by
  rintro Q ⟨V, hV⟩
  exact ⟨V, fun a => ⟨fun ha => let ⟨y, hy, _⟩ := (hV a).1 ha; ⟨y, hy⟩, (hV a).2⟩⟩

/-- `V` is a promise-`UQMA(c, s)` verifier for `Q` under Definition `def:uqma`
(`unique_qma.tex:497-507`): on a yes-instance some unit witness `|ψ⟩` is accepted with probability
at least `c` and every unit state `|φ⟩ ⊥ |ψ⟩` is accepted with probability at most `s`; on a
no-instance every unit witness is accepted with probability at most `s`. -/
@[expose] def IsUQMAVerifier (enc : α ↪ List Bool) (c s : ℕ → ℝ)
    (V : UniformPhaseVerifierFamily) (Q : PromiseProblem α) : Prop :=
  ∀ a,
    (a ∈ Q.yes → ∃ ψ : Qubits (V.witnessLength (enc a).length), ‖ψ‖ = 1 ∧
      c (enc a).length ≤ V.acceptProb (enc a) ψ ∧
      ∀ φ : Qubits (V.witnessLength (enc a).length), ‖φ‖ = 1 →
        inner ℂ ψ φ = 0 → V.acceptProb (enc a) φ ≤ s (enc a).length) ∧
    (a ∈ Q.no → ∀ ψ : Qubits (V.witnessLength (enc a).length), ‖ψ‖ = 1 →
      V.acceptProb (enc a) ψ ≤ s (enc a).length)

/-- **`PromiseUQMA(c, s)`**: Unique Quantum Merlin–Arthur (orthogonal-complement definition). -/
@[expose] def PromiseUQMAWith (c s : ℕ → ℝ) (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ V : UniformPhaseVerifierFamily, IsUQMAVerifier enc c s V Q}

/-- **`PromiseUQMA`** (`unique_qma.tex:497-507`): Unique `QMA` with thresholds `(2/3, 1/3)`. -/
@[expose] noncomputable def PromiseUQMA (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  PromiseUQMAWith (fun _ => 2 / 3) (fun _ => 1 / 3) enc

/-- `V` is a promise-`UQMA(c, s)` verifier under the Marriott–Watrous spectral Definition
`def:uqma_watrous` (`unique_qma.tex:946-955`): on yes-instances `λ₁(Q) ≥ c` and `λ₂(Q) ≤ s`;
on no-instances `λ₁(Q) ≤ s`. -/
@[expose] def IsUQMASpectralVerifier (enc : α ↪ List Bool) (c s : ℕ → ℝ)
    (V : UniformPhaseVerifierFamily) (Q : PromiseProblem α) : Prop :=
  ∀ a,
    (a ∈ Q.yes →
      c (enc a).length ≤ topEigenvalue (V.isSymmetric_acceptOp (enc a)) ∧
      secondEigenvalue (V.isSymmetric_acceptOp (enc a)) ≤ s (enc a).length) ∧
    (a ∈ Q.no →
      topEigenvalue (V.isSymmetric_acceptOp (enc a)) ≤ s (enc a).length)

/-- **`PromiseUQMASpectral(c, s)`**: spectral Unique `QMA` (Definition `def:uqma_watrous`). -/
@[expose] def PromiseUQMASpectralWith (c s : ℕ → ℝ) (enc : α ↪ List Bool) :
    Set (PromiseProblem α) :=
  {Q | ∃ V : UniformPhaseVerifierFamily, IsUQMASpectralVerifier enc c s V Q}

/-- **`PromiseUQMASpectral`** (`unique_qma.tex:946-955`): spectral `UQMA` `(2/3, 1/3)`. -/
@[expose] noncomputable def PromiseUQMASpectral (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  PromiseUQMASpectralWith (fun _ => 2 / 3) (fun _ => 1 / 3) enc

/-- `V` is a promise-`PGQMA(c, s)` verifier with inverse-polynomial spectral gap `1 / p(|x|)`
(`unique_qma.tex:989-996`): on yes-instances `λ₁(Q) ≥ c` and `λ₁(Q) - λ₂(Q) ≥ 1 / p(|x|)`; on
no-instances `λ₁(Q) ≤ s` and `λ₁(Q) - λ₂(Q) ≥ 1 / p(|x|)`. -/
@[expose] def IsPGQMAVerifier (enc : α ↪ List Bool) (c s : ℕ → ℝ) (p : Polynomial ℕ)
    (V : UniformPhaseVerifierFamily) (Q : PromiseProblem α) : Prop :=
  (∀ n, 0 < p.eval n) ∧
  ∀ a,
    (a ∈ Q.yes →
      c (enc a).length ≤ topEigenvalue (V.isSymmetric_acceptOp (enc a)) ∧
      ((p.eval (enc a).length : ℕ) : ℝ)⁻¹ ≤
        topEigenvalue (V.isSymmetric_acceptOp (enc a)) -
          secondEigenvalue (V.isSymmetric_acceptOp (enc a))) ∧
    (a ∈ Q.no →
      topEigenvalue (V.isSymmetric_acceptOp (enc a)) ≤ s (enc a).length ∧
      ((p.eval (enc a).length : ℕ) : ℝ)⁻¹ ≤
        topEigenvalue (V.isSymmetric_acceptOp (enc a)) -
          secondEigenvalue (V.isSymmetric_acceptOp (enc a)))

/-- **`PromisePGQMA(c, s)`**: Poly-Gapped `QMA` with thresholds `(c, s)`. -/
@[expose] def PromisePGQMAWith (c s : ℕ → ℝ) (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ (p : Polynomial ℕ) (V : UniformPhaseVerifierFamily), IsPGQMAVerifier enc c s p V Q}

/-- **`PromisePGQMA`** (`unique_qma.tex:989-996`): Poly-Gapped `QMA` with thresholds `(2/3, 1/3)`.
-/
@[expose] noncomputable def PromisePGQMA (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  PromisePGQMAWith (fun _ => 2 / 3) (fun _ => 1 / 3) enc

end QuantumClasses

/-! ### `R`-Restriction, Witness Partitions, and Lightweight-Gap Observations -/

section WitnessPartition

variable {W : Type*} [Fintype W]

/-- The `R`-restriction of an acceptance-probability function `f : W → ℝ`
(`unique_qma.tex:545-552`, `714-728`): zero off `R`, and unchanged on `R`. -/
noncomputable def rRestrict [DecidableEq W] (R : Finset W) (f : W → ℝ) (y : W) : ℝ :=
  if y ∈ R then f y else 0

/-- The set `Y_yes = {y | p₂ ≤ f y}` of witnesses in the yes-interval (`unique_qma.tex:708`). -/
noncomputable def witnessYes (f : W → ℝ) (p₂ : ℝ) : Finset W :=
  let _ := Classical.decPred (fun y : W => p₂ ≤ f y)
  Finset.univ.filter fun y => p₂ ≤ f y

/-- The set `Y_gap = {y | p₁ < f y ∧ f y < p₂}` of witnesses in the gap-interval
(`unique_qma.tex:707`). -/
noncomputable def witnessGap (f : W → ℝ) (p₁ p₂ : ℝ) : Finset W :=
  let _ := Classical.decPred (fun y : W => p₁ < f y ∧ f y < p₂)
  Finset.univ.filter fun y => p₁ < f y ∧ f y < p₂

/-- The set `Y_no = {y | f y ≤ p₁}` of witnesses in the no-interval (`unique_qma.tex:706`). -/
noncomputable def witnessNo (f : W → ℝ) (p₁ : ℝ) : Finset W :=
  let _ := Classical.decPred (fun y : W => f y ≤ p₁)
  Finset.univ.filter fun y => f y ≤ p₁

/-- Membership characterization for `witnessYes`. -/
theorem mem_witnessYes_iff {f : W → ℝ} {p₂ : ℝ} {y : W} :
    y ∈ witnessYes f p₂ ↔ p₂ ≤ f y := by
  classical
  simp [witnessYes]

/-- Membership characterization for `witnessGap`. -/
theorem mem_witnessGap_iff {f : W → ℝ} {p₁ p₂ : ℝ} {y : W} :
    y ∈ witnessGap f p₁ p₂ ↔ p₁ < f y ∧ f y < p₂ := by
  classical
  simp [witnessGap]

/-- Membership characterization for `witnessNo`. -/
theorem mem_witnessNo_iff {f : W → ℝ} {p₁ : ℝ} {y : W} :
    y ∈ witnessNo f p₁ ↔ f y ≤ p₁ := by
  classical
  simp [witnessNo]

/-- `witnessYes` and `witnessGap` are disjoint. -/
theorem disjoint_witnessYes_witnessGap (f : W → ℝ) (p₁ p₂ : ℝ) :
    Disjoint (witnessYes f p₂) (witnessGap f p₁ p₂) := by
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  rw [mem_witnessYes_iff] at hy1
  rw [mem_witnessGap_iff] at hy2
  linarith

/-- **Observation `ob:ftag` (yes-witnesses, `unique_qma.tex:714-728`)**: for `0 < p₂`, the
yes-witnesses of the `R`-restriction are `Y_yes ∩ R`. -/
theorem rRestrict_witnessYes [DecidableEq W] (R : Finset W) (f : W → ℝ) {p₂ : ℝ} (hp₂ : 0 < p₂) :
    witnessYes (rRestrict R f) p₂ = witnessYes f p₂ ∩ R := by
  ext y
  simp only [mem_witnessYes_iff, Finset.mem_inter, rRestrict]
  split_ifs with hy
  · simp [hy]
  · constructor
    · intro h; linarith
    · rintro ⟨_, h⟩; exact (hy h).elim

/-- **Observation `ob:ftag` (gap-witnesses, `unique_qma.tex:714-728`)**: for `0 ≤ p₁`, the
gap-witnesses of the `R`-restriction are `Y_gap ∩ R`. -/
theorem rRestrict_witnessGap [DecidableEq W] (R : Finset W) (f : W → ℝ) {p₁ p₂ : ℝ}
    (hp₁ : 0 ≤ p₁) :
    witnessGap (rRestrict R f) p₁ p₂ = witnessGap f p₁ p₂ ∩ R := by
  ext y
  simp only [mem_witnessGap_iff, Finset.mem_inter, rRestrict]
  split_ifs with hy
  · simp [hy]
  · constructor
    · rintro ⟨h1, _⟩; linarith
    · rintro ⟨_, h⟩; exact (hy h).elim

/-- **Observation `ob:devision` (yes-monotonicity, `unique_qma.tex:766-773`)**: lowering the upper
threshold preserves having a witness with probability at least the upper threshold. -/
theorem witnessYes_mono_subinterval (f : W → ℝ) {p₂ q₂ : ℝ} (h₂ : q₂ ≤ p₂)
    (h : (witnessYes f p₂).Nonempty) : (witnessYes f q₂).Nonempty := by
  obtain ⟨y, hy⟩ := h
  exact ⟨y, mem_witnessYes_iff.mpr (h₂.trans (mem_witnessYes_iff.mp hy))⟩

omit [Fintype W] in
/-- **Observation `ob:devision` (no-monotonicity, `unique_qma.tex:766-773`)**: raising the lower
threshold preserves every witness having probability at most the lower threshold. -/
theorem witnessNo_mono_subinterval (f : W → ℝ) {p₁ q₁ : ℝ} (h₁ : p₁ ≤ q₁)
    (h : ∀ y : W, f y ≤ p₁) : ∀ y : W, f y ≤ q₁ :=
  fun y => (h y).trans h₁

/-- A **lightweight-gap** yes-instance (`unique_qma.tex:750-752`): `Y_yes` is nonempty and
`|Y_gap| ≤ 3 |Y_yes|`. -/
@[expose] def IsLightweightGap (f : W → ℝ) (p₁ p₂ : ℝ) : Prop :=
  (witnessYes f p₂).Nonempty ∧ (witnessGap f p₁ p₂).card ≤ 3 * (witnessYes f p₂).card

/-- Characterization of `IsLightweightGap`. -/
theorem isLightweightGap_iff (f : W → ℝ) (p₁ p₂ : ℝ) :
    IsLightweightGap f p₁ p₂ ↔
      (witnessYes f p₂).Nonempty ∧ (witnessGap f p₁ p₂).card ≤ 3 * (witnessYes f p₂).card :=
  Iff.rfl

end WitnessPartition

end Papers.arxiv_0810_4840
