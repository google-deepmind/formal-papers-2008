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

public import Papers.arxiv_0810_4840.Binomial
public import Papers.arxiv_0810_4840.ValiantVazirani

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.UniformNat
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Valiant–Vazirani Extended to `MA`: `PromiseMA =_R PromiseUMA`

This module formalizes Section 4 (`unique_qma.tex:664-852`) of Aharonov, Ben-Or, Brandao, and
Sattath (`arXiv:0810.4840`), together with reusable Chebyshev binomial threshold amplification
bounds used across `MA`, `QCMA`, `UQMA`, and `1-D Local Hamiltonian`.

## Main definitions

- `binomWeight`, `trueCount`, `binomTail`: exact binomial distribution weights and upper tail for
  `m` independent Bernoulli(`p`) trials.
- `TMAPPInst`, `encTMAPP`, `tmappEval`, `tmappProb`, `TMAPP`, `UMAPP`: the Trivial MA Promise
  Problem and Unique MA Promise Problem (`unique_qma.tex:672-678, 703-709`).

## Main results

- `binomTail_ge_of_div_le`, `binomTail_le_of_le_div`: exact integer-parameterized Chebyshev
  binomial amplification (`m = 2 K q^2`, `τ = K q (a₁ + a₂)` gives error `≤ 1 / (2 K)`).
- `merlinArthurProb_repeatThreshold`: exact identity linking repeated majority-threshold runs of a
  probabilistic verifier to `binomTail`.
- `TMAPP_complete`, `UMAPP_mem_PromiseUMA`: `TMAPP` is `PromiseMA`-complete and
  `UMAPP ∈ PromiseUMA` (using the unary comparison combinator `computableInPolyTime_unary_lt'`).
- `transform_to_lightweight_gap_of_four_le`, `transform_to_lightweight_gap`: **Lemma
  `le:transforming_to_lightweight_gap`** (`unique_qma.tex:755-799`), in both the sharp `l ≥ 4`
  `l - 2`-bin form and the uniform `l + 1`-bin form valid for all `l : ℕ`.
- `TMAPP_polyRPReducible_UMAPP`, `PromiseMA_rpEquiv_PromiseUMA`,
  `PromiseMA_subset_PromiseRP_of_PromiseUMA_subset_PromiseRP`: **Theorem 1** (`thm:uma_subset_rp`,
  `unique_qma.tex:232, 668`), `PromiseMA =_R PromiseUMA` and
  `PromiseUMA ⊆ PromiseRP → PromiseMA ⊆ PromiseRP`.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Complexity Cslib.Probability Cslib.BitString Turing.MultiTapeTM
  Turing.MultiTapeTM.Universal Finset
open scoped BigOperators

attribute [local irreducible] ComputableInPolyTime

/-! ### Section 4: `TMAPP`, `UMAPP`, Lemma `le:transforming_to_lightweight_gap`, and Theorem 1 -/

section MAPromise

/-- An instance `⟨V, x, a₁, a₂, q, l, r, t⟩` of `TMAPP` / `UMAPP` (`unique_qma.tex:672-678`):
universal-TM description `V`, input `x`, rational thresholds `p₁ = a₁ / q` and `p₂ = a₂ / q`
(unary `a₁, a₂, q` encoding `p₂ - p₁ ≥ 1 / q = 1 / poly(n)`), unary witness length `l`, unary
random-coin length `r`, and unary step bound `t`. -/
abbrev TMAPPInst := Desc × List Bool × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Encoding of `TMAPP` / `UMAPP` instances with all numeric parameters in unary. -/
def encTMAPP : TMAPPInst ↪ List Bool :=
  encPair eDesc (encPair encBits (encPair encUnary (encPair encUnary
    (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))))

/-- Single-run evaluation of a `TMAPP` instance `I` on witness `y` and random coins `rand`. -/
noncomputable def tmappEval (I : TMAPPInst) (y rand : List Bool) : Bool :=
  decide (universal (I.1, (encPair encBits encBits (I.2.1, y ++ rand)).map eBit,
    I.2.2.2.2.2.2.2) = ([eBit true], true))

/-- `tmappEval` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_tmappEval :
    ComputableInPolyTime (fun p : TMAPPInst × (List Bool × List Bool) =>
      tmappEval p.1 p.2.1 p.2.2)
      (encPair encTMAPP (encPair encBits encBits)) encBool := by
  unfold tmappEval encTMAPP
  let encDom := encPair (encPair eDesc (encPair encBits (encPair encUnary (encPair encUnary
    (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))))))
    (encPair encBits encBits)
  have h1 : ComputableInPolyTime
      (fun p : TMAPPInst × (List Bool × List Bool) =>
        (p.1.1, (encPair encBits encBits (p.1.2.1, p.2.1 ++ p.2.2)).map eBit,
          p.1.2.2.2.2.2.2.2))
      encDom eInUnary := by
    have hpair : ComputableInPolyTime
        (fun p : TMAPPInst × (List Bool × List Bool) =>
          encPair encBits encBits (p.1.2.1, p.2.1 ++ p.2.2))
        encDom encBits := by
      have hfst : ComputableInPolyTime
          (fun p : TMAPPInst × (List Bool × List Bool) => p.1.2.1) encDom encBits := by
        dsimp only [encDom]; fun_prop
      have hsnd : ComputableInPolyTime
          (fun p : TMAPPInst × (List Bool × List Bool) => p.2.1 ++ p.2.2) encDom encBits := by
        dsimp only [encDom]; fun_prop
      exact (ComputableInPolyTime.bitsFrame encBits |>.comp' hfst).bitsAppend hsnd
    have hmap : ComputableInPolyTime
        (fun p : TMAPPInst × (List Bool × List Bool) =>
          (encPair encBits encBits (p.1.2.1, p.2.1 ++ p.2.2)).map eBit)
        encDom (encList encUnary) := computableInPolyTime_map_eBit.comp' hpair
    dsimp only [encDom]
    fun_prop
  have h2 : ComputableInPolyTime
      (fun r : List ℕ × Bool => decide (r = ([eBit true], true))) eOut encBool := by
    have heq : ComputableInPolyTime
        (fun r : List ℕ × Bool => decide (r.1 = [eBit true]) && r.2) eOut encBool := by
      fun_prop
    have hfun : (fun r : List ℕ × Bool => decide (r.1 = [eBit true]) && r.2) =
        fun r => decide (r = ([eBit true], true)) := by
      funext ⟨out, b⟩; cases b <;> simp
    rwa [hfun] at heq
  exact h2.comp' (computableInPolyTime_universal.comp' h1)

attribute [local irreducible] encTMAPP tmappEval

/-- Acceptance probability of a `TMAPP` instance `I` on witness `y` over `r = I.2.2.2.2.2.2.1`
uniform random coins. -/
noncomputable def tmappProb (I : TMAPPInst) (y : List Bool) : ℝ :=
  ((Finset.univ.filter fun rand : Fin I.2.2.2.2.2.2.1 → Bool =>
    tmappEval I y (List.ofFn rand) = true).card : ℝ) / (2 : ℝ) ^ I.2.2.2.2.2.2.1

/-- `tmappProb` lies in `[0, 1]`. -/
theorem tmappProb_nonneg (I : TMAPPInst) (y : List Bool) : 0 ≤ tmappProb I y := by
  unfold tmappProb; positivity

/-- `tmappProb` is at most `1`. -/
theorem tmappProb_le_one (I : TMAPPInst) (y : List Bool) : tmappProb I y ≤ 1 := by
  unfold tmappProb
  rw [div_le_one (by positivity)]
  have hle : (Finset.univ.filter fun rand : Fin I.2.2.2.2.2.2.1 → Bool =>
      tmappEval I y (List.ofFn rand) = true).card ≤ 2 ^ I.2.2.2.2.2.2.1 := by
    calc _ ≤ Fintype.card (Fin I.2.2.2.2.2.2.1 → Bool) := Finset.card_le_univ _
      _ = 2 ^ I.2.2.2.2.2.2.1 := by simp
  exact_mod_cast hle

/-- The **Trivial MA Promise Problem** `TMAPP` (`unique_qma.tex:672-678`). -/
noncomputable def TMAPP : PromiseProblem TMAPPInst where
  yes := {I | I.2.2.1 < I.2.2.2.1 ∧ I.2.2.2.1 ≤ I.2.2.2.2.1 ∧
    ∃ y : Fin I.2.2.2.2.2.1 → Bool,
      (I.2.2.2.1 : ℝ) / (I.2.2.2.2.1 : ℝ) ≤ tmappProb I (List.ofFn y)}
  no := {I | I.2.2.1 < I.2.2.2.1 ∧ I.2.2.2.1 ≤ I.2.2.2.2.1 ∧
    ∀ y : Fin I.2.2.2.2.2.1 → Bool,
      tmappProb I (List.ofFn y) ≤ (I.2.2.1 : ℝ) / (I.2.2.2.2.1 : ℝ)}
  disjoint := by
    rw [Set.disjoint_left]
    rintro I ⟨ha, hq, y, hy⟩ ⟨_, _, hno⟩
    have hqpos : (0 : ℝ) < I.2.2.2.2.1 := Nat.cast_pos.mpr (by omega)
    have hle : (I.2.2.2.1 : ℝ) / (I.2.2.2.2.1 : ℝ) ≤ (I.2.2.1 : ℝ) / (I.2.2.2.2.1 : ℝ) :=
      hy.trans (hno y)
    have hlt : (I.2.2.1 : ℝ) / (I.2.2.2.2.1 : ℝ) < (I.2.2.2.1 : ℝ) / (I.2.2.2.2.1 : ℝ) :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr ha) hqpos
    linarith

/-- The **Unique MA Promise Problem** `UMAPP` (`unique_qma.tex:703-709`). -/
noncomputable def UMAPP : PromiseProblem TMAPPInst where
  yes := {I | I.2.2.1 < I.2.2.2.1 ∧ I.2.2.2.1 ≤ I.2.2.2.2.1 ∧
    ∃ y : Fin I.2.2.2.2.2.1 → Bool,
      (I.2.2.2.1 : ℝ) / (I.2.2.2.2.1 : ℝ) ≤ tmappProb I (List.ofFn y) ∧
      ∀ y' : Fin I.2.2.2.2.2.1 → Bool, y' ≠ y →
        tmappProb I (List.ofFn y') ≤ (I.2.2.1 : ℝ) / (I.2.2.2.2.1 : ℝ)}
  no := TMAPP.no
  disjoint := by
    rw [Set.disjoint_left]
    rintro I ⟨ha, hq, y, hy, _⟩ hno
    exact Set.disjoint_left.mp TMAPP.disjoint ⟨ha, hq, y, hy⟩ hno

/-- Size bounds: all unary fields of `I : TMAPPInst` are at most `(encTMAPP I).length`. -/
private theorem fields_le_length_encTMAPP (I : TMAPPInst) :
    I.2.2.2.2.1 ≤ (encTMAPP I).length ∧
    I.2.2.2.2.2.1 ≤ (encTMAPP I).length ∧
    I.2.2.2.2.2.2.1 ≤ (encTMAPP I).length := by
  unfold encTMAPP
  simp only [length_encPair, encUnary_apply, List.length_replicate]
  omega

/-- Strict inequality on unary natural numbers is computable in polynomial time. -/
theorem computableInPolyTime_unary_lt :
    ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))
      (encPair encUnary encUnary) encBool := by
  have hsub : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 - p.1)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.snd encUnary encUnary)
      (ComputableInPolyTime.fst encUnary encUnary)
  have hne : ComputableInPolyTime (fun p : ℕ × ℕ => (p.2 - p.1) != 0)
      (encPair encUnary encUnary) encBool :=
    ComputableInPolyTime.bne hsub (ComputableInPolyTime.const 0)
  have hfun : (fun p : ℕ × ℕ => (p.2 - p.1) != 0) = fun p => decide (p.1 < p.2) := by
    funext ⟨a, b⟩
    by_cases h : a < b
    · simp [h, show b - a ≠ 0 by omega]
    · simp [h, show b - a = 0 by omega]
  rwa [hfun] at hne

/-- Combinator form of `computableInPolyTime_unary_lt`. -/
theorem computableInPolyTime_unary_lt' {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun a => decide (f a < g a)) encIn encBool := by
  simpa only [] using computableInPolyTime_unary_lt.comp' (hf.prod hg)

/-- Amplified threshold verifier for `TMAPP` / `UMAPP` with `K = 2` (so error `≤ 1/4 ≤ 1/3`,
completeness `≥ 3/4 ≥ 2/3`), padding witnesses of length `l` to length `n = |encTMAPP I|` with
trailing `false` bits and taking the first `4 * q^2 * r` random coins from `4 * n^3`. -/
private noncomputable def tmappAmplifiedVerifier (p : TMAPPInst × List Bool) : Bool :=
  let I := p.1
  let n := (encTMAPP I).length
  let a₁ := I.2.2.1
  let a₂ := I.2.2.2.1
  let q := I.2.2.2.2.1
  let l := I.2.2.2.2.2.1
  let r := I.2.2.2.2.2.2.1
  let w := p.2.take n
  let rand := p.2.drop n
  let y := w.take l
  let m := 2 * 2 * q * q
  let τ := 2 * q * (a₁ + a₂)
  (w.drop l).all (!·) &&
    decide (τ < (List.range m).countP fun i => tmappEval I y ((rand.drop (i * r)).take r))

private theorem computableInPolyTime_tmappAmplifiedVerifier :
    ComputableInPolyTime tmappAmplifiedVerifier (encPair encTMAPP encBits) encBool := by
  let encDom := encPair encTMAPP encBits
  have hn : ComputableInPolyTime (fun p : TMAPPInst × List Bool => (encTMAPP p.1).length)
      encDom encUnary :=
    (ComputableInPolyTime.encoding_length encTMAPP).comp'
      (ComputableInPolyTime.fst encTMAPP encBits)
  have ha₁ : ComputableInPolyTime (fun p : TMAPPInst × List Bool => p.1.2.2.1)
      encDom encUnary := by dsimp only [encDom]; unfold encTMAPP; fun_prop
  have ha₂ : ComputableInPolyTime (fun p : TMAPPInst × List Bool => p.1.2.2.2.1)
      encDom encUnary := by dsimp only [encDom]; unfold encTMAPP; fun_prop
  have hq : ComputableInPolyTime (fun p : TMAPPInst × List Bool => p.1.2.2.2.2.1)
      encDom encUnary := by dsimp only [encDom]; unfold encTMAPP; fun_prop
  have hl : ComputableInPolyTime (fun p : TMAPPInst × List Bool => p.1.2.2.2.2.2.1)
      encDom encUnary := by dsimp only [encDom]; unfold encTMAPP; fun_prop
  have hr : ComputableInPolyTime (fun p : TMAPPInst × List Bool => p.1.2.2.2.2.2.2.1)
      encDom encUnary := by dsimp only [encDom]; unfold encTMAPP; fun_prop
  have hw : ComputableInPolyTime (fun p : TMAPPInst × List Bool => p.2.take (encTMAPP p.1).length)
      encDom encBits :=
    ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd encTMAPP encBits) hn
  have hrand : ComputableInPolyTime
      (fun p : TMAPPInst × List Bool => p.2.drop (encTMAPP p.1).length) encDom encBits :=
    ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.snd encTMAPP encBits) hn
  have hy : ComputableInPolyTime
      (fun p : TMAPPInst × List Bool => (p.2.take (encTMAPP p.1).length).take p.1.2.2.2.2.2.1)
      encDom encBits :=
    ComputableInPolyTime.bitsTakeWithInput hw hl
  have hpad : ComputableInPolyTime
      (fun p : TMAPPInst × List Bool =>
        ((p.2.take (encTMAPP p.1).length).drop p.1.2.2.2.2.2.1).all (!·))
      encDom encBool := by
    have hdrop : ComputableInPolyTime
        (fun p : TMAPPInst × List Bool =>
          (p.2.take (encTMAPP p.1).length).drop p.1.2.2.2.2.2.1) encDom encBits :=
      ComputableInPolyTime.bitsDropWithInput hw hl
    have hall : ComputableInPolyTime (fun bs : List Bool => bs.all (!·)) encBits encBool :=
      ComputableInPolyTime.bitsAllWithInput (input := encBits)
        (list := fun bs : List Bool => bs) (test := fun _ b => !b)
        ComputableInPolyTime.id' (by fun_prop)
    exact hall.comp' hdrop
  have hm : ComputableInPolyTime
      (fun p : TMAPPInst × List Bool => 2 * 2 * p.1.2.2.2.2.1 * p.1.2.2.2.2.1)
      encDom encUnary :=
    (((ComputableInPolyTime.const 2).unary_mul' (.const 2)).unary_mul' hq).unary_mul' hq
  have hτ : ComputableInPolyTime
      (fun p : TMAPPInst × List Bool => 2 * p.1.2.2.2.2.1 * (p.1.2.2.1 + p.1.2.2.2.1))
      encDom encUnary :=
    ((ComputableInPolyTime.const 2).unary_mul' hq).unary_mul' (ha₁.unary_add' ha₂)
  have hrange : ComputableInPolyTime
      (fun p : TMAPPInst × List Bool => List.range (2 * 2 * p.1.2.2.2.2.1 * p.1.2.2.2.2.1))
      encDom (encList encUnary) :=
    ComputableInPolyTime.range.comp' hm
  have hstep : ComputableInPolyTime
      (fun z : (TMAPPInst × List Bool) × ℕ =>
        tmappEval z.1.1 ((z.1.2.take (encTMAPP z.1.1).length).take z.1.1.2.2.2.2.2.1)
          (((z.1.2.drop (encTMAPP z.1.1).length).drop (z.2 * z.1.1.2.2.2.2.2.2.1)).take
            z.1.1.2.2.2.2.2.2.1))
      (encPair encDom encUnary) encBool := by
    have h1 : ComputableInPolyTime (fun z : (TMAPPInst × List Bool) × ℕ => z.1.1)
        (encPair encDom encUnary) encTMAPP :=
      (ComputableInPolyTime.fst encTMAPP encBits).comp'
        (ComputableInPolyTime.fst encDom encUnary)
    have hy' : ComputableInPolyTime
        (fun z : (TMAPPInst × List Bool) × ℕ =>
          (z.1.2.take (encTMAPP z.1.1).length).take z.1.1.2.2.2.2.2.1)
        (encPair encDom encUnary) encBits :=
      hy.comp' (ComputableInPolyTime.fst encDom encUnary)
    have hrand' : ComputableInPolyTime
        (fun z : (TMAPPInst × List Bool) × ℕ => z.1.2.drop (encTMAPP z.1.1).length)
        (encPair encDom encUnary) encBits :=
      hrand.comp' (ComputableInPolyTime.fst encDom encUnary)
    have hr' : ComputableInPolyTime
        (fun z : (TMAPPInst × List Bool) × ℕ => z.1.1.2.2.2.2.2.2.1)
        (encPair encDom encUnary) encUnary :=
      hr.comp' (ComputableInPolyTime.fst encDom encUnary)
    have hidx : ComputableInPolyTime
        (fun z : (TMAPPInst × List Bool) × ℕ => z.2 * z.1.1.2.2.2.2.2.2.1)
        (encPair encDom encUnary) encUnary := by
      have hz2 : ComputableInPolyTime (fun z : (TMAPPInst × List Bool) × ℕ => z.2)
          (encPair encDom encUnary) encUnary := ComputableInPolyTime.snd encDom encUnary
      exact ComputableInPolyTime.unary_mul' hz2 hr'
    have hslice : ComputableInPolyTime
        (fun z : (TMAPPInst × List Bool) × ℕ =>
          ((z.1.2.drop (encTMAPP z.1.1).length).drop (z.2 * z.1.1.2.2.2.2.2.2.1)).take
            z.1.1.2.2.2.2.2.2.1)
        (encPair encDom encUnary) encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hrand' hidx) hr'
    exact computableInPolyTime_tmappEval.comp' (h1.prod (hy'.prod hslice))
  have hcnt : ComputableInPolyTime
      (fun p : TMAPPInst × List Bool =>
        (List.range (2 * 2 * p.1.2.2.2.2.1 * p.1.2.2.2.2.1)).countP fun i =>
          tmappEval p.1 ((p.2.take (encTMAPP p.1).length).take p.1.2.2.2.2.2.1)
            (((p.2.drop (encTMAPP p.1).length).drop (i * p.1.2.2.2.2.2.2.1)).take
              p.1.2.2.2.2.2.2.1))
      encDom encUnary :=
    ComputableInPolyTime.countPWithInput hrange hstep
  have hlt : ComputableInPolyTime
      (fun p : TMAPPInst × List Bool =>
        decide (2 * p.1.2.2.2.2.1 * (p.1.2.2.1 + p.1.2.2.2.1) <
          (List.range (2 * 2 * p.1.2.2.2.2.1 * p.1.2.2.2.2.1)).countP fun i =>
            tmappEval p.1 ((p.2.take (encTMAPP p.1).length).take p.1.2.2.2.2.2.1)
              (((p.2.drop (encTMAPP p.1).length).drop (i * p.1.2.2.2.2.2.2.1)).take
                p.1.2.2.2.2.2.2.1)))
      encDom encBool :=
    computableInPolyTime_unary_lt' hτ hcnt
  exact ComputableInPolyTime.bool_and' hpad hlt

/-- Exact acceptance probability of `tmappAmplifiedVerifier` on a padded witness `w`. -/
private theorem merlinArthurProb_tmappAmplifiedVerifier (I : TMAPPInst)
    (w : Fin (encTMAPP I).length → Bool) :
    merlinArthurProb tmappAmplifiedVerifier I (4 * (encTMAPP I).length ^ 3) (List.ofFn w) =
      if ((List.ofFn w).drop I.2.2.2.2.2.1).all (!·) then
        binomTail (2 * 2 * I.2.2.2.2.1 ^ 2) (2 * I.2.2.2.2.1 * (I.2.2.1 + I.2.2.2.1))
          (tmappProb I ((List.ofFn w).take I.2.2.2.2.2.1))
      else 0 := by
  have hfields := fields_le_length_encTMAPP I
  have hqle : I.2.2.2.2.1 ≤ (encTMAPP I).length := hfields.1
  have hrle : I.2.2.2.2.2.2.1 ≤ (encTMAPP I).length := hfields.2.2
  let n := (encTMAPP I).length
  let q := I.2.2.2.2.1
  let l := I.2.2.2.2.2.1
  let r := I.2.2.2.2.2.2.1
  let m := 2 * 2 * q ^ 2
  let τ := 2 * q * (I.2.2.1 + I.2.2.2.1)
  have hmr_le : m * r ≤ 4 * n ^ 3 := by
    have hq2 : q ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hqle 2
    have h1 : 4 * q ^ 2 * r ≤ 4 * n ^ 2 * n := by
      calc 4 * q ^ 2 * r ≤ 4 * n ^ 2 * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 4 hq2)
        _ ≤ 4 * n ^ 2 * n := Nat.mul_le_mul_left (4 * n ^ 2) hrle
    have h2 : m * r = 4 * q ^ 2 * r := rfl
    have h3 : 4 * n ^ 2 * n = 4 * n ^ 3 := by ring
    omega
  have hm_eq : 2 * 2 * q * q = m := by dsimp only [m]; ring
  by_cases hpad : ((List.ofFn w).drop l).all (!·) = true
  · rw [ite_eq_left hpad, merlinArthurProb_eq_div]
    unfold acceptCount
    have hsimp : ∀ rand : Fin (4 * n ^ 3) → Bool,
        tmappAmplifiedVerifier (I, List.ofFn w ++ List.ofFn rand) =
          decide (τ < (List.range m).countP fun i =>
            tmappEval I ((List.ofFn w).take l) (((List.ofFn rand).drop (i * r)).take r)) := by
      intro rand
      unfold tmappAmplifiedVerifier
      have htake_w : (List.ofFn w ++ List.ofFn rand).take (encTMAPP I).length = List.ofFn w := by
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have hdrop_w : (List.ofFn w ++ List.ofFn rand).drop (encTMAPP I).length = List.ofFn rand := by
        rw [List.drop_append_of_le_length (by simp)]
        simp
      have hpad' : ((List.ofFn w).drop I.2.2.2.2.2.1).all (!·) = true := hpad
      simp only [htake_w, hdrop_w, hpad', Bool.true_and, n, q, l, r, m, τ, sq, mul_assoc]
    simp_rw [hsimp]
    let g : List Bool → Bool := fun bs =>
      decide (τ < (List.range m).countP fun i =>
        tmappEval I ((List.ofFn w).take l) ((bs.drop (i * r)).take r))
    have hdep : ∀ bs : List Bool, g bs = g (bs.take (m * r)) := by
      intro bs
      dsimp only [g]
      congr 1; congr 1
      refine List.countP_congr fun i hi => ?_
      have hilt : i < m := List.mem_range.mp hi
      have hhi : i * r + r ≤ m * r := by
        have h1 : (i + 1) * r ≤ m * r := Nat.mul_le_mul_right r hilt
        rw [Nat.add_mul, Nat.one_mul] at h1
        exact h1
      have hslice : ((bs.take (m * r)).drop (i * r)).take r = (bs.drop (i * r)).take r := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      rw [hslice]
    have hpref := acceptProb_take_prefix g hmr_le hdep
    have hrep := acceptProb_repeatThreshold
      (fun rand => tmappEval I ((List.ofFn w).take l) rand) r m τ
    simpa only [g, decide_eq_true_eq, tmappProb] using hpref.trans hrep
  · rw [ite_eq_right hpad, merlinArthurProb_eq_div]
    unfold acceptCount
    have hzero : ∀ rand : Fin (4 * n ^ 3) → Bool,
        tmappAmplifiedVerifier (I, List.ofFn w ++ List.ofFn rand) = false := by
      intro rand
      unfold tmappAmplifiedVerifier
      have htake_w : (List.ofFn w ++ List.ofFn rand).take (encTMAPP I).length = List.ofFn w := by
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have hpadF : ((List.ofFn w).drop I.2.2.2.2.2.1).all (!·) = false :=
        Bool.eq_false_iff.mpr hpad
      simp only [htake_w, hpadF, Bool.false_and]
    simp [hzero]

/-- `UMAPP ∈ PromiseUMA` (`unique_qma.tex:703-709`). -/
theorem UMAPP_mem_PromiseUMA : UMAPP ∈ PromiseUMA encTMAPP := by
  refine ⟨Polynomial.X, Polynomial.C 4 * Polynomial.X ^ 3, tmappAmplifiedVerifier,
    computableInPolyTime_tmappAmplifiedVerifier, fun I => ⟨fun hI => ?_, fun hI w => ?_⟩⟩
  · obtain ⟨ha, hqle, y, hy, huniq⟩ := hI
    have hqpos : 0 < I.2.2.2.2.1 := by omega
    have hlle : I.2.2.2.2.2.1 ≤ (encTMAPP I).length := (fields_le_length_encTMAPP I).2.1
    have hpolX : Polynomial.X.eval (encTMAPP I).length = (encTMAPP I).length := by simp
    have hpolR : (Polynomial.C 4 * Polynomial.X ^ 3).eval (encTMAPP I).length =
        4 * (encTMAPP I).length ^ 3 := by simp
    rw [hpolR]
    let w : Fin (Polynomial.X.eval (encTMAPP I).length) → Bool := fun i =>
      if h : i.val < I.2.2.2.2.2.1 then y ⟨i.val, h⟩ else false
    let w' : Fin (encTMAPP I).length → Bool := fun i =>
      if h : i.val < I.2.2.2.2.2.1 then y ⟨i.val, h⟩ else false
    have hof_eq : List.ofFn w = List.ofFn w' :=
      List.ext_getElem (by simp [hpolX]) fun i _ _ => by simp [w, w']
    have htake : (List.ofFn w').take I.2.2.2.2.2.1 = List.ofFn y := by
      refine List.ext_getElem (by simp [hlle]) fun i _ hi' => ?_
      have hlt : i < I.2.2.2.2.2.1 := by simpa using hi'
      simp [w', hlt]
    have hdrop : ((List.ofFn w').drop I.2.2.2.2.2.1).all (!·) = true := by
      rw [List.all_eq_true]
      intro b hb
      rw [List.mem_iff_getElem] at hb
      obtain ⟨j, _, rfl⟩ := hb
      simp [w', show ¬ (I.2.2.2.2.2.1 + j < I.2.2.2.2.2.1) by omega]
    refine ⟨w, ?_, fun u hu => ?_⟩
    · rw [hof_eq, merlinArthurProb_tmappAmplifiedVerifier, ite_eq_left hdrop, htake]
      have hamp := one_sub_le_binomTail_of_div_le (K := 2) (by norm_num) ha hqpos
        (tmappProb_nonneg I _) (tmappProb_le_one I _) hy
      linarith
    · let u' : Fin (encTMAPP I).length → Bool := fun i => u ⟨i.val, by simp [hpolX]⟩
      have hu_eq : List.ofFn u = List.ofFn u' :=
        List.ext_getElem (by simp [hpolX]) fun i _ _ => by simp [u']
      rw [hu_eq, merlinArthurProb_tmappAmplifiedVerifier]
      split_ifs with hupad
      · let y' : Fin I.2.2.2.2.2.1 → Bool := fun i => u' ⟨i.val, lt_of_lt_of_le i.isLt hlle⟩
        have hutake : (List.ofFn u').take I.2.2.2.2.2.1 = List.ofFn y' :=
          List.ext_getElem (by simp [hlle]) fun i _ _ => by simp [y']
        have hne : y' ≠ y := by
          intro heq
          apply hu
          funext i
          by_cases hi : i.val < I.2.2.2.2.2.1
          · have h1 := congrFun heq ⟨i.val, hi⟩
            simpa [w, y', u', hi] using h1
          · have hall := List.all_eq_true.mp hupad
            have hmem : u' ⟨i.val, by simpa [hpolX] using i.isLt⟩ ∈
                (List.ofFn u').drop I.2.2.2.2.2.1 := by
              rw [List.mem_iff_getElem]
              refine ⟨i.val - I.2.2.2.2.2.1, by simp; omega, ?_⟩
              simp [show I.2.2.2.2.2.1 + (i.val - I.2.2.2.2.2.1) = i.val by omega]
            have hfalse : u' ⟨i.val, by simpa [hpolX] using i.isLt⟩ = false := by
              simpa using hall _ hmem
            simpa [w, u', hi] using hfalse
        rw [hutake]
        have hamp := binomTail_le_of_le_div (K := 2) (by norm_num) ha hqpos
          (tmappProb_nonneg I _) (tmappProb_le_one I _) (huniq y' hne)
        linarith
      · norm_num
  · obtain ⟨ha, hqle, hno⟩ := hI
    have hqpos : 0 < I.2.2.2.2.1 := by omega
    have hlle : I.2.2.2.2.2.1 ≤ (encTMAPP I).length := (fields_le_length_encTMAPP I).2.1
    have hpolX : Polynomial.X.eval (encTMAPP I).length = (encTMAPP I).length := by simp
    have hpolR : (Polynomial.C 4 * Polynomial.X ^ 3).eval (encTMAPP I).length =
        4 * (encTMAPP I).length ^ 3 := by simp
    rw [hpolR]
    let w' : Fin (encTMAPP I).length → Bool := fun i => w ⟨i.val, by simp [hpolX]⟩
    have hw_eq : List.ofFn w = List.ofFn w' :=
      List.ext_getElem (by simp [hpolX]) fun i _ _ => by simp [w']
    rw [hw_eq, merlinArthurProb_tmappAmplifiedVerifier]
    split_ifs
    · let y' : Fin I.2.2.2.2.2.1 → Bool := fun i => w' ⟨i.val, lt_of_lt_of_le i.isLt hlle⟩
      have hwtake : (List.ofFn w').take I.2.2.2.2.2.1 = List.ofFn y' :=
        List.ext_getElem (by simp [hlle]) fun i _ _ => by simp [y']
      rw [hwtake]
      have hamp := binomTail_le_of_le_div (K := 2) (by norm_num) ha hqpos
        (tmappProb_nonneg I _) (tmappProb_le_one I _) (hno y')
      linarith
    · norm_num

/-- `TMAPP ∈ PromiseMA` (`unique_qma.tex:679`). -/
theorem TMAPP_mem_PromiseMA : TMAPP ∈ PromiseMA encTMAPP := by
  refine ⟨Polynomial.X, Polynomial.C 4 * Polynomial.X ^ 3, tmappAmplifiedVerifier,
    computableInPolyTime_tmappAmplifiedVerifier, fun I => ⟨fun hI => ?_, fun hI w => ?_⟩⟩
  · obtain ⟨ha, hqle, y, hy⟩ := hI
    have hqpos : 0 < I.2.2.2.2.1 := by omega
    have hlle : I.2.2.2.2.2.1 ≤ (encTMAPP I).length := (fields_le_length_encTMAPP I).2.1
    have hpolX : Polynomial.X.eval (encTMAPP I).length = (encTMAPP I).length := by simp
    have hpolR : (Polynomial.C 4 * Polynomial.X ^ 3).eval (encTMAPP I).length =
        4 * (encTMAPP I).length ^ 3 := by simp
    rw [hpolR]
    let w : Fin (Polynomial.X.eval (encTMAPP I).length) → Bool := fun i =>
      if h : i.val < I.2.2.2.2.2.1 then y ⟨i.val, h⟩ else false
    let w' : Fin (encTMAPP I).length → Bool := fun i =>
      if h : i.val < I.2.2.2.2.2.1 then y ⟨i.val, h⟩ else false
    have hof_eq : List.ofFn w = List.ofFn w' :=
      List.ext_getElem (by simp [hpolX]) fun i _ _ => by simp [w, w']
    have htake : (List.ofFn w').take I.2.2.2.2.2.1 = List.ofFn y := by
      refine List.ext_getElem (by simp [hlle]) fun i _ hi' => ?_
      have hlt : i < I.2.2.2.2.2.1 := by simpa using hi'
      simp [w', hlt]
    have hdrop : ((List.ofFn w').drop I.2.2.2.2.2.1).all (!·) = true := by
      rw [List.all_eq_true]
      intro b hb
      rw [List.mem_iff_getElem] at hb
      obtain ⟨j, _, rfl⟩ := hb
      simp [w', show ¬ (I.2.2.2.2.2.1 + j < I.2.2.2.2.2.1) by omega]
    refine ⟨w, ?_⟩
    rw [hof_eq, merlinArthurProb_tmappAmplifiedVerifier, ite_eq_left hdrop, htake]
    have hamp := one_sub_le_binomTail_of_div_le (K := 2) (by norm_num) ha hqpos
      (tmappProb_nonneg I _) (tmappProb_le_one I _) hy
    linarith
  · obtain ⟨ha, hqle, hno⟩ := hI
    have hqpos : 0 < I.2.2.2.2.1 := by omega
    have hlle : I.2.2.2.2.2.1 ≤ (encTMAPP I).length := (fields_le_length_encTMAPP I).2.1
    have hpolX : Polynomial.X.eval (encTMAPP I).length = (encTMAPP I).length := by simp
    have hpolR : (Polynomial.C 4 * Polynomial.X ^ 3).eval (encTMAPP I).length =
        4 * (encTMAPP I).length ^ 3 := by simp
    rw [hpolR]
    let w' : Fin (encTMAPP I).length → Bool := fun i => w ⟨i.val, by simp [hpolX]⟩
    have hw_eq : List.ofFn w = List.ofFn w' :=
      List.ext_getElem (by simp [hpolX]) fun i _ _ => by simp [w']
    rw [hw_eq, merlinArthurProb_tmappAmplifiedVerifier]
    split_ifs
    · let y' : Fin I.2.2.2.2.2.1 → Bool := fun i => w' ⟨i.val, lt_of_lt_of_le i.isLt hlle⟩
      have hwtake : (List.ofFn w').take I.2.2.2.2.2.1 = List.ofFn y' :=
        List.ext_getElem (by simp [hlle]) fun i _ _ => by simp [y']
      rw [hwtake]
      have hamp := binomTail_le_of_le_div (K := 2) (by norm_num) ha hqpos
        (tmappProb_nonneg I _) (tmappProb_le_one I _) (hno y')
      linarith
    · norm_num

/-- **`TMAPP` is complete for `PromiseMA`** (`unique_qma.tex:679`). -/
theorem TMAPP_complete : PromiseComplete PromiseMA encTMAPP TMAPP := by
  refine ⟨TMAPP_mem_PromiseMA, fun {α} encA X hX => ?_⟩
  obtain ⟨qP, rP, V, hV, hMA⟩ := hX
  obtain ⟨dV, c, d, hsimV⟩ := polyTime_exists_desc_bool hV
  let f : α → TMAPPInst := fun a =>
    let n := (encA a).length
    let l := qP.eval n
    let r := rP.eval n
    (dV, encA a, 1, 2, 3, l, r, c * (2 * n + 1 + (l + r) + 1) ^ d)
  have hf : ComputableInPolyTime f encA encTMAPP := by
    have henc : ComputableInPolyTime (fun a => encA a) encA encBits := .of_eq fun _ => rfl
    have hn : ComputableInPolyTime (fun a => (encA a).length) encA encUnary :=
      ComputableInPolyTime.encoding_length encA
    have hl : ComputableInPolyTime (fun a => qP.eval (encA a).length) encA encUnary :=
      (ComputableInPolyTime.unary_eval qP).comp' hn
    have hr : ComputableInPolyTime (fun a => rP.eval (encA a).length) encA encUnary :=
      (ComputableInPolyTime.unary_eval rP).comp' hn
    unfold f encTMAPP
    fun_prop
  have hprob (a : α) (y : Fin (qP.eval (encA a).length) → Bool) :
      tmappProb (f a) (List.ofFn y) =
        merlinArthurProb V a (rP.eval (encA a).length) (List.ofFn y) := by
    rw [merlinArthurProb_eq_div]
    unfold tmappProb acceptCount
    refine congrArg (fun c : ℕ => (c : ℝ) / (2 : ℝ) ^ (rP.eval (encA a).length))
      (congrArg Finset.card ?_)
    ext rand
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlen : (encPair encA encBits (a, List.ofFn y ++ List.ofFn rand)).length =
        2 * (encA a).length + 1 + (qP.eval (encA a).length + rP.eval (encA a).length) := by
      simp [f]
    have henc_eq : encPair encBits encBits ((f a).2.1, List.ofFn y ++ List.ofFn rand) =
        encPair encA encBits (a, List.ofFn y ++ List.ofFn rand) := rfl
    unfold tmappEval
    rw [henc_eq]
    have hs := hsimV (a, List.ofFn y ++ List.ofFn rand)
    simpa only [f, hlen] using Eq.to_iff (congrArg (· = true) hs)
  refine ⟨f, hf, fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨y, hy⟩ := (hMA a).1 ha
    exact ⟨by norm_num, by norm_num, y, by simpa [hprob, f] using hy⟩
  · refine ⟨by norm_num, by norm_num, fun y => ?_⟩
    simpa [hprob, f] using (hMA a).2 ha y

/-- Combined threshold-amplification predicate for `TMAPP` with error parameter `K`: repeats `I`
for `m = 2 * K * q ^ 2` independent trials and accepts iff more than `K * q * (a₁ + a₂)` accept. -/
private noncomputable def tmappAmpCheck (p : (TMAPPInst × ℕ) × List Bool) : Bool :=
  let I := p.1.1
  let K := p.1.2
  let a₁ := I.2.2.1
  let a₂ := I.2.2.2.1
  let q := I.2.2.2.2.1
  let l := I.2.2.2.2.2.1
  let r := I.2.2.2.2.2.2.1
  let y := p.2.take l
  let rand := p.2.drop l
  let m := 2 * K * q * q
  let τ := K * q * (a₁ + a₂)
  decide (τ < (List.range m).countP fun i => tmappEval I y ((rand.drop (i * r)).take r))

private theorem computableInPolyTime_tmappAmpCheck :
    ComputableInPolyTime tmappAmpCheck
      (encPair (encPair encTMAPP encUnary) encBits) encBool := by
  let encDom := encPair (encPair encTMAPP encUnary) encBits
  have hK : ComputableInPolyTime (fun p : (TMAPPInst × ℕ) × List Bool => p.1.2)
      encDom encUnary := by dsimp only [encDom]; fun_prop
  have ha₁ : ComputableInPolyTime (fun p : (TMAPPInst × ℕ) × List Bool => p.1.1.2.2.1)
      encDom encUnary := by dsimp only [encDom]; unfold encTMAPP; fun_prop
  have ha₂ : ComputableInPolyTime (fun p : (TMAPPInst × ℕ) × List Bool => p.1.1.2.2.2.1)
      encDom encUnary := by dsimp only [encDom]; unfold encTMAPP; fun_prop
  have hq : ComputableInPolyTime (fun p : (TMAPPInst × ℕ) × List Bool => p.1.1.2.2.2.2.1)
      encDom encUnary := by dsimp only [encDom]; unfold encTMAPP; fun_prop
  have hl : ComputableInPolyTime (fun p : (TMAPPInst × ℕ) × List Bool => p.1.1.2.2.2.2.2.1)
      encDom encUnary := by dsimp only [encDom]; unfold encTMAPP; fun_prop
  have hr : ComputableInPolyTime (fun p : (TMAPPInst × ℕ) × List Bool => p.1.1.2.2.2.2.2.2.1)
      encDom encUnary := by dsimp only [encDom]; unfold encTMAPP; fun_prop
  have hy : ComputableInPolyTime
      (fun p : (TMAPPInst × ℕ) × List Bool => p.2.take p.1.1.2.2.2.2.2.1) encDom encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.snd (encPair encTMAPP encUnary) encBits) hl
  have hrand : ComputableInPolyTime
      (fun p : (TMAPPInst × ℕ) × List Bool => p.2.drop p.1.1.2.2.2.2.2.1) encDom encBits :=
    ComputableInPolyTime.bitsDropWithInput
      (ComputableInPolyTime.snd (encPair encTMAPP encUnary) encBits) hl
  have hm : ComputableInPolyTime
      (fun p : (TMAPPInst × ℕ) × List Bool =>
        2 * p.1.2 * p.1.1.2.2.2.2.1 * p.1.1.2.2.2.2.1) encDom encUnary :=
    (((ComputableInPolyTime.const 2).unary_mul' hK).unary_mul' hq).unary_mul' hq
  have hτ : ComputableInPolyTime
      (fun p : (TMAPPInst × ℕ) × List Bool =>
        p.1.2 * p.1.1.2.2.2.2.1 * (p.1.1.2.2.1 + p.1.1.2.2.2.1)) encDom encUnary :=
    (hK.unary_mul' hq).unary_mul' (ha₁.unary_add' ha₂)
  have hrange : ComputableInPolyTime
      (fun p : (TMAPPInst × ℕ) × List Bool =>
        List.range (2 * p.1.2 * p.1.1.2.2.2.2.1 * p.1.1.2.2.2.2.1))
      encDom (encList encUnary) :=
    ComputableInPolyTime.range.comp' hm
  have hstep : ComputableInPolyTime
      (fun z : ((TMAPPInst × ℕ) × List Bool) × ℕ =>
        tmappEval z.1.1.1 (z.1.2.take z.1.1.1.2.2.2.2.2.1)
          (((z.1.2.drop z.1.1.1.2.2.2.2.2.1).drop (z.2 * z.1.1.1.2.2.2.2.2.2.1)).take
            z.1.1.1.2.2.2.2.2.2.1))
      (encPair encDom encUnary) encBool := by
    have hI : ComputableInPolyTime (fun z : ((TMAPPInst × ℕ) × List Bool) × ℕ => z.1.1.1)
        (encPair encDom encUnary) encTMAPP :=
      (ComputableInPolyTime.fst encTMAPP encUnary).comp'
        ((ComputableInPolyTime.fst (encPair encTMAPP encUnary) encBits).comp'
          (ComputableInPolyTime.fst encDom encUnary))
    have hy' := hy.comp' (ComputableInPolyTime.fst encDom encUnary)
    have hrand' := hrand.comp' (ComputableInPolyTime.fst encDom encUnary)
    have hr' := hr.comp' (ComputableInPolyTime.fst encDom encUnary)
    have hidx : ComputableInPolyTime
        (fun z : ((TMAPPInst × ℕ) × List Bool) × ℕ => z.2 * z.1.1.1.2.2.2.2.2.2.1)
        (encPair encDom encUnary) encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.snd encDom encUnary) hr'
    have hslice := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hrand' hidx) hr'
    exact computableInPolyTime_tmappEval.comp' (hI.prod (hy'.prod hslice))
  have hcnt := ComputableInPolyTime.countPWithInput
    (test := fun (p : (TMAPPInst × ℕ) × List Bool) (i : ℕ) =>
      tmappEval p.1.1 (p.2.take p.1.1.2.2.2.2.2.1)
        (((p.2.drop p.1.1.2.2.2.2.2.1).drop (i * p.1.1.2.2.2.2.2.2.1)).take
          p.1.1.2.2.2.2.2.2.1))
    hrange hstep
  exact computableInPolyTime_unary_lt' hτ hcnt

/-- **Lemma `le:transforming_to_lightweight_gap` (sharp `l ≥ 4` form, `unique_qma.tex:755-799`)**:
there exists a polynomial-time transformation mapping every `TMAPP` instance `I` with witness
length `l ≥ 4` to `l - 2` instances `I₁, …, I_{l-2}` such that if `I ∈ TMAPP.yes` then some `I_j`
is a lightweight-gap `TMAPP.yes` instance, and if `I ∈ TMAPP.no` then every `I_j ∈ TMAPP.no`. -/
theorem transform_to_lightweight_gap_of_four_le :
    ∃ T : TMAPPInst → List TMAPPInst,
      ComputableInPolyTime T encTMAPP (encList encTMAPP) ∧
      (∀ I, 4 ≤ I.2.2.2.2.2.1 → (T I).length = I.2.2.2.2.2.1 - 2) ∧
      (∀ I ∈ TMAPP.yes, 4 ≤ I.2.2.2.2.2.1 →
        ∃ J ∈ T I, J ∈ TMAPP.yes ∧
          IsLightweightGap (fun y : Fin J.2.2.2.2.2.1 → Bool => tmappProb J (List.ofFn y))
            ((J.2.2.1 : ℝ) / (J.2.2.2.2.1 : ℝ)) ((J.2.2.2.1 : ℝ) / (J.2.2.2.2.1 : ℝ))) ∧
      (∀ I ∈ TMAPP.no, ∀ J ∈ T I, J ∈ TMAPP.no) := by
  obtain ⟨dAmp, c, d, hsimAmp⟩ := polyTime_exists_desc_bool computableInPolyTime_tmappAmpCheck
  let encParam := encPair encTMAPP encUnary
  let mkSub (I : TMAPPInst) (j : ℕ) : TMAPPInst :=
    let l := I.2.2.2.2.2.1
    let q := I.2.2.2.2.1
    let r := I.2.2.2.2.2.2.1
    let x' := encParam (I, l)
    let r' := 2 * l * q * q * r
    (dAmp, x', j + 1, j + 2, l, l, r', c * (2 * x'.length + 1 + (l + r') + 1) ^ d)
  let T : TMAPPInst → List TMAPPInst := fun I =>
    (List.range (I.2.2.2.2.2.1 - 2)).map (mkSub I)
  have hT : ComputableInPolyTime T encTMAPP (encList encTMAPP) := by
    have hrange : ComputableInPolyTime (fun I : TMAPPInst => List.range (I.2.2.2.2.2.1 - 2))
        encTMAPP (encList encUnary) := by
      have hl : ComputableInPolyTime (fun I : TMAPPInst => I.2.2.2.2.2.1) encTMAPP encUnary := by
        unfold encTMAPP; fun_prop
      have hsub := ComputableInPolyTime.unary_sub' hl (ComputableInPolyTime.const 2)
      exact ComputableInPolyTime.range.comp' hsub
    have hmk : ComputableInPolyTime (fun p : TMAPPInst × ℕ => mkSub p.1 p.2)
        (encPair encTMAPP encUnary) encTMAPP := by
      have hl : ComputableInPolyTime (fun p : TMAPPInst × ℕ => p.1.2.2.2.2.2.1)
          (encPair encTMAPP encUnary) encUnary := by unfold encTMAPP; fun_prop
      have hq : ComputableInPolyTime (fun p : TMAPPInst × ℕ => p.1.2.2.2.2.1)
          (encPair encTMAPP encUnary) encUnary := by unfold encTMAPP; fun_prop
      have hr : ComputableInPolyTime (fun p : TMAPPInst × ℕ => p.1.2.2.2.2.2.2.1)
          (encPair encTMAPP encUnary) encUnary := by unfold encTMAPP; fun_prop
      have hj : ComputableInPolyTime (fun p : TMAPPInst × ℕ => p.2)
          (encPair encTMAPP encUnary) encUnary := ComputableInPolyTime.snd encTMAPP encUnary
      have hx' : ComputableInPolyTime (fun p : TMAPPInst × ℕ => encParam (p.1, p.1.2.2.2.2.2.1))
          (encPair encTMAPP encUnary) encBits := by
        have harg : ComputableInPolyTime (fun p : TMAPPInst × ℕ => (p.1, p.1.2.2.2.2.2.1))
            (encPair encTMAPP encUnary) encParam :=
          (ComputableInPolyTime.fst encTMAPP encUnary).prod hl
        exact harg.encoding_comp
      have hxlen : ComputableInPolyTime
          (fun p : TMAPPInst × ℕ => (encParam (p.1, p.1.2.2.2.2.2.1)).length)
          (encPair encTMAPP encUnary) encUnary :=
        (ComputableInPolyTime.encoding_length encBits).comp' hx'
      have hdConst : ComputableInPolyTime (fun _ : TMAPPInst × ℕ => dAmp)
          (encPair encTMAPP encUnary) eDesc := ComputableInPolyTime.const dAmp
      have hj1 : ComputableInPolyTime (fun p : TMAPPInst × ℕ => p.2 + 1)
          (encPair encTMAPP encUnary) encUnary :=
        hj.unary_add' (.const 1)
      have hj2 : ComputableInPolyTime (fun p : TMAPPInst × ℕ => p.2 + 2)
          (encPair encTMAPP encUnary) encUnary :=
        hj.unary_add' (.const 2)
      have hr' : ComputableInPolyTime
          (fun p : TMAPPInst × ℕ =>
            2 * p.1.2.2.2.2.2.1 * p.1.2.2.2.2.1 * p.1.2.2.2.2.1 * p.1.2.2.2.2.2.2.1)
          (encPair encTMAPP encUnary) encUnary :=
        ((((ComputableInPolyTime.const 2).unary_mul' hl).unary_mul' hq).unary_mul' hq).unary_mul' hr
      have ht : ComputableInPolyTime
          (fun p : TMAPPInst × ℕ =>
            c * (2 * (encParam (p.1, p.1.2.2.2.2.2.1)).length + 1 +
              (p.1.2.2.2.2.2.1 +
                2 * p.1.2.2.2.2.2.1 * p.1.2.2.2.2.1 * p.1.2.2.2.2.1 * p.1.2.2.2.2.2.2.1) + 1) ^ d)
          (encPair encTMAPP encUnary) encUnary :=
        ComputableInPolyTime.unary_mul' (.const c)
          ((ComputableInPolyTime.unary_pow d).comp'
            ((((ComputableInPolyTime.unary_mul' (.const 2) hxlen).unary_add' (.const 1)).unary_add'
              (hl.unary_add' hr')).unary_add' (.const 1)))
      conv => arg 3; unfold encTMAPP
      exact hdConst.prod (hx'.prod (hj1.prod (hj2.prod (hl.prod (hl.prod (hr'.prod ht))))))
    exact ComputableInPolyTime.mapWithInput hrange hmk
  have hprob (I : TMAPPInst) (j : ℕ) (y : Fin I.2.2.2.2.2.1 → Bool) :
      tmappProb (mkSub I j) (List.ofFn y) =
        binomTail (2 * I.2.2.2.2.2.1 * I.2.2.2.2.1 ^ 2)
          (I.2.2.2.2.2.1 * I.2.2.2.2.1 * (I.2.2.1 + I.2.2.2.1))
          (tmappProb I (List.ofFn y)) := by
    let l := I.2.2.2.2.2.1
    let q := I.2.2.2.2.1
    let r := I.2.2.2.2.2.2.1
    let m := 2 * l * q ^ 2
    have hm_eq : 2 * l * q * q = m := by dsimp only [m]; ring
    have hr'_eq : (mkSub I j).2.2.2.2.2.2.1 = m * r := by dsimp only [mkSub, m]; ring
    unfold tmappProb
    have heval (rand : Fin (mkSub I j).2.2.2.2.2.2.1 → Bool) :
        tmappEval (mkSub I j) (List.ofFn y) (List.ofFn rand) =
          decide (l * q * (I.2.2.1 + I.2.2.2.1) <
            (List.range m).countP fun i =>
              tmappEval I (List.ofFn y) (((List.ofFn rand).drop (i * r)).take r)) := by
      have hlen : (encPair encParam encBits ((I, l), List.ofFn y ++ List.ofFn rand)).length =
          2 * (encParam (I, l)).length + 1 + (l + (mkSub I j).2.2.2.2.2.2.1) := by
        simp [l]
      have henc_eq : encPair encBits encBits ((mkSub I j).2.1, List.ofFn y ++ List.ofFn rand) =
          encPair encParam encBits ((I, l), List.ofFn y ++ List.ofFn rand) := rfl
      conv_lhs => unfold tmappEval
      rw [henc_eq]
      have hs := hsimAmp ((I, l), List.ofFn y ++ List.ofFn rand)
      have hstep : decide (universal (dAmp,
          (encPair encParam encBits ((I, l), List.ofFn y ++ List.ofFn rand)).map eBit,
          (mkSub I j).2.2.2.2.2.2.2) = ([eBit true], true)) =
          tmappAmpCheck ((I, l), List.ofFn y ++ List.ofFn rand) := by
        simpa only [mkSub, hlen, encParam] using hs
      rw [hstep]
      unfold tmappAmpCheck
      have htake_y : (List.ofFn y ++ List.ofFn rand).take I.2.2.2.2.2.1 = List.ofFn y := by
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have hdrop_y : (List.ofFn y ++ List.ofFn rand).drop I.2.2.2.2.2.1 = List.ofFn rand := by
        rw [List.drop_append_of_le_length (by simp)]; simp
      simp only [htake_y, hdrop_y, l, q, r, m, sq, mul_assoc]
    simp_rw [heval, decide_eq_true_eq]
    have hcast :
        ((Finset.univ.filter fun rand : Fin (mkSub I j).2.2.2.2.2.2.1 → Bool =>
          l * q * (I.2.2.1 + I.2.2.2.1) <
            (List.range m).countP fun i =>
              tmappEval I (List.ofFn y) (((List.ofFn rand).drop (i * r)).take r)).card : ℝ) /
          (2 : ℝ) ^ (mkSub I j).2.2.2.2.2.2.1 =
        ((Finset.univ.filter fun rand : Fin (m * r) → Bool =>
          l * q * (I.2.2.1 + I.2.2.2.1) <
            (List.range m).countP fun i =>
              tmappEval I (List.ofFn y) (((List.ofFn rand).drop (i * r)).take r)).card : ℝ) /
          (2 : ℝ) ^ (m * r) := by
      congr 1
      · congr 1
        refine Finset.card_equiv (Equiv.arrowCongr (finCongr hr'_eq) (Equiv.refl Bool)) fun R => ?_
        have hof : List.ofFn (Equiv.arrowCongr (finCongr hr'_eq) (Equiv.refl Bool) R) =
            List.ofFn R := List.ext_getElem (by simp [hr'_eq]) fun i _ _ => by simp
        simp [hof]
      · rw [hr'_eq]
    rw [hcast]
    exact acceptProb_repeatThreshold (fun rand => tmappEval I (List.ofFn y) rand) r m
      (l * q * (I.2.2.1 + I.2.2.2.1))
  refine ⟨T, hT, fun I _ => by simp [T], fun I hI hl4 => ?_, fun I hI J hJ => ?_⟩
  · obtain ⟨ha, hqle, y₀, hy₀⟩ := hI
    have hqpos : 0 < I.2.2.2.2.1 := by omega
    have hlpos : 0 < I.2.2.2.2.2.1 := by omega
    let fAmp : (Fin I.2.2.2.2.2.1 → Bool) → ℝ := fun y =>
      binomTail (2 * I.2.2.2.2.2.1 * I.2.2.2.2.1 ^ 2)
        (I.2.2.2.2.2.1 * I.2.2.2.2.1 * (I.2.2.1 + I.2.2.2.1))
        (tmappProb I (List.ofFn y))
    have hne : (witnessYes fAmp (1 - (I.2.2.2.2.2.1 : ℝ)⁻¹)).Nonempty := by
      refine ⟨y₀, mem_witnessYes_iff.mpr ?_⟩
      have hamp := one_sub_le_binomTail_of_div_le (K := I.2.2.2.2.2.1) hlpos ha hqpos
        (tmappProb_nonneg I _) (tmappProb_le_one I _) hy₀
      have hhalf : (2 * (I.2.2.2.2.2.1 : ℝ))⁻¹ ≤ (I.2.2.2.2.2.1 : ℝ)⁻¹ := by
        have hlR : (0 : ℝ) < I.2.2.2.2.2.1 := Nat.cast_pos.mpr hlpos
        exact inv_anti₀ hlR (by linarith)
      linarith
    obtain ⟨j, hj⟩ := exists_lightweight_gap_of_four_le hl4 fAmp hne
    refine ⟨mkSub I j.val, List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩, ?_, ?_⟩
    · refine ⟨by dsimp only [mkSub]; omega, by dsimp only [mkSub]; omega, ?_⟩
      obtain ⟨y, hy⟩ := hj.1
      rw [mem_witnessYes_iff] at hy
      refine ⟨y, ?_⟩
      simpa only [mkSub, hprob, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hy
    · have hfun : (fun y : Fin (mkSub I j.val).2.2.2.2.2.1 → Bool =>
          tmappProb (mkSub I j.val) (List.ofFn y)) = fAmp := funext fun y => hprob I j.val y
      simpa only [mkSub, hfun, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hj
  · obtain ⟨ha, hqle, hno⟩ := hI
    have hqpos : 0 < I.2.2.2.2.1 := by omega
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hJ
    rw [List.mem_range] at hj
    have hlpos : 0 < I.2.2.2.2.2.1 := by omega
    refine ⟨by dsimp only [mkSub]; omega, by dsimp only [mkSub]; omega, fun y => ?_⟩
    rw [hprob]
    have hamp := binomTail_le_of_le_div (K := I.2.2.2.2.2.1) hlpos ha hqpos
      (tmappProb_nonneg I _) (tmappProb_le_one I _) (hno y)
    have hle : (2 * (I.2.2.2.2.2.1 : ℝ))⁻¹ ≤ (((j + 1 : ℕ) : ℝ)) / (I.2.2.2.2.2.1 : ℝ) := by
      have hj1 : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
      rw [mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact hamp.trans hle

/-- Combined amplification + affine-hash-restriction predicate used in `TMAPP ≤_R UMAPP`. -/
private noncomputable def tmappAmpHashCheck
    (p : (TMAPPInst × ℕ × List Bool) × List Bool) : Bool :=
  let I := p.1.1
  let k := p.1.2.1
  let seedBits := p.1.2.2
  let l := I.2.2.2.2.2.1
  hashZeroBits l k seedBits (p.2.take l) && tmappAmpCheck ((I, l + 3), p.2)

private theorem computableInPolyTime_tmappAmpHashCheck :
    ComputableInPolyTime tmappAmpHashCheck
      (encPair (encPair encTMAPP (encPair encUnary encBits)) encBits) encBool := by
  let encDom := encPair (encPair encTMAPP (encPair encUnary encBits)) encBits
  have hl : ComputableInPolyTime
      (fun p : (TMAPPInst × ℕ × List Bool) × List Bool => p.1.1.2.2.2.2.2.1)
      encDom encUnary := by dsimp only [encDom]; unfold encTMAPP; fun_prop
  have hk : ComputableInPolyTime
      (fun p : (TMAPPInst × ℕ × List Bool) × List Bool => p.1.2.1)
      encDom encUnary := by dsimp only [encDom]; fun_prop
  have hseed : ComputableInPolyTime
      (fun p : (TMAPPInst × ℕ × List Bool) × List Bool => p.1.2.2)
      encDom encBits := by dsimp only [encDom]; fun_prop
  have hy : ComputableInPolyTime
      (fun p : (TMAPPInst × ℕ × List Bool) × List Bool => p.2.take p.1.1.2.2.2.2.2.1)
      encDom encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.snd (encPair encTMAPP (encPair encUnary encBits)) encBits) hl
  have hhash : ComputableInPolyTime
      (fun p : (TMAPPInst × ℕ × List Bool) × List Bool =>
        hashZeroBits p.1.1.2.2.2.2.2.1 p.1.2.1 p.1.2.2 (p.2.take p.1.1.2.2.2.2.2.1))
      encDom encBool :=
    computableInPolyTime_hashZeroBits.comp' ((hl.prod hk).prod (hseed.prod hy))
  have hamp : ComputableInPolyTime
      (fun p : (TMAPPInst × ℕ × List Bool) × List Bool =>
        tmappAmpCheck ((p.1.1, p.1.1.2.2.2.2.2.1 + 3), p.2))
      encDom encBool := by
    have hI : ComputableInPolyTime
        (fun p : (TMAPPInst × ℕ × List Bool) × List Bool => p.1.1) encDom encTMAPP :=
      (ComputableInPolyTime.fst encTMAPP (encPair encUnary encBits)).comp'
        (ComputableInPolyTime.fst (encPair encTMAPP (encPair encUnary encBits)) encBits)
    have hK : ComputableInPolyTime
        (fun p : (TMAPPInst × ℕ × List Bool) × List Bool => p.1.1.2.2.2.2.2.1 + 3)
        encDom encUnary :=
      ComputableInPolyTime.unary_add' hl (ComputableInPolyTime.const 3)
    have hw : ComputableInPolyTime
        (fun p : (TMAPPInst × ℕ × List Bool) × List Bool => p.2) encDom encBits :=
      ComputableInPolyTime.snd (encPair encTMAPP (encPair encUnary encBits)) encBits
    exact computableInPolyTime_tmappAmpCheck.comp' ((hI.prod hK).prod hw)
  exact ComputableInPolyTime.bool_and' hhash hamp

/-- **`TMAPP ≤_R UMAPP`** (`unique_qma.tex:822-852`, Algorithm `alg:tmapp`): one-sided randomized
polynomial-time reduction from `TMAPP` to `UMAPP` via Chebyshev amplification, uniform `(l + 1)`
lightweight-gap threshold selection, and pairwise-independent affine hashing. -/
theorem TMAPP_polyRPReducible_UMAPP : PolyRPReducible encTMAPP encTMAPP TMAPP UMAPP := by
  obtain ⟨dChk, c, d, hsimChk⟩ := polyTime_exists_desc_bool computableInPolyTime_tmappAmpHashCheck
  let encParam := encPair encTMAPP (encPair encUnary encBits)
  let mkInst (I : TMAPPInst) (j k : ℕ) (seedBits : List Bool) : TMAPPInst :=
    let l := I.2.2.2.2.2.1
    let q := I.2.2.2.2.1
    let r := I.2.2.2.2.2.2.1
    let x' := encParam (I, k, seedBits)
    let r' := 2 * (l + 3) * q * q * r
    (dChk, x', j + 1, j + 2, l + 3, l, r', c * (2 * x'.length + 1 + (l + r') + 1) ^ d)
  have hmk_poly : ComputableInPolyTime
      (fun p : ((TMAPPInst × ℕ) × ℕ) × List Bool => mkInst p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encTMAPP encUnary) encUnary) encBits) encTMAPP := by
    let encDom := encPair (encPair (encPair encTMAPP encUnary) encUnary) encBits
    have hI : ComputableInPolyTime
        (fun p : ((TMAPPInst × ℕ) × ℕ) × List Bool => p.1.1.1) encDom encTMAPP :=
      (ComputableInPolyTime.fst encTMAPP encUnary).comp'
        ((ComputableInPolyTime.fst (encPair encTMAPP encUnary) encUnary).comp'
          (ComputableInPolyTime.fst (encPair (encPair encTMAPP encUnary) encUnary) encBits))
    have hj : ComputableInPolyTime
        (fun p : ((TMAPPInst × ℕ) × ℕ) × List Bool => p.1.1.2) encDom encUnary := by
      dsimp only [encDom]; fun_prop
    have hk : ComputableInPolyTime
        (fun p : ((TMAPPInst × ℕ) × ℕ) × List Bool => p.1.2) encDom encUnary := by
      dsimp only [encDom]; fun_prop
    have hseed : ComputableInPolyTime
        (fun p : ((TMAPPInst × ℕ) × ℕ) × List Bool => p.2) encDom encBits := by
      dsimp only [encDom]; fun_prop
    have hl : ComputableInPolyTime
        (fun p : ((TMAPPInst × ℕ) × ℕ) × List Bool => p.1.1.1.2.2.2.2.2.1) encDom encUnary := by
      dsimp only [encDom]; unfold encTMAPP; fun_prop
    have hq : ComputableInPolyTime
        (fun p : ((TMAPPInst × ℕ) × ℕ) × List Bool => p.1.1.1.2.2.2.2.1) encDom encUnary := by
      dsimp only [encDom]; unfold encTMAPP; fun_prop
    have hr : ComputableInPolyTime
        (fun p : ((TMAPPInst × ℕ) × ℕ) × List Bool => p.1.1.1.2.2.2.2.2.2.1) encDom encUnary := by
      dsimp only [encDom]; unfold encTMAPP; fun_prop
    have hx' : ComputableInPolyTime
        (fun p : ((TMAPPInst × ℕ) × ℕ) × List Bool => encParam (p.1.1.1, p.1.2, p.2))
        encDom encBits :=
      (hI.prod (hk.prod hseed)).encoding_comp
    have hxlen : ComputableInPolyTime
        (fun p : ((TMAPPInst × ℕ) × ℕ) × List Bool => (encParam (p.1.1.1, p.1.2, p.2)).length)
        encDom encUnary :=
      (ComputableInPolyTime.encoding_length encBits).comp' hx'
    have hdConst : ComputableInPolyTime
        (fun _ : ((TMAPPInst × ℕ) × ℕ) × List Bool => dChk) encDom eDesc :=
      ComputableInPolyTime.const dChk
    have hj1 : ComputableInPolyTime
        (fun p : ((TMAPPInst × ℕ) × ℕ) × List Bool => p.1.1.2 + 1) encDom encUnary :=
      hj.unary_add' (.const 1)
    have hj2 : ComputableInPolyTime
        (fun p : ((TMAPPInst × ℕ) × ℕ) × List Bool => p.1.1.2 + 2) encDom encUnary :=
      hj.unary_add' (.const 2)
    have hl3 : ComputableInPolyTime
        (fun p : ((TMAPPInst × ℕ) × ℕ) × List Bool => p.1.1.1.2.2.2.2.2.1 + 3) encDom encUnary :=
      hl.unary_add' (.const 3)
    have hr' : ComputableInPolyTime
        (fun p : ((TMAPPInst × ℕ) × ℕ) × List Bool =>
          2 * (p.1.1.1.2.2.2.2.2.1 + 3) * p.1.1.1.2.2.2.2.1 * p.1.1.1.2.2.2.2.1 *
            p.1.1.1.2.2.2.2.2.2.1) encDom encUnary :=
      ((((ComputableInPolyTime.const 2).unary_mul' hl3).unary_mul' hq).unary_mul' hq).unary_mul' hr
    have ht : ComputableInPolyTime
        (fun p : ((TMAPPInst × ℕ) × ℕ) × List Bool =>
          c * (2 * (encParam (p.1.1.1, p.1.2, p.2)).length + 1 +
            (p.1.1.1.2.2.2.2.2.1 +
              2 * (p.1.1.1.2.2.2.2.2.1 + 3) * p.1.1.1.2.2.2.2.1 * p.1.1.1.2.2.2.2.1 *
                p.1.1.1.2.2.2.2.2.2.1) + 1) ^ d) encDom encUnary :=
      ComputableInPolyTime.unary_mul' (.const c)
        ((ComputableInPolyTime.unary_pow d).comp'
          ((((ComputableInPolyTime.unary_mul' (.const 2) hxlen).unary_add' (.const 1)).unary_add'
            (hl.unary_add' hr')).unary_add' (.const 1)))
    conv => arg 3; unfold encTMAPP
    exact hdConst.prod (hx'.prod (hj1.prod (hj2.prod (hl3.prod (hl.prod (hr'.prod ht))))))
  have hprob (I : TMAPPInst) (j k : ℕ) (seedBits : List Bool) (y : Fin I.2.2.2.2.2.1 → Bool) :
      tmappProb (mkInst I j k seedBits) (List.ofFn y) =
        if LinearHash.affineHash (seedOfBits I.2.2.2.2.2.1 k seedBits) y = 0 then
          binomTail (2 * (I.2.2.2.2.2.1 + 3) * I.2.2.2.2.1 ^ 2)
            ((I.2.2.2.2.2.1 + 3) * I.2.2.2.2.1 * (I.2.2.1 + I.2.2.2.1))
            (tmappProb I (List.ofFn y))
        else 0 := by
    let l := I.2.2.2.2.2.1
    let q := I.2.2.2.2.1
    let r := I.2.2.2.2.2.2.1
    let m := 2 * (l + 3) * q ^ 2
    have hm_eq : 2 * (l + 3) * q * q = m := by dsimp only [m]; ring
    have hr'_eq : (mkInst I j k seedBits).2.2.2.2.2.2.1 = m * r := by
      dsimp only [mkInst, m]; ring
    have heval (rand : Fin (mkInst I j k seedBits).2.2.2.2.2.2.1 → Bool) :
        tmappEval (mkInst I j k seedBits) (List.ofFn y) (List.ofFn rand) =
          (decide (LinearHash.affineHash (seedOfBits l k seedBits) y = 0) &&
            decide ((l + 3) * q * (I.2.2.1 + I.2.2.2.1) <
              (List.range m).countP fun i =>
                tmappEval I (List.ofFn y) (((List.ofFn rand).drop (i * r)).take r))) := by
      have hlen :
          (encPair encParam encBits ((I, k, seedBits), List.ofFn y ++ List.ofFn rand)).length =
          2 * (encParam (I, k, seedBits)).length + 1 +
            (l + (mkInst I j k seedBits).2.2.2.2.2.2.1) := by
        simp [l]
      have henc_eq :
          encPair encBits encBits ((mkInst I j k seedBits).2.1, List.ofFn y ++ List.ofFn rand) =
          encPair encParam encBits ((I, k, seedBits), List.ofFn y ++ List.ofFn rand) := rfl
      conv_lhs => unfold tmappEval
      rw [henc_eq]
      have hs := hsimChk ((I, k, seedBits), List.ofFn y ++ List.ofFn rand)
      have hstep : decide (universal (dChk,
          (encPair encParam encBits ((I, k, seedBits), List.ofFn y ++ List.ofFn rand)).map eBit,
          (mkInst I j k seedBits).2.2.2.2.2.2.2) = ([eBit true], true)) =
          tmappAmpHashCheck ((I, k, seedBits), List.ofFn y ++ List.ofFn rand) := by
        simpa only [mkInst, hlen, encParam] using hs
      rw [hstep]
      unfold tmappAmpHashCheck tmappAmpCheck
      have htake_y : (List.ofFn y ++ List.ofFn rand).take I.2.2.2.2.2.1 = List.ofFn y := by
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have hdrop_y : (List.ofFn y ++ List.ofFn rand).drop I.2.2.2.2.2.1 = List.ofFn rand := by
        rw [List.drop_append_of_le_length (by simp)]; simp
      simp only [htake_y, hdrop_y, hashZeroBits_ofFn_eq_decide, l, q, r, m, sq, mul_assoc]
    by_cases hzero : LinearHash.affineHash (seedOfBits l k seedBits) y = 0
    · rw [ite_eq_left hzero]
      unfold tmappProb
      simp_rw [heval, decide_eq_true hzero, Bool.true_and, decide_eq_true_eq]
      have hcast :
          ((Finset.univ.filter fun rand : Fin (mkInst I j k seedBits).2.2.2.2.2.2.1 → Bool =>
            (l + 3) * q * (I.2.2.1 + I.2.2.2.1) <
              (List.range m).countP fun i =>
                tmappEval I (List.ofFn y) (((List.ofFn rand).drop (i * r)).take r)).card : ℝ) /
            (2 : ℝ) ^ (mkInst I j k seedBits).2.2.2.2.2.2.1 =
          ((Finset.univ.filter fun rand : Fin (m * r) → Bool =>
            (l + 3) * q * (I.2.2.1 + I.2.2.2.1) <
              (List.range m).countP fun i =>
                tmappEval I (List.ofFn y) (((List.ofFn rand).drop (i * r)).take r)).card : ℝ) /
            (2 : ℝ) ^ (m * r) := by
        congr 1
        · congr 1
          refine Finset.card_equiv (Equiv.arrowCongr (finCongr hr'_eq) (Equiv.refl Bool))
            fun R => ?_
          have hof : List.ofFn (Equiv.arrowCongr (finCongr hr'_eq) (Equiv.refl Bool) R) =
              List.ofFn R := List.ext_getElem (by simp [hr'_eq]) fun i _ _ => by simp
          simp [hof]
        · rw [hr'_eq]
      rw [hcast]
      exact acceptProb_repeatThreshold (fun rand => tmappEval I (List.ofFn y) rand) r m
        ((l + 3) * q * (I.2.2.1 + I.2.2.2.1))
    · rw [ite_eq_right hzero]
      unfold tmappProb
      simp [heval, hzero]
  let R : TMAPPInst → ProbComp TMAPPInst := fun I => do
    let j ← ProbComp.sampleBoundedIndex I.2.2.2.2.2.1
    let k ← ProbComp.sampleDyadicIndex (I.2.2.2.2.2.1 + 2)
    let seedBits ← BitString.sampleList (k * I.2.2.2.2.2.1 + k)
    return mkInst I j k seedBits
  have hR : IsPPTOn encTMAPP encTMAPP R := by
    have hj : IsPPTOn encTMAPP encUnary
        (fun I : TMAPPInst => ProbComp.sampleBoundedIndex I.2.2.2.2.2.1) :=
      isPPTOn_sampleBoundedIndex (by unfold encTMAPP; fun_prop)
    have hk : IsPPTOn (encPair encTMAPP encUnary) encUnary
        (fun p : TMAPPInst × ℕ => ProbComp.sampleDyadicIndex (p.1.2.2.2.2.2.1 + 2)) :=
      isPPTOn_sampleDyadicIndex (by unfold encTMAPP; fun_prop)
    have hstep : IsPPTOn (encPair (encPair encTMAPP encUnary) encUnary) encTMAPP
        (fun p : (TMAPPInst × ℕ) × ℕ =>
          (fun w => mkInst p.1.1 p.1.2 p.2 w) <$>
            BitString.sampleList (p.2 * p.1.1.2.2.2.2.2.1 + p.2)) :=
      IsPPTOn.of_seeded (by unfold encTMAPP; fun_prop) hmk_poly
    have hinner : IsPPTOn (encPair encTMAPP encUnary) encTMAPP
        (fun p : TMAPPInst × ℕ => do
          let k ← ProbComp.sampleDyadicIndex (p.1.2.2.2.2.2.1 + 2)
          let seedBits ← BitString.sampleList (k * p.1.2.2.2.2.2.1 + k)
          return mkInst p.1 p.2 k seedBits) := by
      simpa only [bind_pure_comp] using hk.bind_with hstep
    simpa only [R] using hj.bind_with hinner
  -- Success probability polynomial: `96 * (n + 3) ^ 2`.
  let poly : Polynomial ℕ := Polynomial.C 96 * (Polynomial.X + Polynomial.C 3) ^ 2
  refine polyRPReducible_iff.mpr ⟨poly, R, fun n => ?_, hR, ?_, ?_⟩
  · simp [poly]
  · intro I hIno J hJ
    obtain ⟨ha, hqle, hno⟩ := hIno
    have hqpos : 0 < I.2.2.2.2.1 := by omega
    simp only [R] at hJ
    supp_cases hJ with ⟨j, hj_supp, hJ⟩
    obtain ⟨k, _, seedBits, _, rfl⟩ := hJ
    have hj_le : j ≤ I.2.2.2.2.2.1 := by
      rw [ProbComp.eval_sampleBoundedIndex] at hj_supp
      simp only [PMF.mem_support_map_iff] at hj_supp
      obtain ⟨idx, _, rfl⟩ := hj_supp
      exact min_le_left _ _
    refine ⟨by dsimp only [mkInst]; omega, by dsimp only [mkInst]; omega, fun y => ?_⟩
    rw [hprob]
    split_ifs
    · have hamp := binomTail_le_of_le_div (K := I.2.2.2.2.2.1 + 3) (by omega) ha hqpos
        (tmappProb_nonneg I _) (tmappProb_le_one I _) (hno y)
      have hle : (2 * ((I.2.2.2.2.2.1 + 3 : ℕ) : ℝ))⁻¹ ≤
          ((j + 1 : ℕ) : ℝ) / ((I.2.2.2.2.2.1 + 3 : ℕ) : ℝ) := by
        have hj1 : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
        rw [mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact hamp.trans hle
    · positivity
  · intro I hIyes
    obtain ⟨ha, hqle, y₀, hy₀⟩ := hIyes
    have hqpos : 0 < I.2.2.2.2.1 := by omega
    let l := I.2.2.2.2.2.1
    let fAmp : BitString l → ℝ := fun y =>
      binomTail (2 * (l + 3) * I.2.2.2.2.1 ^ 2)
        ((l + 3) * I.2.2.2.2.1 * (I.2.2.1 + I.2.2.2.1))
        (tmappProb I (List.ofFn y))
    have hne : (witnessYes fAmp (1 - ((l + 3 : ℕ) : ℝ)⁻¹)).Nonempty := by
      refine ⟨y₀, mem_witnessYes_iff.mpr ?_⟩
      have hamp := one_sub_le_binomTail_of_div_le (K := l + 3) (by omega) ha hqpos
        (tmappProb_nonneg I _) (tmappProb_le_one I _) hy₀
      have hhalf : (2 * ((l + 3 : ℕ) : ℝ))⁻¹ ≤ ((l + 3 : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
      linarith
    obtain ⟨j₀, hj₀⟩ := exists_lightweight_gap_uniform l fAmp hne
    let p₁ : ℝ := ((j₀.val + 1 : ℕ) : ℝ) / ((l + 3 : ℕ) : ℝ)
    let p₂ : ℝ := ((j₀.val + 2 : ℕ) : ℝ) / ((l + 3 : ℕ) : ℝ)
    have hlw : IsLightweightGap fAmp p₁ p₂ := by
      simpa only [p₁, p₂, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hj₀
    let S₁ : Finset (BitString l) := witnessYes fAmp p₂
    let S₂ : Finset (BitString l) := witnessGap fAmp p₁ p₂
    let S : Finset (BitString l) := S₁ ∪ S₂
    have hSne : S.Nonempty := hlw.1.mono Finset.subset_union_left
    let k₀ : ℕ := Nat.log 2 S.card + 2
    have hS_le : S.card ≤ 2 ^ l := by
      calc S.card ≤ Fintype.card (BitString l) := Finset.card_le_univ _
        _ = 2 ^ l := by simp [BitString]
    have hk₀_le : k₀ ≤ l + 2 := by
      have hlog : Nat.log 2 S.card ≤ l := by
        calc Nat.log 2 S.card ≤ Nat.log 2 (2 ^ l) := Nat.log_mono_right hS_le
          _ = l := Nat.log_pow (by norm_num) l
      omega
    have hk₀_lt : k₀ < dyadicSize (l + 2) := lt_of_le_of_lt hk₀_le (lt_dyadicSize (l + 2))
    have hcard_lo : 2 ^ k₀ ≤ 4 * S.card := by
      have hpow := Nat.pow_log_le_self 2 hSne.card_pos.ne'
      have h4 : 2 ^ k₀ = 4 * 2 ^ Nat.log 2 S.card := by dsimp only [k₀]; ring
      rw [h4]
      exact Nat.mul_le_mul_left 4 hpow
    have hcard_hi : 2 * S.card ≤ 2 ^ k₀ := by
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) S.card
      have h2 : 2 ^ k₀ = 2 * 2 ^ (Nat.log 2 S.card + 1) := by dsimp only [k₀]; ring
      rw [h2]
      exact Nat.mul_le_mul_left 2 hlt.le
    have hinner_seed : (1 / 24 : ℝ) ≤
        ((ProbComp.eval (do
          let seedBits ← BitString.sampleList (k₀ * l + k₀)
          return mkInst I j₀.val k₀ seedBits)).toOuterMeasure UMAPP.yes).toReal := by
      rw [bind_pure_comp, ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
      let goodSeed : ((Fin k₀ → BitString l) × BitString k₀) → Prop := fun s =>
        #{y ∈ S₁ | LinearHash.affineHash s y = 0} = 1 ∧
        #{y ∈ S₂ | LinearHash.affineHash s y = 0} = 0
      have hsub : {seedBits | goodSeed (seedOfBits l k₀ seedBits)} ⊆
          (fun seedBits => mkInst I j₀.val k₀ seedBits) ⁻¹' UMAPP.yes := by
        intro seedBits ⟨h1, h0⟩
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
        have hy_mem : y ∈ Finset.filter (fun y => LinearHash.affineHash (seedOfBits l k₀ seedBits)
            y = 0) S₁ := by rw [hy]; exact Finset.mem_singleton_self y
        rw [Finset.mem_filter] at hy_mem
        have hyS₁ : p₂ ≤ fAmp y := mem_witnessYes_iff.mp hy_mem.1
        refine ⟨by dsimp only [mkInst]; omega, by dsimp only [mkInst]; omega, y, ?_,
          fun y' hy' => ?_⟩
        · rw [hprob, ite_eq_left hy_mem.2]
          exact hyS₁
        · rw [hprob]
          split_ifs with h0'
          · by_contra hgt
            push Not at hgt
            by_cases hge : p₂ ≤ fAmp y'
            · have hy'_mem : y' ∈ Finset.filter (fun y =>
                  LinearHash.affineHash (seedOfBits l k₀ seedBits) y = 0) S₁ :=
                Finset.mem_filter.mpr ⟨mem_witnessYes_iff.mpr hge, h0'⟩
              rw [hy, Finset.mem_singleton] at hy'_mem
              exact hy' hy'_mem
            · push Not at hge
              have hy'_mem : y' ∈ Finset.filter (fun y =>
                  LinearHash.affineHash (seedOfBits l k₀ seedBits) y = 0) S₂ :=
                Finset.mem_filter.mpr ⟨mem_witnessGap_iff.mpr ⟨hgt, hge⟩, h0'⟩
              have hcard_pos : 0 < #{y ∈ S₂ | LinearHash.affineHash (seedOfBits l k₀ seedBits)
                  y = 0} := Finset.card_pos.mpr ⟨y', hy'_mem⟩
              omega
          · positivity
      have hne_top_seed :
          (ProbComp.eval (BitString.sampleList (k₀ * l + k₀))).toOuterMeasure
            ((fun seedBits => mkInst I j₀.val k₀ seedBits) ⁻¹' UMAPP.yes) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (by
          rw [PMF.toOuterMeasure_apply]
          exact (tsum_le_tsum (Set.indicator_le_self _ _)).trans_eq (PMF.tsum_coe _))
      have hmono :
          ((ProbComp.eval (BitString.sampleList (k₀ * l + k₀))).toOuterMeasure
            {seedBits | goodSeed (seedOfBits l k₀ seedBits)}).toReal ≤
          ((ProbComp.eval (BitString.sampleList (k₀ * l + k₀))).toOuterMeasure
            ((fun seedBits => mkInst I j₀.val k₀ seedBits) ⁻¹' UMAPP.yes)).toReal :=
        ENNReal.toReal_mono hne_top_seed (MeasureTheory.OuterMeasure.mono _ hsub)
      refine le_trans ?_ hmono
      rw [toOuterMeasure_sampleList_seedOfBits l k₀ goodSeed]
      have hcardY : Fintype.card (BitString k₀) = 2 ^ k₀ := by simp [BitString]
      have hdisj : Disjoint S₁ S₂ := disjoint_witnessYes_witnessGap fAmp p₁ p₂
      have hScard : S.card = S₁.card + S₂.card := Finset.card_union_of_disjoint hdisj
      exact alternative_valiant_vazirani_lightweight_gap
        (LinearHash.isPairwiseIndependentHash_affineHash k₀ l) hdisj 0 hlw.1 hlw.2
        (hScard ▸ hcardY.symm ▸ hcard_lo) (hScard ▸ hcardY.symm ▸ hcard_hi)
    have hk₀_prob : ((dyadicSize (l + 2) : ℝ))⁻¹ ≤
        ((ProbComp.eval (ProbComp.sampleDyadicIndex (l + 2))).toOuterMeasure {k₀}).toReal := by
      rw [ProbComp.eval_sampleDyadicIndex, PMF.toOuterMeasure_map_apply]
      have hpre : Fin.val ⁻¹' ({k₀} : Set ℕ) = {⟨k₀, hk₀_lt⟩} := by ext x; simp [Fin.ext_iff]
      rw [hpre, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hbind_k := PMF.toOuterMeasure_bind_ge_mul
      (ProbComp.eval (ProbComp.sampleDyadicIndex (l + 2)))
      (fun k => ProbComp.eval (do
        let seedBits ← BitString.sampleList (k * l + k)
        return mkInst I j₀.val k seedBits))
      {k₀} UMAPP.yes (s₂ := (1 / 24 : ℝ)) (by norm_num) hk₀_prob
      (fun k _ hk => by simpa [Set.mem_singleton_iff.mp hk] using hinner_seed)
    rw [← ProbComp.eval_bind] at hbind_k
    have hj₀_lt : j₀.val < dyadicSize l :=
      lt_of_le_of_lt (Nat.le_of_lt_succ j₀.isLt) (lt_dyadicSize l)
    have hj₀_prob : ((dyadicSize l : ℝ))⁻¹ ≤
        ((ProbComp.eval (ProbComp.sampleBoundedIndex l)).toOuterMeasure {j₀.val}).toReal := by
      rw [ProbComp.eval_sampleBoundedIndex, PMF.toOuterMeasure_map_apply]
      have hsub : ({⟨j₀.val, hj₀_lt⟩} : Set (Fin (dyadicSize l))) ⊆
          (fun idx : Fin (dyadicSize l) => min l idx.val) ⁻¹' {j₀.val} := by
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        simp [Nat.min_eq_right (Nat.le_of_lt_succ j₀.isLt)]
      have hne_top_j :
          (PMF.uniformOfFintype (Fin (dyadicSize l))).toOuterMeasure
            ((fun idx : Fin (dyadicSize l) => min l idx.val) ⁻¹' {j₀.val}) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (by
          rw [PMF.toOuterMeasure_apply]
          exact (tsum_le_tsum (Set.indicator_le_self _ _)).trans_eq (PMF.tsum_coe _))
      have hmono :
          ((PMF.uniformOfFintype (Fin (dyadicSize l))).toOuterMeasure {⟨j₀.val, hj₀_lt⟩}).toReal ≤
          ((PMF.uniformOfFintype (Fin (dyadicSize l))).toOuterMeasure
            ((fun idx : Fin (dyadicSize l) => min l idx.val) ⁻¹' {j₀.val})).toReal :=
        ENNReal.toReal_mono hne_top_j (MeasureTheory.OuterMeasure.mono _ hsub)
      refine le_trans ?_ hmono
      rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hbind_j := PMF.toOuterMeasure_bind_ge_mul
      (ProbComp.eval (ProbComp.sampleBoundedIndex l))
      (fun j => ProbComp.eval (do
        let k ← ProbComp.sampleDyadicIndex (l + 2)
        let seedBits ← BitString.sampleList (k * l + k)
        return mkInst I j k seedBits))
      {j₀.val} UMAPP.yes (s₂ := ((dyadicSize (l + 2) : ℝ))⁻¹ * (1 / 24)) (by positivity) hj₀_prob
      (fun j _ hj => by simpa [Set.mem_singleton_iff.mp hj] using hbind_k)
    rw [← ProbComp.eval_bind] at hbind_j
    refine le_trans ?_ hbind_j
    have hlen_le : l ≤ (encTMAPP I).length := (fields_le_length_encTMAPP I).2.1
    have hd1 : (dyadicSize l : ℝ) ≤ 2 * ((encTMAPP I).length + 3 : ℝ) := by
      have : dyadicSize l ≤ 2 * ((encTMAPP I).length + 3) := by
        have := dyadicSize_le l; omega
      exact_mod_cast this
    have hd2 : (dyadicSize (l + 2) : ℝ) ≤ 2 * ((encTMAPP I).length + 3 : ℝ) := by
      have : dyadicSize (l + 2) ≤ 2 * ((encTMAPP I).length + 3) := by
        have := dyadicSize_le (l + 2); omega
      exact_mod_cast this
    have hpos1 : (0 : ℝ) < dyadicSize l := Nat.cast_pos.mpr (dyadicSize_pos _)
    have hpos2 : (0 : ℝ) < dyadicSize (l + 2) := Nat.cast_pos.mpr (dyadicSize_pos _)
    have hpoly_eq : ((poly.eval (encTMAPP I).length : ℕ) : ℝ) =
        96 * ((encTMAPP I).length + 3 : ℝ) ^ 2 := by
      simp [poly]
    rw [hpoly_eq, inv_le_iff_one_le_mul₀ (by positivity)]
    have hprod : (dyadicSize l : ℝ) * (dyadicSize (l + 2) : ℝ) * 24 ≤
        96 * ((encTMAPP I).length + 3 : ℝ) ^ 2 := by nlinarith
    calc (1 : ℝ)
        = (dyadicSize l : ℝ)⁻¹ * ((dyadicSize (l + 2) : ℝ)⁻¹ * (1 / 24)) *
            ((dyadicSize l : ℝ) * (dyadicSize (l + 2) : ℝ) * 24) := by
          field_simp [hpos1.ne', hpos2.ne']
      _ ≤ (dyadicSize l : ℝ)⁻¹ * ((dyadicSize (l + 2) : ℝ)⁻¹ * (1 / 24)) *
            (96 * ((encTMAPP I).length + 3 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)

/-- **`PromiseMA ⊆_R PromiseUMA`**: every promise problem in `PromiseMA` reduces to
`UMAPP ∈ PromiseUMA` under a one-sided randomized polynomial-time reduction. -/
theorem PromiseMA_rpReducible_PromiseUMA :
    PromiseClassRPReducible PromiseMA PromiseUMA := by
  intro α encA X hX
  exact ⟨TMAPPInst, encTMAPP, UMAPP, UMAPP_mem_PromiseUMA,
    TMAPP_polyRPReducible_UMAPP.comp_polyTimeReducible (TMAPP_complete.2 encA X hX)⟩

/-- **`PromiseMA =_R PromiseUMA`** (`unique_qma.tex:232, 668`). -/
theorem PromiseMA_rpEquiv_PromiseUMA :
    PromiseClassRPEquiv PromiseMA PromiseUMA :=
  ⟨PromiseMA_rpReducible_PromiseUMA,
    PromiseClassRPReducible.of_subset (C₁ := PromiseUMA) (C₂ := PromiseMA)
      fun _ => PromiseUMA_subset_PromiseMA⟩

/-- **Theorem 1 (`thm:uma_subset_rp`, `unique_qma.tex:232, 668`)**: if `PromiseUMA ⊆ PromiseRP`,
then `PromiseMA ⊆ PromiseRP`. -/
theorem PromiseMA_subset_PromiseRP_of_PromiseUMA_subset_PromiseRP
    (h : ∀ {β : Type} (encB : β ↪ List Bool), PromiseUMA encB ⊆ PromiseRP encB)
    {α : Type} (encA : α ↪ List Bool) :
    PromiseMA encA ⊆ PromiseRP encA :=
  PromiseMA_rpReducible_PromiseUMA.subset_PromiseRP h encA

end MAPromise

end Papers.arxiv_0810_4840
