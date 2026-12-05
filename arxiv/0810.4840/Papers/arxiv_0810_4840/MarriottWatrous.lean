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

public import Papers.arxiv_0810_4840.MarriottWatrousBase

import CslibFrontier.Computability.Circuit.Quantum.PhaseCode.Relabel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_0810_4840.QCMABase
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Spectral Preservation for Marriott–Watrous Witness-Preserving Amplification

Proves that `marriottWatrousVerifier V m τ` preserves the complete eigenbasis of `V.acceptOp x`
while applying the monotone binomial tail `p ↦ binomTail (m |x|) (τ |x|) p` to every eigenvalue.

## Main results

- `acceptOp_marriottWatrous_apply_eigenvector`: every eigenvector `ψ` of `V.acceptOp x` with
  eigenvalue `p` is an eigenvector of `(marriottWatrousVerifier V m τ).acceptOp x` with
  eigenvalue `binomTail (m x.length) (τ x.length) p`.
- `eigenvalues_marriottWatrous`, `topEigenvalue_marriottWatrous`,
  `secondEigenvalue_marriottWatrous`.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Quantum Turing.MultiTapeTM Finset
open scoped BigOperators

section MarriottWatrousSpectral

/-- Embed a work state `φ : Qubits w` together with a record prefix `r : Fin k → Bool` (`k ≤ M`)
and fixed input `x` (and zeros elsewhere) into the `W`-qubit register of `marriottWatrousVerifier`.
-/
@[expose] noncomputable def mwEmbedWorkRec {n l w M T : ℕ} (hnl : n + l ≤ w) (x : List Bool)
    {k : ℕ} (hk : k ≤ M) (r : Fin k → Bool) (φ : Qubits w) :
    Qubits (mwTotalWidth n l w M T) :=
  let base : Fin (mwTotalWidth n l w M T) → Bool :=
    glue (blockEmb (mwRecBase n w) (by
      simp only [mwTotalWidth_eq, mwCntBase_eq, mwAgrBase_eq, mwScrBase_eq, mwRecBase_eq]; omega))
      r (inputState (mwTotalWidth n l w M T) x)
  embedState (mwWorkEmb (M := M) (T := T) hnl) base φ

/-- Explicit formula for `mwEmbedWorkRec` in terms of `embedState` and `glue`. -/
theorem mwEmbedWorkRec_eq {n l w M T : ℕ} (hnl : n + l ≤ w) (x : List Bool)
    {k : ℕ} (hk : k ≤ M) (r : Fin k → Bool) (φ : Qubits w) :
    mwEmbedWorkRec hnl x hk r φ =
      embedState (mwWorkEmb (M := M) (T := T) hnl)
        (glue (blockEmb (mwRecBase n w) (by
          simp only [mwTotalWidth_eq, mwCntBase_eq, mwAgrBase_eq, mwScrBase_eq,
            mwRecBase_eq]; omega))
          r (inputState (mwTotalWidth n l w M T) x)) φ := rfl

private noncomputable def mwAcceptProj (V : UniformPhaseVerifierFamily) (n : ℕ) :
    Qubits (V.width n) →ₗ[ℂ] Qubits (V.width n) :=
  let w := V.width n
  let U : Qubits w ≃ₗᵢ[ℂ] Qubits w := Circuit.eval (Circuit.ofPhaseCodes w (V.gates n))
  let Proj₁ : Qubits w →ₗ[ℂ] Qubits w :=
    (restrictOutcomes (accepting w)).adjoint ∘ₗ restrictOutcomes (accepting w)
  U.symm.toLinearMap ∘ₗ Proj₁ ∘ₗ U.toLinearMap

theorem mwEmbedWorkRec_zero {n l w M T : ℕ} (hnl : n + l ≤ w) (x : List Bool)
    (hx : x.length = n) (ψ : Qubits l) :
    Circuit.eval
      (Circuit.ofPhaseCodes (mwTotalWidth n l w M T)
        ((mwCopyInCodes n l).map fun g => (false, g)))
      (embedState (blockEmb n (by
        simp only [mwTotalWidth_eq, mwCntBase_eq, mwAgrBase_eq, mwScrBase_eq,
          mwRecBase_eq]; omega))
        (inputState (mwTotalWidth n l w M T) x) ψ) =
    mwEmbedWorkRec hnl x (Nat.zero_le M) Fin.elim0
      (embedState (blockEmb n hnl) (inputState w x) ψ) := by
  let W := mwTotalWidth n l w M T
  have hcl : GateCode.IsClassical W (mwCopyInCodes n l) := isClassical_mwCopyInCodes hnl
  rw [Circuit.ofPhaseCodes_map, embedState_eq_sum, embedState_eq_sum, mwEmbedWorkRec,
    map_sum, map_sum]
  simp only [map_smul, embedState_ket]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Circuit.eval_ofCodes_ket hcl]
  refine congrArg (ψ.ofLp z • ·) (congrArg ket ?_)
  refine funext_readBit fun p => ?_
  have hW_ge : n + w ≤ W := by
    simp only [W, mwTotalWidth_eq, mwCntBase_eq, mwAgrBase_eq, mwScrBase_eq, mwRecBase_eq]; omega
  have hX_hi : ∀ q, n + l ≤ q →
      readBit (glue (blockEmb n (by omega)) z (inputState W x)) q = false := fun q hq => by
    rw [GateCode.readBit_glue_of_forall_ne _ z _ (fun i h => by
      simp only [blockEmb_apply_val] at h; omega)]
    exact readBit_inputState_of_le (by omega)
  rw [readBit_classicalRun_mwCopyInCodes hnl _ hX_hi p]
  by_cases hp : p < W
  · by_cases h1 : p < n
    · rw [ite_eq_right (by omega), readBit_of_lt _ hp, readBit_of_lt _ hp,
        glue_of_not _ z _ (fun i h => by
          have := congrArg Fin.val h; simp only [blockEmb_apply_val] at this; omega),
        glue_of_not (mwWorkEmb hnl) _ _ (fun i h => by
          have hval := congrArg Fin.val h
          rw [mwWorkEmb_apply_val] at hval
          simp only at hval
          rw [mwWorkWire_eq] at hval; split_ifs at hval <;> omega),
        glue_of_not (blockEmb (mwRecBase n w) _) _ _ (fun i => i.elim0)]
    · by_cases h2 : p < n + l
      · rw [ite_eq_right (by omega), readBit_of_lt _ hp, readBit_of_lt _ hp]
        let j : Fin l := ⟨p - n, by omega⟩
        have hpe1 : (⟨p, hp⟩ : Fin W) = blockEmb n (by omega) j :=
          Fin.ext (by simp [j, blockEmb_apply_val]; omega)
        have hpe2 : (⟨p, hp⟩ : Fin W) = mwWorkEmb hnl ⟨p, by omega⟩ := by
          ext; rw [mwWorkEmb_apply_val, mwWorkWire_eq]; simp [h1, h2]
        have hpe3 : (⟨p, by omega⟩ : Fin w) = blockEmb n hnl j :=
          Fin.ext (by simp [j, blockEmb_apply_val]; omega)
        rw [hpe1, glue_apply_emb, ← hpe1, hpe2, glue_apply_emb, hpe3, glue_apply_emb]
      · by_cases h3 : p < 2 * n + l
        · rw [ite_eq_left ⟨by omega, h3⟩,
            GateCode.readBit_glue_of_forall_ne _ z _ (fun i h => by
              simp only [blockEmb_apply_val] at h; omega),
            readBit_inputState (by omega), readBit_of_lt _ hp]
          have hpe : (⟨p, hp⟩ : Fin W) = mwWorkEmb hnl ⟨p - (n + l), by omega⟩ := by
            ext; rw [mwWorkEmb_apply_val, mwWorkWire_eq]
            simp [show p - (n + l) < n by omega]; omega
          rw [hpe, glue_apply_emb, glue_of_not (blockEmb n hnl) z _ (fun i h => by
            have := congrArg Fin.val h; simp only [blockEmb_apply_val] at this; omega),
            ← readBit_fin (inputState w x), readBit_inputState (by omega)]
        · rw [ite_eq_right (by omega), hX_hi p (by omega), readBit_of_lt _ hp]
          by_cases h4 : p < n + w
          · have hpe : (⟨p, hp⟩ : Fin W) = mwWorkEmb hnl ⟨p - n, by omega⟩ := by
              ext; rw [mwWorkEmb_apply_val, mwWorkWire_eq]
              simp [show ¬ (p - n < n) by omega,
                show ¬ (p - n < n + l) by omega]; omega
            rw [hpe, glue_apply_emb, glue_of_not (blockEmb n hnl) z _ (fun i h => by
              have := congrArg Fin.val h; simp only [blockEmb_apply_val] at this; omega),
              ← readBit_fin (inputState w x),
              readBit_inputState_of_le (by simp only; omega)]
          · rw [glue_of_not (mwWorkEmb hnl) _ _ (fun i h => by
                have hval := congrArg Fin.val h
                have hlt := mwWorkWire_lt hnl i.isLt
                rw [mwWorkEmb_apply_val] at hval
                simp only at hval; omega),
              glue_of_not (blockEmb (mwRecBase n w) _) _ _ (fun i => i.elim0),
              ← readBit_fin (inputState W x),
              readBit_inputState_of_le (by simp only; omega)]
  · rw [readBit_of_le _ (not_lt.mp hp), ite_eq_right (by omega), readBit_of_le _ (not_lt.mp hp)]

private theorem eval_mwStepCodes_embedWorkRec (V : UniformPhaseVerifierFamily) {x : List Bool}
    {M T k : ℕ} (hk : k < M) (r : Fin k → Bool) (φ : Qubits (V.width x.length)) :
    let n := x.length
    let l := V.witnessLength n
    let w := V.width n
    let hnl := V.add_witnessLength_le n
    let E : Qubits l →ₗᵢ[ℂ] Qubits w := embedState (V.witnessQubits n) (inputState w x)
    let P₁ : Qubits w →ₗ[ℂ] Qubits w := mwAcceptProj V n
    Circuit.eval
      (Circuit.ofPhaseCodes (mwTotalWidth n l w M T) (mwStepCodes n l w M (V.gates n) k))
      (mwEmbedWorkRec hnl x hk.le r φ) =
    mwEmbedWorkRec hnl x hk (Fin.snoc r true) (altStepOp E P₁ k true φ) +
      mwEmbedWorkRec hnl x hk (Fin.snoc r false) (altStepOp E P₁ k false φ) := by
  intro n l w hnl E P₁
  let W := mwTotalWidth n l w M T
  let eW : Fin w ↪ Fin W := mwWorkEmb hnl
  let eRk : Fin k ↪ Fin W := blockEmb (mwRecBase n w) (by
    simp only [W, mwTotalWidth_eq, mwCntBase_eq, mwAgrBase_eq, mwScrBase_eq, mwRecBase_eq]; omega)
  let eRk1 : Fin (k + 1) ↪ Fin W := blockEmb (mwRecBase n w) (by
    simp only [W, mwTotalWidth_eq, mwCntBase_eq, mwAgrBase_eq, mwScrBase_eq, mwRecBase_eq]; omega)
  let base_r : Fin W → Bool := glue eRk r (inputState W x)
  have hbase_snoc (b : Bool) :
      glue eRk1 (Fin.snoc r b) (inputState W x) =
        Function.update base_r ⟨mwRecBase n w + k, by
          simp only [W, mwTotalWidth_eq, mwCntBase_eq, mwAgrBase_eq, mwScrBase_eq,
            mwRecBase_eq]; omega⟩ b := by
    funext q
    by_cases hq : q.val = mwRecBase n w + k
    · have hq_eq : q = ⟨mwRecBase n w + k, by
          simp only [W, mwTotalWidth_eq, mwCntBase_eq, mwAgrBase_eq, mwScrBase_eq,
            mwRecBase_eq]; omega⟩ :=
        Fin.ext hq
      have hqe : q = eRk1 (Fin.last k) := Fin.ext (by simp [eRk1, blockEmb_apply_val, hq]; omega)
      rw [hq_eq, Function.update_self, ← hq_eq, hqe, glue_apply_emb, Fin.snoc_last]
    · rw [Function.update_of_ne (fun h => hq (congrArg Fin.val h))]
      by_cases hq2 : mwRecBase n w ≤ q.val ∧ q.val < mwRecBase n w + k
      · let j : Fin k := ⟨q.val - mwRecBase n w, by omega⟩
        have h1 : q = eRk1 j.castSucc :=
          Fin.ext (by simp [eRk1, j, blockEmb_apply_val]; omega)
        have h2 : q = eRk j := Fin.ext (by simp [eRk, j, blockEmb_apply_val]; omega)
        dsimp only [base_r]
        rw [h1, glue_apply_emb, Fin.snoc_castSucc, ← h1, h2, glue_apply_emb]
      · dsimp only [base_r]
        rw [glue_of_not eRk1 _ _ (fun i hi => by
              have hval := congrArg Fin.val hi
              dsimp only [eRk1] at hval; rw [blockEmb_apply_val] at hval; omega),
            glue_of_not eRk _ _ (fun i hi => by
              have hval := congrArg Fin.val hi
              dsimp only [eRk] at hval; rw [blockEmb_apply_val] at hval; omega)]
  have hbase_rec_k : base_r ⟨mwRecBase n w + k, by
      simp only [W, mwTotalWidth_eq, mwCntBase_eq, mwAgrBase_eq, mwScrBase_eq,
        mwRecBase_eq]; omega⟩ = false := by
    dsimp only [base_r]
    rw [glue_of_not eRk _ _ (fun i hi => by
          have hval := congrArg Fin.val hi
          dsimp only [eRk] at hval; rw [blockEmb_apply_val] at hval; omega),
        ← readBit_fin (inputState W x),
        readBit_inputState_of_le (by dsimp only; rw [mwRecBase_eq]; omega)]
  have heW_ne_rec (i : Fin w) : (eW i : ℕ) ≠ mwRecBase n w + k := by
    have hlt : mwWorkWire n l i.val < n + w := mwWorkWire_lt (l := l) hnl i.isLt
    dsimp only [eW]; rw [mwWorkEmb_apply_val, mwRecBase_eq]; omega
  -- Helper: flipping qubit `mwRecBase n w + k` conditioned on `P : (Fin w → Bool) → Bool`
  have hflip_step (P : (Fin w → Bool) → Bool) (χ : Qubits w)
      (gs : List GateCode) (hgs : GateCode.IsClassical W gs)
      (hrun : ∀ z : Fin w → Bool,
        GateCode.classicalRun gs (glue eW z base_r) =
          Function.update (glue eW z base_r) ⟨mwRecBase n w + k, by
            simp only [W, mwTotalWidth_eq, mwCntBase_eq, mwAgrBase_eq, mwScrBase_eq,
              mwRecBase_eq]; omega⟩ (P z)) :
      Circuit.eval (Circuit.ofCodes W gs) (embedState eW base_r χ) =
        embedState eW (glue eRk1 (Fin.snoc r true) (inputState W x))
          (WithLp.toLp 2 fun z => if P z then χ.ofLp z else 0) +
        embedState eW (glue eRk1 (Fin.snoc r false) (inputState W x))
          (WithLp.toLp 2 fun z => if P z then 0 else χ.ofLp z) := by
    rw [embedState_eq_sum, embedState_eq_sum, embedState_eq_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, Circuit.eval_ofCodes_ket hgs, hrun z]
    have hupd_glue (b : Bool) :
        Function.update (glue eW z base_r) ⟨mwRecBase n w + k, by
          simp only [W, mwTotalWidth_eq, mwCntBase_eq, mwAgrBase_eq, mwScrBase_eq,
            mwRecBase_eq]; omega⟩ b =
        glue eW z (glue eRk1 (Fin.snoc r b) (inputState W x)) := by
      rw [hbase_snoc b]
      funext q
      by_cases hq : ∃ i, eW i = q
      · obtain ⟨i, rfl⟩ := hq
        rw [Function.update_of_ne (fun h => heW_ne_rec i (congrArg Fin.val h)),
          glue_apply_emb, glue_apply_emb]
      · push Not at hq
        rw [glue_of_not eW z _ hq]
        by_cases hqk : q = ⟨mwRecBase n w + k, by
            simp only [W, mwTotalWidth_eq, mwCntBase_eq, mwAgrBase_eq, mwScrBase_eq,
              mwRecBase_eq]; omega⟩
        · subst hqk; simp
        · rw [Function.update_of_ne hqk, Function.update_of_ne hqk, glue_of_not eW z _ hq]
    cases hPz : P z
    · simp only [hPz, Bool.false_eq_true, ↓reduceIte, zero_smul, zero_add, hupd_glue false]
    · simp only [hPz, ↓reduceIte, zero_smul, add_zero, hupd_glue true]
  -- Now split on parity of `k`
  by_cases hpar : k % 2 = 0
  · rw [mwStepCodes_of_even hpar, altStepOp_of_even E P₁ hpar, altStepOp_of_even E P₁ hpar]
    simp only [Bool.false_eq_true, ↓reduceIte]
    let U : Qubits w ≃ₗᵢ[ℂ] Qubits w := Circuit.eval (Circuit.ofPhaseCodes w (V.gates n))
    let Proj₁ : Qubits w →ₗ[ℂ] Qubits w :=
      (restrictOutcomes (accepting w)).adjoint ∘ₗ restrictOutcomes (accepting w)
    have hof_fwd :
        Circuit.ofPhaseCodes W ((V.gates n).map (PhaseGateCode.relabel (mwWorkWire n l))) =
        (Circuit.ofPhaseCodes w (V.gates n)).mapWires eW :=
      Circuit.ofPhaseCodes_map_relabel eW (mwWorkWire n l) (fun _ => rfl) (V.wellFormed n)
    have hof_inv : Circuit.ofPhaseCodes W
        ((invertPhaseCodes (V.gates n)).map (PhaseGateCode.relabel (mwWorkWire n l))) =
        (Circuit.ofPhaseCodes w (invertPhaseCodes (V.gates n))).mapWires eW :=
      Circuit.ofPhaseCodes_map_relabel eW (mwWorkWire n l) (fun _ => rfl)
        (wellFormed_invertPhaseCodes (V.wellFormed n))
    have hinv_eval (ψ : Qubits w) :
        Circuit.eval (Circuit.ofPhaseCodes w (invertPhaseCodes (V.gates n))) ψ = U.symm ψ := by
      apply U.injective
      simpa [U] using eval_ofPhaseCodes_invertPhaseCodes_right (V.wellFormed n) ψ
    have hcl_cnot : GateCode.IsClassical W [(false, mwRecBase n w + k, [mwWorkWire n l 0])] := by
      intro g hg; obtain rfl := List.mem_singleton.mp hg
      have h0 : mwWorkWire n l 0 < n + w := mwWorkWire_lt hnl (V.width_pos n)
      have hW : mwRecBase n w + M ≤ W := by
        simp only [W, mwTotalWidth_eq, mwCntBase_eq, mwAgrBase_eq, mwScrBase_eq,
          mwRecBase_eq]; omega
      have hW' : n + w + M ≤ W := hW
      refine ⟨rfl, by simp, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
          not_false_eq_true, and_true, mwRecBase_eq]; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, mwRecBase_eq]; omega
    have hrun_cnot (z : Fin w → Bool) :
        GateCode.classicalRun [(false, mwRecBase n w + k, [mwWorkWire n l 0])] (glue eW z base_r) =
          Function.update (glue eW z base_r) ⟨mwRecBase n w + k, by
            simp only [W, mwTotalWidth_eq, mwCntBase_eq, mwAgrBase_eq, mwScrBase_eq,
              mwRecBase_eq]; omega⟩
            (z ⟨0, V.width_pos n⟩) := by
      have hlt : mwRecBase n w + k < W := by
        simp only [W, mwTotalWidth_eq, mwCntBase_eq, mwAgrBase_eq, mwScrBase_eq,
          mwRecBase_eq]; omega
      rw [GateCode.classicalRun_cons, GateCode.classicalRun_nil]
      simp only [GateCode.classicalStep, GateCode.target_mk, GateCode.controls_mk, hlt, ↓reduceDIte,
        List.all_cons, List.all_nil, Bool.and_true]
      rw [glue_of_not eW z base_r (fun i h => heW_ne_rec i (congrArg Fin.val h)),
        hbase_rec_k, Bool.false_xor]
      have hw0 : readBit (glue eW z base_r) (mwWorkWire n l 0) = z ⟨0, V.width_pos n⟩ := by
        have hlt0 : mwWorkWire n l 0 < W := by
          have h0 : mwWorkWire n l 0 < n + w := mwWorkWire_lt (l := l) hnl (V.width_pos n)
          have hW' : n + w ≤ W := by
            simp only [W, mwTotalWidth_eq, mwCntBase_eq, mwAgrBase_eq, mwScrBase_eq,
              mwRecBase_eq]; omega
          omega
        rw [readBit_of_lt _ hlt0]
        change glue eW z base_r (eW ⟨0, V.width_pos n⟩) = _
        rw [glue_apply_emb]
      rw [hw0]
    have hProj₁_apply (χ : Qubits w) :
        Proj₁ χ = WithLp.toLp 2 fun z => if z ⟨0, V.width_pos n⟩ then χ.ofLp z else 0 := by
      ext z
      have hket_in (u : Qubits w) : inner ℂ (ket z) u = u.ofLp z := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single z]
        · simp [ket_apply]
        · intro y _ hy; simp [ket_apply, hy]
        · intro h; exact (h (Finset.mem_univ z)).elim
      rw [← hket_in (Proj₁ χ)]
      change inner ℂ (ket z) ((restrictOutcomes (accepting w)).adjoint
        (restrictOutcomes (accepting w) χ)) = _
      rw [LinearMap.adjoint_inner_right, inner_restrictOutcomes]
      by_cases hz : z ∈ accepting w
      · rw [Finset.sum_eq_single z]
        · simp [ket_apply, (mem_accepting (V.width_pos n)).mp hz]
        · intro y _ hy; simp [ket_apply, hy]
        · intro h; exact (h hz).elim
      · rw [Finset.sum_eq_zero fun y hy => by
          have hyz : y ≠ z := fun h => hz (h ▸ hy)
          simp [ket_apply, hyz]]
        have hzf : z ⟨0, V.width_pos n⟩ = false := by
          cases h : z ⟨0, V.width_pos n⟩
          · rfl
          · exact (hz ((mem_accepting (V.width_pos n)).mpr h)).elim
        simp [hzf]
    have hProj₁_comp_apply (χ : Qubits w) :
        ((1 - Proj₁) χ) = WithLp.toLp 2 fun z => if z ⟨0, V.width_pos n⟩ then 0 else χ.ofLp z := by
      ext z
      simp only [LinearMap.sub_apply, one_apply_eq_self, WithLp.ofLp_sub, Pi.sub_apply,
        hProj₁_apply]
      cases z ⟨0, V.width_pos n⟩ <;> simp
    have hof_app : ∀ gs₁ gs₂ : List PhaseGateCode,
        Circuit.ofPhaseCodes W (gs₁ ++ gs₂) =
          Circuit.ofPhaseCodes W gs₁ ++ Circuit.ofPhaseCodes W gs₂ :=
      fun gs₁ gs₂ => List.filterMap_append
    change Circuit.eval (Circuit.ofPhaseCodes W
        ((V.gates n).map (PhaseGateCode.relabel (mwWorkWire n l)) ++
          [(false, (false, mwRecBase n w + k, [mwWorkWire n l 0]))] ++
          (invertPhaseCodes (V.gates n)).map (PhaseGateCode.relabel (mwWorkWire n l))))
        (embedState eW base_r φ) = _
    rw [hof_app, hof_app, Circuit.eval_append, Circuit.eval_append, hof_fwd, hof_inv,
      Circuit.eval_mapWires_embedState,
      show Circuit.ofPhaseCodes W [(false, (false, mwRecBase n w + k, [mwWorkWire n l 0]))] =
        Circuit.ofCodes W [(false, mwRecBase n w + k, [mwWorkWire n l 0])] from
        Circuit.ofPhaseCodes_map [(false, mwRecBase n w + k, [mwWorkWire n l 0])],
      hflip_step (fun z => z ⟨0, V.width_pos n⟩) (U φ) _ hcl_cnot hrun_cnot,
      map_add, Circuit.eval_mapWires_embedState, Circuit.eval_mapWires_embedState,
      hinv_eval, hinv_eval, ← hProj₁_apply, ← hProj₁_comp_apply]
    have hcomp_eq : U.symm ((1 - Proj₁) (U φ)) = (1 - P₁) φ := by
      rw [LinearMap.sub_apply, one_apply_eq_self, map_sub, U.symm_apply_apply]; rfl
    rw [hcomp_eq]
    rfl
  · rw [mwStepCodes_of_odd hpar, altStepOp_of_odd E P₁ hpar, altStepOp_of_odd E P₁ hpar]
    simp only [Bool.false_eq_true, ↓reduceIte]
    let chk := mwCheckValidCodes n l w (mwScrBase n w M)
    have hcl_chk : GateCode.IsClassical W chk := isClassical_mwCheckValidCodes hnl
    have hchk_no_rec : (∀ g ∈ chk, g.2.1 ≠ mwRecBase n w + k) ∧
        (∀ g ∈ chk, mwRecBase n w + k ∉ g.2.2) := by
      have hord : n + w ≤ mwRecBase n w + k ∧ mwRecBase n w + k < mwScrBase n w M := by
        simp only [mwScrBase_eq, mwRecBase_eq]; omega
      constructor
      · intro g hg
        have ⟨hlo, _⟩ := target_mem_mwCheckValidCodes hnl hg
        change g.target ≠ mwRecBase n w + k; omega
      · intro g hg hmem
        rcases controls_mem_mwCheckValidCodes hnl hg hmem with hlt | hge <;> omega
    have hcl_step : GateCode.IsClassical W
        (chk ++ [(false, mwRecBase n w + k, [mwScrBase n w M + 2 * (w - l)])] ++ chk.reverse) := by
      simp only [GateCode.IsClassical.append]
      refine ⟨⟨hcl_chk, ?_⟩, isClassical_reverse hcl_chk⟩
      intro g hg; obtain rfl := List.mem_singleton.mp hg
      have hord : mwRecBase n w + k < mwScrBase n w M ∧
          mwScrBase n w M + 2 * (w - l) < W := by
        simp only [W, mwTotalWidth_eq, mwCntBase_eq, mwAgrBase_eq, mwScrBase_eq,
          mwRecBase_eq]; omega
      refine ⟨rfl, by simp, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
          not_false_eq_true, and_true]; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega
    have hrun_odd (z : Fin w → Bool) :
        GateCode.classicalRun
          (chk ++ [(false, mwRecBase n w + k, [mwScrBase n w M + 2 * (w - l)])] ++ chk.reverse)
          (glue eW z base_r) =
        Function.update (glue eW z base_r) ⟨mwRecBase n w + k, by
          simp only [W, mwTotalWidth_eq, mwCntBase_eq, mwAgrBase_eq, mwScrBase_eq,
            mwRecBase_eq]; omega⟩
          (decide (AgreeOff (blockEmb n hnl) z (inputState w x))) := by
      have hord : mwRecBase n w + k < mwScrBase n w M ∧
          mwScrBase n w M + 2 * (w - l) < W := by
        simp only [W, mwTotalWidth_eq, mwCntBase_eq, mwAgrBase_eq, mwScrBase_eq,
          mwRecBase_eq]; omega
      rw [classicalRun_compute_xor_uncompute hcl_chk (by omega) (by omega) (by omega)
        hchk_no_rec.1 hchk_no_rec.2]
      rw [glue_of_not eW z base_r (fun i h => heW_ne_rec i (congrArg Fin.val h)),
        hbase_rec_k, Bool.false_xor]
      have hXin : ∀ i < n, readBit (glue eW z base_r) i = x.getD i false := fun i hi => by
        rw [GateCode.readBit_glue_of_forall_ne eW z base_r (fun j h => by
              dsimp only [eW] at h; rw [mwWorkEmb_apply_val, mwWorkWire_eq] at h
              split_ifs at h <;> omega),
            GateCode.readBit_glue_of_forall_ne eRk r _ (fun j h => by
              dsimp only [eRk] at h; rw [blockEmb_apply_val, mwRecBase_eq] at h; omega),
            readBit_inputState (by
              simp only [W, mwTotalWidth_eq, mwCntBase_eq, mwAgrBase_eq, mwScrBase_eq,
                mwRecBase_eq]; omega)]
      have hXscr : ∀ p, mwScrBase n w M ≤ p → p ≤ mwScrBase n w M + 2 * (w - l) →
          readBit (glue eW z base_r) p = false := fun p hp1 hp2 => by
        rw [GateCode.readBit_glue_of_forall_ne eW z base_r (fun j h => by
              have hlt : mwWorkWire n l j.val < n + w := mwWorkWire_lt (l := l) hnl j.isLt
              dsimp only [eW] at h; rw [mwWorkEmb_apply_val] at h
              simp only [mwScrBase_eq, mwRecBase_eq] at hp1; omega),
            GateCode.readBit_glue_of_forall_ne eRk r _ (fun j h => by
              dsimp only [eRk] at h; rw [blockEmb_apply_val] at h
              simp only [mwScrBase_eq] at hp1; omega),
            readBit_inputState_of_le (by simp only [mwScrBase_eq, mwRecBase_eq] at hp1; omega)]
      have hchk_res := readBit_classicalRun_mwCheckValidCodes (M := M) (T := T) hnl
        (glue eW z base_r) x rfl hXin hXscr
      rw [glue_comp] at hchk_res
      rw [hchk_res]
    have hP₀_apply (χ : Qubits w) :
        (E.toLinearMap ∘ₗ E.toLinearMap.adjoint) χ =
          WithLp.toLp 2 fun z =>
            if AgreeOff (blockEmb n hnl) z (inputState w x) then χ.ofLp z else 0 := by
      have hadj (u : Fin l → Bool) :
          (E.toLinearMap.adjoint χ).ofLp u =
            χ.ofLp (glue (blockEmb n hnl) u (inputState w x)) := by
        have hket_in {m' : ℕ} (b : Fin m' → Bool) (v : Qubits m') :
            inner ℂ (ket b) v = v.ofLp b := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single b]
          · simp [ket_apply]
          · intro y _ hy; simp [ket_apply, hy]
          · intro h; exact (h (Finset.mem_univ b)).elim
        rw [← hket_in u, LinearMap.adjoint_inner_right]
        change inner ℂ (E (ket u)) χ = _
        rw [show E (ket u) = ket (glue (blockEmb n hnl) u (inputState w x)) from
          embedState_ket _ _ u, hket_in]
      ext z
      change (embedState (blockEmb n hnl) (inputState w x) (E.toLinearMap.adjoint χ)).ofLp z = _
      rw [embedState_apply]
      by_cases hz : AgreeOff (blockEmb n hnl) z (inputState w x)
      · simp only [hz, ↓reduceIte, hadj, glue_comp_of_agreeOff hz]
      · simp [hz]
    have hP₀_comp_apply (χ : Qubits w) :
        ((1 - E.toLinearMap ∘ₗ E.toLinearMap.adjoint) χ) =
          WithLp.toLp 2 fun z =>
            if AgreeOff (blockEmb n hnl) z (inputState w x) then 0 else χ.ofLp z := by
      ext z
      simp only [LinearMap.sub_apply, one_apply_eq_self, WithLp.ofLp_sub, Pi.sub_apply,
        hP₀_apply]
      split_ifs <;> simp
    change Circuit.eval (Circuit.ofPhaseCodes W
        ((chk ++ [(false, mwRecBase n w + k, [mwScrBase n w M + 2 * (w - l)])] ++
          chk.reverse).map fun g => (false, g))) (embedState eW base_r φ) = _
    rw [Circuit.ofPhaseCodes_map,
      hflip_step (fun z => decide (AgreeOff (blockEmb n hnl) z (inputState w x))) φ _
        hcl_step hrun_odd]
    simp only [decide_eq_true_eq]
    rw [← hP₀_apply φ, ← hP₀_comp_apply φ]
    rfl

theorem eval_mwSteps_embedWorkRec (V : UniformPhaseVerifierFamily) (x : List Bool)
    (M T : ℕ) {k : ℕ} (hk : k ≤ M) (ψ : Qubits (V.witnessLength x.length)) :
    let n := x.length
    let l := V.witnessLength n
    let w := V.width n
    let hnl := V.add_witnessLength_le n
    let E : Qubits l →ₗᵢ[ℂ] Qubits w := embedState (V.witnessQubits n) (inputState w x)
    let U : Qubits w ≃ₗᵢ[ℂ] Qubits w := Circuit.eval (Circuit.ofPhaseCodes w (V.gates n))
    let Proj₁ : Qubits w →ₗ[ℂ] Qubits w :=
      (restrictOutcomes (accepting w)).adjoint ∘ₗ restrictOutcomes (accepting w)
    let P₁ : Qubits w →ₗ[ℂ] Qubits w := U.symm.toLinearMap ∘ₗ Proj₁ ∘ₗ U.toLinearMap
    Circuit.eval
      (Circuit.ofPhaseCodes (mwTotalWidth n l w M T)
        ((List.range k).flatMap (mwStepCodes n l w M (V.gates n))))
      (mwEmbedWorkRec hnl x (Nat.zero_le M) Fin.elim0 (E ψ)) =
    ∑ r : Fin k → Bool, mwEmbedWorkRec hnl x hk r (altProjOp E P₁ k r (E ψ)) := by
  intro n l w hnl E U Proj₁ P₁
  let W := mwTotalWidth n l w M T
  induction k with
  | zero =>
    simp only [List.range_zero, List.flatMap_nil, Circuit.ofPhaseCodes, List.filterMap_nil,
      Circuit.eval_nil]
    rw [Finset.sum_eq_single Fin.elim0]
    · rw [altProjOp_zero, one_apply_eq_self]
    · intro r _ hr; exact (hr (Subsingleton.elim r Fin.elim0)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  | succ k ih =>
    have hof_app : ∀ gs₁ gs₂ : List PhaseGateCode,
        Circuit.ofPhaseCodes W (gs₁ ++ gs₂) =
          Circuit.ofPhaseCodes W gs₁ ++ Circuit.ofPhaseCodes W gs₂ :=
      fun gs₁ gs₂ => List.filterMap_append
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, hof_app, Circuit.eval_append,
      ih (Nat.le_of_succ_le hk), map_sum]
    refine (Finset.sum_congr rfl fun r _ => eval_mwStepCodes_embedWorkRec V hk r _).trans ?_
    let eSnoc : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool :=
      { toFun := fun v => (Fin.init v, v (Fin.last k))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun v => Fin.snoc_init_self v
        right_inv := fun p => by ext <;> simp }
    symm
    rw [Fintype.sum_equiv eSnoc _
      (fun p : (Fin k → Bool) × Bool =>
        mwEmbedWorkRec hnl x hk (Fin.snoc p.1 p.2)
          (altStepOp E P₁ k p.2 (altProjOp E P₁ k p.1 (E ψ))))
      (fun r => by
        have hr : Fin.snoc (Fin.init r) (r (Fin.last k)) = r := Fin.snoc_init_self r
        change mwEmbedWorkRec hnl x hk r (altProjOp E P₁ (k + 1) r (E ψ)) =
          mwEmbedWorkRec hnl x hk (Fin.snoc (Fin.init r) (r (Fin.last k)))
            (altStepOp E P₁ k (r (Fin.last k)) (altProjOp E P₁ k (Fin.init r) (E ψ)))
        rw [hr, altProjOp_succ, LinearMap.comp_apply])]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_bool]
    rfl

/-- **Exact eigenbasis preservation for Marriott–Watrous amplification**: every eigenvector `ψ` of
`V.acceptOp x` with eigenvalue `p` is an eigenvector of `(marriottWatrousVerifier V m τ).acceptOp x`
with eigenvalue `binomTail (m x.length) (τ x.length) p`. -/
theorem acceptOp_marriottWatrous_apply_eigenvector (V : UniformPhaseVerifierFamily) (m τ : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hτ : ComputableInPolyTime τ encUnary encUnary)
    (x : List Bool) {ψ : Qubits (V.witnessLength x.length)} {p : ℝ}
    (heig : V.acceptOp x ψ = (p : ℂ) • ψ) :
    (marriottWatrousVerifier V m τ hm hτ).acceptOp x ψ =
      ((binomTail (m x.length) (τ x.length) p : ℝ) : ℂ) • ψ := by
  let n := x.length
  let l := V.witnessLength n
  let w := V.width n
  let M := m n
  let T := τ n
  let W := mwTotalWidth n l w M T
  let hnl := V.add_witnessLength_le n
  let E : Qubits l →ₗᵢ[ℂ] Qubits w := embedState (V.witnessQubits n) (inputState w x)
  let U : Qubits w ≃ₗᵢ[ℂ] Qubits w := Circuit.eval (Circuit.ofPhaseCodes w (V.gates n))
  let Proj₁ : Qubits w →ₗ[ℂ] Qubits w :=
    (restrictOutcomes (accepting w)).adjoint ∘ₗ restrictOutcomes (accepting w)
  let P₁ : Qubits w →ₗ[ℂ] Qubits w := U.symm.toLinearMap ∘ₗ Proj₁ ∘ₗ U.toLinearMap
  have hP₁_symm : P₁.IsSymmetric := by
    intro u v
    have hProj₁_symm : Proj₁.IsSymmetric := (LinearMap.isPositive_adjoint_comp_self _).isSymmetric
    have h1 : inner ℂ (P₁ u) v = inner ℂ (Proj₁ (U u)) (U v) := by
      change inner ℂ (U.symm (Proj₁ (U u))) v = _
      rw [← U.inner_map_map]; simp
    have h2 : inner ℂ u (P₁ v) = inner ℂ (U u) (Proj₁ (U v)) := by
      change inner ℂ u (U.symm (Proj₁ (U v))) = _
      rw [← U.inner_map_map]; simp
    rw [h1, h2, hProj₁_symm]
  have heq_of_re_inner : ∀ {A B : Qubits l →ₗ[ℂ] Qubits l},
      A.IsSymmetric → B.IsSymmetric →
      (∀ u, RCLike.re (inner ℂ u (A u)) = RCLike.re (inner ℂ u (B u))) → A = B := by
    intro A B hA hB hre
    have hsub : ∀ u, inner ℂ u ((A - B) u) = 0 := fun u => by
      have hAi : (inner ℂ u (A u)).im = 0 := by
        have hc : (starRingEnd ℂ) (inner ℂ u (A u)) = inner ℂ u (A u) := by
          rw [inner_conj_symm, hA u u]
        have hi := congrArg Complex.im hc; simp only [Complex.conj_im] at hi; linarith
      have hBi : (inner ℂ u (B u)).im = 0 := by
        have hc : (starRingEnd ℂ) (inner ℂ u (B u)) = inner ℂ u (B u) := by
          rw [inner_conj_symm, hB u u]
        have hi := congrArg Complex.im hc; simp only [Complex.conj_im] at hi; linarith
      have heq : inner ℂ u (A u) = inner ℂ u (B u) := Complex.ext (hre u) (by rw [hAi, hBi])
      simp [LinearMap.sub_apply, inner_sub_right, heq]
    have hpol : ∀ u v, inner ℂ u ((A - B) v) = 0 := fun u v => by
      let D := A - B
      have h1 := hsub (u + v); have h2 := hsub (u - v)
      have h3 := hsub (u + Complex.I • v); have h4 := hsub (u - Complex.I • v)
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I] at h1 h2 h3 h4
      have h4eq : (4 : ℂ) * inner ℂ u (D v) = 0 := by
        linear_combination h1 - h2 - Complex.I * h3 + Complex.I * h4 +
          (2 * inner ℂ u (D v) - 2 * inner ℂ v (D u)) * Complex.I_sq
      exact (mul_eq_zero.mp h4eq).resolve_left (by norm_num)
    apply LinearMap.ext; intro v
    have hv := hpol ((A - B) v) v
    rw [inner_self_eq_zero] at hv
    exact sub_eq_zero.mp hv
  have hP₁_idem : P₁ ∘ₗ P₁ = P₁ := by
    have hProj₁_idem : Proj₁ ∘ₗ Proj₁ = Proj₁ := by
      have h1 : ∀ (u : Qubits w) (z : Fin w → Bool),
          (Proj₁ u).ofLp z = if z ∈ accepting w then u.ofLp z else 0 := fun u z => by
        have hket_in (v : Qubits w) : inner ℂ (ket z) v = v.ofLp z := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single z]
          · simp [ket_apply]
          · intro y _ hy; simp [ket_apply, hy]
          · intro h; exact (h (Finset.mem_univ z)).elim
        rw [← hket_in (Proj₁ u)]
        change inner ℂ (ket z) ((restrictOutcomes (accepting w)).adjoint
          (restrictOutcomes (accepting w) u)) = _
        rw [LinearMap.adjoint_inner_right, inner_restrictOutcomes]
        by_cases hz : z ∈ accepting w
        · rw [Finset.sum_eq_single z]
          · simp [ket_apply, hz]
          · intro y _ hy; simp [ket_apply, hy]
          · intro h; exact (h hz).elim
        · rw [Finset.sum_eq_zero fun y hy => by
            have hyz : y ≠ z := fun h => hz (h ▸ hy)
            simp [ket_apply, hyz]]
          simp [hz]
      apply LinearMap.ext; intro u; ext z
      rw [LinearMap.comp_apply, h1, h1]
      split_ifs <;> rfl
    apply LinearMap.ext; intro u
    change U.symm (Proj₁ (U (U.symm (Proj₁ (U u))))) = U.symm (Proj₁ (U u))
    simp only [LinearIsometryEquiv.apply_symm_apply]
    congr 1
    exact LinearMap.congr_fun hProj₁_idem (U u)
  have hQ_eq : V.acceptOp x = E.toLinearMap.adjoint ∘ₗ P₁ ∘ₗ E.toLinearMap := by
    have hsymm_rhs : (E.toLinearMap.adjoint ∘ₗ P₁ ∘ₗ E.toLinearMap).IsSymmetric := by
      intro u v
      change inner ℂ (E.toLinearMap.adjoint (P₁ (E u))) v =
        inner ℂ u (E.toLinearMap.adjoint (P₁ (E v)))
      rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right, hP₁_symm]; rfl
    refine heq_of_re_inner (V.isSymmetric_acceptOp x) hsymm_rhs fun u => ?_
    rw [V.re_inner_acceptOp x u]
    change V.acceptProb x u =
      RCLike.re (inner ℂ u (E.toLinearMap.adjoint (U.symm (Proj₁ (U (E u))))))
    rw [LinearMap.adjoint_inner_right]
    change V.acceptProb x u = RCLike.re (inner ℂ (E u) (U.symm (Proj₁ (U (E u)))))
    rw [← U.inner_map_map (E u), LinearIsometryEquiv.apply_symm_apply]
    change V.acceptProb x u = RCLike.re (inner ℂ (U (E u))
      ((restrictOutcomes (accepting w)).adjoint (restrictOutcomes (accepting w) (U (E u)))))
    rw [LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← RCLike.ofReal_pow,
      RCLike.ofReal_re, norm_restrictOutcomes_sq]
    rfl
  -- Express `inner ℂ φ ((mw.acceptOp x) ψ')` for arbitrary `φ, ψ' : Qubits l`
  have hinner_mw (φ ψ' : Qubits l) :
      inner ℂ φ ((marriottWatrousVerifier V m τ hm hτ).acceptOp x ψ') =
        ∑ r : Fin M → Bool with T < trueCount (agreeBits r),
          inner ℂ (altProjOp E P₁ M r (E φ)) (altProjOp E P₁ M r (E ψ')) := by
    let mw := marriottWatrousVerifier V m τ hm hτ
    have hcl_post : GateCode.IsClassical W (mwPostCodes n l w M T) :=
      isClassical_mwPostCodes (V.width_pos n)
    have hpre_state (χ : Qubits l) :
        Circuit.eval (Circuit.ofPhaseCodes W (mw.gates n))
          (embedState (mw.witnessQubits n) (inputState W x) χ) =
        Circuit.eval (Circuit.ofCodes W (mwPostCodes n l w M T))
          (∑ r : Fin M → Bool, mwEmbedWorkRec hnl x le_rfl r (altProjOp E P₁ M r (E χ))) := by
      have hof_app : ∀ gs₁ gs₂ : List PhaseGateCode,
          Circuit.ofPhaseCodes W (gs₁ ++ gs₂) =
            Circuit.ofPhaseCodes W gs₁ ++ Circuit.ofPhaseCodes W gs₂ :=
        fun gs₁ gs₂ => List.filterMap_append
      change Circuit.eval (Circuit.ofPhaseCodes W (mwCodes n l w M T (V.gates n)))
        (embedState (blockEmb n _) (inputState W x) χ) = _
      rw [mwCodes_eq_append, hof_app, hof_app, Circuit.eval_append, Circuit.eval_append,
        mwEmbedWorkRec_zero hnl x rfl χ]
      change Circuit.eval (Circuit.ofPhaseCodes W ((mwPostCodes n l w M T).map fun g => (false, g)))
        (Circuit.eval (Circuit.ofPhaseCodes W
          ((List.range M).flatMap (mwStepCodes n l w M (V.gates n))))
          (mwEmbedWorkRec hnl x (Nat.zero_le M) Fin.elim0 (E χ))) = _
      rw [eval_mwSteps_embedWorkRec V x M T le_rfl χ, Circuit.ofPhaseCodes_map]
    let MWOp : Qubits l →ₗ[ℂ] Qubits l :=
      ∑ r : Fin M → Bool with T < trueCount (agreeBits r),
        (altProjOp E P₁ M r ∘ₗ E.toLinearMap).adjoint ∘ₗ (altProjOp E P₁ M r ∘ₗ E.toLinearMap)
    have hMWOp_symm : MWOp.IsSymmetric := by
      intro u v
      simp only [MWOp, LinearMap.sum_apply, sum_inner, inner_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      exact (LinearMap.isPositive_adjoint_comp_self _).isSymmetric u v
    let mwOp : Qubits l →ₗ[ℂ] Qubits l := mw.acceptOp x
    have hMWOp_eq : mwOp = MWOp := by
      refine heq_of_re_inner (mw.isSymmetric_acceptOp x) hMWOp_symm fun χ => ?_
      have hre_mw : RCLike.re (inner ℂ χ (mwOp χ)) = mw.acceptProb x χ := mw.re_inner_acceptOp x χ
      rw [hre_mw]
      have hrhs : RCLike.re (inner ℂ χ (MWOp χ)) =
          ∑ r : Fin M → Bool with T < trueCount (agreeBits r),
            ‖altProjOp E P₁ M r (E χ)‖ ^ 2 := by
        simp only [MWOp, LinearMap.sum_apply, inner_sum, map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [LinearMap.re_inner_adjoint_comp_self_apply]
        rfl
      rw [hrhs]
      change measureProb (Circuit.eval (Circuit.ofPhaseCodes W (mw.gates n))
        (embedState (mw.witnessQubits n) (inputState W x) χ)) (accepting W) = _
      rw [hpre_state χ]
      let S (χ' : Qubits l) : Qubits W :=
        ∑ r : Fin M → Bool, mwEmbedWorkRec hnl x le_rfl r (altProjOp E P₁ M r (E χ'))
      have hcl_apply (Y : Fin W → Bool) :
          (Circuit.eval (Circuit.ofCodes W (mwPostCodes n l w M T)) (S χ)).ofLp Y =
            (S χ).ofLp (GateCode.classicalUnrun (mwPostCodes n l w M T) Y) :=
        Circuit.eval_ofCodes_apply hcl_post (S χ) Y
      change ∑ Y ∈ accepting W,
        ‖(Circuit.eval (Circuit.ofCodes W (mwPostCodes n l w M T)) (S χ)).ofLp Y‖ ^ 2 = _
      simp_rw [hcl_apply]
      let σ : Equiv.Perm (Fin W → Bool) :=
        { toFun := GateCode.classicalRun (mwPostCodes n l w M T)
          invFun := GateCode.classicalUnrun (mwPostCodes n l w M T)
          left_inv := GateCode.classicalUnrun_classicalRun hcl_post
          right_inv := GateCode.classicalRun_classicalUnrun hcl_post }
      have hacc_sum : ∑ Y ∈ accepting W, ‖(S χ).ofLp (σ.symm Y)‖ ^ 2 =
          ∑ Y : Fin W → Bool, if Y ∈ accepting W then ‖(S χ).ofLp (σ.symm Y)‖ ^ 2 else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      change ∑ Y ∈ accepting W, ‖(S χ).ofLp (σ.symm Y)‖ ^ 2 = _
      rw [hacc_sum, Fintype.sum_equiv σ.symm
        (fun Y => if Y ∈ accepting W then ‖(S χ).ofLp (σ.symm Y)‖ ^ 2 else 0)
        (fun Z => if σ Z ∈ accepting W then ‖(S χ).ofLp Z‖ ^ 2 else 0)
        (fun Y => by simp)]
      let eW : Fin w ↪ Fin W := mwWorkEmb hnl
      let eR : Fin M ↪ Fin W := mwRecEmb
      have heW_ne_eR (t : Fin M) (i : Fin w) : eW i ≠ eR t := fun h => by
        have hval := congrArg Fin.val h
        have hlt : mwWorkWire n l i.val < n + w := mwWorkWire_lt (l := l) hnl i.isLt
        dsimp only [eW, eR] at hval
        rw [mwWorkEmb_apply_val, mwRecEmb_apply_val, mwRecBase_eq] at hval; omega
      have hS_apply (Z : Fin W → Bool) :
          (S χ).ofLp Z =
            if AgreeOff eW Z (glue eR (Z ∘ eR) (inputState W x)) then
              (altProjOp E P₁ M (Z ∘ eR) (E χ)).ofLp (Z ∘ eW)
            else 0 := by
        simp only [S, WithLp.ofLp_sum, Finset.sum_apply, mwEmbedWorkRec, embedState_apply]
        rw [Finset.sum_eq_single (Z ∘ eR)]
        · rfl
        · intro r _ hr
          refine ite_eq_right fun hA => hr (funext fun t => ?_)
          have := hA (eR t) (heW_ne_eR t)
          rw [show glue (blockEmb (mwRecBase n w) _) r (inputState W x) =
            glue eR r (inputState W x) from rfl, glue_apply_emb] at this
          exact this.symm
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hW0 : 0 < W := mw.width_pos n
      have hσ_iff (Z : Fin W → Bool)
          (hZ : AgreeOff eW Z (glue eR (Z ∘ eR) (inputState W x))) :
          σ Z ∈ accepting W ↔ T < trueCount (agreeBits (Z ∘ eR)) := by
        have hZhi : ∀ p, mwAgrBase n l w M ≤ p → readBit Z p = false := fun p hp => by
          by_cases hpW : p < W
          · rw [readBit_of_lt _ hpW, hZ ⟨p, hpW⟩ (fun i h => by
                have hval := congrArg Fin.val h
                have hlt : mwWorkWire n l i.val < n + w := mwWorkWire_lt (l := l) hnl i.isLt
                dsimp only [eW] at hval; rw [mwWorkEmb_apply_val] at hval
                simp only [mwAgrBase_eq, mwScrBase_eq, mwRecBase_eq] at hp; omega),
              glue_of_not eR _ _ (fun t h => by
                have hval := congrArg Fin.val h
                dsimp only [eR] at hval; rw [mwRecEmb_apply_val] at hval
                simp only [mwAgrBase_eq, mwScrBase_eq] at hp; omega),
              ← readBit_fin (inputState W x),
              readBit_inputState_of_le (by
                simp only [mwAgrBase_eq, mwScrBase_eq, mwRecBase_eq] at hp ⊢; omega)]
          · exact readBit_of_le _ (not_lt.mp hpW)
        rw [mem_accepting hW0, ← readBit_fin (σ Z) ⟨0, hW0⟩]
        change readBit (GateCode.classicalRun (mwPostCodes n l w M T) Z) 0 = true ↔ _
        rw [readBit_classicalRun_mwPostCodes (V.width_pos n) Z hZhi, decide_eq_true_eq]
      have hterm : ∀ Z : Fin W → Bool,
          (if σ Z ∈ accepting W then ‖(S χ).ofLp Z‖ ^ 2 else 0) =
          ∑ r : Fin M → Bool with T < trueCount (agreeBits r),
            if AgreeOff eW Z (glue eR r (inputState W x)) then
              ‖(altProjOp E P₁ M r (E χ)).ofLp (Z ∘ eW)‖ ^ 2
            else 0 := by
        intro Z
        by_cases hA : AgreeOff eW Z (glue eR (Z ∘ eR) (inputState W x))
        · rw [hS_apply Z, ite_eq_left hA]
          by_cases hT : T < trueCount (agreeBits (Z ∘ eR))
          · rw [ite_eq_left ((hσ_iff Z hA).mpr hT), Finset.sum_eq_single (Z ∘ eR)]
            · rw [ite_eq_left hA]
            · intro r _ hr
              refine ite_eq_right fun hAr => hr (funext fun t => ?_)
              have := hAr (eR t) (heW_ne_eR t)
              rw [glue_apply_emb] at this
              exact this.symm
            · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)).elim
          · rw [ite_eq_right (mt (hσ_iff Z hA).mp hT)]
            symm
            refine Finset.sum_eq_zero fun r hr => ?_
            have hrT : T < trueCount (agreeBits r) := (Finset.mem_filter.mp hr).2
            have hne : r ≠ Z ∘ eR := fun h => hT (h ▸ hrT)
            refine ite_eq_right fun hAr => hne (funext fun t => ?_)
            have := hAr (eR t) (heW_ne_eR t)
            rw [glue_apply_emb] at this
            exact this.symm
        · rw [hS_apply Z, ite_eq_right hA, norm_zero, zero_pow (by norm_num), ite_self]
          symm
          refine Finset.sum_eq_zero fun r _ => ?_
          refine ite_eq_right fun hAr => hA ?_
          have hr_eq : Z ∘ eR = r := funext fun t => by
            have := hAr (eR t) (heW_ne_eR t)
            rwa [glue_apply_emb] at this
          rwa [hr_eq]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [sum_agreeOff_comp eW (glue eR r (inputState W x))
        (fun u => ‖(altProjOp E P₁ M r (E χ)).ofLp u‖ ^ 2), EuclideanSpace.norm_sq_eq]
    rw [show (marriottWatrousVerifier V m τ hm hτ).acceptOp x ψ' = MWOp ψ' from
      LinearMap.congr_fun hMWOp_eq ψ']
    simp only [MWOp, LinearMap.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    rfl
  -- Prove the eigenvector identity by testing against the eigenbasis of `V.acceptOp x`
  have hQ_symm : (V.acceptOp x).IsSymmetric := V.isSymmetric_acceptOp x
  let b := hQ_symm.eigenvectorBasis (finrank_qubits l)
  let μ := hQ_symm.eigenvalues (finrank_qubits l)
  have heig' : (E.toLinearMap.adjoint ∘ₗ P₁ ∘ₗ E.toLinearMap) ψ = (p : ℂ) • ψ := by
    rwa [← hQ_eq]
  apply ext_inner_left ℂ
  intro φ
  let φ' : Qubits l := φ
  let A : Qubits l →ₗ[ℂ] Qubits l := (marriottWatrousVerifier V m τ hm hτ).acceptOp x
  have hinner_A (φ₁ φ₂ : Qubits l) :
      inner ℂ φ₁ (A φ₂) =
        ∑ r : Fin M → Bool with T < trueCount (agreeBits r),
          inner ℂ (altProjOp E P₁ M r (E φ₁)) (altProjOp E P₁ M r (E φ₂)) :=
    hinner_mw φ₁ φ₂
  change inner ℂ φ' (A ψ) = inner ℂ φ' (((binomTail (m x.length) (τ x.length) p : ℝ) : ℂ) • ψ)
  rw [← b.sum_repr' φ', sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [inner_smul_left]
  congr 1
  have hbi_eig : (E.toLinearMap.adjoint ∘ₗ P₁ ∘ₗ E.toLinearMap) (b i) = (μ i : ℂ) • b i := by
    rw [← hQ_eq]
    exact hQ_symm.apply_eigenvectorBasis (finrank_qubits l) i
  -- Decompose `b i = c • ψ + w`? Even better: test `b i` directly against `ψ`!
  -- Wait: if `μ i ≠ p`, then `inner ℂ (b i) ψ = 0` so both sides are `0`!
  -- If `μ i = p`, decompose `b i = a • ψ + u` with `u ⊥ ψ` (and `u` is ALSO a `p`-eigenvector!)
  by_cases hψ0 : ψ = 0
  · subst hψ0; simp
  · let c : ℂ := inner ℂ ψ (b i) / (‖ψ‖ ^ 2 : ℂ)
    let u : Qubits l := b i - c • ψ
    have hnorm_ne : (‖ψ‖ : ℂ) ≠ 0 := by
      exact_mod_cast (norm_pos_iff.mpr hψ0).ne'
    have hu_perp : inner ℂ ψ u = 0 := by
      simp only [u, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      change inner ℂ ψ (b i) - c * ((‖ψ‖ : ℂ) ^ 2) = 0
      simp only [c]
      field_simp [hnorm_ne]
      ring
    have hbi_eq : b i = c • ψ + u := by simp [u]
    by_cases hμp : μ i = p
    · have hu_eig : (E.toLinearMap.adjoint ∘ₗ P₁ ∘ₗ E.toLinearMap) u = (p : ℂ) • u := by
        simp only [u, map_sub, map_smul, hbi_eig, heig', hμp]
        module
      rw [hbi_eq, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right,
        hinner_A u ψ, hinner_A ψ ψ]
      have hu0 : ∑ r : Fin M → Bool with T < trueCount (agreeBits r),
          inner ℂ (altProjOp E P₁ M r (E u)) (altProjOp E P₁ M r (E ψ)) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        have hperp' : inner ℂ u ψ = 0 := by
          rw [← inner_conj_symm, hu_perp, map_zero]
        exact inner_altProjOp_eigenvectors E P₁ hP₁_symm hP₁_idem hu_eig heig' hperp' M r
      have hψ_val : ∑ r : Fin M → Bool with T < trueCount (agreeBits r),
          inner ℂ (altProjOp E P₁ M r (E ψ)) (altProjOp E P₁ M r (E ψ)) =
          ((binomTail M T p : ℝ) : ℂ) * inner ℂ ψ ψ := by
        have hterm (r : Fin M → Bool) :
            inner ℂ (altProjOp E P₁ M r (E ψ)) (altProjOp E P₁ M r (E ψ)) =
              ((binomWeight M p (agreeBits r) : ℝ) : ℂ) * ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← RCLike.ofReal_pow, ← Complex.ofReal_mul]
          exact congrArg Complex.ofReal
            (norm_sq_altProjOp_eigenvector E P₁ hP₁_symm hP₁_idem heig' M r)
        simp_rw [hterm, ← Finset.sum_mul, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← RCLike.ofReal_pow]
        congr 1
        rw [← Complex.ofReal_sum]
        congr 1
        rw [binomTail_eq_sum, Finset.sum_filter, Finset.sum_filter]
        have hinj : Function.Injective (agreeBits (m := M)) := by
          intro r₁ r₂ h
          funext ⟨k, hk⟩
          induction k with
          | zero => simpa [agreeBits_zero] using congrFun h ⟨0, hk⟩
          | succ k ih =>
            have h1 := congrFun h ⟨k + 1, hk⟩
            have hp := ih (by omega)
            rw [agreeBits_succ, agreeBits_succ, hp] at h1
            cases h1a : r₁ ⟨k + 1, hk⟩ <;> cases h2a : r₂ ⟨k + 1, hk⟩ <;>
              cases h2b : r₂ ⟨k, by omega⟩ <;> simp [h1a, h2a, h2b] at h1 ⊢
        exact Fintype.sum_equiv
          (Equiv.ofBijective agreeBits (Finite.injective_iff_bijective.mp hinj)) _ _ fun _ => rfl
      have hu_rhs : inner ℂ u ψ = 0 := by rw [← inner_conj_symm, hu_perp, map_zero]
      rw [hu0, hψ_val, hu_rhs, mul_zero, add_zero]
    · have hperp_bi : inner ℂ (b i) ψ = 0 := by
        have h1 : inner ℂ (V.acceptOp x (b i)) ψ = inner ℂ (b i) (V.acceptOp x ψ) :=
          hQ_symm (b i) ψ
        rw [hQ_symm.apply_eigenvectorBasis (finrank_qubits l) i, heig,
          inner_smul_left, inner_smul_right] at h1
        simp only [RCLike.conj_ofReal] at h1
        have hsub : ((μ i - p : ℝ) : ℂ) * inner ℂ (b i) ψ = 0 := by
          push_cast; linear_combination h1
        exact (mul_eq_zero.mp hsub).resolve_left (by exact_mod_cast sub_ne_zero.mpr hμp)
      rw [hinner_A (b i) ψ, inner_smul_right, hperp_bi, mul_zero]
      refine Finset.sum_eq_zero fun r _ =>
        inner_altProjOp_eigenvectors E P₁ hP₁_symm hP₁_idem hbi_eig heig' hperp_bi M r

/-- **Exact eigenvalue amplification theorem for Marriott–Watrous**: the `i`-th decreasingly sorted
eigenvalue of `(marriottWatrousVerifier V m τ).acceptOp x` equals
`binomTail (m x.length) (τ x.length) (λ_i(V.acceptOp x))`. -/
theorem eigenvalues_marriottWatrous (V : UniformPhaseVerifierFamily) (m τ : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hτ : ComputableInPolyTime τ encUnary encUnary) (x : List Bool)
    (i : Fin (2 ^ V.witnessLength x.length)) :
    ((marriottWatrousVerifier V m τ hm hτ).isSymmetric_acceptOp x).eigenvalues
        (finrank_qubits (V.witnessLength x.length)) i =
      binomTail (m x.length) (τ x.length)
        ((V.isSymmetric_acceptOp x).eigenvalues (finrank_qubits (V.witnessLength x.length)) i) := by
  let l := V.witnessLength x.length
  let hQ := V.isSymmetric_acceptOp x
  let hQ' := (marriottWatrousVerifier V m τ hm hτ).isSymmetric_acceptOp x
  let b := hQ.eigenvectorBasis (finrank_qubits l)
  let μ := hQ.eigenvalues (finrank_qubits l)
  have hμ_bounds (j : Fin (2 ^ l)) : 0 ≤ μ j ∧ μ j ≤ 1 := by
    have hnorm : ‖b j‖ = 1 := b.orthonormal.1 j
    have heq : μ j = V.acceptProb x (b j) := by
      rw [← V.re_inner_acceptOp x (b j), hQ.apply_eigenvectorBasis (finrank_qubits l) j,
        inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hnorm, RCLike.ofReal_one, one_pow,
        mul_one, RCLike.ofReal_re]
    rw [heq]
    exact ⟨V.acceptProb_nonneg x (b j), by simpa [hnorm] using V.acceptProb_le x (b j)⟩
  have hanti : Antitone (fun j => binomTail (m x.length) (τ x.length) (μ j)) := by
    intro j₁ j₂ hj
    exact binomTail_mono (hμ_bounds j₂).1 (hQ.eigenvalues_antitone (finrank_qubits l) hj)
      (hμ_bounds j₁).2
  have heig_all (j : Fin (2 ^ l)) :
      (marriottWatrousVerifier V m τ hm hτ).acceptOp x (b j) =
        ((binomTail (m x.length) (τ x.length) (μ j) : ℝ) : ℂ) • b j :=
    acceptOp_marriottWatrous_apply_eigenvector V m τ hm hτ x
      (hQ.apply_eigenvectorBasis (finrank_qubits l) j)
  exact congrFun (hQ'.eigenvalues_eq_of_eigenbasis (finrank_qubits l) b hanti heig_all) i

/-- **Top eigenvalue under Marriott–Watrous amplification**. -/
theorem topEigenvalue_marriottWatrous (V : UniformPhaseVerifierFamily) (m τ : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hτ : ComputableInPolyTime τ encUnary encUnary) (x : List Bool) :
    topEigenvalue ((marriottWatrousVerifier V m τ hm hτ).isSymmetric_acceptOp x) =
      binomTail (m x.length) (τ x.length) (topEigenvalue (V.isSymmetric_acceptOp x)) :=
  eigenvalues_marriottWatrous V m τ hm hτ x ⟨0, Nat.two_pow_pos _⟩

/-- **Second eigenvalue under Marriott–Watrous amplification** (for `l ≥ 1`, and `0` when `l = 0`).
-/
theorem secondEigenvalue_marriottWatrous (V : UniformPhaseVerifierFamily) (m τ : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hτ : ComputableInPolyTime τ encUnary encUnary) (x : List Bool) :
    secondEigenvalue ((marriottWatrousVerifier V m τ hm hτ).isSymmetric_acceptOp x) =
      if 1 < 2 ^ V.witnessLength x.length then
        binomTail (m x.length) (τ x.length) (secondEigenvalue (V.isSymmetric_acceptOp x))
      else 0 := by
  by_cases h : 1 < 2 ^ V.witnessLength x.length
  · have h' : 1 < 2 ^ (marriottWatrousVerifier V m τ hm hτ).witnessLength x.length := by
      simpa using h
    rw [ite_eq_left h, secondEigenvalue_eq_of_one_lt _ h', secondEigenvalue_eq_of_one_lt _ h]
    exact eigenvalues_marriottWatrous V m τ hm hτ x ⟨1, h⟩
  · have h' : ¬ 1 < 2 ^ (marriottWatrousVerifier V m τ hm hτ).witnessLength x.length := by
      simpa using h
    rw [ite_eq_right h, secondEigenvalue_eq_zero_of_not_one_lt _ h']

end MarriottWatrousSpectral

end Papers.arxiv_0810_4840
