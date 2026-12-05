module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Ren, Ni Cao, "Finding Short Cycles in
   an Embedded Graph in Polynomial Time", arXiv:0807.1620, https://arxiv.org/abs/0807.1620.
   Original paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0807_1620.PolyTime
public import Papers.arxiv_0807_1620.ProjectivePlane

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Corollary: Polynomial-Time Shortest Contractible Cycle in the Projective Plane

This module proves the unconditional **Corollary** of Han Ren and Ni Cao (`arXiv:0807.1620`,
Section 1, `main.tex:166-168`), combining:
- `PolyTime.lean`: deterministic polynomial-time computability
  (`Computability.ComputableInPolyTime`) and unconditional Theorem B correctness of
  `findShortestTwosidedMask`; and
- `ProjectivePlane.lean`: covering monodromy of `TauCeti.RealProjectiveSpace.mk 2 : S² → RP²`
  showing that for any drawing `Φ : RP2Drawing G`, a simple cycle is `Φ.toScheme`-twosided if and
  only if it is contractible in `TauCeti.RealProjectiveSpace 2` (`RP2Drawing.IsContractibleCycle`).

## Source correspondence

`main.tex` (`arXiv:0807.1620`, Section 1):
* Corollary (`166-168`): *"There is a polynomially bounded algorithm to find a shortest
  contractible cycle in an embedded graph in the projective plane."*
-/

public section

namespace Papers.arxiv_0807_1620

open Computability SimpleGraph TauCeti

/-! ### 1. Unconditional Projective-Plane Corollary -/

section ProjectivePlaneCorollary

/-- Unconditional correctness of `findShortestTwosidedMask` for contractible cycles of any
projective-plane drawing `Φ : RP2Drawing G` on a connected finite graph `G : SimpleGraph (Fin n)`.
When a contractible simple cycle exists, the output mask encodes a shortest contractible cycle
`Φ.IsShortestContractible γ`; otherwise it returns `none`. -/
theorem findShortestTwosidedMask_rp2_correct {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (Φ : RP2Drawing G) :
    match findShortestTwosidedMask n (encodeFinGraphMask ⟨n, G⟩) (negMaskOfScheme n Φ.toScheme) with
    | none => ¬ ∃ γ : SimpleCycle G, Φ.IsContractibleCycle γ
    | some m => ∃ γ : SimpleCycle G,
        m = finsetToEdgeMask n γ.edges ∧ Φ.IsShortestContractible γ := by
  classical
  have hB := findShortestTwosidedMask_correct hG Φ.toScheme
  rw [← encodeFinGraphMask_eq_adjMaskOfSimpleGraph n G] at hB
  cases hres :
      findShortestTwosidedMask n (encodeFinGraphMask ⟨n, G⟩) (negMaskOfScheme n Φ.toScheme) with
  | none =>
    rw [hres] at hB
    rintro ⟨γ, hγ⟩
    exact hB ⟨γ, (Φ.isTwosided_iff_isContractibleCycle γ).mpr hγ⟩
  | some m =>
    rw [hres] at hB
    obtain ⟨γ, hm, hshort⟩ := hB
    exact ⟨γ, hm, (Φ.isShortestTwosided_iff_isShortestContractible γ).mp hshort⟩

/-- **Corollary (`arXiv:0807.1620`, Section 1, `main.tex:166-168`)**: there exists a deterministic
polynomial-time algorithm (`Computability.ComputableInPolyTime`) taking a finite graph and its
combinatorial embedding scheme `(G, Π)` (under the canonical injective encodings
`encodeEmbeddedFinGraph` and `encodeOptionMask`) that, for every connected finite graph
`G : SimpleGraph (Fin n)` and every projective-plane drawing `Φ : RP2Drawing G` in
`TauCeti.RealProjectiveSpace 2` inducing `Φ.toScheme`, decides whether `G` has a contractible
simple cycle under `Φ` and outputs the edge mask of a shortest contractible simple cycle whenever
one exists. -/
theorem corollary_shortestContractible_rp2 :
    ∃ findContractible : EmbeddedFinGraph → Option (List Bool),
      ComputableInPolyTime encodeEmbeddedFinGraph encodeOptionMask findContractible ∧
      (∀ {n : ℕ} {G : SimpleGraph (Fin n)}
        (_hG : G.Connected) (Φ : RP2Drawing G),
        match findContractible ⟨⟨n, G⟩, Φ.toScheme⟩ with
        | none => ¬ ∃ γ : SimpleCycle G, Φ.IsContractibleCycle γ
        | some m => ∃ γ : SimpleCycle G,
            m = finsetToEdgeMask n γ.edges ∧ Φ.IsShortestContractible γ) :=
  ⟨fun E ↦ findShortestTwosidedMask E.1.1 (encodeFinGraphMask E.1) (negMaskOfScheme E.1.1 E.2),
    findShortestTwosidedMask_scheme_computableInPolyTime,
    fun hG Φ ↦ findShortestTwosidedMask_rp2_correct hG Φ⟩

/-- Specialization of `corollary_shortestContractible_rp2` phrased explicitly via the decoded
`Option (SimpleCycle G)` interface `corollary_shortestContractible_rp2_of_theoremB`: any choice
decoding `some m` into the unique `SimpleCycle G` with edge mask `m` satisfies the abstract
Theorem B-to-contractible specification. -/
theorem findShortestTwosidedMask_rp2_decoded_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (Φ : RP2Drawing G) :
    ∃ found : Option (SimpleCycle G),
      (found.map (fun γ ↦ finsetToEdgeMask n γ.edges) =
        findShortestTwosidedMask n (encodeFinGraphMask ⟨n, G⟩)
          (negMaskOfScheme n Φ.toScheme)) ∧
      ((∃ γ : SimpleCycle G, Φ.IsContractibleCycle γ) ↔ found.isSome) ∧
      ∀ γ : SimpleCycle G, found = some γ → Φ.IsShortestContractible γ := by
  classical
  have hcorr := findShortestTwosidedMask_rp2_correct hG Φ
  cases hres :
      findShortestTwosidedMask n (encodeFinGraphMask ⟨n, G⟩) (negMaskOfScheme n Φ.toScheme) with
  | none =>
    rw [hres] at hcorr
    refine ⟨none, by simp, ⟨fun hex ↦ (hcorr hex).elim, fun hs ↦ by simp at hs⟩,
      fun _ h ↦ by cases h⟩
  | some m =>
    rw [hres] at hcorr
    obtain ⟨γ₀, hm₀, hshort₀⟩ := hcorr
    refine ⟨some γ₀, by simp [hm₀],
      ⟨fun _ ↦ rfl, fun _ ↦ ⟨γ₀, ((Φ.isShortestContractible_def _).mp hshort₀).1⟩⟩,
      fun γ h ↦ ?_⟩
    cases h
    exact hshort₀

end ProjectivePlaneCorollary

/-! ### 2. Concrete End-to-End Non-Vacuity Witnesses -/

section CorollaryWitnesses

/-- End-to-end non-vacuity check on `rp2C6ChordDrawing`
($C_6 + \{0, 3\} \hookrightarrow \mathbb{RP}^2$):
1. `rp2C6ChordDrawing` is a crossing-free topological embedding of the connected graph
   `rp2C6ChordGraph`;
2. `findShortestTwosidedMask` outputs `some m` encoding a shortest contractible cycle `γ` of length
   `6` (`rp2C6Cycle.length = 6`), avoiding both shorter `4`-cycles (`rp2FourCycleUpper` and
   `rp2FourCycleLower`, which are non-contractible in `RealProjectiveSpace 2`). -/
theorem rp2C6ChordDrawing_corollary_witness :
    rp2C6ChordDrawing.IsTopologicalEmbedding ∧
      rp2C6ChordGraph.Connected ∧
      ¬ rp2C6ChordDrawing.IsContractibleCycle rp2FourCycleUpper ∧
      ¬ rp2C6ChordDrawing.IsContractibleCycle rp2FourCycleLower ∧
      rp2FourCycleUpper.length = 4 ∧
      ∃ m : List Bool,
        findShortestTwosidedMask 6 (encodeFinGraphMask ⟨6, rp2C6ChordGraph⟩)
          (negMaskOfScheme 6 rp2C6ChordDrawing.toScheme) = some m ∧
        ∃ γ : SimpleCycle rp2C6ChordGraph,
          m = finsetToEdgeMask 6 γ.edges ∧
          rp2C6ChordDrawing.IsShortestContractible γ ∧ γ.length = 6 := by
  classical
  obtain ⟨hemb, _, hu, hl, hshort6, _⟩ := exists_rp2Drawing_c6Chord_contractible_witness
  have hu_nc : ¬ rp2C6ChordDrawing.IsContractibleCycle rp2FourCycleUpper := fun h ↦
    hu ((rp2C6ChordDrawing.isContractibleCycle_ofWalk_iff
      rp2FourCycleUpperWalk_isCycle rp2FourCycleUpper_def.symm).mp h)
  have hl_nc : ¬ rp2C6ChordDrawing.IsContractibleCycle rp2FourCycleLower := fun h ↦
    hl ((rp2C6ChordDrawing.isContractibleCycle_ofWalk_iff
      rp2FourCycleLowerWalk_isCycle rp2FourCycleLower_def.symm).mp h)
  have hlen4 : rp2FourCycleUpper.length = 4 := rp2FourCycleUpper_length
  have hlen6 : rp2C6Cycle.length = 6 := rp2C6Cycle_length
  have hcorr := findShortestTwosidedMask_rp2_correct rp2C6ChordGraph_connected rp2C6ChordDrawing
  cases hres : findShortestTwosidedMask 6 (encodeFinGraphMask ⟨6, rp2C6ChordGraph⟩)
      (negMaskOfScheme 6 rp2C6ChordDrawing.toScheme) with
  | none =>
    rw [hres] at hcorr
    exact (hcorr ⟨rp2C6Cycle, ((rp2C6ChordDrawing.isShortestContractible_def _).mp hshort6).1⟩).elim
  | some m =>
    rw [hres] at hcorr
    obtain ⟨γ, hm, hγ_short⟩ := hcorr
    have hle1 : γ.length ≤ rp2C6Cycle.length :=
      ((rp2C6ChordDrawing.isShortestContractible_def _).mp hγ_short).2
        rp2C6Cycle ((rp2C6ChordDrawing.isShortestContractible_def _).mp hshort6).1
    have hle2 : rp2C6Cycle.length ≤ γ.length :=
      ((rp2C6ChordDrawing.isShortestContractible_def _).mp hshort6).2
        γ ((rp2C6ChordDrawing.isShortestContractible_def _).mp hγ_short).1
    exact ⟨hemb, rp2C6ChordGraph_connected, hu_nc, hl_nc, hlen4, m, rfl, γ, hm, hγ_short,
      by omega⟩

/-- End-to-end non-vacuity check on `k4UpperCapRP2Drawing` ($K_4 \hookrightarrow \mathbb{RP}^2$ in
the upper hemisphere): `findShortestTwosidedMask` returns `some m` encoding a shortest contractible
cycle of length `3`. -/
theorem k4UpperCapRP2Drawing_corollary_witness :
    ∃ m : List Bool,
      findShortestTwosidedMask 4 (encodeFinGraphMask ⟨4, (⊤ : SimpleGraph (Fin 4))⟩)
        (negMaskOfScheme 4 k4UpperCapRP2Drawing.toScheme) = some m ∧
      ∃ γ : SimpleCycle (⊤ : SimpleGraph (Fin 4)),
        m = finsetToEdgeMask 4 γ.edges ∧
        k4UpperCapRP2Drawing.IsShortestContractible γ ∧ γ.length = 3 := by
  classical
  let htri_w : (⊤ : SimpleGraph (Fin 4)).Walk 0 0 :=
    Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
      (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 2)
        (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 2 0) .nil))
  have htri_cyc : htri_w.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    exact ⟨by simp [htri_w], by simp [htri_w], by simp [htri_w]⟩
  let γ₃ : SimpleCycle (⊤ : SimpleGraph (Fin 4)) := SimpleCycle.ofWalk htri_w htri_cyc
  have hγ₃_len : γ₃.length = 3 := by rw [SimpleCycle.length_ofWalk]; rfl
  have hconn : (⊤ : SimpleGraph (Fin 4)).Connected := SimpleGraph.connected_top
  have hall := completeGraphFin4_rp2_and_surfaceEmbedding.2.2.2.2
  have hcorr := findShortestTwosidedMask_rp2_correct hconn k4UpperCapRP2Drawing
  cases hres : findShortestTwosidedMask 4 (encodeFinGraphMask ⟨4, (⊤ : SimpleGraph (Fin 4))⟩)
      (negMaskOfScheme 4 k4UpperCapRP2Drawing.toScheme) with
  | none =>
    rw [hres] at hcorr
    exact (hcorr ⟨γ₃, hall γ₃⟩).elim
  | some m =>
    rw [hres] at hcorr
    obtain ⟨γ, hm, hγ_short⟩ := hcorr
    have hle1 : γ.length ≤ γ₃.length :=
      ((k4UpperCapRP2Drawing.isShortestContractible_def _).mp hγ_short).2 γ₃ (hall γ₃)
    have hge3 : 3 ≤ γ.length := γ.three_le_length
    exact ⟨m, rfl, γ, hm, hγ_short, by omega⟩

end CorollaryWitnesses

end Papers.arxiv_0807_1620
