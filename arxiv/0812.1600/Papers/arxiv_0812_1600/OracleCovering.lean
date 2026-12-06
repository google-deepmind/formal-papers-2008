module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Montalban, Theodore A. Slaman,
   "K-trivials are NCR", arXiv:0812.1600v1, https://arxiv.org/abs/0812.1600v1. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.AlgorithmicRandomness.KTrivial
public import PaperLib.Computability.AlgorithmicRandomness.OracleTest
public import Papers.arxiv_0812_1600.Defs

import PaperLib.Computability.AlgorithmicRandomness.KTrivialLowness

/-!
# K-Triviality and George Barmpalias's Uniform Oracle Covering Proof

This module formalizes Subsection 1.2 of Antonio Montalbán and Theodore A. Slaman,
*K-trivials are NCR* (`arXiv:0812.1600v1`), under standard Lean axioms together with the
published Nies and Kjos-Hanssen–Nies megatheorems registered in
`PaperLib.Computability.AlgorithmicRandomness.KTrivialLowness`:

- Oracle-set and test-slice bridges (`boolSeqSet_oracle_eq`,
  `isUniformOracleCEOpenSeq_of_isRelTest`, `exists_isRelTest_of_isUniformOracleCEOpenSeq`,
  `passesTest_iff_notMem_iInter`) connecting `IsRelTest` from `Defs.lean` with
  `Computability.IsUniformOracleCEOpenSeq`.
- Prefix-complexity characterization of `K`-triviality (`isKTrivial_iff_def18`, Definition 1.8)
  and computably enumerable `K`-trivial Turing covering (`exists_ce_isKTrivial_computes`,
  Theorem 1.9, Nies strengthening Chaitin).
- George Barmpalias's complete proof of Theorem 1.10
  (`exists_computable_and_ceOpen_cover_of_isKTrivial`), formalizing level-ignoring single-oracle
  codes (`ignoreLevelCode`, `ignoreLevelIndex`), the stage-trimmed oracle Martin-Löf test
  `barmpaliasTrimmedTest`, the universal-test dichotomy (`universalOracleMLTest_dichotomy`), and
  the uniform $\Sigma^0_1$ covering theorem.
- Specialization (`exists_universal_ceOpen_cover_of_isKTrivial`) to the canonical universal
  enumeration `Computability.universalOracleCEOpenFamily` with dyadic measure slack and a
  primitive-recursive monotone stage enumeration of `V` for the proof of Theorem 2.1.
-/

public section

namespace Papers.arxiv_0812_1600

open scoped ENNReal
open PaperLib.Computability

/-! ### Oracle and Test-Slice Bridges -/

/-- The oracle of `Computability.boolSeqSet Z` coincides with `{k : ℕ | Z k = true}.oracle`. -/
@[simp, grind =]
lemma boolSeqSet_oracle_eq (Z : ℕ → Bool) :
    (Computability.boolSeqSet Z).oracle = {k : ℕ | Z k = true}.oracle := by
  rw [Computability.boolSeqSet_def]

/-- Every `Z`-r.e. test `W` induces a uniformly `Z`-c.e. open sequence `n ↦ [W_n]` in Cantor
space. -/
theorem isUniformOracleCEOpenSeq_of_isRelTest {Z : ℕ → Bool} {W : Set (ℕ × List Bool)}
    (hW : IsRelTest Z W) :
    Computability.IsUniformOracleCEOpenSeq Z (fun n ↦ cylinderOpenSet (testSlice W n)) := by
  rw [isRelTest_iff, ← boolSeqSet_oracle_eq Z] at hW
  refine Computability.isUniformOracleCEOpenSeq_iff.mpr ⟨(· ∈ W), hW, fun n ↦ ?_⟩
  rw [cylinderOpenSet_def]
  ext X
  simp [mem_testSlice_iff]

/-- Every uniformly `Z`-c.e. open sequence `V` arises as `n ↦ [W_n]` for a `Z`-r.e. test `W`. -/
theorem exists_isRelTest_of_isUniformOracleCEOpenSeq {Z : ℕ → Bool}
    {V : ℕ → Set (ℕ → Bool)} (hV : Computability.IsUniformOracleCEOpenSeq Z V) :
    ∃ W : Set (ℕ × List Bool),
      IsRelTest Z W ∧ ∀ n : ℕ, V n = cylinderOpenSet (testSlice W n) := by
  obtain ⟨R, hR, hVEq⟩ := Computability.isUniformOracleCEOpenSeq_iff.mp hV
  refine ⟨{p : ℕ × List Bool | R p}, ?_, fun n ↦ ?_⟩
  · rw [isRelTest_iff, ← boolSeqSet_oracle_eq Z]
    exact hR
  · rw [hVEq n, cylinderOpenSet_def]
    ext X
    simp [mem_testSlice_iff]

/-- Passing a test `W` holds iff `X` avoids the intersection `⋂ n, [W_n]`. -/
theorem passesTest_iff_notMem_iInter {X : ℕ → Bool} {W : Set (ℕ × List Bool)} :
    PassesTest X W ↔ X ∉ ⋂ n : ℕ, cylinderOpenSet (testSlice W n) := by
  rw [passesTest_iff, Set.mem_iInter, not_forall]

/-! ### K-Triviality and Computably Enumerable Covering -/

/-- A binary sequence `X : ℕ → Bool` is `K`-trivial iff there exists a constant `k` such that
`K(X ↾ ℓ) ≤ K(0^ℓ) + k` for every length `ℓ : ℕ`. -/
theorem isKTrivial_iff_def18 {X : ℕ → Bool} :
    Computability.IsKTrivial X ↔
      ∃ k : ℕ, ∀ ℓ : ℕ,
        Computability.prefixComplexity (Computability.prefixWord X ℓ) ≤
          Computability.prefixComplexity (List.replicate ℓ false) + k :=
  Computability.isKTrivial_iff

/-- If `X` is `K`-trivial, then there exists a computably enumerable `K`-trivial sequence `A`
whose set oracle computes `X`. -/
theorem exists_ce_isKTrivial_computes {X : ℕ → Bool} (hX : Computability.IsKTrivial X) :
    ∃ A : ℕ → Bool, REPred (fun n : ℕ ↦ A n = true) ∧ Computability.IsKTrivial A ∧
      TuringReducible {n : ℕ | X n = true}.oracle {n : ℕ | A n = true}.oracle := by
  obtain ⟨A, hAce, hAK, hred⟩ := Computability.nies_ce_ktrivial_cover hX
  rw [boolSeqSet_oracle_eq, boolSeqSet_oracle_eq] at hred
  exact ⟨A, hAce, hAK, hred⟩

/-! ### George Barmpalias's Uniform Oracle Covering Construction -/

/-- Single-oracle program transformer projecting a paired natural input `Nat.pair a b` onto its
second component `b` before running `d`. -/
def ignoreLevelCode (d : TauCeti.Oracle.Single.Code) : TauCeti.Oracle.Single.Code :=
  d.comp .right

/-- Definitional equation for `ignoreLevelCode`. -/
lemma ignoreLevelCode_def (d : TauCeti.Oracle.Single.Code) :
    ignoreLevelCode d = d.comp .right := by
  rfl

/-- `ignoreLevelCode` is primitive recursive. -/
theorem primrec_ignoreLevelCode : Primrec ignoreLevelCode :=
  TauCeti.Oracle.Single.Code.primrec₂_comp.comp Primrec.id
    (Primrec.const TauCeti.Oracle.Single.Code.right)

/-- Evaluating `ignoreLevelCode d` on `Nat.pair a b` ignores `a` and evaluates `d` on `b` against
any oracle `O`. -/
@[simp, grind =]
theorem eval_ignoreLevelCode_pair (O : ℕ →. ℕ) (d : TauCeti.Oracle.Single.Code) (a b : ℕ) :
    TauCeti.Oracle.Single.Code.eval O (ignoreLevelCode d) (Nat.pair a b) =
      TauCeti.Oracle.Single.Code.eval O d b := by
  simp only [ignoreLevelCode_def, TauCeti.Oracle.Single.Code.eval_comp,
    TauCeti.Oracle.Single.Code.eval_right, Nat.unpair_pair]
  exact Part.bind_some b _

/-- Evaluating `ignoreLevelCode d` on `encode (r, σ)` ignores the level `r` and runs `d` on
`encode σ` against any oracle `O`. -/
theorem eval_ignoreLevelCode (O : ℕ →. ℕ) (d : TauCeti.Oracle.Single.Code) (r : ℕ)
    (σ : List Bool) :
    TauCeti.Oracle.Single.Code.eval O (ignoreLevelCode d) (Encodable.encode (r, σ)) =
      TauCeti.Oracle.Single.Code.eval O d (Encodable.encode σ) := by
  simp

/-- Gödel index `encode (ignoreLevelCode (c e))` assigning to index `e` of an oracle $\Sigma^0_1$
family the code index of its constant-in-level sequence. -/
def ignoreLevelIndex (c : ℕ → TauCeti.Oracle.Single.Code) (e : ℕ) : ℕ :=
  Encodable.encode (ignoreLevelCode (c e))

/-- Definitional equation for `ignoreLevelIndex`. -/
lemma ignoreLevelIndex_def (c : ℕ → TauCeti.Oracle.Single.Code) (e : ℕ) :
    ignoreLevelIndex c e = Encodable.encode (ignoreLevelCode (c e)) := by
  rfl

/-- If `c : ℕ → TauCeti.Oracle.Single.Code` is computable, then `ignoreLevelIndex c` is
computable. -/
theorem computable_ignoreLevelIndex {c : ℕ → TauCeti.Oracle.Single.Code} (hc : Computable c) :
    Computable (ignoreLevelIndex c) :=
  (Primrec.encode.comp primrec_ignoreLevelCode).to_comp.comp hc

/-- Decoding `ignoreLevelIndex c e` recovers `ignoreLevelCode (c e)`. -/
@[simp, grind =]
theorem ofNat_ignoreLevelIndex (c : ℕ → TauCeti.Oracle.Single.Code) (e : ℕ) :
    Denumerable.ofNat TauCeti.Oracle.Single.Code (ignoreLevelIndex c e) =
      ignoreLevelCode (c e) := by
  rw [ignoreLevelIndex_def, Denumerable.ofNat_encode]

/-- Stage-trimmed oracle Martin-Löf test `M_i^Z` trimming the `e`-th oracle $\Sigma^0_1$ class at
dyadic measure threshold `2^{-(i+1)}`. -/
def barmpaliasTrimmedTest (c : ℕ → TauCeti.Oracle.Single.Code) (e i : ℕ) (Z : ℕ → Bool) :
    Set (ℕ → Bool) :=
  Computability.oracleTrimmedOpenSet Z (ignoreLevelIndex c e) (i + 1)

/-- Definitional equation for `barmpaliasTrimmedTest`. -/
lemma barmpaliasTrimmedTest_def (c : ℕ → TauCeti.Oracle.Single.Code) (e i : ℕ)
    (Z : ℕ → Bool) :
    barmpaliasTrimmedTest c e i Z =
      Computability.oracleTrimmedOpenSet Z (ignoreLevelIndex c e) (i + 1) := by
  rfl

/-- Sharp measure bound `λ(M_i^Z) ≤ 2^{-(i+1)}` for `barmpaliasTrimmedTest`. -/
theorem fairCoinMeasure_barmpaliasTrimmedTest_le (c : ℕ → TauCeti.Oracle.Single.Code)
    (e i : ℕ) (Z : ℕ → Bool) :
    Computability.fairCoinMeasure (barmpaliasTrimmedTest c e i Z) ≤ (2 : ℝ≥0∞)⁻¹ ^ (i + 1) := by
  rw [barmpaliasTrimmedTest_def]
  exact Computability.fairCoinMeasure_oracleTrimmedOpenSet_le Z (ignoreLevelIndex c e) (i + 1)

/-- For every code sequence `c`, index `e`, and oracle `Z`, `i ↦ barmpaliasTrimmedTest c e i Z` is
an oracle Martin-Löf test relative to `Z`. -/
theorem isOracleMartinLofTest_barmpaliasTrimmedTest (c : ℕ → TauCeti.Oracle.Single.Code)
    (e : ℕ) (Z : ℕ → Bool) :
    Computability.IsOracleMartinLofTest Z (fun i ↦ barmpaliasTrimmedTest c e i Z) := by
  let n := ignoreLevelIndex c e
  refine Computability.isOracleMartinLofTest_iff.mpr ⟨?_, fun i ↦ ?_⟩
  · have hmemPrim : PrimrecPred (fun q : List Bool × List (List Bool) ↦ q.1 ∈ q.2) :=
      ((PrimrecRel.exists_mem_list Primrec.eq).comp Primrec.snd Primrec.fst).of_eq fun _ ↦ by simp
    have hidx : Primrec (fun x : (ℕ × List Bool) × ℕ ↦ ((n, x.1.1 + 1), x.2)) :=
      ((Primrec.const n).pair (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))).pair Primrec.snd
    have hlist : ComputableIn {(Computability.boolSeqSet Z).oracle}
        (fun x : (ℕ × List Bool) × ℕ ↦
          Computability.oracleTrimmedStageList Z n (x.1.1 + 1) x.2) :=
      (Computability.computableIn_oracleTrimmedStageList Z).comp hidx.computableIn
    have hcp : ComputablePredIn {(Computability.boolSeqSet Z).oracle}
        (fun x : (ℕ × List Bool) × ℕ ↦
          x.1.2 ∈ Computability.oracleTrimmedStageList Z n (x.1.1 + 1) x.2) :=
      (ComputablePred.computablePredIn hmemPrim.computablePred).preimage
        (((Primrec.snd.comp Primrec.fst).computableIn).pair hlist)
    refine Computability.isUniformOracleCEOpenSeq_iff.mpr ⟨_, hcp.rePredIn_exists_nat, fun i ↦ ?_⟩
    rw [barmpaliasTrimmedTest_def, Computability.oracleTrimmedOpenSet_def]
    ext X
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨s, σ, hs, hX⟩ ↦ ⟨σ, ⟨s, hs⟩, hX⟩, fun ⟨σ, ⟨s, hs⟩, hX⟩ ↦ ⟨s, σ, hs, hX⟩⟩
  · exact (fairCoinMeasure_barmpaliasTrimmedTest_le c e i Z).trans
      (pow_le_pow_right_of_le_one' (by norm_num) (Nat.le_succ i))

/-- Whenever `U e Z` is enumerated by `c e` and satisfies `λ(U e Z) ≤ 2^{-(i+1)}`, stage trimming
halts without truncation and `barmpaliasTrimmedTest c e i Z = U e Z`. -/
theorem barmpaliasTrimmedTest_eq_of_measure_le {U : ℕ → (ℕ → Bool) → Set (ℕ → Bool)}
    {c : ℕ → TauCeti.Oracle.Single.Code} {e i : ℕ} {Z : ℕ → Bool}
    (hUEq : U e Z = ⋃ (σ : List Bool)
      (_ : (TauCeti.Oracle.Single.Code.eval (Computability.boolSeqSet Z).oracle (c e)
        (Encodable.encode σ)).Dom), PiNat.wordCylinder σ)
    (hmeas : Computability.fairCoinMeasure (U e Z) ≤ (2 : ℝ≥0∞)⁻¹ ^ (i + 1)) :
    barmpaliasTrimmedTest c e i Z = U e Z := by
  have huntrim : (⋃ (σ : List Bool)
      (_ : (TauCeti.Oracle.Single.Code.eval (Computability.boolSeqSet Z).oracle
        (Denumerable.ofNat TauCeti.Oracle.Single.Code (ignoreLevelIndex c e))
        (Encodable.encode (i + 1, σ))).Dom), PiNat.wordCylinder σ) = U e Z := by
    rw [hUEq]
    ext X
    simp
  rw [barmpaliasTrimmedTest_def,
    Computability.oracleTrimmedOpenSet_eq_of_measure_le (huntrim.symm ▸ hmeas), huntrim]

/-- At level `f(e) = i₀ + ignoreLevelIndex c e`, `barmpaliasTrimmedTest c e (f e) Z` is contained
in `universalOracleMLTest Z i₀` for every `i₀, e : ℕ` and every oracle `Z : ℕ → Bool`. -/
theorem barmpaliasTrimmedTest_subset_universalOracleMLTest
    (c : ℕ → TauCeti.Oracle.Single.Code) (i₀ e : ℕ) (Z : ℕ → Bool) :
    barmpaliasTrimmedTest c e (i₀ + ignoreLevelIndex c e) Z ⊆
      Computability.universalOracleMLTest Z i₀ := by
  rw [barmpaliasTrimmedTest_def]
  exact Computability.oracleTrimmedOpenSet_subset_universalOracleMLTest Z i₀
    (ignoreLevelIndex c e)

/-- For any uniform oracle $\Sigma^0_1$ family `U` and any level `i₀ : ℕ` of the universal oracle
Martin-Löf test, there exists a computable function `g₀ : ℕ → ℕ` such that for each `e : ℕ`,
either some oracle `Z` has `λ(U e Z) ≥ 2^{-(g₀ e + 1)}` or `U e Z ⊆ universalOracleMLTest Z i₀`
for every oracle `Z`. -/
theorem universalOracleMLTest_dichotomy
    {U : ℕ → (ℕ → Bool) → Set (ℕ → Bool)}
    (hU : Computability.IsUniformOracleCEOpenFamily U) (i₀ : ℕ) :
    ∃ g₀ : ℕ → ℕ, Computable g₀ ∧
      ∀ e : ℕ,
        (∃ Z : ℕ → Bool,
          (2 : ℝ≥0∞)⁻¹ ^ (g₀ e + 1) ≤ Computability.fairCoinMeasure (U e Z)) ∨
          (∀ Z : ℕ → Bool, U e Z ⊆ Computability.universalOracleMLTest Z i₀) := by
  obtain ⟨c, hc, hUEq⟩ := Computability.isUniformOracleCEOpenFamily_iff.mp hU
  let g₀ : ℕ → ℕ := fun e ↦ i₀ + ignoreLevelIndex c e
  have hg₀ : Computable g₀ :=
    Primrec.nat_add.to_comp.comp (Computable.const i₀) (computable_ignoreLevelIndex hc)
  refine ⟨g₀, hg₀, fun e ↦ ?_⟩
  by_cases hex :
      ∃ Z : ℕ → Bool, (2 : ℝ≥0∞)⁻¹ ^ (g₀ e + 1) ≤ Computability.fairCoinMeasure (U e Z)
  · exact Or.inl hex
  · refine Or.inr fun Z ↦ ?_
    push Not at hex
    have hle : Computability.fairCoinMeasure (U e Z) ≤ (2 : ℝ≥0∞)⁻¹ ^ (g₀ e + 1) := (hex Z).le
    rw [← barmpaliasTrimmedTest_eq_of_measure_le (hUEq e Z) hle]
    exact barmpaliasTrimmedTest_subset_universalOracleMLTest c i₀ e Z

/-- If `X` is `K`-trivial and `U` is a uniform oracle $\Sigma^0_1$ family, there exist a
computable function `g : ℕ → ℕ` and a $\Sigma^0_1$ open set `V ⊆ ℕ → Bool` of uniform measure
strictly less than `1` such that for every `e : ℕ`, if `λ(U e Z) < 2^{-g(e)}` for every oracle
`Z`, then `U e X ⊆ V`. -/
theorem exists_computable_and_ceOpen_cover_of_isKTrivial
    {X : ℕ → Bool} (hX : Computability.IsKTrivial X)
    {U : ℕ → (ℕ → Bool) → Set (ℕ → Bool)}
    (hU : Computability.IsUniformOracleCEOpenFamily U) :
    ∃ (g : ℕ → ℕ) (V : Set (ℕ → Bool)),
      Computable g ∧
      Computability.IsCEOpenSet V ∧
      Computability.fairCoinMeasure V < 1 ∧
      ∀ e : ℕ,
        (∀ Z : ℕ → Bool, Computability.fairCoinMeasure (U e Z) < (2 : ℝ≥0∞)⁻¹ ^ g e) →
          U e X ⊆ V := by
  obtain ⟨i₀, V, hVce, hVlt, hTX⟩ := hX.exists_ceOpenSet_cover_universalOracleMLTest
  obtain ⟨g₀, hg₀, hdich⟩ := universalOracleMLTest_dichotomy hU i₀
  refine ⟨fun e ↦ g₀ e + 1, V, Primrec.succ.to_comp.comp hg₀, hVce, hVlt, fun e hsmall ↦ ?_⟩
  rcases hdich e with ⟨Z, hZge⟩ | hsub
  · exact False.elim ((not_lt_of_ge hZge) (hsmall Z))
  · exact (hsub X).trans hTX

/-! ### Universal Enumeration Specialization with Dyadic Slack and Stage Lists -/

private lemma exists_dyadic_slack_of_lt_one {x : ℝ≥0∞} (hx : x < 1) :
    ∃ a₀ : ℕ, x + 2 * (2 : ℝ≥0∞)⁻¹ ^ a₀ ≤ 1 := by
  let δ : ℝ≥0∞ := 1 - x
  have hδ_pos : 0 < δ := tsub_pos_iff_lt.mpr hx
  have hxδ : x + δ = 1 := add_tsub_cancel_of_le hx.le
  have htend : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ k) Filter.atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  obtain ⟨k, hk⟩ := (htend.eventually (Iio_mem_nhds hδ_pos)).exists
  refine ⟨k + 1, ?_⟩
  have htwo : 2 * (2 : ℝ≥0∞)⁻¹ ^ (k + 1) = (2 : ℝ≥0∞)⁻¹ ^ k := by
    rw [pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [htwo, ← hxδ]
  exact add_le_add_right hk.le x

/-- Specialization of uniform oracle $\Sigma^0_1$ covering to the canonical universal enumeration
`Computability.universalOracleCEOpenFamily`, incorporating a dyadic slack threshold `a₀` with
`λ(V) + 2 ⋅ 2^{-a₀} ≤ 1` (`a₀ ≤ g e` and `λ(V) + 2^{-g(e)} < 1` for every `e`) together with a
primitive-recursive prefix-monotone cylinder-list stage enumeration `V_stage` of `V`. -/
theorem exists_universal_ceOpen_cover_of_isKTrivial
    {X : ℕ → Bool} (hX : Computability.IsKTrivial X) :
    ∃ (g : ℕ → ℕ) (V : Set (ℕ → Bool)) (V_stage : ℕ → List (List Bool)) (a₀ : ℕ),
      Computable g ∧
      Computability.IsCEOpenSet V ∧
      Primrec V_stage ∧
      (∀ ⦃s₁ s₂ : ℕ⦄, s₁ ≤ s₂ → V_stage s₁ <+: V_stage s₂) ∧
      V = (⋃ s : ℕ, ⋃ σ ∈ V_stage s, PiNat.wordCylinder σ) ∧
      Computability.fairCoinMeasure V + 2 * (2 : ℝ≥0∞)⁻¹ ^ a₀ ≤ 1 ∧
      (∀ e : ℕ, a₀ ≤ g e) ∧
      (∀ e : ℕ, Computability.fairCoinMeasure V + (2 : ℝ≥0∞)⁻¹ ^ g e < 1) ∧
      (∀ e : ℕ,
        Computability.fairCoinMeasure (Computability.universalOracleCEOpenFamily e X) ≤
          (2 : ℝ≥0∞)⁻¹ ^ g e →
          Computability.universalOracleCEOpenFamily e X ⊆ V) ∧
      ∀ e : ℕ,
        (∀ Z : ℕ → Bool,
          Computability.fairCoinMeasure (Computability.universalOracleCEOpenFamily e Z) <
            (2 : ℝ≥0∞)⁻¹ ^ g e) →
          Computability.universalOracleCEOpenFamily e X ⊆ V := by
  obtain ⟨i₀, V, hVce, hVlt, hTX⟩ := hX.exists_ceOpenSet_cover_universalOracleMLTest
  obtain ⟨V_stage, hVprim, hVmono, hVEq⟩ :=
    Computability.isCEOpenSet_iff_exists_primrec_stageList.mp hVce
  obtain ⟨a₀, ha₀⟩ := exists_dyadic_slack_of_lt_one hVlt
  let c : ℕ → TauCeti.Oracle.Single.Code := Denumerable.ofNat TauCeti.Oracle.Single.Code
  have hc : Computable c := Computable.ofNat _
  let g : ℕ → ℕ := fun e ↦ max a₀ (i₀ + ignoreLevelIndex c e + 1)
  have hg : Computable g := by
    have h1 : Computable (fun e : ℕ ↦ i₀ + ignoreLevelIndex c e + 1) :=
      Primrec.succ.to_comp.comp
        (Primrec.nat_add.to_comp.comp (Computable.const i₀) (computable_ignoreLevelIndex hc))
    exact Primrec.nat_max.to_comp.comp (Computable.const a₀) h1
  have hlt_one : ∀ e : ℕ, Computability.fairCoinMeasure V + (2 : ℝ≥0∞)⁻¹ ^ g e < 1 := by
    intro e
    have hpow_le : (2 : ℝ≥0∞)⁻¹ ^ g e ≤ (2 : ℝ≥0∞)⁻¹ ^ a₀ :=
      pow_le_pow_right_of_le_one' (by norm_num) (le_max_left _ _)
    have hne0 : (2 : ℝ≥0∞)⁻¹ ^ a₀ ≠ 0 :=
      pow_ne_zero a₀ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
    have hnetop : (2 : ℝ≥0∞)⁻¹ ^ a₀ ≠ ⊤ :=
      ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
    have hpow_lt : (2 : ℝ≥0∞)⁻¹ ^ a₀ < 2 * (2 : ℝ≥0∞)⁻¹ ^ a₀ := by
      rw [two_mul]
      exact ENNReal.lt_add_right hnetop hne0
    have hVtop : Computability.fairCoinMeasure V ≠ ⊤ := ne_top_of_lt hVlt
    exact ((add_le_add_right hpow_le _).trans_lt
      ((ENNReal.add_lt_add_iff_left hVtop).mpr hpow_lt)).trans_le ha₀
  have hcover_le : ∀ e : ℕ,
      Computability.fairCoinMeasure (Computability.universalOracleCEOpenFamily e X) ≤
        (2 : ℝ≥0∞)⁻¹ ^ g e →
        Computability.universalOracleCEOpenFamily e X ⊆ V := by
    intro e hle
    have hg_ge : i₀ + ignoreLevelIndex c e + 1 ≤ g e := le_max_right _ _
    have hpow_le : (2 : ℝ≥0∞)⁻¹ ^ g e ≤ (2 : ℝ≥0∞)⁻¹ ^ (i₀ + ignoreLevelIndex c e + 1) :=
      pow_le_pow_right_of_le_one' (by norm_num) hg_ge
    have heq := barmpaliasTrimmedTest_eq_of_measure_le
      (U := Computability.universalOracleCEOpenFamily) (c := c)
      (e := e) (i := i₀ + ignoreLevelIndex c e) (Z := X)
      (Computability.universalOracleCEOpenFamily_def e X) (hle.trans hpow_le)
    rw [← heq]
    exact (barmpaliasTrimmedTest_subset_universalOracleMLTest c i₀ e X).trans hTX
  exact ⟨g, V, V_stage, a₀, hg, hVce, hVprim, hVmono, hVEq, ha₀,
    fun _ ↦ le_max_left _ _, hlt_one, hcover_le, fun e hsmall ↦ hcover_le e (hsmall X).le⟩

end Papers.arxiv_0812_1600
