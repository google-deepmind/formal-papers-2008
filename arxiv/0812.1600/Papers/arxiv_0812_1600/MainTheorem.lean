module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Montalban, Theodore A. Slaman,
   "K-trivials are NCR", arXiv:0812.1600v1, https://arxiv.org/abs/0812.1600v1. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.AlgorithmicRandomness.KTrivial
public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import Papers.arxiv_0812_1600.ConfirmationMachine

import Papers.arxiv_0812_1600.Granularity
import Papers.arxiv_0812_1600.OracleCovering
import TauCeti.Computability.SingleOracle.Recursion
import TauCeti.Data.PFun.Basic

/-!
# Every $K$-Trivial Sequence Is Never Continuously Random

This module completes the formalization of Section 2 of Antonio Montalbán and Theodore A. Slaman,
*K-trivials are NCR* (`arXiv:0812.1600v1`), proving Theorem 2.1 (`isNCR1_of_isKTrivial`) under
standard Lean axioms together with the published Nies and Kjos-Hanssen–Nies megatheorems
registered in `PaperLib.Computability.AlgorithmicRandomness.KTrivialLowness`:

- Uniform single-oracle enumeration (`exists_primrec_codeOfThreshold`) assigning to each dyadic
  threshold `a : ℕ` a single-oracle program whose universal $\Sigma^0_1$ class equals
  `constructedOracleOpen c_X c_yf V_stage a Z` across every oracle `Z : ℕ → Bool`.
- Self-referential threshold selection via Kleene's recursion theorem
  (`exists_ktrivial_confirm_cover`), choosing `e* = encode c*` and `a = g(e*) + 1` so that
  `constructedOracleOpen c_X c_yf V_stage a X ⊆ V` with dyadic slack `a₀ < a`.
- Eventual stabilization and compactness confirmation (`exists_confirmedEvent_for_gt`): for every
  `n > a`, requirement `R_n` stabilizes to `prefixWord Y (f n)` and has its clopen request covered
  by some finite stage `V_stage t`, recording `(n, prefixWord Y (f n), cw)` in `confirmedEvents`.
- The Solovay-correct `repSeq m`-test `confirmRelTest` (`isRelTest_confirmRelTest`,
  `isSolovayCorrect_confirmRelTest`) and the proof of Theorem 2.1 (`isNCR1_of_isKTrivial`,
  `kTrivial_subset_ncr1`), followed by joint non-vacuity and non-triviality witnesses.
-/

public section

namespace Papers.arxiv_0812_1600

open scoped ENNReal
open PaperLib.Computability

/-! ### Uniform Single-Oracle Enumeration and Kleene Fixed Point -/

private lemma exists_code_of_primrec_nat {g : ℕ → ℕ} (hg : Primrec g) :
    ∃ c : TauCeti.Oracle.Single.Code, ∀ (O : ℕ →. ℕ) (n : ℕ),
      TauCeti.Oracle.Single.Code.eval O c n = Part.some (g n) := by
  obtain ⟨c, hc⟩ := TauCeti.Oracle.Single.Code.exists_forall_eval_eq_of_partrec
    (Nat.Partrec.of_primrec (Primrec.nat_iff.mp hg))
  exact ⟨c, fun O n ↦ by simp [hc O]⟩

private lemma exists_code_oracle_answers :
    ∃ c : TauCeti.Oracle.Single.Code, ∀ (O : ℕ → ℕ) (n k : ℕ),
      TauCeti.Oracle.Single.Code.eval (O : ℕ →. ℕ) c (Nat.pair n k) =
        Part.some (Encodable.encode ((List.range k).map O)) := by
  obtain ⟨cs, hcs⟩ := exists_code_of_primrec_nat
    (g := fun m ↦ Encodable.encode (Denumerable.ofNat (List ℕ) m.unpair.1 ++ [m.unpair.2]))
    (Primrec.encode.comp <|
      Primrec.list_append.comp ((Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp Primrec.unpair))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const [])))
  refine ⟨.prec .zero (.comp cs (.pair (.comp .right .right) (.comp .oracle (.comp .left .right)))),
    fun O n k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [TauCeti.Oracle.Single.Code.eval_prec_succ, ih]
    simp [hcs, Seq.seq, List.range_succ]

private lemma exists_code_answers_pred {P : ℕ × ℕ × List ℕ → Prop} (hP : PrimrecPred P) :
    ∃ c : TauCeti.Oracle.Single.Code, ∀ (O : ℕ → ℕ) (p : ℕ),
      (TauCeti.Oracle.Single.Code.eval (O : ℕ →. ℕ) c p).Dom ↔
        ∃ k : ℕ, P (p, k, (List.range k).map O) := by
  obtain ⟨ca, hca⟩ := exists_code_oracle_answers
  obtain ⟨hdecP, hP_prim⟩ := hP
  have hg : Primrec (fun q : ℕ × ℕ × List ℕ ↦ bif @decide (P q) (hdecP q) then (0 : ℕ) else 1) :=
    Primrec.cond hP_prim (Primrec.const 0) (Primrec.const 1)
  obtain ⟨cg, hcg⟩ := exists_code_of_primrec_nat
    (g := fun m ↦
      let q := (m.unpair.1.unpair.1, m.unpair.1.unpair.2, Denumerable.ofNat (List ℕ) m.unpair.2)
      bif @decide (P q) (hdecP q) then 0 else 1)
    (hg.comp <|
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).pair <|
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).pair <|
          (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair))
  let t : TauCeti.Oracle.Single.Code := .comp cg (.pair (.pair .left .right) ca)
  have ht : ∀ (O : ℕ → ℕ) (p k : ℕ),
      TauCeti.Oracle.Single.Code.eval (O : ℕ →. ℕ) t (Nat.pair p k) =
        Part.some (bif @decide (P (p, k, (List.range k).map O)) (hdecP _) then 0 else 1) := by
    intro O p k
    simp [t, hca, hcg, Seq.seq]
  let c : TauCeti.Oracle.Single.Code := .comp (.rfind' t) (.pair (.pair .left .right) .zero)
  refine ⟨c, fun O p ↦ ?_⟩
  have hid : TauCeti.Oracle.Single.Code.eval (O : ℕ →. ℕ) (.pair .left .right) p =
      Part.some p := by
    simp [Seq.seq]
  have hfn : (fun k : ℕ ↦ Part.map (fun m : ℕ ↦ decide (m = 0))
      (TauCeti.Oracle.Single.Code.eval (O : ℕ →. ℕ) t (Nat.pair p k))) =
      fun k : ℕ ↦ Part.some (@decide (P (p, k, (List.range k).map O)) (hdecP _)) := by
    ext k y
    rw [ht]
    cases @decide (P (p, k, (List.range k).map O)) (hdecP _) <;> simp
  have heval : TauCeti.Oracle.Single.Code.eval (O : ℕ →. ℕ) c p =
      (Nat.rfind fun k : ℕ ↦
        Part.some (@decide (P (p, k, (List.range k).map O)) (hdecP _))).map (· + 0) := by
    simp [c, hid, Seq.seq, hfn]
  have hdom_map : ((Nat.rfind fun k : ℕ ↦
        Part.some (@decide (P (p, k, (List.range k).map O)) (hdecP _))).map (· + 0)).Dom ↔
      (Nat.rfind fun k : ℕ ↦
        Part.some (@decide (P (p, k, (List.range k).map O)) (hdecP _))).Dom := by
    simp [Part.dom_iff_mem]
  rw [heval, hdom_map, Part.dom_iff_mem]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, @of_decide_eq_true _ (hdecP _)
      (Part.mem_some_iff.mp (Nat.mem_rfind.mp hk).1).symm⟩,
    fun hex ↦ ?_⟩
  have hexB : ∃ k : ℕ, @decide (P (p, k, (List.range k).map O)) (hdecP _) = true :=
    let ⟨k, hk⟩ := hex; ⟨k, @decide_eq_true _ (hdecP _) hk⟩
  refine ⟨Nat.find hexB, Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr (Nat.find_spec hexB).symm,
    fun {j} hj ↦ Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min hexB hj)).symm⟩⟩

private lemma map_range_eq_prefixWord (Z : ℕ → Bool) (k : ℕ) :
    (List.range k).map Z = Computability.prefixWord Z k := by
  induction k with
  | zero => simp [Computability.prefixWord_zero]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, ih, Computability.prefixWord_succ]

private lemma isPrefix_map_range_indicator_iff {Z : ℕ → Bool} {xp : List Bool} {k : ℕ} :
    xp <+: ((List.range k).map ((Computability.boolSeqSet Z).indicator (1 : ℕ → ℕ))).map
        (fun v ↦ decide (v ≠ 0)) ↔
      xp.length ≤ k ∧ Z ∈ PiNat.wordCylinder xp := by
  have hmap : ((List.range k).map ((Computability.boolSeqSet Z).indicator (1 : ℕ → ℕ))).map
      (fun v ↦ decide (v ≠ 0)) = Computability.prefixWord Z k := by
    rw [List.map_map, ← map_range_eq_prefixWord]
    refine List.map_congr_left fun i _ ↦ ?_
    cases hZi : Z i <;> simp [Computability.mem_boolSeqSet_iff, hZi]
  rw [hmap, Computability.mem_wordCylinder_iff_prefixWord]
  refine ⟨fun hpref ↦ ?_, fun ⟨hle, hprefZ⟩ ↦ ?_⟩
  · have hlen : xp.length ≤ k := by
      simpa only [Computability.length_prefixWord] using hpref.length_le
    obtain ⟨r, hr⟩ := hpref
    have htake := congrArg (List.take xp.length) hr
    rw [List.take_left, Computability.take_prefixWord Z hlen] at htake
    exact ⟨hlen, htake.symm⟩
  · rw [← hprefZ]
    exact Computability.prefixWord_isPrefix_iff.mpr hle

/-- For any `c_X`, `c_yf`, and primitive-recursive `V_stage`, there exists a primitive-recursive
code family `codeOfThreshold : ℕ → TauCeti.Oracle.Single.Code` such that for every threshold
`a : ℕ` and every oracle `Z : ℕ → Bool`,
`universalOracleCEOpenFamily (encode (codeOfThreshold a)) Z = constructedOracleOpen ... a Z`. -/
theorem exists_primrec_codeOfThreshold (c_X : Nat.Partrec.Code)
    (c_yf : TauCeti.Oracle.Single.Code) {V_stage : ℕ → List (List Bool)}
    (hV : Primrec V_stage) :
    ∃ codeOfThreshold : ℕ → TauCeti.Oracle.Single.Code,
      Primrec codeOfThreshold ∧
      ∀ (a : ℕ) (Z : ℕ → Bool),
        Computability.universalOracleCEOpenFamily (Encodable.encode (codeOfThreshold a)) Z =
          constructedOracleOpen c_X c_yf V_stage a Z := by
  let P : ℕ × ℕ × List ℕ → Prop := fun p ↦
    ∃ σ ∈ (Encodable.decode (α := List Bool) p.1.unpair.2).toList,
      ∃ e ∈ (machineState c_X c_yf V_stage p.1.unpair.1 p.2.1).emittedU,
        e.2.1 <+: p.2.2.map (fun v ↦ decide (v ≠ 0)) ∧ σ ∈ e.2.2
  have hP : PrimrecPred P := by
    obtain ⟨_, hne0_raw⟩ := (Primrec.eq.comp Primrec.id (Primrec.const 0)).not
    have hne0 : Primrec (fun v : ℕ ↦ decide (v ≠ 0)) := hne0_raw.of_eq fun v ↦ by simp
    have hmapL : Primrec (fun q : (ℕ × List Bool × List (List Bool)) ×
        ((ℕ × ℕ × List ℕ) × List Bool) ↦ q.2.1.2.2.map (fun v ↦ decide (v ≠ 0))) :=
      Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
        (hne0.comp Primrec.snd)
    have hpref : PrimrecRel (fun (e : ℕ × List Bool × List (List Bool))
        (r : (ℕ × ℕ × List ℕ) × List Bool) ↦
          e.2.1 <+: r.1.2.2.map (fun v ↦ decide (v ≠ 0))) :=
      List.primrecRel_isPrefix.comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) hmapL
    have hmemCw : PrimrecRel (fun (e : ℕ × List Bool × List (List Bool))
        (r : (ℕ × ℕ × List ℕ) × List Bool) ↦ r.2 ∈ e.2.2) :=
      ((PrimrecRel.exists_mem_list Primrec.eq).comp
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd)).of_eq fun _ ↦ by simp
    have hbody : PrimrecRel (fun (e : ℕ × List Bool × List (List Bool))
        (r : (ℕ × ℕ × List ℕ) × List Bool) ↦
          e.2.1 <+: r.1.2.2.map (fun v ↦ decide (v ≠ 0)) ∧ r.2 ∈ e.2.2) :=
      PrimrecPred.and hpref hmemCw
    have hemList : Primrec (fun r : (ℕ × ℕ × List ℕ) × List Bool ↦
        (machineState c_X c_yf V_stage r.1.1.unpair.1 r.1.2.1).emittedU) :=
      (primrec₂_emittedU_machineState c_X c_yf hV).comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    have hinner : PrimrecRel (fun (σ : List Bool) (p : ℕ × ℕ × List ℕ) ↦
        ∃ e ∈ (machineState c_X c_yf V_stage p.1.unpair.1 p.2.1).emittedU,
          e.2.1 <+: p.2.2.map (fun v ↦ decide (v ≠ 0)) ∧ σ ∈ e.2.2) :=
      (PrimrecRel.exists_mem_list hbody).comp
        (hemList.comp (Primrec.snd.pair Primrec.fst))
        (Primrec.snd.pair Primrec.fst)
    have htoList : Primrec (fun p : ℕ × ℕ × List ℕ ↦
        (Encodable.decode (α := List Bool) p.1.unpair.2).toList) :=
      (Primrec.option_casesOn
        (Primrec.decode.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))
        (Primrec.const ([] : List (List Bool)))
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])).to₂).of_eq
        fun p ↦ by cases Encodable.decode (α := List Bool) p.1.unpair.2 <;> rfl
    exact (PrimrecRel.exists_mem_list hinner).comp htoList Primrec.id
  obtain ⟨c_all, hc_all⟩ := exists_code_answers_pred hP
  let codeOfThreshold : ℕ → TauCeti.Oracle.Single.Code := fun a ↦ c_all.curry a
  have hcode_prim : Primrec codeOfThreshold :=
    TauCeti.Oracle.Single.Code.primrec₂_curry.comp (Primrec.const c_all) Primrec.id
  refine ⟨codeOfThreshold, hcode_prim, fun a Z ↦ ?_⟩
  let OZ : ℕ → ℕ := (Computability.boolSeqSet Z).indicator (1 : ℕ → ℕ)
  have hOZ : (OZ : ℕ →. ℕ) = (Computability.boolSeqSet Z).oracle :=
    funext fun n ↦ ((Computability.boolSeqSet Z).oracle_apply n).symm
  rw [Computability.universalOracleCEOpenFamily_encode]
  ext W
  simp only [Set.mem_iUnion, exists_prop, mem_constructedOracleOpen_iff, mem_wordListOpen_iff]
  refine ⟨fun ⟨σ, hdom, hWσ⟩ ↦ ?_, fun ⟨s, e, hem, hZ, σ, hσe, hWσ⟩ ↦ ?_⟩
  · rw [← hOZ, show codeOfThreshold a = c_all.curry a from rfl,
      TauCeti.Oracle.Single.Code.eval_curry, hc_all] at hdom
    obtain ⟨k, σ', hσ', e, hem, hpr, hσ'e⟩ := hdom
    simp only [Nat.unpair_pair, Encodable.encodek, Option.toList_some,
      List.mem_singleton] at hσ' hem
    rcases hσ' with rfl
    exact ⟨k, e, hem, (isPrefix_map_range_indicator_iff.mp hpr).2, σ', hσ'e, hWσ⟩
  · refine ⟨σ, ?_, hWσ⟩
    rw [← hOZ, show codeOfThreshold a = c_all.curry a from rfl,
      TauCeti.Oracle.Single.Code.eval_curry, hc_all]
    let k := max s e.2.1.length
    refine ⟨k, σ, ?_, e, ?_, isPrefix_map_range_indicator_iff.mpr ⟨le_max_right _ _, hZ⟩, hσe⟩
    · simp [Nat.unpair_pair]
    · simp only [Nat.unpair_pair]
      exact (emittedU_isPrefix_of_le c_X c_yf V_stage a (le_max_left _ _)).subset hem

/-- Kleene fixed-point threshold theorem: given the universal covering data `(g, V, V_stage, a₀)`
for a `K`-trivial sequence `X`, there exists a threshold `a > a₀` such that
`constructedOracleOpen c_X c_yf V_stage a X ⊆ V`. -/
theorem exists_ktrivial_confirm_cover {X : ℕ → Bool}
    (c_X : Nat.Partrec.Code) (c_yf : TauCeti.Oracle.Single.Code)
    {g : ℕ → ℕ} {V : Set (ℕ → Bool)} {V_stage : ℕ → List (List Bool)} {a₀ : ℕ}
    (hg : Computable g) (hV_prim : Primrec V_stage) (ha₀_le : ∀ e : ℕ, a₀ ≤ g e)
    (hV_cover : ∀ e : ℕ,
      Computability.fairCoinMeasure (Computability.universalOracleCEOpenFamily e X) ≤
        (2 : ℝ≥0∞)⁻¹ ^ g e →
        Computability.universalOracleCEOpenFamily e X ⊆ V) :
    ∃ a : ℕ, a₀ < a ∧ constructedOracleOpen c_X c_yf V_stage a X ⊆ V := by
  obtain ⟨codeOfThreshold, hcode_prim, hcode_eq⟩ :=
    exists_primrec_codeOfThreshold c_X c_yf hV_prim
  let F : TauCeti.Oracle.Single.Code → TauCeti.Oracle.Single.Code :=
    fun c ↦ codeOfThreshold (g (Encodable.encode c) + 1)
  have hF : Computable F :=
    hcode_prim.to_comp.comp (Primrec.succ.to_comp.comp (hg.comp Primrec.encode.to_comp))
  obtain ⟨c_star, hc_star⟩ := TauCeti.Oracle.Single.Code.fixed_point hF
  let e_star : ℕ := Encodable.encode c_star
  let a : ℕ := g e_star + 1
  have ha₀_lt : a₀ < a := Nat.lt_succ_of_le (ha₀_le e_star)
  have hfam_eq : Computability.universalOracleCEOpenFamily e_star X =
      constructedOracleOpen c_X c_yf V_stage a X := by
    let OX : ℕ → ℕ := (Computability.boolSeqSet X).indicator (1 : ℕ → ℕ)
    have hOX : (OX : ℕ →. ℕ) = (Computability.boolSeqSet X).oracle :=
      funext fun n ↦ ((Computability.boolSeqSet X).oracle_apply n).symm
    have heval : TauCeti.Oracle.Single.Code.eval (Computability.boolSeqSet X).oracle
        (codeOfThreshold a) =
        TauCeti.Oracle.Single.Code.eval (Computability.boolSeqSet X).oracle c_star := by
      rw [← hOX]
      exact hc_star OX
    rw [show e_star = Encodable.encode c_star from rfl,
      Computability.universalOracleCEOpenFamily_encode, ← heval,
      ← Computability.universalOracleCEOpenFamily_encode, hcode_eq]
  have hmeas_le : Computability.fairCoinMeasure
      (Computability.universalOracleCEOpenFamily e_star X) ≤ (2 : ℝ≥0∞)⁻¹ ^ g e_star := by
    rw [hfam_eq]
    exact (fairCoinMeasure_constructedOracleOpen_le c_X c_yf V_stage a X).trans
      (pow_le_pow_right_of_le_one' (by norm_num) (Nat.le_succ (g e_star)))
  exact ⟨a, ha₀_lt, hfam_eq ▸ hV_cover e_star hmeas_le⟩

/-! ### Eventual Stabilization and Compactness Confirmation -/

private lemma prefixWord_eq_iff_forall_lt {X₁ X₂ : ℕ → Bool} {u : ℕ} :
    Computability.prefixWord X₁ u = Computability.prefixWord X₂ u ↔
      ∀ k < u, X₁ k = X₂ k := by
  induction u with
  | zero => simp [Computability.prefixWord_zero]
  | succ u ih =>
    rw [Computability.prefixWord_succ, Computability.prefixWord_succ]
    refine ⟨fun h k hk ↦ ?_, fun h ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · have htake := congrArg (List.take u) h
        rw [List.take_left' (Computability.length_prefixWord X₁ u),
          List.take_left' (Computability.length_prefixWord X₂ u)] at htake
        exact ih.mp htake k hlt
      · simpa using congrArg List.getLast? h
    · rw [ih.mpr fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h u (Nat.lt_succ_self u)]

private lemma persist_slot_of_uninjured_upto {c_X : Nat.Partrec.Code}
    {c_yf : TauCeti.Oracle.Single.Code} {V_stage : ℕ → List (List Bool)}
    {a s₀ n : ℕ} {sl₀ : ReqSlot} (han : a < n) (hns₀ : n ≤ s₀)
    (hsl₀ : (n, sl₀) ∈ (machineState c_X c_yf V_stage a s₀).slots) :
    ∀ m : ℕ,
      (∀ j < m, Computability.prefixWord (xStage c_X (s₀ + j + 1)) sl₀.xPref.length =
        sl₀.xPref) →
      ∃ sl : ReqSlot, (n, sl) ∈ (machineState c_X c_yf V_stage a (s₀ + m)).slots ∧
        sl.xPref = sl₀.xPref ∧ sl.yCand = sl₀.yCand ∧ sl.clopenWords = sl₀.clopenWords := by
  intro m
  induction m with
  | zero => exact fun _ ↦ ⟨sl₀, hsl₀, rfl, rfl, rfl⟩
  | succ m ih =>
    intro huninj
    obtain ⟨sl₁, hsl₁, hxp₁, hyc₁, hcw₁⟩ := ih fun j hj ↦ huninj j (Nat.lt_succ_of_lt hj)
    have huninj_m : Computability.prefixWord (xStage c_X (s₀ + m + 1)) sl₁.xPref.length =
        sl₁.xPref := by
      rw [hxp₁]
      exact huninj m (Nat.lt_succ_self m)
    obtain ⟨⟨sl₂, hsl₂, hxp₂, hyc₂, hcw₂⟩, _⟩ :=
      mem_slots_and_confirmed_succ_of_uninjured han (by omega) hsl₁ huninj_m
    exact ⟨sl₂, hsl₂, hxp₂.trans hxp₁, hyc₂.trans hyc₁, hcw₂.trans hcw₁⟩

/-- Eventual stabilization and compactness confirmation: if `c_X` enumerates `{k | X k = true}`,
`c_yf` computes `n ↦ binaryWordEquiv.symm (prefixWord Y (f n))` from `{k | X k = true}.oracle`,
`V = ⋃ s, wordListOpen (V_stage s)` (`V_stage` prefix-monotone), and
`constructedOracleOpen c_X c_yf V_stage a X ⊆ V`, then for every `n > a` some stage `t` records
`(n, prefixWord Y (f n), cw)` in `(machineState c_X c_yf V_stage a t).confirmedEvents`. -/
theorem exists_confirmedEvent_for_gt {X Y : ℕ → Bool} {f : ℕ → ℕ}
    {c_X : Nat.Partrec.Code} {c_yf : TauCeti.Oracle.Single.Code}
    {V : Set (ℕ → Bool)} {V_stage : ℕ → List (List Bool)} {a n : ℕ}
    (hc_X : ∀ k : ℕ, X k = true ↔ (c_X.eval k).Dom)
    (hc_yf : ∀ m : ℕ,
      Computability.binaryWordEquiv.symm (Computability.prefixWord Y (f m)) ∈
        TauCeti.Oracle.Single.Code.eval {k : ℕ | X k = true}.oracle c_yf m)
    (hV_mono : ∀ ⦃s₁ s₂ : ℕ⦄, s₁ ≤ s₂ → V_stage s₁ <+: V_stage s₂)
    (hV_eq : V = ⋃ s : ℕ, wordListOpen (V_stage s))
    (hcover : constructedOracleOpen c_X c_yf V_stage a X ⊆ V)
    (han : a < n) :
    ∃ (t : ℕ) (cw : List (List Bool)),
      (n, Computability.prefixWord Y (f n), cw) ∈
        (machineState c_X c_yf V_stage a t).confirmedEvents := by
  classical
  let AX : Set ℕ := {k : ℕ | X k = true}
  let σX : ℕ → Option ℕ := fun z ↦ some (bif X z then 1 else 0)
  have hσX : ∀ z y, σX z = some y ↔ y ∈ AX.oracle z := by
    intro z y
    cases hXz : X z <;>
      (simp only [σX, AX, Set.oracle_apply, Set.mem_ofPred_eq, hXz, Bool.false_eq_true,
        not_false_eq_true, Set.indicator_of_notMem, Set.indicator_of_mem, Pi.one_apply,
        Bool.cond_false, Bool.cond_true, Option.some.injEq, Part.mem_some_iff]; exact eq_comm)
  obtain ⟨s₀, d_n, hd_n, hout_n⟩ :=
    (TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln hσX).mp (hc_yf n)
  have hy_n : Computability.binaryWordEquiv d_n.output = Computability.prefixWord Y (f n) := by
    rw [hout_n, Computability.binaryWordEquiv.apply_symm_apply]
  obtain ⟨s₁, hs₁⟩ := exists_stage_forall_lt_xStage_eq hc_X d_n.use
  let s_star : ℕ := max (max s₀ s₁) n
  have heval_after : ∀ s ≥ s_star,
      TauCeti.Oracle.Single.Code.evaln (stageOracle c_X (s + 1)) (s + 1) c_yf n = some d_n ∧
      Computability.prefixWord (xStage c_X (s + 1)) d_n.use =
        Computability.prefixWord X d_n.use := by
    intro s hs
    have hs₀ : s₀ ≤ s + 1 := ((le_max_left _ _).trans (le_max_left _ _)).trans (hs.trans (by omega))
    have hs₁' : s₁ ≤ s + 1 :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans (hs.trans (by omega))
    have heqOn : Set.EqOn σX (stageOracle c_X (s + 1)) (Set.Iio d_n.use) := fun z hz ↦ by
      simp [σX, hs₁ (s + 1) hs₁' z hz]
    exact ⟨TauCeti.Oracle.Single.Code.evaln_mono hs₀
      (TauCeti.Oracle.Single.Code.evaln_eq_some_of_eqOn hd_n heqOn),
      prefixWord_eq_iff_forall_lt.mpr (hs₁ (s + 1) hs₁')⟩
  -- Step 1: Reach an active slot `(n, sl)` at some stage `t₀ ≥ s_star` aligned with `X` and `Y`.
  have hactive_true : ∃ (t₀ : ℕ) (sl : ReqSlot),
      s_star ≤ t₀ ∧ (n, sl) ∈ (machineState c_X c_yf V_stage a t₀).slots ∧
      X ∈ PiNat.wordCylinder sl.xPref ∧ sl.yCand = Computability.prefixWord Y (f n) := by
    by_cases hex_sl : ∃ sl₀ : ReqSlot, (n, sl₀) ∈ (machineState c_X c_yf V_stage a s_star).slots
    · obtain ⟨sl₀, hsl₀⟩ := hex_sl
      by_cases hXmem : X ∈ PiNat.wordCylinder sl₀.xPref
      · obtain ⟨_, _, ⟨d₀, hd₀, hxp₀, hyc₀⟩, _, _⟩ := mem_slots_machineState_spec hsl₀
        have hlen₀ : sl₀.xPref.length = d₀.use := by
          rw [hxp₀, Computability.length_prefixWord]
        have hprefEq : Computability.prefixWord (xStage c_X sl₀.stageCreated) d₀.use =
            Computability.prefixWord X d₀.use := by
          rw [← hxp₀, ← hlen₀, (Computability.mem_wordCylinder_iff_prefixWord.mp hXmem)]
        have heqOn₀ : Set.EqOn (stageOracle c_X sl₀.stageCreated) σX (Set.Iio d₀.use) :=
          fun z hz ↦ by simp [σX, prefixWord_eq_iff_forall_lt.mp hprefEq z hz]
        have hd₀_eq : d₀ = d_n := TauCeti.Oracle.Single.Code.evaln_unique
          (TauCeti.Oracle.Single.Code.evaln_eq_some_of_eqOn hd₀ heqOn₀) hd_n
        exact ⟨s_star, sl₀, le_rfl, hsl₀, hXmem, by rw [hyc₀, hd₀_eq, hy_n]⟩
      · obtain ⟨s₂, hs₂⟩ := exists_stage_forall_lt_xStage_eq hc_X sl₀.xPref.length
        have hex_inj : ∃ m : ℕ,
            Computability.prefixWord (xStage c_X (s_star + m + 1)) sl₀.xPref.length ≠
              sl₀.xPref := by
          refine ⟨s₂, fun heq ↦ hXmem (Computability.mem_wordCylinder_iff_prefixWord.mpr ?_)⟩
          rw [← prefixWord_eq_iff_forall_lt.mpr (hs₂ (s_star + s₂ + 1) (by omega)), heq]
        let m₀ : ℕ := Nat.find hex_inj
        obtain ⟨sl_m, hsl_m, hxp_m, _, _⟩ := persist_slot_of_uninjured_upto han
          (le_max_right _ _) hsl₀ m₀ fun j hj ↦ not_ne_iff.mp (Nat.find_min hex_inj hj)
        have hinj_m : Computability.prefixWord (xStage c_X (s_star + m₀ + 1)) sl_m.xPref.length ≠
            sl_m.xPref := by
          rw [hxp_m]
          exact Nat.find_spec hex_inj
        have hnone := not_mem_slots_succ_of_injured han (by omega) hsl_m hinj_m
        obtain ⟨heval_m, hpref_m⟩ := heval_after (s_star + m₀ + 1) (by omega)
        obtain ⟨sl_new, hsl_new, hxp_new, hyc_new⟩ :=
          exists_mem_slots_succ_of_none_and_evaln han (by omega) hnone heval_m
        refine ⟨s_star + m₀ + 2, sl_new, by omega, hsl_new, ?_, hyc_new.trans hy_n⟩
        rw [hxp_new, hpref_m]
        exact Computability.prefixWord_self_mem_wordCylinder X d_n.use
    · push Not at hex_sl
      obtain ⟨heval₀, hpref₀⟩ := heval_after s_star le_rfl
      obtain ⟨sl_new, hsl_new, hxp_new, hyc_new⟩ :=
        exists_mem_slots_succ_of_none_and_evaln han (by omega) hex_sl heval₀
      refine ⟨s_star + 1, sl_new, by omega, hsl_new, ?_, hyc_new.trans hy_n⟩
      rw [hxp_new, hpref₀]
      exact Computability.prefixWord_self_mem_wordCylinder X d_n.use
  -- Step 2: `sl` is never injured after `t₀` and is covered by `V_stage (t₁ + 1)` by compactness.
  obtain ⟨t₀, sl, ht₀_ge, hsl, hX_sl, hy_sl⟩ := hactive_true
  obtain ⟨_, hsc_le, ⟨d_sl, _, hxp_sl, _⟩, hem_sl, _⟩ := mem_slots_machineState_spec hsl
  have hlen_sl : sl.xPref.length = d_sl.use := by
    rw [hxp_sl, Computability.length_prefixWord]
  have huninj_forever : ∀ s ≥ t₀,
      Computability.prefixWord (xStage c_X (s + 1)) sl.xPref.length = sl.xPref := by
    intro s hs
    have hsc_X : Computability.prefixWord (xStage c_X sl.stageCreated) sl.xPref.length =
        Computability.prefixWord X sl.xPref.length := by
      rw [hlen_sl, ← hxp_sl, ← hlen_sl, Computability.mem_wordCylinder_iff_prefixWord.mp hX_sl]
    conv_rhs => rw [← Computability.mem_wordCylinder_iff_prefixWord.mp hX_sl]
    refine prefixWord_eq_iff_forall_lt.mpr fun k hk ↦ ?_
    exact xStage_eq_of_le hc_X (prefixWord_eq_iff_forall_lt.mp hsc_X k hk)
      (hsc_le.trans (hs.trans (Nat.le_succ s)))
  have hcw_sub_V : wordListOpen sl.clopenWords ⊆ ⋃ s : ℕ, wordListOpen (V_stage s) := by
    rw [← hV_eq]
    exact (wordListOpen_subset_constructedOracleOpen hem_sl hX_sl).trans hcover
  obtain ⟨F, hFcov⟩ := (isCompact_wordListOpen sl.clopenWords).elim_finite_subcover
    (fun s : ℕ ↦ wordListOpen (V_stage s)) (fun s ↦ isOpen_wordListOpen (V_stage s)) hcw_sub_V
  let m₁ : ℕ := F.sup id
  have hcw_sub_stage : wordListOpen sl.clopenWords ⊆ wordListOpen (V_stage (t₀ + m₁ + 1)) := by
    intro W hW
    obtain ⟨s, hsF, hWs⟩ := Set.mem_iUnion₂.mp (hFcov hW)
    have hs_m₁ : s ≤ m₁ := Finset.le_sup (f := id) hsF
    have hs_le : s ≤ t₀ + m₁ + 1 := by omega
    exact wordListOpen_mono (hV_mono hs_le).subset hWs
  obtain ⟨sl_end, hsl_end, hxp_end, hyc_end, hcw_end⟩ :=
    persist_slot_of_uninjured_upto han ((le_max_right _ _).trans ht₀_ge) hsl m₁
      fun j _ ↦ huninj_forever (t₀ + j) (by omega)
  have huninj_end : Computability.prefixWord (xStage c_X (t₀ + m₁ + 1)) sl_end.xPref.length =
      sl_end.xPref := by
    rw [hxp_end]
    exact huninj_forever (t₀ + m₁) (by omega)
  have hconf := (mem_slots_and_confirmed_succ_of_uninjured han (by omega) hsl_end huninj_end).2
    (hcw_end ▸ hcw_sub_stage)
  rw [hyc_end, hy_sl, hcw_end] at hconf
  exact ⟨t₀ + m₁ + 1, sl.clopenWords, hconf⟩

/-! ### Solovay-Correct Confirmation Test and Main Theorem -/

/-- Relativized confirmation test `S` collecting pairs `(n, σ)` confirmed in `V` by
`machineState c_X c_yf V_stage a` whose upper rational measure approximation `(m σ k).2` drops
strictly below `2^{-n}` at some stage `k`. -/
def confirmRelTest (c_X : Nat.Partrec.Code) (c_yf : TauCeti.Oracle.Single.Code)
    (V_stage : ℕ → List (List Bool)) (a : ℕ) (m : List Bool → ℕ → ℚ × ℚ) :
    Set (ℕ × List Bool) :=
  {p | (∃ (s : ℕ) (cw : List (List Bool)),
      (p.1, p.2, cw) ∈ (machineState c_X c_yf V_stage a s).confirmedEvents) ∧
    ∃ k : ℕ, (m p.2 k).2 < (2 : ℚ)⁻¹ ^ p.1}

/-- Definitional equation for `confirmRelTest`. -/
lemma confirmRelTest_def (c_X : Nat.Partrec.Code) (c_yf : TauCeti.Oracle.Single.Code)
    (V_stage : ℕ → List (List Bool)) (a : ℕ) (m : List Bool → ℕ → ℚ × ℚ) :
    confirmRelTest c_X c_yf V_stage a m =
      {p | (∃ (s : ℕ) (cw : List (List Bool)),
          (p.1, p.2, cw) ∈ (machineState c_X c_yf V_stage a s).confirmedEvents) ∧
        ∃ k : ℕ, (m p.2 k).2 < (2 : ℚ)⁻¹ ^ p.1} := by
  rfl

/-- Membership characterization for `confirmRelTest`. -/
@[simp, grind =]
lemma mem_confirmRelTest_iff {c_X : Nat.Partrec.Code} {c_yf : TauCeti.Oracle.Single.Code}
    {V_stage : ℕ → List (List Bool)} {a : ℕ} {m : List Bool → ℕ → ℚ × ℚ}
    {p : ℕ × List Bool} :
    p ∈ confirmRelTest c_X c_yf V_stage a m ↔
      (∃ (s : ℕ) (cw : List (List Bool)),
        (p.1, p.2, cw) ∈ (machineState c_X c_yf V_stage a s).confirmedEvents) ∧
      ∃ k : ℕ, (m p.2 k).2 < (2 : ℚ)⁻¹ ^ p.1 :=
  Iff.rfl

/-- `confirmRelTest` is a `repSeq m`-test whenever `V_stage` is primitive recursive. -/
theorem isRelTest_confirmRelTest (c_X : Nat.Partrec.Code)
    (c_yf : TauCeti.Oracle.Single.Code) {V_stage : ℕ → List (List Bool)}
    (hV_prim : Primrec V_stage) (a : ℕ) (m : List Bool → ℕ → ℚ × ℚ) :
    IsRelTest (repSeq m) (confirmRelTest c_X c_yf V_stage a m) := by
  let A : Set ℕ := {j : ℕ | repSeq m j = true}
  let O : ℕ → ℕ := A.indicator (1 : ℕ → ℕ)
  have hOA : (O : ℕ →. ℕ) = A.oracle := funext fun n ↦ (A.oracle_apply n).symm
  have hmO : ComputableIn {(O : ℕ →. ℕ)} (fun p : List Bool × ℕ ↦ m p.1 p.2) := by
    rw [hOA]
    exact computableIn_measureRep_of_repSeq m
  have hR₁ : REPredIn {(O : ℕ →. ℕ)} (fun p : ℕ × List Bool ↦
      ∃ (s : ℕ) (cw : List (List Bool)),
        (p.1, p.2, cw) ∈ (machineState c_X c_yf V_stage a s).confirmedEvents) := by
    have hmatch : PrimrecRel (fun (ev : ℕ × List Bool × List (List Bool))
        (q : (ℕ × List Bool) × ℕ) ↦ ev.1 = q.1.1 ∧ ev.2.1 = q.1.2) :=
      PrimrecPred.and
        (Primrec.eq.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
    have hlist : Primrec (fun q : (ℕ × List Bool) × ℕ ↦
        (machineState c_X c_yf V_stage a q.2).confirmedEvents) :=
      (primrec₂_confirmedEvents_machineState c_X c_yf hV_prim).comp (Primrec.const a) Primrec.snd
    have hp₁ : PrimrecPred (fun q : (ℕ × List Bool) × ℕ ↦
        ∃ ev ∈ (machineState c_X c_yf V_stage a q.2).confirmedEvents,
          ev.1 = q.1.1 ∧ ev.2.1 = q.1.2) :=
      (PrimrecRel.exists_mem_list hmatch).comp hlist Primrec.id
    refine ((ComputablePred.computablePredIn (G := {(O : ℕ →. ℕ)})
        hp₁.computablePred).rePredIn_exists_nat).of_eq fun p ↦ ?_
    simp only [Prod.exists]
    exact ⟨fun ⟨s, n', yc, cw, hmem, hn', hyc⟩ ↦ ⟨s, cw, hn' ▸ hyc ▸ hmem⟩,
      fun ⟨s, cw, hmem⟩ ↦ ⟨s, p.1, p.2, cw, hmem, rfl, rfl⟩⟩
  have hR₂ : REPredIn {(O : ℕ →. ℕ)}
      (fun p : ℕ × List Bool ↦ ∃ k : ℕ, (m p.2 k).2 < (2 : ℚ)⁻¹ ^ p.1) := by
    have hlt := ComputablePred.computablePredIn (G := {(O : ℕ →. ℕ)})
      Computability.computablePred_rat_lt
    have harg := ((Primrec.snd (α := ℕ) (β := List Bool)).comp
      (Primrec.fst (α := ℕ × List Bool) (β := ℕ))).pair
      (Primrec.snd (α := ℕ × List Bool) (β := ℕ))
    have hmArg := @ComputableIn.comp ((ℕ × List Bool) × ℕ) (List Bool × ℕ) (ℚ × ℚ) _ _ _
      {(O : ℕ →. ℕ)} _ _ hmO (harg.computableIn (O := {(O : ℕ →. ℕ)}))
    have hlhs := @ComputableIn.comp ((ℕ × List Bool) × ℕ) (ℚ × ℚ) ℚ _ _ _
      {(O : ℕ →. ℕ)} _ _ (ComputableIn.snd (α := ℚ) (β := ℚ)) hmArg
    have hnOf := (Primrec.fst (α := ℕ) (β := List Bool)).comp
      (Primrec.fst (α := ℕ × List Bool) (β := ℕ))
    have hrhs := (Computability.computable_rat_pow.comp
      (Computable.const (2 : ℚ)⁻¹) hnOf.to_comp).computableIn (O := {(O : ℕ →. ℕ)})
    exact ((hlt.preimage (hlhs.pair hrhs)).of_eq fun _ ↦ Iff.rfl).rePredIn_exists_nat
  rw [isRelTest_iff, ← hOA]
  exact (hR₁.and hR₂).of_eq fun _ ↦ Iff.rfl

private lemma sum_range_getElem? {α : Type*} (L : List α) (f : α → ℝ≥0∞) :
    (∑ i ∈ Finset.range L.length, (L[i]?.map f).getD 0) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some,
      List.getElem?_cons_succ]
    rw [ih, add_comm]

/-- Under the $\lambda(V)$-slack budget `λ(V) + 2 ⋅ 2^{-a₀} ≤ 1` (`a₀ ≤ a`), `confirmRelTest` is
Solovay-correct for `μ`, with total slice measure bounded by `λ(V) < 1`. -/
theorem isSolovayCorrect_confirmRelTest {μ : MeasureTheory.Measure (ℕ → Bool)}
    {m : List Bool → ℕ → ℚ × ℚ} (hm : IsMeasureRepresentation m μ)
    {c_X : Nat.Partrec.Code} {c_yf : TauCeti.Oracle.Single.Code}
    {V : Set (ℕ → Bool)} {V_stage : ℕ → List (List Bool)} {a₀ a : ℕ}
    (hV_mono : ∀ ⦃s₁ s₂ : ℕ⦄, s₁ ≤ s₂ → V_stage s₁ <+: V_stage s₂)
    (hV_sub : ∀ s : ℕ, wordListOpen (V_stage s) ⊆ V)
    (ha₀ : Computability.fairCoinMeasure V + 2 * (2 : ℝ≥0∞)⁻¹ ^ a₀ ≤ 1)
    (ha₀_le : a₀ ≤ a) :
    IsSolovayCorrect μ (confirmRelTest c_X c_yf V_stage a m) := by
  classical
  have : MeasureTheory.IsProbabilityMeasure μ := hm.isProbabilityMeasure
  let S := confirmRelTest c_X c_yf V_stage a m
  have hmem_S : ∀ p : S,
      (∃ (s : ℕ) (cw : List (List Bool)),
        (p.1.1, p.1.2, cw) ∈ (machineState c_X c_yf V_stage a s).confirmedEvents) ∧
      ∃ k : ℕ, (m p.1.2 k).2 < (2 : ℚ)⁻¹ ^ p.1.1 :=
    fun p ↦ mem_confirmRelTest_iff.mp p.2
  have hμ_le : ∀ p : S, μ (PiNat.wordCylinder p.1.2) ≤ (2 : ℝ≥0∞)⁻¹ ^ p.1.1 := by
    intro p
    obtain ⟨_, k, hk⟩ := hmem_S p
    have hreal : μ.real (PiNat.wordCylinder p.1.2) ≤ (2 : ℝ)⁻¹ ^ p.1.1 := by
      calc μ.real (PiNat.wordCylinder p.1.2)
          ≤ ((m p.1.2 k).2 : ℝ) := hm.le_right p.1.2 k
        _ ≤ (((2 : ℚ)⁻¹ ^ p.1.1 : ℚ) : ℝ) := by exact_mod_cast hk.le
        _ = (2 : ℝ)⁻¹ ^ p.1.1 := by push_cast; rfl
    have hne : μ (PiNat.wordCylinder p.1.2) ≠ ⊤ := MeasureTheory.measure_ne_top μ _
    rw [← ENNReal.ofReal_toReal hne, ← MeasureTheory.measureReal_def]
    calc ENNReal.ofReal (μ.real (PiNat.wordCylinder p.1.2))
        ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ p.1.1) := ENNReal.ofReal_le_ofReal hreal
      _ = (2 : ℝ≥0∞)⁻¹ ^ p.1.1 := by
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
            ENNReal.ofReal_ofNat]
  have hfin_le : ∀ F : Finset S,
      (∑ p ∈ F, μ (PiNat.wordCylinder p.1.2)) ≤ Computability.fairCoinMeasure V := by
    intro F
    let stageOf : S → ℕ := fun p ↦ (hmem_S p).1.choose
    let cwOf : S → List (List Bool) := fun p ↦ (hmem_S p).1.choose_spec.choose
    have hmem_stage : ∀ p : S,
        (p.1.1, p.1.2, cwOf p) ∈ (machineState c_X c_yf V_stage a (stageOf p)).confirmedEvents :=
      fun p ↦ (hmem_S p).1.choose_spec.choose_spec
    let S_max : ℕ := F.sup stageOf
    let L := (machineState c_X c_yf V_stage a S_max).confirmedEvents
    let w : ℕ → ℝ≥0∞ := fun i ↦ (L[i]?.map fun ev ↦ (2 : ℝ≥0∞)⁻¹ ^ ev.1).getD 0
    have hex_idx : ∀ q : {p : S // p ∈ F},
        ∃ i : ℕ, i < L.length ∧ L[i]? = some (q.1.1.1, q.1.1.2, cwOf q.1) := by
      intro q
      have hmemL : (q.1.1.1, q.1.1.2, cwOf q.1) ∈ L :=
        (confirmedEvents_isPrefix_of_le c_X c_yf V_stage a
          (Finset.le_sup (f := stageOf) q.2)).subset (hmem_stage q.1)
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmemL
      exact ⟨i, hi, by rw [List.getElem?_eq_getElem hi, heq]⟩
    let idxOf : {p : S // p ∈ F} → ℕ := fun q ↦ (hex_idx q).choose
    have hidx_lt : ∀ q : {p : S // p ∈ F}, idxOf q < L.length := fun q ↦ (hex_idx q).choose_spec.1
    have hidx_eq : ∀ q : {p : S // p ∈ F},
        L[idxOf q]? = some (q.1.1.1, q.1.1.2, cwOf q.1) := fun q ↦ (hex_idx q).choose_spec.2
    have hidx_inj : Function.Injective idxOf := by
      intro q₁ q₂ h
      have heq_opt : some (q₁.1.1.1, q₁.1.1.2, cwOf q₁.1) =
          some (q₂.1.1.1, q₂.1.1.2, cwOf q₂.1) := by
        rw [← hidx_eq q₁, h, hidx_eq q₂]
      have heq := Option.some.inj heq_opt
      exact Subtype.ext (Subtype.ext (Prod.ext
        (congrArg (fun x : ℕ × List Bool × List (List Bool) ↦ x.1) heq)
        (congrArg (fun x : ℕ × List Bool × List (List Bool) ↦ x.2.1) heq)))
    have hsub_range : Finset.univ.image idxOf ⊆ Finset.range L.length := by
      intro i hi
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (hidx_lt q)
    calc ∑ p ∈ F, μ (PiNat.wordCylinder p.1.2)
        = ∑ q : {p : S // p ∈ F}, μ (PiNat.wordCylinder q.1.1.2) :=
          (Finset.sum_coe_sort F fun p : S ↦ μ (PiNat.wordCylinder p.1.2)).symm
      _ ≤ ∑ q : {p : S // p ∈ F}, w (idxOf q) := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          dsimp only [w]
          rw [hidx_eq q]
          exact hμ_le q.1
      _ = ∑ i ∈ Finset.univ.image idxOf, w i :=
          (Finset.sum_image (f := w) fun _ _ _ _ h ↦ hidx_inj h).symm
      _ ≤ ∑ i ∈ Finset.range L.length, w i :=
          Finset.sum_le_sum_of_subset hsub_range
      _ = (L.map fun ev ↦ (2 : ℝ≥0∞)⁻¹ ^ ev.1).sum :=
          sum_range_getElem? L (fun ev ↦ (2 : ℝ≥0∞)⁻¹ ^ ev.1)
      _ ≤ Computability.fairCoinMeasure V :=
          confirmedEvents_measure_sum_le hV_mono hV_sub ha₀ ha₀_le S_max
  have htsum_S : (∑' p : S, μ (PiNat.wordCylinder p.1.2)) ≤ Computability.fairCoinMeasure V := by
    rw [tsum_eq_iSup_sum]
    exact iSup_le hfin_le
  let eSigma : (Σ n : ℕ, testSlice S n) ≃ S :=
    { toFun := fun x ↦ ⟨(x.1, x.2.1), mem_testSlice_iff.mp x.2.2⟩
      invFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, mem_testSlice_iff.mpr p.2⟩⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have htsum_slices : (∑' n : ℕ, μ (cylinderOpenSet (testSlice S n))) ≤
      Computability.fairCoinMeasure V := by
    calc ∑' n : ℕ, μ (cylinderOpenSet (testSlice S n))
        ≤ ∑' n : ℕ, ∑' σ : testSlice S n, μ (PiNat.wordCylinder σ.1) :=
          tsum_le_tsum fun n ↦ measure_cylinderOpenSet_le_tsum μ (testSlice S n)
      _ = ∑' x : Σ n : ℕ, testSlice S n, μ (PiNat.wordCylinder x.2.1) :=
          (tsum_sigma' fun x : Σ n : ℕ, testSlice S n ↦ μ (PiNat.wordCylinder x.2.1)).symm
      _ = ∑' p : S, μ (PiNat.wordCylinder p.1.2) :=
          eSigma.tsum_eq (fun p : S ↦ μ (PiNat.wordCylinder p.1.2))
      _ ≤ Computability.fairCoinMeasure V := htsum_S
  rw [isSolovayCorrect_iff]
  have hV_le_one : Computability.fairCoinMeasure V ≤ 1 := le_self_add.trans ha₀
  exact (htsum_slices.trans hV_le_one).trans_lt ENNReal.one_lt_top

/-- Every $K$-trivial binary sequence belongs to $\mathrm{NCR}_1$: no continuous probability
measure on Cantor space makes a $K$-trivial sequence $1$-random relative to any representation of
the measure. -/
theorem isNCR1_of_isKTrivial {Y : ℕ → Bool} (hY : Computability.IsKTrivial Y) :
    IsNCR1 Y := by
  rw [isNCR1_iff_forall]
  intro μ m _ hm hY_rand
  have : MeasureTheory.IsProbabilityMeasure μ := hm.isProbabilityMeasure
  -- 1. Obtain a c.e. K-trivial sequence `X` whose set oracle computes `Y`.
  obtain ⟨X, hX_ce, hX_K, hYX⟩ := exists_ce_isKTrivial_computes hY
  let AX : Set ℕ := {k : ℕ | X k = true}
  obtain ⟨c_X, hc_X_raw⟩ := Nat.Partrec.Code.exists_code.mp hX_ce
  have hc_X : ∀ k : ℕ, X k = true ↔ (c_X.eval k).Dom := fun k ↦ by
    have hk := congr_fun hc_X_raw (Encodable.encode k)
    simp only [Encodable.encodek] at hk
    rw [Encodable.encode_nat] at hk
    rw [hk, Part.dom_iff_mem]
    simp
  -- 2. Obtain an `X`-computable function `f` dominating `granularity hm` via Reimann–Slaman.
  obtain ⟨f, _, hf_comp, _, hf_meas, _⟩ :=
    exists_ce_dominated_modulus_package hX_ce hYX hm hY_rand
  -- 3. Obtain a single-oracle code `c_yf` computing `n ↦ binaryWordEquiv.symm (prefixWord Y (f n))`
  --    relative to `AX.oracle`.
  obtain ⟨cY, hcY⟩ := TauCeti.Oracle.Single.Code.turingReducible_iff_exists_code.mp hYX
  have hY_ind_comp : ComputableIn {AX.oracle} ({k : ℕ | Y k = true}.indicator (1 : ℕ → ℕ)) := by
    refine (TauCeti.Oracle.Single.Code.recursiveIn_eval AX.oracle cY).of_eq fun k ↦ ?_
    change TauCeti.Oracle.Single.Code.eval {n : ℕ | X n = true}.oracle cY k = _
    rw [hcY, Set.oracle_apply]
    simp
  have hY_compX : ComputableIn {AX.oracle} Y := by
    obtain ⟨_, hdec1_raw⟩ := Primrec.eq.comp Primrec.id (Primrec.const (1 : ℕ))
    have hdec1 : Primrec (fun v : ℕ ↦ decide (v = 1)) := hdec1_raw.of_eq fun v ↦ by simp
    refine (hdec1.computableIn.comp hY_ind_comp).of_eq fun k ↦ congrArg Part.some ?_
    cases hYk : Y k <;> simp [hYk]
  have hyf_comp : ComputableIn {AX.oracle}
      (fun n : ℕ ↦ Computability.binaryWordEquiv.symm (Computability.prefixWord Y (f n))) :=
    Computability.primrec_binaryWordEquiv_symm.computableIn.comp
      ((Computability.computableIn_prefixWord hY_compX).comp hf_comp)
  obtain ⟨c_yf, hc_yf_eq⟩ := TauCeti.Oracle.Single.Code.exists_code.mp hyf_comp
  have hc_yf : ∀ n : ℕ,
      Computability.binaryWordEquiv.symm (Computability.prefixWord Y (f n)) ∈
        TauCeti.Oracle.Single.Code.eval AX.oracle c_yf n := by
    intro n
    have hn := congr_fun hc_yf_eq n
    rw [hn]
    simp
  -- 4. Obtain Barmpalias's c.e. open cover `(g, V, V_stage, a₀)` for `X` and pick `a > a₀` by
  --    Kleene's recursion theorem so that `constructedOracleOpen c_X c_yf V_stage a X ⊆ V`.
  obtain ⟨g, V, V_stage, a₀, hg, _, hV_prim, hV_mono, hV_eq_raw, ha₀_slack, ha₀_le, _,
    hV_cover, _⟩ := exists_universal_ceOpen_cover_of_isKTrivial hX_K
  have hV_eq : V = ⋃ s : ℕ, wordListOpen (V_stage s) := by
    simpa only [wordListOpen_def] using hV_eq_raw
  have hV_sub : ∀ s : ℕ, wordListOpen (V_stage s) ⊆ V := fun s W hW ↦ by
    rw [hV_eq]
    exact Set.mem_iUnion.mpr ⟨s, hW⟩
  obtain ⟨a, ha₀_lt, hU_sub_V⟩ :=
    exists_ktrivial_confirm_cover c_X c_yf hg hV_prim ha₀_le hV_cover
  -- 5. Form the Solovay-correct `repSeq m`-test `S` and contradict `IsOneRandomRel m μ Y`.
  let S := confirmRelTest c_X c_yf V_stage a m
  have hS_rel : IsRelTest (repSeq m) S := isRelTest_confirmRelTest c_X c_yf hV_prim a m
  have hS_sol : IsSolovayCorrect μ S :=
    isSolovayCorrect_confirmRelTest hm hV_mono hV_sub ha₀_slack ha₀_lt.le
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (isOneRandomRel_iff_forall_solovay_eventually_notMem.mp hY_rand S hS_rel hS_sol)
  let n : ℕ := max N (a + 1)
  have han : a < n := Nat.lt_of_succ_le (le_max_right _ _)
  obtain ⟨t, cw, hconf⟩ :=
    exists_confirmedEvent_for_gt hc_X hc_yf hV_mono hV_eq hU_sub_V han
  have hreal_lt : μ.real (PiNat.wordCylinder (Computability.prefixWord Y (f n))) <
      (((2 : ℚ)⁻¹ ^ n : ℚ) : ℝ) := by
    have htop : (2 : ℝ≥0∞)⁻¹ ^ n ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
    have hlt := (ENNReal.toReal_lt_toReal (MeasureTheory.measure_ne_top μ _) htop).mpr (hf_meas n)
    rw [← MeasureTheory.measureReal_def, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat] at hlt
    simpa only [Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat] using hlt
  obtain ⟨k, hk⟩ := (hm.measure_real_lt_iff_exists_snd_lt _ _).mp hreal_lt
  have hmemS : Computability.prefixWord Y (f n) ∈ testSlice S n :=
    mem_testSlice_iff.mpr (mem_confirmRelTest_iff.mpr ⟨⟨t, cw, hconf⟩, ⟨k, hk⟩⟩)
  exact hN n (le_max_left _ _)
    (mem_cylinderOpenSet_iff.mpr
      ⟨Computability.prefixWord Y (f n), hmemS,
        Computability.prefixWord_self_mem_wordCylinder Y (f n)⟩)

/-- Inclusion form: the class of $K$-trivial binary sequences is contained in $\mathrm{NCR}_1$. -/
theorem kTrivial_subset_ncr1 :
    {Y : ℕ → Bool | Computability.IsKTrivial Y} ⊆ {Y : ℕ → Bool | IsNCR1 Y} :=
  fun _ hY ↦ isNCR1_of_isKTrivial hY

/-! ### Joint Non-Vacuity and Non-Triviality Witnesses -/

/-- Joint non-vacuity and proper-subset witness: there exists a non-constant $K$-trivial sequence
in $\mathrm{NCR}_1$, and there exists a binary sequence outside $\mathrm{NCR}_1$. -/
theorem exists_isKTrivial_and_isNCR1_and_exists_not_isNCR1 :
    (∃ Y : ℕ → Bool, Y 0 ≠ Y 1 ∧ Computability.IsKTrivial Y ∧ IsNCR1 Y) ∧
      (∃ R : ℕ → Bool, ¬ IsNCR1 R) := by
  obtain ⟨_, hp_raw⟩ : PrimrecPred (fun n : ℕ ↦ n % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
  have hcomp : Computable (fun n : ℕ ↦ decide (n % 2 = 0)) :=
    (hp_raw.of_eq fun _ ↦ rfl).to_comp
  have hK : Computability.IsKTrivial (fun n : ℕ ↦ decide (n % 2 = 0)) :=
    Computability.isKTrivial_of_computable hcomp
  exact ⟨⟨fun n ↦ decide (n % 2 = 0), by simp, hK, isNCR1_of_isKTrivial hK⟩, exists_not_isNCR1⟩

end Papers.arxiv_0812_1600

end
