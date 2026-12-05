module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Kai-Min Chung, Zhenming
   Liu, Michael Mitzenmacher, Rafail Ostrovsky, "AMS Without 4-Wise Independence on Product
   Domains", arXiv:0806.4790, https://arxiv.org/abs/0806.4790. Original paper copyright (c) 2008
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.KWiseIndependent
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_0806_4790.Defs
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Foundations.Data.Finset.OffDiag
import CslibFrontier.Probability.KWiseIndependent.TugOfWar
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-`k` Combinatorial Variance Analysis (`arXiv:0806.4790`, Section 4.1)

This module formalizes Section 4.1 (`\label{sec:analysis}`, `main.tex:567-703`) and Lemma 2
(`\label{lem:main_lemma}`, `main.tex:512-513`) of Braverman, Chung, Liu, Mitzenmacher, and
Ostrovsky, *"AMS Without 4-Wise Independence on Product Domains"* (`arXiv:0806.4790`), proving
`Var[Y] ≤ (3^k - 1) (𝔼[Y])² ≤ 3^k (𝔼[Y])²` for all `k, n : ℕ` via:

* projection `Φ_S` and inverse projection `Φ_S⁻¹` (Definition 2),
* pair groups `σ_S(c, d)` (Definition 3) and the decomposition of
  `Err = Y - 𝔼[Y]` (Eq. `\ref{eq:errdecompose}`),
* projected hashing `H_S(c)` (Definition 4, Eq.
  `\ref{eq: outside ht eprojected pairs}`),
* hyper-projections `Υ_{S, c}(v)` (Definition 5, Eq.
  `\ref{eq: turn_to_inner_prod}`),
* similarity `(a, b) ~ (c, d)` and dominance `c ≺ d` (Definition 6,
  Eq. `\ref{eq:final_err}`),
* the cross-term vanishing lemma (Lemma 3, `main.tex:668-675`) and
  diagonalized variance identity (Eq. `\ref{eq:simplified_var}`),
* the Cauchy–Schwarz chain (`main.tex:686-703`) establishing Lemma 2,
* a public counterexample (`counterexample_lemma_main_literal_l2Norm`) documenting the missing
  square typo `𝔼[Y] = ‖v‖` (instead of `‖v‖²`) in the statement of Lemma 2 at `main.tex:512`
  (the paper's own proof at `main.tex:575` computes `𝔼[Y] = ‖v‖²`).

## Main definitions

* `Papers.arxiv_0806_4790.productSketchErr`: centered error variable `Err = Y - ‖v‖²`.
* `Papers.arxiv_0806_4790.projVec`, `Papers.arxiv_0806_4790.invProjVec`: projection `Φ_S` and
  inverse projection `Φ_S⁻¹` (Definition 2).
* `Papers.arxiv_0806_4790.pairGroup`: pair group `σ_S(c, d)` (Definition 3).
* `Papers.arxiv_0806_4790.projHash`: projected hash `H_S(c)` (Definition 4).
* `Papers.arxiv_0806_4790.hyperProj`: hyper-projection `Υ_{S, c}(v)` (Definition 5).
* `Papers.arxiv_0806_4790.AreSimilarPairs`, `Papers.arxiv_0806_4790.DominatedBy`: pair
  similarity `~` and coordinatewise dominance `≺` (Definition 6).

## Main results

* `Papers.arxiv_0806_4790.card_pairGroup`: `|σ_S(c, d)| = n ^ |Sᶜ|`.
* `Papers.arxiv_0806_4790.card_similarPairs_of_dominatedBy`:
  `|{(a, b) | (a, b) ~ (c, d)}| = 2^|S|`.
* `Papers.arxiv_0806_4790.lemma_vanish`, `Papers.arxiv_0806_4790.lemma_vanish_iff`:
  Lemma 3 (`\label{lem:vanish}`, `main.tex:668-675`).
* `Papers.arxiv_0806_4790.variance_productSketch_eq_sum`: Eq. `\ref{eq:simplified_var}`.
* `Papers.arxiv_0806_4790.variance_productSketch_le_three_pow_sub_one`,
  `Papers.arxiv_0806_4790.lemma_main`: Lemma 2 (`\label{lem:main_lemma}`, `main.tex:512-513`,
  `701-703`).
* `Papers.arxiv_0806_4790.counterexample_lemma_main_literal_l2Norm`: counterexample to the
  missing-square typo `𝔼[Y] = ‖v‖` at `main.tex:512`.
-/

public section

namespace Papers.arxiv_0806_4790

open Finset Fintype Cslib.Probability
open scoped BigOperators

/-! ### Error variable `Err = Y - 𝔼[Y]` (`main.tex:580-582`) -/

/-- The centered sketch error `Err = Y - ‖v‖²` (`main.tex:581`, Eq. `\ref{eq:X defined}`). -/
def productSketchErr {ι Y : Type*} {k n : ℕ} (h : ι → Fin n → Y) (sgn : Y → ℝ)
    (θ : Fin k → ι) (v : (Fin k → Fin n) → ℝ) : ℝ :=
  productSketch h sgn θ v - sqL2Norm v

theorem productSketchErr_eq_sub {ι Y : Type*} {k n : ℕ} (h : ι → Fin n → Y) (sgn : Y → ℝ)
    (θ : Fin k → ι) (v : (Fin k → Fin n) → ℝ) :
    productSketchErr h sgn θ v = productSketch h sgn θ v - sqL2Norm v := by rfl

/-- Off-diagonal expansion of `Err` (`main.tex:581`, Eq. `\ref{eq:X defined}`):
`Err = ∑_{p ≠ q} H(p) H(q) v_p v_q`. -/
theorem productSketchErr_eq_sum_offDiag {ι Y : Type*} {k n : ℕ} (h : ι → Fin n → Y)
    {sgn : Y → ℝ} (hsgn : ∀ y, sgn y ^ 2 = 1) (θ : Fin k → ι) (v : (Fin k → Fin n) → ℝ) :
    productSketchErr h sgn θ v =
      ∑ pq ∈ (Finset.univ : Finset (Fin k → Fin n)).offDiag,
        productHash h sgn θ pq.1 * productHash h sgn θ pq.2 * (v pq.1 * v pq.2) := by
  rw [productSketchErr_eq_sub, productSketch_eq_sq_sum, sqL2Norm_eq_sum,
    Finset.sq_sum_eq_sum_sq_add_sum_offDiag]
  have hdiag : ∑ p : Fin k → Fin n, (v p * productHash h sgn θ p) ^ 2 =
      ∑ p : Fin k → Fin n, v p ^ 2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mul_pow, productHash_sq h hsgn, mul_one]
  rw [hdiag, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun pq _ ↦ by ring

/-! ### Definition 2 (`\label{def:projection}`, `main.tex:593-596`): Projection and inverse -/

/-- Projection `Φ_S(c) ∈ [n]^{|S|}` restricting an index vector `c : Fin k → Fin n` to coordinates
in `S ⊆ [k]` (`main.tex:593-594`, Definition 2). -/
@[expose] def projVec {k n : ℕ} (S : Finset (Fin k)) (c : Fin k → Fin n) : ↥S → Fin n :=
  fun i ↦ c i.1

/-- Inverse projection `Φ_S⁻¹(a, b) ∈ [n]^k` combining `a : ↥S → Fin n` on `S` and
`b : ↥Sᶜ → Fin n` on `Sᶜ` (`main.tex:595-596`, Definition 2). -/
@[expose] def invProjVec {k n : ℕ} (S : Finset (Fin k)) (a : ↥S → Fin n) (b : ↥Sᶜ → Fin n) :
    Fin k → Fin n :=
  fun i ↦ if hi : i ∈ S then a ⟨i, hi⟩ else b ⟨i, Finset.mem_compl.mpr hi⟩

theorem projVec_invProjVec {k n : ℕ} (S : Finset (Fin k)) (a : ↥S → Fin n) (b : ↥Sᶜ → Fin n) :
    projVec S (invProjVec S a b) = a := by
  funext ⟨i, hi⟩
  simp [projVec, invProjVec, hi]

theorem projVec_compl_invProjVec {k n : ℕ} (S : Finset (Fin k)) (a : ↥S → Fin n)
    (b : ↥Sᶜ → Fin n) :
    projVec Sᶜ (invProjVec S a b) = b := by
  funext ⟨i, hi⟩
  have hnot : i ∉ S := Finset.mem_compl.mp hi
  simp [projVec, invProjVec, hnot]

theorem invProjVec_projVec {k n : ℕ} (S : Finset (Fin k)) (c : Fin k → Fin n) :
    invProjVec S (projVec S c) (projVec Sᶜ c) = c := by
  funext i
  by_cases hi : i ∈ S <;> simp [projVec, invProjVec, hi]

/-- Equivalence `(Fin k → Fin n) ≃ (↥S → Fin n) × (↥Sᶜ → Fin n)` induced by `Φ_S` and `Φ_S⁻¹`. -/
def projVecEquiv {k n : ℕ} (S : Finset (Fin k)) :
    (Fin k → Fin n) ≃ (↥S → Fin n) × (↥Sᶜ → Fin n) where
  toFun c := (projVec S c, projVec Sᶜ c)
  invFun ab := invProjVec S ab.1 ab.2
  left_inv c := invProjVec_projVec S c
  right_inv ab := Prod.ext (projVec_invProjVec S ab.1 ab.2) (projVec_compl_invProjVec S ab.1 ab.2)

/-! ### Definition 3 (`\label{def:pairs projection}`, `main.tex:603-613`): Pair groups -/

/-- The pair group `σ_S(c, d)` (`main.tex:603-608`, Definition 3): pairs `(p, q) ∈ [n]^k × [n]^k`
satisfying `Φ_S(p) = c`, `Φ_S(q) = d`, and `Φ_{Sᶜ}(p) = Φ_{Sᶜ}(q)`. -/
def pairGroup {k n : ℕ} (S : Finset (Fin k)) (c d : ↥S → Fin n) :
    Finset ((Fin k → Fin n) × (Fin k → Fin n)) :=
  Finset.univ.filter fun pq ↦
    projVec S pq.1 = c ∧ projVec S pq.2 = d ∧ projVec Sᶜ pq.1 = projVec Sᶜ pq.2

theorem mem_pairGroup {k n : ℕ} {S : Finset (Fin k)} {c d : ↥S → Fin n}
    {pq : (Fin k → Fin n) × (Fin k → Fin n)} :
    pq ∈ pairGroup S c d ↔
      projVec S pq.1 = c ∧ projVec S pq.2 = d ∧ projVec Sᶜ pq.1 = projVec Sᶜ pq.2 := by
  simp [pairGroup]

/-- Explicit parametrization of `σ_S(c, d)` by `a : ↥Sᶜ → Fin n` (`main.tex:610`). -/
theorem pairGroup_eq_image {k n : ℕ} (S : Finset (Fin k)) (c d : ↥S → Fin n) :
    pairGroup S c d =
      Finset.univ.image fun a : ↥Sᶜ → Fin n ↦ (invProjVec S c a, invProjVec S d a) := by
  ext ⟨p, q⟩
  simp only [mem_pairGroup, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨hp, hq, hcompl⟩
    refine ⟨projVec Sᶜ p, ?_, ?_⟩
    · rw [← hp, invProjVec_projVec]
    · rw [← hq, hcompl, invProjVec_projVec]
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨projVec_invProjVec S c a, projVec_invProjVec S d a,
      (projVec_compl_invProjVec S c a).trans (projVec_compl_invProjVec S d a).symm⟩

private theorem invProjVec_pair_injective {k n : ℕ} (S : Finset (Fin k)) (c d : ↥S → Fin n) :
    Function.Injective (fun a : ↥Sᶜ → Fin n ↦ (invProjVec S c a, invProjVec S d a)) := by
  intro a₁ a₂ h
  have h1 := congrArg (projVec Sᶜ ∘ Prod.fst) h
  simpa only [Function.comp_apply, projVec_compl_invProjVec] using h1

/-- Exact cardinality `|σ_S(c, d)| = n ^ |Sᶜ|` (`main.tex:610`). -/
theorem card_pairGroup {k n : ℕ} (S : Finset (Fin k)) (c d : ↥S → Fin n) :
    #(pairGroup S c d) = n ^ #Sᶜ := by
  rw [pairGroup_eq_image, Finset.card_image_of_injective _ (invProjVec_pair_injective S c d),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

/-- Characterization of full Hamming distance on `↥S → Fin n`. -/
theorem hammingDist_eq_card_iff {α β : Type*} [Fintype α] [DecidableEq β] (c d : α → β) :
    hammingDist c d = Fintype.card α ↔ ∀ i : α, c i ≠ d i := by
  unfold hammingDist
  rw [← Finset.card_univ, Finset.card_filter_eq_iff]
  simp

/-- Partition of `Err` by pair groups (`main.tex:611-613`, Eq. `\ref{eq:errdecompose}`). -/
theorem productSketchErr_eq_sum_pairGroup {ι Y : Type*} {k n : ℕ} (h : ι → Fin n → Y)
    {sgn : Y → ℝ} (hsgn : ∀ y, sgn y ^ 2 = 1) (θ : Fin k → ι) (v : (Fin k → Fin n) → ℝ) :
    productSketchErr h sgn θ v =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S.Nonempty),
        ∑ cd ∈ Finset.univ.filter (fun cd : (↥S → Fin n) × (↥S → Fin n) ↦
            hammingDist cd.1 cd.2 = #S),
          ∑ pq ∈ pairGroup S cd.1 cd.2,
            productHash h sgn θ pq.1 * productHash h sgn θ pq.2 * (v pq.1 * v pq.2) := by
  rw [productSketchErr_eq_sum_offDiag h hsgn θ v]
  let idx : Finset (Σ S : Finset (Fin k), (↥S → Fin n) × (↥S → Fin n)) :=
    (Finset.univ.filter (fun S : Finset (Fin k) ↦ S.Nonempty)).sigma fun S ↦
      Finset.univ.filter fun cd : (↥S → Fin n) × (↥S → Fin n) ↦ hammingDist cd.1 cd.2 = #S
  have hpart : (Finset.univ : Finset (Fin k → Fin n)).offDiag =
      idx.biUnion fun x ↦ pairGroup x.1 x.2.1 x.2.2 := by
    ext ⟨p, q⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_biUnion, idx,
      Finset.mem_sigma, Finset.mem_filter, mem_pairGroup]
    constructor
    · intro hpq
      let S : Finset (Fin k) := Finset.univ.filter fun i ↦ p i ≠ q i
      have hSne : S.Nonempty := by
        obtain ⟨i, hi⟩ : ∃ i : Fin k, p i ≠ q i := by
          by_contra! hall
          exact hpq (funext hall)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      refine ⟨⟨S, (projVec S p, projVec S q)⟩, ⟨hSne, ?_⟩, rfl, rfl, ?_⟩
      · rw [show #S = Fintype.card ↥S from (Fintype.card_coe S).symm, hammingDist_eq_card_iff]
        intro ⟨i, hi⟩
        exact (Finset.mem_filter.mp hi).2
      · funext ⟨i, hi⟩
        have hnot : ¬(p i ≠ q i) := by
          intro hne
          exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        exact not_not.mp hnot
    · rintro ⟨⟨S, ⟨c, d⟩⟩, ⟨⟨i₀, hi₀⟩, hham⟩, h1, h2, -⟩
      dsimp only at hham hi₀ h1 h2
      rw [show #S = Fintype.card ↥S from (Fintype.card_coe S).symm,
        hammingDist_eq_card_iff] at hham
      intro heq
      have hc : c ⟨i₀, hi₀⟩ = d ⟨i₀, hi₀⟩ := by
        rw [← h1, ← h2]
        exact congrFun heq i₀
      exact hham ⟨i₀, hi₀⟩ hc
  have hdisj : Set.PairwiseDisjoint (idx : Set _)
      (fun x : Σ S : Finset (Fin k), (↥S → Fin n) × (↥S → Fin n) ↦ pairGroup x.1 x.2.1 x.2.2) := by
    rintro ⟨S₁, ⟨c₁, d₁⟩⟩ hx₁ ⟨S₂, ⟨c₂, d₂⟩⟩ hx₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ⟨p, q⟩ hp1 hp2
    simp only [Finset.mem_coe, idx, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx₁ hx₂
    rw [mem_pairGroup] at hp1 hp2
    dsimp only at hp1 hp2
    have hS : S₁ = S₂ := by
      ext i
      have hham1 : ∀ j : ↥S₁, c₁ j ≠ d₁ j :=
        (hammingDist_eq_card_iff c₁ d₁).mp (by simpa only [Fintype.card_coe] using hx₁.2)
      have hham2 : ∀ j : ↥S₂, c₂ j ≠ d₂ j :=
        (hammingDist_eq_card_iff c₂ d₂).mp (by simpa only [Fintype.card_coe] using hx₂.2)
      constructor
      · intro hi1
        by_contra hi2
        have hpq_eq : p i = q i :=
          congrFun hp2.2.2 ⟨i, Finset.mem_compl.mpr hi2⟩
        have hcd_ne : p i ≠ q i := by
          have := hham1 ⟨i, hi1⟩
          rwa [← hp1.1, ← hp1.2.1] at this
        exact hcd_ne hpq_eq
      · intro hi2
        by_contra hi1
        have hpq_eq : p i = q i :=
          congrFun hp1.2.2 ⟨i, Finset.mem_compl.mpr hi1⟩
        have hcd_ne : p i ≠ q i := by
          have := hham2 ⟨i, hi2⟩
          rwa [← hp2.1, ← hp2.2.1] at this
        exact hcd_ne hpq_eq
    subst hS
    apply hne
    have hc : c₁ = c₂ := hp1.1.symm.trans hp2.1
    have hd : d₁ = d₂ := hp1.2.1.symm.trans hp2.2.1
    subst hc hd
    rfl
  rw [hpart, Finset.sum_biUnion hdisj, Finset.sum_sigma]

/-! ### Definition 4 (`\label{def:projectedhashing}`, `main.tex:619-626`): Projected hashing -/

/-- Projected hash `H_S(c) = ∏_{i ∈ S} sgn (h (θ i) (c i))` (`main.tex:619-622`, Definition 4). -/
def projHash {ι Y : Type*} {k n : ℕ} (h : ι → Fin n → Y) (sgn : Y → ℝ)
    (θ : Fin k → ι) (S : Finset (Fin k)) (c : ↥S → Fin n) : ℝ :=
  ∏ i : ↥S, sgn (h (θ i.1) (c i))

theorem projHash_eq_prod {ι Y : Type*} {k n : ℕ} (h : ι → Fin n → Y) (sgn : Y → ℝ)
    (θ : Fin k → ι) (S : Finset (Fin k)) (c : ↥S → Fin n) :
    projHash h sgn θ S c = ∏ i : ↥S, sgn (h (θ i.1) (c i)) := by rfl

/-- On every pair `(p, q) ∈ σ_S(c, d)`, the product `H(p) H(q)` collapses to `H_S(c) H_S(d)`
(`main.tex:615-617`). -/
theorem productHash_mul_eq_projHash_of_mem_pairGroup {ι Y : Type*} {k n : ℕ} (h : ι → Fin n → Y)
    {sgn : Y → ℝ} (hsgn : ∀ y, sgn y ^ 2 = 1) (θ : Fin k → ι) {S : Finset (Fin k)}
    {c d : ↥S → Fin n} {pq : (Fin k → Fin n) × (Fin k → Fin n)} (hpq : pq ∈ pairGroup S c d) :
    productHash h sgn θ pq.1 * productHash h sgn θ pq.2 =
      projHash h sgn θ S c * projHash h sgn θ S d := by
  rw [mem_pairGroup] at hpq
  rcases hpq with ⟨hp, hq, hcompl⟩
  rw [productHash_eq_prod, productHash_eq_prod, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_prod_compl S]
  have hS : ∏ i ∈ S, sgn (h (θ i) (pq.1 i)) * sgn (h (θ i) (pq.2 i)) =
      projHash h sgn θ S c * projHash h sgn θ S d := by
    rw [projHash_eq_prod, projHash_eq_prod, ← Finset.prod_mul_distrib,
      ← Finset.prod_coe_sort S (fun i ↦ sgn (h (θ i) (pq.1 i)) * sgn (h (θ i) (pq.2 i)))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← hp, ← hq]
    rfl
  have hSc : ∏ i ∈ Sᶜ, sgn (h (θ i) (pq.1 i)) * sgn (h (θ i) (pq.2 i)) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have heq : pq.1 i = pq.2 i := congrFun hcompl ⟨i, hi⟩
    rw [heq, ← sq, hsgn]
  rw [hS, hSc, mul_one]

/-! ### Definition 5 (`\label{def:hyperproj}`, `main.tex:628-636`): Hyper-projection -/

/-- Hyper-projection `Υ_{S, c}(v) ∈ ℝ^{[n]^{|Sᶜ|}}` with entries `w_d = v_{Φ_S⁻¹(c, d)}`
(`main.tex:630-631`, Definition 5). -/
@[expose] def hyperProj {k n : ℕ} (S : Finset (Fin k)) (c : ↥S → Fin n)
    (v : (Fin k → Fin n) → ℝ) : (↥Sᶜ → Fin n) → ℝ :=
  fun d ↦ v (invProjVec S c d)

/-- The pair-group weight sum equals the inner product `⟨Υ_{S, c}(v), Υ_{S, d}(v)⟩`
(`main.tex:628-636`). -/
theorem sum_pairGroup_eq_dotProduct_hyperProj {k n : ℕ} (S : Finset (Fin k)) (c d : ↥S → Fin n)
    (v : (Fin k → Fin n) → ℝ) :
    ∑ pq ∈ pairGroup S c d, v pq.1 * v pq.2 = hyperProj S c v ⬝ᵥ hyperProj S d v := by
  rw [pairGroup_eq_image, Finset.sum_image (fun _ _ _ _ h ↦ invProjVec_pair_injective S c d h)]
  rfl

/-- Reformulation of `Err` via projected hashing and hyper-projection inner products
(`main.tex:634-636`, Eq. `\ref{eq: turn_to_inner_prod}`). -/
theorem productSketchErr_eq_sum_inner {ι Y : Type*} {k n : ℕ} (h : ι → Fin n → Y)
    {sgn : Y → ℝ} (hsgn : ∀ y, sgn y ^ 2 = 1) (θ : Fin k → ι) (v : (Fin k → Fin n) → ℝ) :
    productSketchErr h sgn θ v =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S.Nonempty),
        ∑ cd ∈ Finset.univ.filter (fun cd : (↥S → Fin n) × (↥S → Fin n) ↦
            hammingDist cd.1 cd.2 = #S),
          projHash h sgn θ S cd.1 * projHash h sgn θ S cd.2 *
            (hyperProj S cd.1 v ⬝ᵥ hyperProj S cd.2 v) := by
  rw [productSketchErr_eq_sum_pairGroup h hsgn θ v]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun cd _ ↦ ?_
  rw [← sum_pairGroup_eq_dotProduct_hyperProj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  rw [productHash_mul_eq_projHash_of_mem_pairGroup h hsgn θ hpq]

/-- Parseval identity for hyper-projections (`main.tex:701`):
`∑_{c ∈ [n]^{|S|}} ⟨Υ_{S, c}(v), Υ_{S, c}(v)⟩ = ‖v‖²`. -/
theorem sum_hyperProj_dot_self {k n : ℕ} (S : Finset (Fin k)) (v : (Fin k → Fin n) → ℝ) :
    ∑ c : ↥S → Fin n, hyperProj S c v ⬝ᵥ hyperProj S c v = sqL2Norm v := by
  rw [sqL2Norm_eq_sum, ← (projVecEquiv S).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  unfold dotProduct hyperProj
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [projVecEquiv, Equiv.coe_fn_symm_mk, sq]

/-! ### Definition 6 (`\label{def:similar pairs}`, `main.tex:643-655`): Similarity & dominance -/

/-- Pair similarity `(a, b) ~ (c, d)` (`main.tex:646`, Definition 6): for every coordinate `i`,
the unordered pair `{a i, b i}` equals `{c i, d i}`. -/
@[expose] def AreSimilarPairs {α : Type*} {n : ℕ} (a b c d : α → Fin n) : Prop :=
  ∀ i : α, ({a i, b i} : Finset (Fin n)) = {c i, d i}

/-- Coordinatewise dominance `c ≺ d` (`main.tex:648`, Definition 6): `c i < d i` for every `i`. -/
@[expose] def DominatedBy {α : Type*} {n : ℕ} (c d : α → Fin n) : Prop :=
  ∀ i : α, c i < d i

instance instDecidableAreSimilarPairs {α : Type*} [Fintype α] {n : ℕ} (a b c d : α → Fin n) :
    Decidable (AreSimilarPairs a b c d) :=
  inferInstanceAs (Decidable (∀ i : α, ({a i, b i} : Finset (Fin n)) = {c i, d i}))

instance instDecidableDominatedBy {α : Type*} [Fintype α] {n : ℕ} (c d : α → Fin n) :
    Decidable (DominatedBy c d) :=
  inferInstanceAs (Decidable (∀ i : α, c i < d i))

theorem areSimilarPairs_refl {α : Type*} {n : ℕ} (a b : α → Fin n) :
    AreSimilarPairs a b a b := fun _ ↦ rfl

theorem areSimilarPairs_symm {α : Type*} {n : ℕ} {a b c d : α → Fin n}
    (h : AreSimilarPairs a b c d) : AreSimilarPairs c d a b :=
  fun i ↦ (h i).symm

theorem areSimilarPairs_trans {α : Type*} {n : ℕ} {a b c d e f : α → Fin n}
    (h1 : AreSimilarPairs a b c d) (h2 : AreSimilarPairs c d e f) :
    AreSimilarPairs a b e f :=
  fun i ↦ (h1 i).trans (h2 i)

/-- `c ≺ d ⇒ Ham(c, d) = |α|` (`main.tex:648`). -/
theorem hammingDist_eq_card_of_dominatedBy {α : Type*} [Fintype α] {n : ℕ} {c d : α → Fin n}
    (hcd : DominatedBy c d) : hammingDist c d = Fintype.card α :=
  (hammingDist_eq_card_iff c d).mpr fun i ↦ (hcd i).ne

/-- Unordered-pair equality `{x, y} = {u, v}` is equivalent to `(x = u ∧ y = v) ∨ (x = v ∧ y = u)`
when `u ≠ v`. -/
private theorem pair_eq_pair_iff {β : Type*} [DecidableEq β] {x y u v : β} (huv : u ≠ v) :
    ({x, y} : Finset β) = {u, v} ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  constructor
  · intro h
    have hx : x ∈ ({u, v} : Finset β) := h ▸ Finset.mem_insert_self x {y}
    have hy : y ∈ ({u, v} : Finset β) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have hu : u ∈ ({x, y} : Finset β) := h.symm ▸ Finset.mem_insert_self u {v}
    have hv : v ∈ ({x, y} : Finset β) :=
      h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hu hv
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rcases hv with h1 | h1 <;> exact (huv h1.symm).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · rcases hu with h1 | h1 <;> exact (huv h1).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.pair_comm _ _

/-- Similar pairs produce identical projected hash products (`main.tex:652`). -/
theorem projHash_mul_eq_of_areSimilarPairs {ι Y : Type*} {k n : ℕ} (h : ι → Fin n → Y)
    (sgn : Y → ℝ) (θ : Fin k → ι) {S : Finset (Fin k)} {a b c d : ↥S → Fin n}
    (hcd : DominatedBy c d) (hsim : AreSimilarPairs a b c d) :
    projHash h sgn θ S a * projHash h sgn θ S b =
      projHash h sgn θ S c * projHash h sgn θ S d := by
  simp only [projHash_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases (pair_eq_pair_iff (hcd i).ne).mp (hsim i) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, mul_comm]

/-- Canonical dominated representative `(min(a, b), max(a, b))` of a full-Hamming-distance pair. -/
@[expose] def domRep {α : Type*} {n : ℕ} (ab : (α → Fin n) × (α → Fin n)) :
    (α → Fin n) × (α → Fin n) :=
  (fun i ↦ min (ab.1 i) (ab.2 i), fun i ↦ max (ab.1 i) (ab.2 i))

private theorem dominatedBy_domRep {α : Type*} {n : ℕ} {a b : α → Fin n} (hab : ∀ i, a i ≠ b i) :
    DominatedBy (domRep (a, b)).1 (domRep (a, b)).2 := fun i ↦ by
  dsimp only [domRep]
  rcases lt_or_gt_of_ne (hab i) with hlt | hgt
  · rwa [min_eq_left hlt.le, max_eq_right hlt.le]
  · rwa [min_eq_right hgt.le, max_eq_left hgt.le]

private theorem areSimilarPairs_domRep {α : Type*} {n : ℕ} (a b : α → Fin n) :
    AreSimilarPairs a b (domRep (a, b)).1 (domRep (a, b)).2 := fun i ↦ by
  dsimp only [domRep]
  rcases le_total (a i) (b i) with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]
  · rw [min_eq_right hle, max_eq_left hle, Finset.pair_comm]

/-- Uniqueness of the dominated representative in each similarity class (`main.tex:652`). -/
theorem domRep_unique {α : Type*} {n : ℕ} {a b c d : α → Fin n}
    (hcd : DominatedBy c d) (hsim : AreSimilarPairs a b c d) :
    domRep (a, b) = (c, d) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · dsimp only [domRep]
    rcases (pair_eq_pair_iff (hcd i).ne).mp (hsim i) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, min_eq_left (hcd i).le]
    · rw [h1, h2, min_eq_right (hcd i).le]
  · dsimp only [domRep]
    rcases (pair_eq_pair_iff (hcd i).ne).mp (hsim i) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, max_eq_right (hcd i).le]
    · rw [h1, h2, max_eq_left (hcd i).le]

/-- Exact size `2^{|α|}` of each similarity class `[c, d]` with `c ≺ d` (`main.tex:686`). -/
theorem card_similarPairs_of_dominatedBy {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    {c d : α → Fin n} (hcd : DominatedBy c d) :
    #{ab : (α → Fin n) × (α → Fin n) | AreSimilarPairs ab.1 ab.2 c d} = 2 ^ Fintype.card α := by
  let swapMask : (α → Bool) → (α → Fin n) × (α → Fin n) :=
    fun m ↦ (fun i ↦ if m i then d i else c i, fun i ↦ if m i then c i else d i)
  have hinj : Function.Injective swapMask := by
    intro m₁ m₂ h
    funext i
    have hi := congrFun (congrArg Prod.fst h) i
    dsimp only [swapMask] at hi
    cases hm1 : m₁ i <;> cases hm2 : m₂ i <;> simp only [hm1, hm2, Bool.false_eq_true, ↓reduceIte]
      at hi
    · rfl
    · exact ((hcd i).ne hi).elim
    · exact ((hcd i).ne.symm hi).elim
    · rfl
  have himg : (Finset.univ.filter fun ab : (α → Fin n) × (α → Fin n) ↦
      AreSimilarPairs ab.1 ab.2 c d) = Finset.univ.image swapMask := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hsim
      refine ⟨fun i ↦ decide (a i = d i), Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)⟩
      · rcases (pair_eq_pair_iff (hcd i).ne).mp (hsim i) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [swapMask, h1, (hcd i).ne]
        · simp [swapMask, h1]
      · rcases (pair_eq_pair_iff (hcd i).ne).mp (hsim i) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [swapMask, h1, h2, (hcd i).ne]
        · simp [swapMask, h1, h2]
    · rintro ⟨m, hm⟩ i
      have ha : a i = (swapMask m).1 i := congrFun (congrArg Prod.fst hm.symm) i
      have hb : b i = (swapMask m).2 i := congrFun (congrArg Prod.snd hm.symm) i
      rw [ha, hb]
      dsimp only [swapMask]
      cases m i
      · rfl
      · exact Finset.pair_comm (d i) (c i)
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool]

/-- Regrouping a sum over full-Hamming-distance pairs by their unique dominated representative. -/
private theorem sum_hammingDist_eq_sum_dominatedBy {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (f : (α → Fin n) × (α → Fin n) → ℝ) :
    ∑ ab ∈ Finset.univ.filter (fun ab : (α → Fin n) × (α → Fin n) ↦
        hammingDist ab.1 ab.2 = Fintype.card α), f ab =
      ∑ cd ∈ Finset.univ.filter (fun cd : (α → Fin n) × (α → Fin n) ↦ DominatedBy cd.1 cd.2),
        ∑ ab ∈ Finset.univ.filter (fun ab : (α → Fin n) × (α → Fin n) ↦
            AreSimilarPairs ab.1 ab.2 cd.1 cd.2), f ab := by
  have hmaps : ∀ ab ∈ Finset.univ.filter (fun ab : (α → Fin n) × (α → Fin n) ↦
      hammingDist ab.1 ab.2 = Fintype.card α),
      domRep ab ∈ Finset.univ.filter (fun cd : (α → Fin n) × (α → Fin n) ↦
        DominatedBy cd.1 cd.2) := by
    intro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hammingDist_eq_card_iff] at hab ⊢
    exact dominatedBy_domRep hab
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  refine Finset.sum_congr rfl fun ⟨c, d⟩ hcd ↦ ?_
  have hdom : DominatedBy c d := (Finset.mem_filter.mp hcd).2
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hammingDist_eq_card_iff]
  constructor
  · rintro ⟨-, hrep⟩
    have hc : (domRep (a, b)).1 = c := congrArg Prod.fst hrep
    have hd : (domRep (a, b)).2 = d := congrArg Prod.snd hrep
    rw [← hc, ← hd]
    exact areSimilarPairs_domRep a b
  · intro hsim
    refine ⟨fun i ↦ ?_, domRep_unique hdom hsim⟩
    rcases (pair_eq_pair_iff (hdom i).ne).mp (hsim i) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact (hdom i).ne
    · rw [h1, h2]; exact (hdom i).ne.symm

/-- Final grouped representation of `Err` (`main.tex:653-655`, Eq. `\ref{eq:final_err}`). -/
theorem productSketchErr_eq_final {ι Y : Type*} {k n : ℕ} (h : ι → Fin n → Y)
    {sgn : Y → ℝ} (hsgn : ∀ y, sgn y ^ 2 = 1) (θ : Fin k → ι) (v : (Fin k → Fin n) → ℝ) :
    productSketchErr h sgn θ v =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S.Nonempty),
        ∑ cd ∈ Finset.univ.filter (fun cd : (↥S → Fin n) × (↥S → Fin n) ↦
            DominatedBy cd.1 cd.2),
          projHash h sgn θ S cd.1 * projHash h sgn θ S cd.2 *
            (∑ ab ∈ Finset.univ.filter (fun ab : (↥S → Fin n) × (↥S → Fin n) ↦
                AreSimilarPairs ab.1 ab.2 cd.1 cd.2),
              hyperProj S ab.1 v ⬝ᵥ hyperProj S ab.2 v) := by
  rw [productSketchErr_eq_sum_inner h hsgn θ v]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [show #S = Fintype.card ↥S from (Fintype.card_coe S).symm,
    sum_hammingDist_eq_sum_dominatedBy]
  refine Finset.sum_congr rfl fun cd hcd ↦ ?_
  have hdom : DominatedBy cd.1 cd.2 := (Finset.mem_filter.mp hcd).2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hsim : AreSimilarPairs ab.1 ab.2 cd.1 cd.2 := (Finset.mem_filter.mp hab).2
  rw [projHash_mul_eq_of_areSimilarPairs h sgn θ hdom hsim]

/-! ### Lemma 3 (`\label{lem:vanish}`, `main.tex:668-675`) & Eq. `\ref{eq:simplified_var}` -/

section GeneralVarianceProof

variable {ι Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y] {k n : ℕ}

/-- **Lemma 3 (`\label{lem:vanish}`, `main.tex:668-675`)**: for any subsets `S, S' ⊆ [k]` and
dominated pairs `c ≺ d ∈ [n]^{|S|}`, `c' ≺ d' ∈ [n]^{|S'|}`, the expectation
`𝔼[H_S(c) H_S(d) H_{S'}(c') H_{S'}(d')]` equals `1` if `⟨S, (c, d)⟩ = ⟨S', (c', d')⟩` and `0`
otherwise. -/
theorem lemma_vanish {h : ι → Fin n → Y} {sgn : Y → ℝ}
    (hh : IsKWiseIndependentHash 4 h) (hsgn : ∀ y, sgn y ^ 2 = 1) (hsgn₀ : 𝔼 y, sgn y = 0)
    (S S' : Finset (Fin k)) {c d : ↥S → Fin n} (hcd : DominatedBy c d)
    {c' d' : ↥S' → Fin n} (hcd' : DominatedBy c' d') :
    𝔼 θ : Fin k → ι,
        projHash h sgn θ S c * projHash h sgn θ S d *
          (projHash h sgn θ S' c' * projHash h sgn θ S' d') =
      if (⟨S, (c, d)⟩ : Σ T : Finset (Fin k), (↥T → Fin n) × (↥T → Fin n)) = ⟨S', (c', d')⟩
      then 1 else 0 := by
  have hι := hh.nonempty
  have hprod_dite : ∀ (T : Finset (Fin k)) (g : ↥T → ℝ),
      ∏ i : ↥T, g i = ∏ j : Fin k, (if hj : j ∈ T then g ⟨j, hj⟩ else 1) := fun T g ↦ by
    rw [Finset.prod_dite, Finset.prod_const_one, mul_one]
    refine Finset.prod_nbij (fun i : ↥T ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg
        (fun x : {x : Fin k // x ∈ Finset.univ.filter (· ∈ T)} ↦ x.1) h))
      (fun x _ ↦ ⟨⟨x.1, (Finset.mem_filter.mp x.2).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hfactor : ∀ θ : Fin k → ι,
      projHash h sgn θ S c * projHash h sgn θ S d *
          (projHash h sgn θ S' c' * projHash h sgn θ S' d') =
        ∏ j : Fin k,
          ((if hj : j ∈ S then sgn (h (θ j) (c ⟨j, hj⟩)) * sgn (h (θ j) (d ⟨j, hj⟩)) else 1) *
           (if hj' : j ∈ S' then sgn (h (θ j) (c' ⟨j, hj'⟩)) * sgn (h (θ j) (d' ⟨j, hj'⟩))
            else 1)) := fun θ ↦ by
    rw [Finset.prod_mul_distrib]
    congr 1
    · rw [projHash_eq_prod, projHash_eq_prod, ← Finset.prod_mul_distrib]
      exact hprod_dite S (fun i ↦ sgn (h (θ i.1) (c i)) * sgn (h (θ i.1) (d i)))
    · rw [projHash_eq_prod, projHash_eq_prod, ← Finset.prod_mul_distrib]
      exact hprod_dite S' (fun i ↦ sgn (h (θ i.1) (c' i)) * sgn (h (θ i.1) (d' i)))
  simp only [hfactor]
  rw [← Fintype.prod_expect (g := fun j i ↦
    (if hj : j ∈ S then sgn (h i (c ⟨j, hj⟩)) * sgn (h i (d ⟨j, hj⟩)) else 1) *
    (if hj' : j ∈ S' then sgn (h i (c' ⟨j, hj'⟩)) * sgn (h i (d' ⟨j, hj'⟩)) else 1))]
  have hcoord : ∀ j : Fin k,
      𝔼 i : ι,
        (if hj : j ∈ S then sgn (h i (c ⟨j, hj⟩)) * sgn (h i (d ⟨j, hj⟩)) else 1) *
        (if hj' : j ∈ S' then sgn (h i (c' ⟨j, hj'⟩)) * sgn (h i (d' ⟨j, hj'⟩)) else 1) =
      if (j ∈ S ↔ j ∈ S') ∧
          ∀ (hj : j ∈ S) (hj' : j ∈ S'), c ⟨j, hj⟩ = c' ⟨j, hj'⟩ ∧ d ⟨j, hj⟩ = d' ⟨j, hj'⟩
      then 1 else 0 := fun j ↦ by
    by_cases hj : j ∈ S <;> by_cases hj' : j ∈ S'
    · have hlhs : (fun i : ι ↦
          (if hj : j ∈ S then sgn (h i (c ⟨j, hj⟩)) * sgn (h i (d ⟨j, hj⟩)) else 1) *
          (if hj' : j ∈ S' then sgn (h i (c' ⟨j, hj'⟩)) * sgn (h i (d' ⟨j, hj'⟩)) else 1)) =
          fun i : ι ↦ sgn (h i (c ⟨j, hj⟩)) * sgn (h i (d ⟨j, hj⟩)) *
            (sgn (h i (c' ⟨j, hj'⟩)) * sgn (h i (d' ⟨j, hj'⟩))) := by
        funext i; simp only [hj, hj', ↓reduceDIte]
      rw [hlhs, hh.expect_sign_mul_sign_mul_sign_mul_sign hsgn hsgn₀
        (hcd ⟨j, hj⟩).ne (hcd' ⟨j, hj'⟩).ne]
      congr 1
      apply propext
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨fun _ ↦ hj', fun _ ↦ hj⟩, fun _ _ ↦ ⟨h1.symm, h2.symm⟩⟩
        · have hlt1 := hcd ⟨j, hj⟩
          have hlt2 := hcd' ⟨j, hj'⟩
          rw [h1, h2] at hlt2
          exact (lt_asymm hlt1 hlt2).elim
      · rintro ⟨-, hall⟩
        obtain ⟨h1, h2⟩ := hall hj hj'
        exact Or.inl ⟨h1.symm, h2.symm⟩
    · simp only [hj, hj', ↓reduceDIte, mul_one, iff_false, not_true_eq_false, false_and, ↓reduceIte]
      exact (hh.mono (by norm_num)).expect_sign_mul_sign hsgn₀ (hcd ⟨j, hj⟩).ne
    · simp only [hj, hj', ↓reduceDIte, one_mul, false_iff, not_true_eq_false, false_and, ↓reduceIte]
      exact (hh.mono (by norm_num)).expect_sign_mul_sign hsgn₀ (hcd' ⟨j, hj'⟩).ne
    · simp only [hj, hj', ↓reduceDIte, mul_one, Fintype.expect_const, iff_self,
        IsEmpty.forall_iff, and_self, ↓reduceIte]
  simp only [hcoord, Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · intro hall
    have hS : S = S' := Finset.ext fun j ↦ (hall j (Finset.mem_univ j)).1
    subst hS
    congr 1
    exact Prod.ext
      (funext fun ⟨j, hj⟩ ↦ ((hall j (Finset.mem_univ j)).2 hj hj).1)
      (funext fun ⟨j, hj⟩ ↦ ((hall j (Finset.mem_univ j)).2 hj hj).2)
  · intro heq
    cases heq
    intro j _
    exact ⟨Iff.rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-- Direct restatement of Lemma 3 (`\label{lem:vanish}`, `main.tex:668-673`): the expectation lies
in `{0, 1}` and equals `1` iff `(S = S') ∧ HEq c c' ∧ HEq d d'`. -/
theorem lemma_vanish_iff {h : ι → Fin n → Y} {sgn : Y → ℝ}
    (hh : IsKWiseIndependentHash 4 h) (hsgn : ∀ y, sgn y ^ 2 = 1) (hsgn₀ : 𝔼 y, sgn y = 0)
    (S S' : Finset (Fin k)) {c d : ↥S → Fin n} (hcd : DominatedBy c d)
    {c' d' : ↥S' → Fin n} (hcd' : DominatedBy c' d') :
    (𝔼 θ : Fin k → ι,
        projHash h sgn θ S c * projHash h sgn θ S d *
          (projHash h sgn θ S' c' * projHash h sgn θ S' d') = 0 ∨
      𝔼 θ : Fin k → ι,
        projHash h sgn θ S c * projHash h sgn θ S d *
          (projHash h sgn θ S' c' * projHash h sgn θ S' d') = 1) ∧
    (𝔼 θ : Fin k → ι,
        projHash h sgn θ S c * projHash h sgn θ S d *
          (projHash h sgn θ S' c' * projHash h sgn θ S' d') = 1 ↔
      S = S' ∧ HEq c c' ∧ HEq d d') := by
  rw [lemma_vanish hh hsgn hsgn₀ S S' hcd hcd']
  constructor
  · split_ifs <;> simp
  · split_ifs with hEq
    · simp only [true_iff]
      cases hEq
      exact ⟨rfl, HEq.rfl, HEq.rfl⟩
    · simp only [zero_ne_one, false_iff]
      rintro ⟨rfl, hc, hd⟩
      cases eq_of_heq hc
      cases eq_of_heq hd
      exact hEq rfl

/-- Diagonalized variance identity (`main.tex:678-680`, Eq. `\ref{eq:simplified_var}`):
`Var[Y] = ∑_{S ≠ ∅} ∑_{c ≺ d} (∑_{(a,b) ~ (c,d)} ⟨Υ_{S,a}(v), Υ_{S,b}(v)⟩)²`. -/
theorem variance_productSketch_eq_sum {h : ι → Fin n → Y} {sgn : Y → ℝ}
    (hh : IsKWiseIndependentHash 4 h) (hsgn : ∀ y, sgn y ^ 2 = 1) (hsgn₀ : 𝔼 y, sgn y = 0)
    (v : (Fin k → Fin n) → ℝ) :
    𝔼 θ : Fin k → ι, productSketchErr h sgn θ v ^ 2 =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S.Nonempty),
        ∑ cd ∈ Finset.univ.filter (fun cd : (↥S → Fin n) × (↥S → Fin n) ↦
            DominatedBy cd.1 cd.2),
          (∑ ab ∈ Finset.univ.filter (fun ab : (↥S → Fin n) × (↥S → Fin n) ↦
              AreSimilarPairs ab.1 ab.2 cd.1 cd.2),
            hyperProj S ab.1 v ⬝ᵥ hyperProj S ab.2 v) ^ 2 := by
  let idx : Finset (Σ S : Finset (Fin k), (↥S → Fin n) × (↥S → Fin n)) :=
    (Finset.univ.filter (fun S : Finset (Fin k) ↦ S.Nonempty)).sigma fun S ↦
      Finset.univ.filter fun cd : (↥S → Fin n) × (↥S → Fin n) ↦ DominatedBy cd.1 cd.2
  let coeff (x : Σ S : Finset (Fin k), (↥S → Fin n) × (↥S → Fin n)) : ℝ :=
    ∑ ab ∈ Finset.univ.filter (fun ab : (↥x.1 → Fin n) × (↥x.1 → Fin n) ↦
        AreSimilarPairs ab.1 ab.2 x.2.1 x.2.2),
      hyperProj x.1 ab.1 v ⬝ᵥ hyperProj x.1 ab.2 v
  have herr : ∀ θ : Fin k → ι, productSketchErr h sgn θ v =
      ∑ x ∈ idx, (projHash h sgn θ x.1 x.2.1 * projHash h sgn θ x.1 x.2.2) * coeff x := fun θ ↦ by
    rw [productSketchErr_eq_final h hsgn θ v, Finset.sum_sigma]
  have herr2 : ∀ θ : Fin k → ι, productSketchErr h sgn θ v ^ 2 =
      ∑ x ∈ idx, ∑ y ∈ idx,
        (coeff x * coeff y) *
          (projHash h sgn θ x.1 x.2.1 * projHash h sgn θ x.1 x.2.2 *
            (projHash h sgn θ y.1 y.2.1 * projHash h sgn θ y.1 y.2.2)) := fun θ ↦ by
    rw [herr θ, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  simp only [herr2, Finset.expect_sum_comm, ← Finset.mul_expect]
  have hrhs :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S.Nonempty),
        ∑ cd ∈ Finset.univ.filter (fun cd : (↥S → Fin n) × (↥S → Fin n) ↦
            DominatedBy cd.1 cd.2),
          (∑ ab ∈ Finset.univ.filter (fun ab : (↥S → Fin n) × (↥S → Fin n) ↦
              AreSimilarPairs ab.1 ab.2 cd.1 cd.2),
            hyperProj S ab.1 v ⬝ᵥ hyperProj S ab.2 v) ^ 2 =
      ∑ x ∈ idx, coeff x ^ 2 :=
    (Finset.sum_sigma _ _ fun x ↦ coeff x ^ 2).symm
  rw [hrhs]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxdom : DominatedBy x.2.1 x.2.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
  rw [Finset.sum_eq_single x]
  · rw [lemma_vanish hh hsgn hsgn₀ x.1 x.1 hxdom hxdom]
    simp only [↓reduceIte, mul_one, sq]
  · intro y hy hyx
    have hydom : DominatedBy y.2.1 y.2.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2).2
    rw [lemma_vanish hh hsgn hsgn₀ x.1 y.1 hxdom hydom]
    simp only [hyx.symm, ↓reduceIte, mul_zero]
  · intro hx'
    exact (hx' hx).elim

/-! ### Cauchy–Schwarz chain and Lemma 2 (`\label{lem:main_lemma}`, `main.tex:686-703`) -/

/-- **Sharp variance bound for the general-`k` product AMS sketch** (`main.tex:702`):
`Var[Y] ≤ (3^k - 1) (𝔼[Y])²` for all `k, n : ℕ` and all `v ∈ ℝ^{[n]^k}`. -/
theorem variance_productSketch_le_three_pow_sub_one {h : ι → Fin n → Y} {sgn : Y → ℝ}
    (hh : IsKWiseIndependentHash 4 h) (hsgn : ∀ y, sgn y ^ 2 = 1) (hsgn₀ : 𝔼 y, sgn y = 0)
    (v : (Fin k → Fin n) → ℝ) :
    𝔼 θ : Fin k → ι, (productSketch h sgn θ v - 𝔼 θ', productSketch h sgn θ' v) ^ 2 ≤
      ((3 : ℝ) ^ k - 1) * (𝔼 θ : Fin k → ι, productSketch h sgn θ v) ^ 2 := by
  have hmean := expect_productSketch (hh.mono (by norm_num)) hsgn hsgn₀ v
  rw [hmean]
  have herr_eq : (fun θ : Fin k → ι ↦ (productSketch h sgn θ v - sqL2Norm v) ^ 2) =
      fun θ : Fin k → ι ↦ productSketchErr h sgn θ v ^ 2 := by
    funext θ; rw [productSketchErr_eq_sub]
  rw [herr_eq, variance_productSketch_eq_sum hh hsgn hsgn₀ v]
  -- Step 1: Bound the inner sum for each nonempty `S ⊆ [k]` by `2^|S| * (‖v‖²)²`.
  have hS_bound : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S.Nonempty),
      ∑ cd ∈ Finset.univ.filter (fun cd : (↥S → Fin n) × (↥S → Fin n) ↦
          DominatedBy cd.1 cd.2),
        (∑ ab ∈ Finset.univ.filter (fun ab : (↥S → Fin n) × (↥S → Fin n) ↦
            AreSimilarPairs ab.1 ab.2 cd.1 cd.2),
          hyperProj S ab.1 v ⬝ᵥ hyperProj S ab.2 v) ^ 2 ≤
      (2 : ℝ) ^ #S * sqL2Norm v ^ 2 := by
    intro S _
    -- Cauchy–Schwarz 1 & 2 (`main.tex:688-690`)
    have hcs12 : ∀ cd ∈ Finset.univ.filter (fun cd : (↥S → Fin n) × (↥S → Fin n) ↦
          DominatedBy cd.1 cd.2),
        (∑ ab ∈ Finset.univ.filter (fun ab : (↥S → Fin n) × (↥S → Fin n) ↦
            AreSimilarPairs ab.1 ab.2 cd.1 cd.2),
          hyperProj S ab.1 v ⬝ᵥ hyperProj S ab.2 v) ^ 2 ≤
        (2 : ℝ) ^ #S *
          ∑ ab ∈ Finset.univ.filter (fun ab : (↥S → Fin n) × (↥S → Fin n) ↦
              AreSimilarPairs ab.1 ab.2 cd.1 cd.2),
            (hyperProj S ab.1 v ⬝ᵥ hyperProj S ab.1 v) *
              (hyperProj S ab.2 v ⬝ᵥ hyperProj S ab.2 v) := by
      intro cd hcd
      have hdom : DominatedBy cd.1 cd.2 := (Finset.mem_filter.mp hcd).2
      have hcard := card_similarPairs_of_dominatedBy hdom
      rw [Fintype.card_coe] at hcard
      calc (∑ ab ∈ Finset.univ.filter (fun ab : (↥S → Fin n) × (↥S → Fin n) ↦
              AreSimilarPairs ab.1 ab.2 cd.1 cd.2),
            hyperProj S ab.1 v ⬝ᵥ hyperProj S ab.2 v) ^ 2
          ≤ (#(Finset.univ.filter (fun ab : (↥S → Fin n) × (↥S → Fin n) ↦
                AreSimilarPairs ab.1 ab.2 cd.1 cd.2)) : ℝ) *
              ∑ ab ∈ Finset.univ.filter (fun ab : (↥S → Fin n) × (↥S → Fin n) ↦
                  AreSimilarPairs ab.1 ab.2 cd.1 cd.2),
                (hyperProj S ab.1 v ⬝ᵥ hyperProj S ab.2 v) ^ 2 :=
            sq_sum_le_card_mul_sum_sq
        _ = (2 : ℝ) ^ #S *
              ∑ ab ∈ Finset.univ.filter (fun ab : (↥S → Fin n) × (↥S → Fin n) ↦
                  AreSimilarPairs ab.1 ab.2 cd.1 cd.2),
                (hyperProj S ab.1 v ⬝ᵥ hyperProj S ab.2 v) ^ 2 := by
            rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ (2 : ℝ) ^ #S *
              ∑ ab ∈ Finset.univ.filter (fun ab : (↥S → Fin n) × (↥S → Fin n) ↦
                  AreSimilarPairs ab.1 ab.2 cd.1 cd.2),
                (hyperProj S ab.1 v ⬝ᵥ hyperProj S ab.1 v) *
                  (hyperProj S ab.2 v ⬝ᵥ hyperProj S ab.2 v) := by
            gcongr with ab _
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
              (hyperProj S ab.1 v) (hyperProj S ab.2 v)
            simpa only [dotProduct, sq] using hcs
    -- Recombine similarity classes and drop full-Hamming restriction (`main.tex:694-699`)
    calc ∑ cd ∈ Finset.univ.filter (fun cd : (↥S → Fin n) × (↥S → Fin n) ↦
            DominatedBy cd.1 cd.2),
          (∑ ab ∈ Finset.univ.filter (fun ab : (↥S → Fin n) × (↥S → Fin n) ↦
              AreSimilarPairs ab.1 ab.2 cd.1 cd.2),
            hyperProj S ab.1 v ⬝ᵥ hyperProj S ab.2 v) ^ 2
        ≤ ∑ cd ∈ Finset.univ.filter (fun cd : (↥S → Fin n) × (↥S → Fin n) ↦
            DominatedBy cd.1 cd.2),
          (2 : ℝ) ^ #S *
            ∑ ab ∈ Finset.univ.filter (fun ab : (↥S → Fin n) × (↥S → Fin n) ↦
                AreSimilarPairs ab.1 ab.2 cd.1 cd.2),
              (hyperProj S ab.1 v ⬝ᵥ hyperProj S ab.1 v) *
                (hyperProj S ab.2 v ⬝ᵥ hyperProj S ab.2 v) :=
          Finset.sum_le_sum hcs12
      _ = (2 : ℝ) ^ #S *
            ∑ ab ∈ Finset.univ.filter (fun ab : (↥S → Fin n) × (↥S → Fin n) ↦
                hammingDist ab.1 ab.2 = Fintype.card ↥S),
              (hyperProj S ab.1 v ⬝ᵥ hyperProj S ab.1 v) *
                (hyperProj S ab.2 v ⬝ᵥ hyperProj S ab.2 v) := by
          rw [← Finset.mul_sum, ← sum_hammingDist_eq_sum_dominatedBy]
      _ ≤ (2 : ℝ) ^ #S *
            ∑ ab : (↥S → Fin n) × (↥S → Fin n),
              (hyperProj S ab.1 v ⬝ᵥ hyperProj S ab.1 v) *
                (hyperProj S ab.2 v ⬝ᵥ hyperProj S ab.2 v) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun ab ↦ ?_) (by positivity)
          have h1 : 0 ≤ hyperProj S ab.1 v ⬝ᵥ hyperProj S ab.1 v :=
            Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
          have h2 : 0 ≤ hyperProj S ab.2 v ⬝ᵥ hyperProj S ab.2 v :=
            Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
          exact mul_nonneg h1 h2
      _ = (2 : ℝ) ^ #S * sqL2Norm v ^ 2 := by
          rw [Fintype.sum_prod_type]
          dsimp only
          rw [← Finset.sum_mul_sum, ← sq, sum_hyperProj_dot_self]
  -- Step 2: Sum `2^|S|` over all nonempty subsets `S ⊆ [k]` (`main.tex:702`).
  have hsum_pow :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S.Nonempty), (2 : ℝ) ^ #S =
        (3 : ℝ) ^ k - 1 := by
    have hall : ∑ S : Finset (Fin k), (2 : ℝ) ^ #S = (3 : ℝ) ^ k := by
      have hbin := Finset.prod_add (fun _ : Fin k ↦ (2 : ℝ)) (fun _ : Fin k ↦ (1 : ℝ)) Finset.univ
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow, mul_one,
        Finset.powerset_univ] at hbin
      simpa only [show (2 + 1 : ℝ) = 3 by norm_num] using hbin.symm
    have hsplit : (Finset.univ : Finset (Finset (Fin k))) =
        insert ∅ (Finset.univ.filter fun S : Finset (Fin k) ↦ S.Nonempty) := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      exact S.eq_empty_or_nonempty
    have hnotmem : (∅ : Finset (Fin k)) ∉
        Finset.univ.filter (fun S : Finset (Fin k) ↦ S.Nonempty) := by
      simp
    have hsum_ins := congrArg (fun T : Finset (Finset (Fin k)) ↦ ∑ S ∈ T, (2 : ℝ) ^ #S) hsplit
    rw [Finset.sum_insert hnotmem, Finset.card_empty, pow_zero] at hsum_ins
    linarith
  calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S.Nonempty),
        ∑ cd ∈ Finset.univ.filter (fun cd : (↥S → Fin n) × (↥S → Fin n) ↦
            DominatedBy cd.1 cd.2),
          (∑ ab ∈ Finset.univ.filter (fun ab : (↥S → Fin n) × (↥S → Fin n) ↦
              AreSimilarPairs ab.1 ab.2 cd.1 cd.2),
            hyperProj S ab.1 v ⬝ᵥ hyperProj S ab.2 v) ^ 2
      ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S.Nonempty),
          (2 : ℝ) ^ #S * sqL2Norm v ^ 2 := Finset.sum_le_sum hS_bound
    _ = (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S.Nonempty), (2 : ℝ) ^ #S) *
          sqL2Norm v ^ 2 := (Finset.sum_mul _ _ _).symm
    _ = ((3 : ℝ) ^ k - 1) * sqL2Norm v ^ 2 := by rw [hsum_pow]

/-- **Lemma 2 (`\label{lem:main_lemma}`, `main.tex:512-513`, repaired `𝔼[Y] = ‖v‖²`)**:
for any `k, n : ℕ`, any vector `v ∈ ℝ^{[n]^k}`, and `k` independent 4-wise independent sign hash
functions `h₁, …, h_k : [n] → {-1, 1}`, the product AMS sketch `Y = (∑_p v_p H(p))²` satisfies
`𝔼[Y] = ‖v‖²` and `Var[Y] ≤ 3^k (𝔼[Y])²`. -/
theorem lemma_main {h : ι → Fin n → Y} {sgn : Y → ℝ}
    (hh : IsKWiseIndependentHash 4 h) (hsgn : ∀ y, sgn y ^ 2 = 1) (hsgn₀ : 𝔼 y, sgn y = 0)
    (v : (Fin k → Fin n) → ℝ) :
    𝔼 θ : Fin k → ι, productSketch h sgn θ v = sqL2Norm v ∧
      𝔼 θ : Fin k → ι, (productSketch h sgn θ v - 𝔼 θ', productSketch h sgn θ' v) ^ 2 ≤
        (3 : ℝ) ^ k * (𝔼 θ : Fin k → ι, productSketch h sgn θ v) ^ 2 := by
  refine ⟨expect_productSketch (hh.mono (by norm_num)) hsgn hsgn₀ v, ?_⟩
  have hle := variance_productSketch_le_three_pow_sub_one hh hsgn hsgn₀ v
  have hsq : 0 ≤ (𝔼 θ : Fin k → ι, productSketch h sgn θ v) ^ 2 := sq_nonneg _
  linarith

/-- **Counterexample to the literal typo `𝔼[Y] = ‖v‖` in `main.tex:512`**:
for `k = 3`, `n = 4`, and the single-entry vector `v` with `v 0 = 2` and `v p = 0` for `p ≠ 0`,
under any 4-wise independent sign hash family `h`, `𝔼[Y] = 4 = ‖v‖²` whereas `‖v‖ = 2`, so
`𝔼[Y] ≠ ‖v‖`. (The paper's proof at `main.tex:575` already computes `𝔼[Y] = ‖v‖²`.) -/
theorem counterexample_lemma_main_literal_l2Norm {h : ι → Fin 4 → Y} {sgn : Y → ℝ}
    (hh : IsKWiseIndependentHash 4 h) (hsgn : ∀ y, sgn y ^ 2 = 1) (hsgn₀ : 𝔼 y, sgn y = 0) :
    let v : (Fin 3 → Fin 4) → ℝ := fun p ↦ if p = 0 then 2 else 0
    𝔼 θ : Fin 3 → ι, productSketch h sgn θ v = 4 ∧
      l2Norm v = 2 ∧
      𝔼 θ : Fin 3 → ι, productSketch h sgn θ v ≠ l2Norm v := by
  intro v
  have hsq : sqL2Norm v = 4 := by
    rw [sqL2Norm_eq_sum]
    rw [Finset.sum_eq_single (0 : Fin 3 → Fin 4)]
    · simp [v]; norm_num
    · intro p _ hp; simp [v, hp]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  have hmean : 𝔼 θ : Fin 3 → ι, productSketch h sgn θ v = 4 := by
    rw [expect_productSketch (hh.mono (by norm_num)) hsgn hsgn₀ v, hsq]
  have hl2 : l2Norm v = 2 := by
    rw [l2Norm_eq_sqrt, hsq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨hmean, hl2, by rw [hmean, hl2]; norm_num⟩

end GeneralVarianceProof

end Papers.arxiv_0806_4790
