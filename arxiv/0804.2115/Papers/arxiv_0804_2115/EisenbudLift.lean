module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. A. Bokut, Yuqun Chen, Yongshan Chen,
   "Composition-Diamond Lemma for Tensor Product of Free Algebras", arXiv:0804.2115v2,
   https://arxiv.org/abs/0804.2115, DOI: https://doi.org/10.1016/j.jalgebra.2010.02.021.
   Original paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Groebner.MinimalBasis
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.MonomialOrder
public import Papers.arxiv_0804_2115.Basic
public import Papers.arxiv_0804_2115.CommutativeBridge
public import TauCeti.RingTheory.MvPolynomial.Groebner.Basic

import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import TauCeti.RingTheory.MvPolynomial.MonomialOrder

/-!
# Eisenbud–Peeva–Sturmfels Lifting of Commutative Gröbner Bases

This module proves Lemmas 4.3–4.4 and Theorem 4.5 (the Eisenbud–Peeva–Sturmfels lifting theorem
from minimal commutative Gröbner bases to associative Gröbner–Shirshov bases) in Section 4 of
Bokut, Chen, and Chen (`arXiv:0804.2115v2`), building on the commutative-to-noncommutative bridge
in `Papers.arxiv_0804_2115.CommutativeBridge`.

## Main declarations

- `Papers.arxiv_0804_2115.equivModLT_mul_deltaLinMap_mul`: Lemma 4.3,
  `a δ(s) b ≡ δ(γ(ab) s) mod (S₁, w)`.
- `Papers.arxiv_0804_2115.equivModLT_deltaLinMap_tail_mul`: Lemma 4.4,
  splitting `δ((f - f̄) g)` modulo `(S₁, w)` into `aᵢ δ(uᵢ g) bᵢ` with `uᵢ ∈ U(ḡ)`.
- `Papers.arxiv_0804_2115.trivialModLT_deltaLinMap_mul_of_mem`: generalized Lemma 4.4 reduction
  showing `δ(p g)` is trivial modulo `(S', w)` whenever `v + m.degree g ≺ γ(w)` for `v ∈ supp(p)`.
- `Papers.arxiv_0804_2115.isAssocGroebnerShirshovBasis_eisenbudLiftSet`: Theorem 4.5, showing
  that lifting a minimal Gröbner basis `S ⊆ k[X]` yields an associative Gröbner–Shirshov basis
  `S' ⊆ k⟨X⟩` under `epsOrder m`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:0804.2115v2`), Section 4,
lines 920–1038 (Lemmas 4.3–4.4 and Theorem 4.5). All proofs rely only on standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_0804_2115

section MainTheorems

variable {k X : Type*} [CommRing k]

private lemma freeMonoid_ext {u v : FreeMonoid X} (h : u.toList = v.toList) : u = v := by
  rw [← FreeMonoid.ofList_toList u, ← FreeMonoid.ofList_toList v, h]

private lemma degree_monomial_one_mul (m : MonomialOrder X) (u : X →₀ ℕ)
    {g : MvPolynomial X k} (hg : g ≠ 0) :
    m.degree (MvPolynomial.monomial u (1 : k) * g) = u + m.degree g := by
  have h1 : m.leadingCoeff (MvPolynomial.monomial u (1 : k)) ∈ nonZeroDivisors k := by
    rw [MonomialOrder.leadingCoeff_monomial]; exact Submonoid.one_mem _
  have hdeg := m.degree_mul_of_left_mem_nonZeroDivisors h1 hg
  have h10 : (1 : k) ≠ 0 := fun h0 ↦ hg <| by
    have : Subsingleton k := subsingleton_of_zero_eq_one h0.symm
    exact Subsingleton.elim g 0
  have hu : m.degree (MvPolynomial.monomial u (1 : k)) = u := by
    classical
    rw [MonomialOrder.degree_monomial, ite_eq_right h10]
  rwa [hu] at hdeg

private lemma leadingCoeff_monomial_one_mul (m : MonomialOrder X) (u : X →₀ ℕ)
    (g : MvPolynomial X k) :
    m.leadingCoeff (MvPolynomial.monomial u (1 : k) * g) = m.leadingCoeff g := by
  have h1 : m.leadingCoeff (MvPolynomial.monomial u (1 : k)) ∈ nonZeroDivisors k := by
    rw [MonomialOrder.leadingCoeff_monomial]; exact Submonoid.one_mem _
  rw [m.leadingCoeff_mul_of_left_mem_nonZeroDivisors h1, MonomialOrder.leadingCoeff_monomial,
    one_mul]

private lemma support_single_mul_mul_single_lt {lt : FreeMonoid X → FreeMonoid X → Prop}
    (hlt : IsMonomialOrder lt) (g : MonoidAlgebra k (FreeMonoid X)) (a b w : FreeMonoid X)
    (h : lt (a * monoidLeadingWord hlt g * b) w) :
    ∀ u ∈ (MonoidAlgebra.single a (1 : k) * g * MonoidAlgebra.single b (1 : k)).coeff.support,
      lt u w := fun _ hu ↦
  (support_single_mul_mul_single_le hlt g a b hu).elim (fun hlt' ↦ hlt.trans hlt' h) (· ▸ h)

private lemma support_assocComp_lt {lt : FreeMonoid X → FreeMonoid X → Prop}
    (hlt : IsMonomialOrder lt) {f g : MonoidAlgebra k (FreeMonoid X)}
    (hf : IsMonic hlt f) (hg : IsMonic hlt g) {w : FreeMonoid X}
    {comp : MonoidAlgebra k (FreeMonoid X)} (hcomp : IsAssocComposition hlt f g w comp) :
    ∀ u ∈ comp.coeff.support, lt u w := by
  cases hcomp with
  | intersection a b w hwf hwg _ =>
    have h1 := leadingWord_mul_left_mul_right hlt hf 1 b
    have h2 := leadingWord_mul_left_mul_right hlt hg a 1
    rw [← MonoidAlgebra.one_def, one_mul, one_mul, ← hwf] at h1
    rw [← MonoidAlgebra.one_def, mul_one, mul_one, ← hwg] at h2
    exact support_sub_lt_of_isMonic hlt h1.1 h2.1 h1.2 h2.2
  | inclusion a b hw =>
    have h2 := leadingWord_mul_left_mul_right hlt hg a b
    rw [← hw] at h2
    exact support_sub_lt_of_isMonic hlt hf h2.1 rfl h2.2

variable [LinearOrder X]

/-- If `w = a * deltaWord (m.degree s) * b` equals `deltaWord (gammaWord (a * b) + m.degree s)`,
then `single a 1 * deltaLinMap s * single b 1 ≡ deltaLinMap (monomial (gammaWord (a * b)) 1 * s)`
modulo `(commutatorSetX k X, w)`. -/
theorem equivModLT_mul_deltaLinMap_mul (m : MonomialOrder X) (a b : FreeMonoid X)
    (s : MvPolynomial X k)
    (hw : a * deltaWord (m.degree s) * b = deltaWord (gammaWord (a * b) + m.degree s)) :
    EquivModLT (isMonomialOrder_epsOrder m) (commutatorSetX k X)
      (a * deltaWord (m.degree s) * b)
      (MonoidAlgebra.single a (1 : k) * deltaLinMap s * MonoidAlgebra.single b (1 : k))
      (deltaLinMap (MvPolynomial.monomial (gammaWord (a * b)) (1 : k) * s)) := by
  classical
  rw [equivModLT_iff]
  set w := a * deltaWord (m.degree s) * b
  set h := MonoidAlgebra.single a (1 : k) * deltaLinMap s * MonoidAlgebra.single b (1 : k) -
    deltaLinMap (MvPolynomial.monomial (gammaWord (a * b)) (1 : k) * s)
  refine trivialModLT_commutatorSetX_of_gammaAlgHom_eq_zero m (w := w) (h := h) ?_ ?_
  · simp only [h, map_sub, map_mul, gammaAlgHom_single, gammaAlgHom_deltaLinMap, gammaWord_mul]
    rw [mul_right_comm, MvPolynomial.monomial_mul_monomial, one_mul, sub_self]
  · set s' := s - m.leadingTerm s
    have hs : s = m.leadingTerm s + s' := by simp [s']
    have hlead :
        MonoidAlgebra.single a (1 : k) * deltaLinMap (m.leadingTerm s) *
            MonoidAlgebra.single b (1 : k) =
          deltaLinMap (MvPolynomial.monomial (gammaWord (a * b)) (1 : k) * m.leadingTerm s) := by
      rw [MonomialOrder.leadingTerm, MvPolynomial.monomial_mul_monomial, one_mul,
        deltaLinMap_monomial, deltaLinMap_monomial, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, one_mul, mul_one]
      exact congrArg (MonoidAlgebra.single · (m.leadingCoeff s)) hw
    have hh : h = MonoidAlgebra.single a (1 : k) * deltaLinMap s' * MonoidAlgebra.single b (1 : k) -
        deltaLinMap (MvPolynomial.monomial (gammaWord (a * b)) (1 : k) * s') := by
      dsimp only [h]
      conv_lhs => rw [hs, map_add, mul_add, add_mul, mul_add, map_add, hlead]
      abel
    have hs'_lt : ∀ d ∈ s'.support, m.toSyn d < m.toSyn (m.degree s) := by
      intro d hd
      have hcoeff : s'.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      have hne : d ≠ m.degree s := by
        rintro rfl
        simp [s', MonomialOrder.leadingTerm, MonomialOrder.leadingCoeff] at hcoeff
      have hds : d ∈ s.support := by
        rw [MvPolynomial.mem_support_iff]
        intro h0
        simp [s', MonomialOrder.leadingTerm, h0, hne.symm] at hcoeff
      exact lt_of_le_of_ne (m.le_degree hds) fun heq ↦ hne (m.toSyn.injective heq)
    have hgw : gammaWord w = gammaWord (a * b) + m.degree s := by
      rw [hw, gammaWord_deltaWord]
    intro u hu
    rw [hh, MonoidAlgebra.coeff_sub] at hu
    rcases Finset.mem_union.mp (Finsupp.support_sub hu) with hu1 | hu2
    · rcases mem_support_single_mul_mul_single hu1 with ⟨v, hv, rfl⟩
      rcases mem_support_deltaLinMap_iff.mp hv with ⟨d, hd, rfl⟩
      rw [epsOrder_iff]; left; rw [hgw]
      have hga : gammaWord (a * deltaWord d * b) = gammaWord (a * b) + d := by
        simp only [gammaWord_mul, gammaWord_deltaWord]; abel
      rw [hga, map_add, map_add]
      have := hs'_lt d hd
      gcongr
    · rcases mem_support_deltaLinMap_iff.mp hu2 with ⟨e, he, rfl⟩
      have he' := MvPolynomial.mem_support_iff.mp he
      rw [MvPolynomial.coeff_monomial_mul'] at he'
      by_cases hle : gammaWord (a * b) ≤ e
      · rw [ite_eq_left hle, one_mul] at he'
        have hd : e - gammaWord (a * b) ∈ s'.support := MvPolynomial.mem_support_iff.mpr he'
        rw [epsOrder_iff]; left; rw [hgw, gammaWord_deltaWord]
        have heq : e = gammaWord (a * b) + (e - gammaWord (a * b)) :=
          (add_tsub_cancel_of_le hle).symm
        rw [heq, map_add, map_add]
        have := hs'_lt _ hd
        gcongr
      · rw [ite_eq_right hle] at he'
        exact absurd rfl he'

private lemma equivModLT_deltaLinMap_monomial_mul (m : MonomialOrder X)
    {g : MvPolynomial X k} (hg : g ≠ 0) (v : X →₀ ℕ) :
    EquivModLT (isMonomialOrder_epsOrder m) (commutatorSetX k X)
      (deltaWord (v + m.degree g))
      (deltaLinMap (MvPolynomial.monomial v (1 : k) * g))
      (MonoidAlgebra.single (deltaWord (leftPart (m.degree g) v)) (1 : k) *
        deltaLinMap (MvPolynomial.monomial (midPart (m.degree g) v) (1 : k) * g) *
        MonoidAlgebra.single (deltaWord (rightPart (m.degree g) v)) (1 : k)) := by
  set d := m.degree g
  set q := MvPolynomial.monomial (midPart d v) (1 : k) * g
  have hdeg_q : m.degree q = midPart d v + d := degree_monomial_one_mul m (midPart d v) hg
  have hsum := leftPart_add_midPart_add_rightPart d v
  have hv_split : leftPart d v + rightPart d v + midPart d v = v := by
    calc leftPart d v + rightPart d v + midPart d v
        = leftPart d v + midPart d v + rightPart d v := by abel
      _ = v := hsum
  have hwv : deltaWord (leftPart d v) * deltaWord (m.degree q) * deltaWord (rightPart d v) =
      deltaWord (gammaWord (deltaWord (leftPart d v) * deltaWord (rightPart d v)) +
        m.degree q) := by
    rw [hdeg_q, deltaWord_leftPart_mul_midPart_mul_rightPart]
    congr 1
    rw [gammaWord_mul, gammaWord_deltaWord, gammaWord_deltaWord]
    calc v + d = (leftPart d v + rightPart d v + midPart d v) + d := by rw [hv_split]
      _ = leftPart d v + rightPart d v + (midPart d v + d) := by abel
  have hlem := (equivModLT_mul_deltaLinMap_mul m (deltaWord (leftPart d v))
    (deltaWord (rightPart d v)) q hwv).symm
  rw [hdeg_q, deltaWord_leftPart_mul_midPart_mul_rightPart] at hlem
  have hmon_eq : MvPolynomial.monomial
      (gammaWord (deltaWord (leftPart d v) * deltaWord (rightPart d v))) (1 : k) * q =
      MvPolynomial.monomial v (1 : k) * g := by
    dsimp only [q]
    rw [← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul, gammaWord_mul,
      gammaWord_deltaWord, gammaWord_deltaWord, hv_split]
  rwa [hmon_eq] at hlem

/-- For `f, g ∈ k[X]` with `g ≠ 0` and `w = deltaWord (m.degree f + m.degree g)`,
`deltaLinMap ((f - m.leadingTerm f) * g)` is congruent modulo `(commutatorSetX k X, w)` to a
`k`-linear combination of `aᵢ * deltaLinMap (monomial uᵢ 1 * g) * bᵢ` with
`uᵢ ∈ middleMonomials (m.degree g)`, `aᵢ` supported on letters `≤ min(supp(ḡ))`, `bᵢ` supported
on letters `≥ max(supp(ḡ))`, and `gammaAlgHom (∑ αᵢ aᵢ uᵢ bᵢ) = f - m.leadingTerm f`. -/
theorem equivModLT_deltaLinMap_tail_mul (m : MonomialOrder X) (f g : MvPolynomial X k)
    (hg : g ≠ 0) :
    ∃ (I : Finset (X →₀ ℕ)) (α : (X →₀ ℕ) → k) (a b : (X →₀ ℕ) → FreeMonoid X)
      (u : (X →₀ ℕ) → (X →₀ ℕ)),
      (∀ i ∈ I, u i ∈ middleMonomials (m.degree g)) ∧
      (∀ i ∈ I, ∀ x ∈ (gammaWord (a i)).support, ∀ y ∈ (m.degree g).support, x ≤ y) ∧
      (∀ i ∈ I, ∀ x ∈ (gammaWord (b i)).support, ∀ y ∈ (m.degree g).support, y ≤ x) ∧
      gammaAlgHom (∑ i ∈ I, α i •
        MonoidAlgebra.single (a i * deltaWord (u i) * b i) (1 : k)) = f - m.leadingTerm f ∧
      EquivModLT (isMonomialOrder_epsOrder m) (commutatorSetX k X)
        (deltaWord (m.degree f + m.degree g))
        (deltaLinMap ((f - m.leadingTerm f) * g))
        (∑ i ∈ I, α i • (MonoidAlgebra.single (a i) (1 : k) *
          deltaLinMap (MvPolynomial.monomial (u i) (1 : k) * g) *
          MonoidAlgebra.single (b i) (1 : k))) := by
  classical
  set d := m.degree g
  set f' := f - m.leadingTerm f
  refine ⟨f'.support, fun v ↦ f'.coeff v,
    fun v ↦ deltaWord (leftPart d v),
    fun v ↦ deltaWord (rightPart d v),
    fun v ↦ midPart d v,
    fun v _ ↦ midPart_mem_middleMonomials d v,
    fun v _ x hx y hy ↦ leftPart_le_of_mem_support d v (by rwa [gammaWord_deltaWord] at hx) hy,
    fun v _ x hx y hy ↦ rightPart_ge_of_mem_support d v (by rwa [gammaWord_deltaWord] at hx) hy,
    ?_, ?_⟩
  · rw [map_sum]
    conv_rhs => rw [f'.as_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_smul, gammaAlgHom_single, gammaWord_mul, gammaWord_mul, gammaWord_deltaWord,
      gammaWord_deltaWord, gammaWord_deltaWord, leftPart_add_midPart_add_rightPart,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  · rw [equivModLT_iff]
    have hexp : deltaLinMap (f' * g) =
        ∑ v ∈ f'.support, f'.coeff v • deltaLinMap (MvPolynomial.monomial v (1 : k) * g) := by
      conv_lhs => rw [f'.as_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← map_smul, ← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hexp, ← Finset.sum_sub_distrib]
    refine trivialModLT_sum (isMonomialOrder_epsOrder m) (commutatorSetX k X) _ _ _ fun v hv ↦ ?_
    rw [← smul_sub]
    refine TrivialModLT.smul (f'.coeff v) ?_
    have hvlt : m.toSyn v < m.toSyn (m.degree f) := by
      have hcoeff : f'.coeff v ≠ 0 := MvPolynomial.mem_support_iff.mp hv
      have hne : v ≠ m.degree f := by
        rintro rfl
        simp [f', MonomialOrder.leadingTerm, MonomialOrder.leadingCoeff] at hcoeff
      have hvf : v ∈ f.support := by
        rw [MvPolynomial.mem_support_iff]
        intro h0
        simp [f', MonomialOrder.leadingTerm, h0, hne.symm] at hcoeff
      exact lt_of_le_of_ne (m.le_degree hvf) fun heq ↦ hne (m.toSyn.injective heq)
    refine (equivModLT_iff .. |>.mp (equivModLT_deltaLinMap_monomial_mul m hg v)).mono
      subset_rfl (Or.inl ((epsOrder_iff ..).mpr (Or.inl ?_)))
    rw [gammaWord_deltaWord, gammaWord_deltaWord, map_add, map_add]
    gcongr

/-- If `g ∈ S` (`g ≠ 0`) and every monomial `v ∈ p.support` satisfies
`v + m.degree g ≺[m] gammaWord w`, then `deltaLinMap (p * g)` is trivial modulo
`(eisenbudLiftSet m S, w)`. -/
theorem trivialModLT_deltaLinMap_mul_of_mem (m : MonomialOrder X)
    {S : Set (MvPolynomial X k)} {g : MvPolynomial X k} (hgS : g ∈ S) (hg0 : g ≠ 0)
    (p : MvPolynomial X k) (w : FreeMonoid X)
    (hbound : ∀ v ∈ p.support, m.toSyn (v + m.degree g) < m.toSyn (gammaWord w)) :
    TrivialModLT (isMonomialOrder_epsOrder m) (eisenbudLiftSet m S) w (deltaLinMap (p * g)) := by
  classical
  set d := m.degree g
  have hexp : deltaLinMap (p * g) =
      ∑ v ∈ p.support, p.coeff v • deltaLinMap (MvPolynomial.monomial v (1 : k) * g) := by
    conv_lhs => rw [p.as_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← map_smul, ← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hexp]
  refine trivialModLT_sum (isMonomialOrder_epsOrder m) (eisenbudLiftSet m S) w _ _ fun v hv ↦ ?_
  refine TrivialModLT.smul (p.coeff v) ?_
  set q := MvPolynomial.monomial (midPart d v) (1 : k) * g
  have hq0 : q ≠ 0 := by
    intro h0
    have hlc : m.leadingCoeff q = 0 := by rw [h0, MonomialOrder.leadingCoeff_zero]
    rw [leadingCoeff_monomial_one_mul] at hlc
    exact (MonomialOrder.leadingCoeff_ne_zero_iff.mpr hg0) hlc
  have hltw : epsOrder m (deltaWord (v + d)) w :=
    (epsOrder_iff ..).mpr (Or.inl (by rw [gammaWord_deltaWord]; exact hbound v hv))
  have hcomm : TrivialModLT (isMonomialOrder_epsOrder m) (eisenbudLiftSet m S) w
      (deltaLinMap (MvPolynomial.monomial v (1 : k) * g) -
        MonoidAlgebra.single (deltaWord (leftPart d v)) (1 : k) * deltaLinMap q *
          MonoidAlgebra.single (deltaWord (rightPart d v)) (1 : k)) :=
    (equivModLT_iff .. |>.mp (equivModLT_deltaLinMap_monomial_mul m hg0 v)).mono
      (commutatorSetX_subset_eisenbudLiftSet m S) (Or.inl hltw)
  have hgen : TrivialModLT (isMonomialOrder_epsOrder m) (eisenbudLiftSet m S) w
      (MonoidAlgebra.single (deltaWord (leftPart d v)) (1 : k) * deltaLinMap q *
        MonoidAlgebra.single (deltaWord (rightPart d v)) (1 : k)) := by
    refine trivialModLT_of_gen (isMonomialOrder_epsOrder m)
      ((mem_eisenbudLiftSet_iff ..).mpr
        (Or.inl ⟨g, hgS, midPart d v, midPart_mem_middleMonomials d v, rfl⟩))
      (deltaWord (leftPart d v)) (deltaWord (rightPart d v)) ?_
    rw [leadingWord_deltaLinMap m hq0, degree_monomial_one_mul m _ hg0,
      deltaWord_leftPart_mul_midPart_mul_rightPart]
    exact hltw
  have heq : deltaLinMap (MvPolynomial.monomial v (1 : k) * g) =
      (deltaLinMap (MvPolynomial.monomial v (1 : k) * g) -
        MonoidAlgebra.single (deltaWord (leftPart d v)) (1 : k) * deltaLinMap q *
          MonoidAlgebra.single (deltaWord (rightPart d v)) (1 : k)) +
        MonoidAlgebra.single (deltaWord (leftPart d v)) (1 : k) * deltaLinMap q *
          MonoidAlgebra.single (deltaWord (rightPart d v)) (1 : k) := by abel
  rw [heq]
  exact hcomm.add hgen

private lemma trivialModLT_deltaLinMap_of_mem_ideal (m : MonomialOrder X)
    {S : Set (MvPolynomial X k)} (hS : m.IsMinimalGroebnerBasis S (Ideal.span S))
    {p : MvPolynomial X k} (hp : p ∈ Ideal.span S) {w : FreeMonoid X}
    (hdeg : p = 0 ∨ m.toSyn (m.degree p) < m.toSyn (gammaWord w)) :
    TrivialModLT (isMonomialOrder_epsOrder m) (eisenbudLiftSet m S) w (deltaLinMap p) := by
  by_cases hp0 : p = 0
  · rw [hp0, map_zero]; exact trivialModLT_zero _ _ _
  · have hdeg_lt : m.toSyn (m.degree p) < m.toSyn (gammaWord w) :=
      hdeg.resolve_left hp0
    have hrem : m.IsRemainder p S 0 := hS.isGroebnerBasis.isRemainder_zero_iff_mem.mpr hp
    obtain ⟨q, hq_eq, hq_deg⟩ := hrem.exists_linearCombination
    rw [add_zero, Finsupp.linearCombination_apply] at hq_eq
    rw [hq_eq, Finsupp.sum, map_sum]
    refine trivialModLT_sum (isMonomialOrder_epsOrder m) (eisenbudLiftSet m S) w _ _ fun s hs ↦ ?_
    have hqs0 : q s ≠ 0 := Finsupp.mem_support_iff.mp hs
    have hs0 : (s : MvPolynomial X k) ≠ 0 := hS.ne_zero_of_mem s.2
    have hdb : m.toSyn (m.degree (s : MvPolynomial X k)) + m.toSyn (m.degree (q s)) ≤
        m.toSyn (m.degree p) :=
      (MonomialOrder.toWithBotSyn_withBotDegree_add_le_iff hs0 hqs0 hp0).mp (hq_deg s)
    rw [smul_eq_mul]
    refine trivialModLT_deltaLinMap_mul_of_mem m s.2 hs0 (q s) w fun v hv ↦ ?_
    have hv_le : m.toSyn v ≤ m.toSyn (m.degree (q s)) := m.le_degree hv
    calc m.toSyn (v + m.degree (s : MvPolynomial X k))
        = m.toSyn v + m.toSyn (m.degree (s : MvPolynomial X k)) := map_add _ _ _
      _ ≤ m.toSyn (m.degree (q s)) + m.toSyn (m.degree (s : MvPolynomial X k)) := by gcongr
      _ = m.toSyn (m.degree (s : MvPolynomial X k)) + m.toSyn (m.degree (q s)) := add_comm _ _
      _ ≤ m.toSyn (m.degree p) := hdb
      _ < m.toSyn (gammaWord w) := hdeg_lt

private lemma isMonic_of_mem_eisenbudLiftSet [Nontrivial k] (m : MonomialOrder X)
    {S : Set (MvPolynomial X k)} (hS : m.IsMinimalGroebnerBasis S (Ideal.span S))
    {f : MonoidAlgebra k (FreeMonoid X)} (hf : f ∈ eisenbudLiftSet m S) :
    IsMonic (isMonomialOrder_epsOrder m) f := by
  rcases (mem_eisenbudLiftSet_iff ..).mp hf with ⟨s, hs, u, _, rfl⟩ | hf_comm
  · have hlc : m.leadingCoeff (MvPolynomial.monomial u (1 : k) * s) = 1 := by
      rw [leadingCoeff_monomial_one_mul, hS.leadingCoeff_eq_one hs]
    exact isMonic_deltaLinMap m
      (MonomialOrder.leadingCoeff_ne_zero_iff.mp (by rw [hlc]; exact one_ne_zero)) hlc
  · rcases mem_commutatorSetX_iff.mp hf_comm with ⟨x, y, hyx, rfl⟩
    exact (isMonic_and_leadingWord_commutator m hyx).1

private lemma leadingWord_liftGen (m : MonomialOrder X)
    {S : Set (MvPolynomial X k)} (hS : m.IsMinimalGroebnerBasis S (Ideal.span S))
    {s : MvPolynomial X k} (hs : s ∈ S) (u : X →₀ ℕ) :
    monoidLeadingWord (isMonomialOrder_epsOrder m)
        (deltaLinMap (MvPolynomial.monomial u (1 : k) * s)) =
      deltaWord (u + m.degree s) := by
  have hs0 : s ≠ 0 := hS.ne_zero_of_mem hs
  have h10 : (1 : k) ≠ 0 := by
    rw [← hS.leadingCoeff_eq_one hs]
    exact MonomialOrder.leadingCoeff_ne_zero_iff.mpr hs0
  have hlc : m.leadingCoeff (MvPolynomial.monomial u (1 : k) * s) = 1 := by
    rw [leadingCoeff_monomial_one_mul, hS.leadingCoeff_eq_one hs]
  have hne : MvPolynomial.monomial u (1 : k) * s ≠ 0 :=
    MonomialOrder.leadingCoeff_ne_zero_iff.mp (by rw [hlc]; exact h10)
  rw [leadingWord_deltaLinMap m hne, degree_monomial_one_mul m u hs0]

/-- Shared reduction for lift-commutator compositions: if `comp` has all words `< w` and its
`γ`-image equals `c • (monomial (gammaWord (a * b) + u) 1 * s)` for some lifted generator with
`a * deltaWord (u + m.degree s) * b < w`, then `comp` is trivial modulo `(eisenbudLiftSet m S, w)`.
-/
private lemma trivialModLT_of_gammaAlgHom_eq_liftGen (m : MonomialOrder X)
    {S : Set (MvPolynomial X k)} (hS : m.IsMinimalGroebnerBasis S (Ideal.span S))
    {w : FreeMonoid X} {comp : MonoidAlgebra k (FreeMonoid X)}
    (hcomp_lt : ∀ z ∈ comp.coeff.support, epsOrder m z w)
    {s : MvPolynomial X k} (hs : s ∈ S) {u : X →₀ ℕ} (hu : u ∈ middleMonomials (m.degree s))
    (a b : FreeMonoid X) (c : k)
    (hlt : epsOrder m (a * deltaWord (u + m.degree s) * b) w)
    (hgamma : gammaAlgHom comp =
      c • (MvPolynomial.monomial (gammaWord (a * b) + u) (1 : k) * s)) :
    TrivialModLT (isMonomialOrder_epsOrder m) (eisenbudLiftSet m S) w comp := by
  classical
  set g := deltaLinMap (MvPolynomial.monomial u (1 : k) * s)
  set q := c • (MonoidAlgebra.single a (1 : k) * g * MonoidAlgebra.single b (1 : k))
  have hglw : monoidLeadingWord (isMonomialOrder_epsOrder m) g = deltaWord (u + m.degree s) :=
    leadingWord_liftGen m hS hs u
  have hq_triv : TrivialModLT (isMonomialOrder_epsOrder m) (eisenbudLiftSet m S) w q :=
    (trivialModLT_of_gen (isMonomialOrder_epsOrder m)
      ((mem_eisenbudLiftSet_iff ..).mpr (Or.inl ⟨s, hs, u, hu, rfl⟩))
      a b (hglw.symm ▸ hlt)).smul c
  have hker : gammaAlgHom (comp - q) = 0 := by
    rw [map_sub, hgamma]
    simp only [q, g, map_smul, map_mul, gammaAlgHom_single, gammaAlgHom_deltaLinMap, gammaWord_mul]
    rw [mul_right_comm, MvPolynomial.monomial_mul_monomial, one_mul, ← mul_assoc,
      MvPolynomial.monomial_mul_monomial, one_mul, sub_self]
  have hdiff : TrivialModLT (isMonomialOrder_epsOrder m) (commutatorSetX k X) w (comp - q) := by
    refine trivialModLT_commutatorSetX_of_gammaAlgHom_eq_zero m hker fun z hz ↦ ?_
    rw [MonoidAlgebra.coeff_sub] at hz
    rcases Finset.mem_union.mp (Finsupp.support_sub hz) with hz1 | hz2
    · exact hcomp_lt z hz1
    · have hz2' : z ∈ (c • (MonoidAlgebra.single a (1 : k) * g *
          MonoidAlgebra.single b (1 : k)).coeff).support := by
        simpa only [q, MonoidAlgebra.coeff_smul] using hz2
      exact support_single_mul_mul_single_lt (isMonomialOrder_epsOrder m) g a b w
        (hglw.symm ▸ hlt) z (Finsupp.support_smul hz2')
  have heq : comp = (comp - q) + q := by abel
  rw [heq]
  exact (hdiff.mono (commutatorSetX_subset_eisenbudLiftSet m S) (Or.inr rfl)).add hq_triv

private lemma eq_zero_or_degree_sub_lt (m : MonomialOrder X) {p₁ p₂ : MvPolynomial X k}
    {d : X →₀ ℕ} (hdeg1 : m.degree p₁ = d) (hdeg2 : m.degree p₂ = d)
    (hlc1 : m.leadingCoeff p₁ = 1) (hlc2 : m.leadingCoeff p₂ = 1) :
    p₁ - p₂ = 0 ∨ m.toSyn (m.degree (p₁ - p₂)) < m.toSyn d := by
  by_cases h0 : p₁ - p₂ = 0
  · exact Or.inl h0
  · right
    rw [← hdeg1]
    refine m.degree_sub_lt h0 (by rw [hdeg1, hdeg2]) ?_
    rw [hdeg1, ← hdeg2]
    change m.leadingCoeff p₂ = m.leadingCoeff p₁
    rw [hlc1, hlc2]

private lemma trivialModLT_comp_lift_lift [Nontrivial k] (m : MonomialOrder X)
    {S : Set (MvPolynomial X k)} (hS : m.IsMinimalGroebnerBasis S (Ideal.span S))
    {s₁ s₂ : MvPolynomial X k} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S)
    {u v : X →₀ ℕ} (a₁ b₁ a₂ b₂ w : FreeMonoid X)
    (hw1 : w = a₁ * deltaWord (u + m.degree s₁) * b₁)
    (hw2 : w = a₂ * deltaWord (v + m.degree s₂) * b₂)
    (hw_sorted : w.toList.Pairwise (· ≤ ·)) :
    TrivialModLT (isMonomialOrder_epsOrder m) (eisenbudLiftSet m S) w
      (MonoidAlgebra.single a₁ (1 : k) * deltaLinMap (MvPolynomial.monomial u (1 : k) * s₁) *
          MonoidAlgebra.single b₁ (1 : k) -
        MonoidAlgebra.single a₂ (1 : k) * deltaLinMap (MvPolynomial.monomial v (1 : k) * s₂) *
          MonoidAlgebra.single b₂ (1 : k)) := by
  set p₁ := MvPolynomial.monomial u (1 : k) * s₁
  set p₂ := MvPolynomial.monomial v (1 : k) * s₂
  have hdeg1 : m.degree p₁ = u + m.degree s₁ := degree_monomial_one_mul m u (hS.ne_zero_of_mem hs₁)
  have hdeg2 : m.degree p₂ = v + m.degree s₂ := degree_monomial_one_mul m v (hS.ne_zero_of_mem hs₂)
  have hw_eq : w = deltaWord (gammaWord w) := eq_deltaWord_of_pairwise_le hw_sorted
  have hw1' : a₁ * deltaWord (m.degree p₁) * b₁ =
      deltaWord (gammaWord (a₁ * b₁) + m.degree p₁) := by
    rw [hdeg1, ← hw1, hw_eq]
    congr 1; rw [hw1]; simp only [gammaWord_mul, gammaWord_deltaWord]; abel
  have hw2' : a₂ * deltaWord (m.degree p₂) * b₂ =
      deltaWord (gammaWord (a₂ * b₂) + m.degree p₂) := by
    rw [hdeg2, ← hw2, hw_eq]
    congr 1; rw [hw2]; simp only [gammaWord_mul, gammaWord_deltaWord]; abel
  have hlem1 := equivModLT_mul_deltaLinMap_mul m a₁ b₁ p₁ hw1'
  have hlem2 := equivModLT_mul_deltaLinMap_mul m a₂ b₂ p₂ hw2'
  rw [hdeg1, ← hw1, equivModLT_iff] at hlem1
  rw [hdeg2, ← hw2, equivModLT_iff] at hlem2
  set q₁ := MvPolynomial.monomial (gammaWord (a₁ * b₁)) (1 : k) * p₁
  set q₂ := MvPolynomial.monomial (gammaWord (a₂ * b₂)) (1 : k) * p₂
  have hq1_lc : m.leadingCoeff q₁ = 1 := by
    rw [leadingCoeff_monomial_one_mul, leadingCoeff_monomial_one_mul, hS.leadingCoeff_eq_one hs₁]
  have hq2_lc : m.leadingCoeff q₂ = 1 := by
    rw [leadingCoeff_monomial_one_mul, leadingCoeff_monomial_one_mul, hS.leadingCoeff_eq_one hs₂]
  have hp1_ne : p₁ ≠ 0 := MonomialOrder.leadingCoeff_ne_zero_iff.mp (by
    rw [leadingCoeff_monomial_one_mul, hS.leadingCoeff_eq_one hs₁]; exact one_ne_zero)
  have hp2_ne : p₂ ≠ 0 := MonomialOrder.leadingCoeff_ne_zero_iff.mp (by
    rw [leadingCoeff_monomial_one_mul, hS.leadingCoeff_eq_one hs₂]; exact one_ne_zero)
  have hq1_deg : m.degree q₁ = gammaWord w := by
    rw [degree_monomial_one_mul m _ hp1_ne, hdeg1, hw1]
    simp only [gammaWord_mul, gammaWord_deltaWord]; abel
  have hq2_deg : m.degree q₂ = gammaWord w := by
    rw [degree_monomial_one_mul m _ hp2_ne, hdeg2, hw2]
    simp only [gammaWord_mul, gammaWord_deltaWord]; abel
  have hdiff_ideal : TrivialModLT (isMonomialOrder_epsOrder m) (eisenbudLiftSet m S) w
      (deltaLinMap (q₁ - q₂)) :=
    trivialModLT_deltaLinMap_of_mem_ideal m hS
      (Ideal.sub_mem _
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span hs₁)))
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span hs₂))))
      (eq_zero_or_degree_sub_lt m hq1_deg hq2_deg hq1_lc hq2_lc)
  have hcomb :
      MonoidAlgebra.single a₁ (1 : k) * deltaLinMap p₁ * MonoidAlgebra.single b₁ (1 : k) -
        MonoidAlgebra.single a₂ (1 : k) * deltaLinMap p₂ * MonoidAlgebra.single b₂ (1 : k) =
      (MonoidAlgebra.single a₁ (1 : k) * deltaLinMap p₁ * MonoidAlgebra.single b₁ (1 : k) -
        deltaLinMap q₁) -
      (MonoidAlgebra.single a₂ (1 : k) * deltaLinMap p₂ * MonoidAlgebra.single b₂ (1 : k) -
        deltaLinMap q₂) + deltaLinMap (q₁ - q₂) := by rw [map_sub]; abel
  rw [hcomb]
  exact ((hlem1.mono (commutatorSetX_subset_eisenbudLiftSet m S) (Or.inr rfl)).sub
    (hlem2.mono (commutatorSetX_subset_eisenbudLiftSet m S) (Or.inr rfl))).add hdiff_ideal

private lemma not_subword_inv_of_pairwise_le {w a b : FreeMonoid X} {x y : X}
    (hw : w.toList.Pairwise (· ≤ ·)) (hyx : y < x)
    (heq : w = a * (FreeMonoid.of x * FreeMonoid.of y) * b) : False := by
  rw [heq, FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
    FreeMonoid.toList_of, FreeMonoid.toList_of, List.pairwise_append] at hw
  have h2 := (List.pairwise_append.mp hw.1).2.1
  rw [List.singleton_append, List.pairwise_cons] at h2
  exact not_le_of_gt hyx (h2.1 y (List.mem_singleton_self y))

omit [LinearOrder X] in
private lemma mem_support_add_of_right {u d : X →₀ ℕ} {z : X} (hz : z ∈ d.support) :
    z ∈ (u + d).support := by
  rw [Finsupp.mem_support_iff] at hz ⊢
  rw [Finsupp.add_apply]; omega

private lemma min_max_of_add_middle {d u : X →₀ ℕ} (hu : u ∈ middleMonomials d)
    (hne : (u + d).support.Nonempty) :
    ∃ hdne : d.support.Nonempty,
      ∀ z ∈ (u + d).support, d.support.min' hdne ≤ z ∧ z ≤ d.support.max' hdne := by
  have hdne : d.support.Nonempty := by
    obtain ⟨z, hz⟩ := hne
    rcases Finset.mem_union.mp (Finsupp.support_add hz) with hzu | hzd
    · obtain ⟨⟨a, ha, _⟩, _⟩ := mem_middleMonomials_iff.mp hu z hzu; exact ⟨a, ha⟩
    · exact ⟨z, hzd⟩
  refine ⟨hdne, fun z hz ↦ ?_⟩
  rcases Finset.mem_union.mp (Finsupp.support_add hz) with hzu | hzd
  · obtain ⟨⟨a, ha, haz⟩, ⟨b, hb, hzb⟩⟩ := mem_middleMonomials_iff.mp hu z hzu
    exact ⟨le_of_lt (lt_of_le_of_lt (Finset.min'_le _ a ha) haz),
      le_of_lt (lt_of_lt_of_le hzb (Finset.le_max' _ b hb))⟩
  · exact ⟨Finset.min'_le _ z hzd, Finset.le_max' _ z hzd⟩

private lemma trivialModLT_comp_lift_comm_inter (m : MonomialOrder X)
    {S : Set (MvPolynomial X k)} (hS : m.IsMinimalGroebnerBasis S (Ideal.span S))
    {s₁ : MvPolynomial X k} (hs₁ : s₁ ∈ S) {u : X →₀ ℕ} (hu : u ∈ middleMonomials (m.degree s₁))
    {x y : X} (hyx : y < x) {a b w : FreeMonoid X}
    (hwf : w = deltaWord (u + m.degree s₁) * b)
    (hwg : w = a * (FreeMonoid.of x * FreeMonoid.of y))
    (hoverlap : (deltaWord (u + m.degree s₁)).toList.length +
      (FreeMonoid.of x * FreeMonoid.of y).toList.length > w.toList.length)
    (hcomp_lt : ∀ z ∈ (deltaLinMap (MvPolynomial.monomial u (1 : k) * s₁) *
      MonoidAlgebra.single b (1 : k) - MonoidAlgebra.single a (1 : k) *
        (MonoidAlgebra.single (FreeMonoid.of x * FreeMonoid.of y) (1 : k) -
          MonoidAlgebra.single (FreeMonoid.of y * FreeMonoid.of x) (1 : k))).coeff.support,
      epsOrder m z w) :
    TrivialModLT (isMonomialOrder_epsOrder m) (eisenbudLiftSet m S) w
      (deltaLinMap (MvPolynomial.monomial u (1 : k) * s₁) * MonoidAlgebra.single b (1 : k) -
        MonoidAlgebra.single a (1 : k) *
          (MonoidAlgebra.single (FreeMonoid.of x * FreeMonoid.of y) (1 : k) -
            MonoidAlgebra.single (FreeMonoid.of y * FreeMonoid.of x) (1 : k))) := by
  set fbar := deltaWord (u + m.degree s₁)
  have hblen : b.toList.length < 2 := by
    have h1 : w.toList.length = fbar.toList.length + b.toList.length := by
      rw [hwf, FreeMonoid.toList_mul, List.length_append]
    have h2 : (FreeMonoid.of x * FreeMonoid.of y).toList.length = 2 := by simp
    omega
  have hblen_ne0 : b.toList.length ≠ 0 := fun hb0 ↦ by
    have hb1 : b = 1 := freeMonoid_ext (List.eq_nil_of_length_eq_zero hb0)
    rw [hb1, mul_one] at hwf
    exact not_subword_inv_of_pairwise_le (pairwise_le_deltaWord (u + m.degree s₁)) hyx
      (by change fbar = _; rw [← hwf, hwg, mul_one])
  obtain ⟨b₀, hb₀⟩ := List.length_eq_one_iff.mp (show b.toList.length = 1 by omega)
  have hweq : fbar.toList ++ [b₀] = (a.toList ++ [x]) ++ [y] := by
    simpa [hb₀, List.append_assoc] using congrArg FreeMonoid.toList (hwf.symm.trans hwg)
  have hb₀_y : b₀ = y := List.singleton_inj.mp (List.append_inj_right' hweq (by simp))
  have hfbar_eq : fbar.toList = a.toList ++ [x] := List.append_inj_left' hweq (by simp)
  have hb_eq : b = FreeMonoid.of y := freeMonoid_ext (by simp [hb₀, hb₀_y])
  have hfbar_x : x ∈ (u + m.degree s₁).support := by
    rw [← gammaWord_deltaWord (u + m.degree s₁), mem_support_gammaWord_iff]
    change x ∈ fbar.toList; rw [hfbar_eq]; simp
  obtain ⟨hdne, hminmax⟩ := min_max_of_add_middle hu ⟨x, hfbar_x⟩
  set xmin := (m.degree s₁).support.min' hdne
  set xmax := (m.degree s₁).support.max' hdne
  have hx_eq_max : x = xmax := by
    refine le_antisymm (hminmax x hfbar_x).2 ?_
    have hmax_mem : xmax ∈ fbar.toList := by
      rw [← mem_support_gammaWord_iff, gammaWord_deltaWord]
      exact mem_support_add_of_right (Finset.max'_mem _ hdne)
    rw [hfbar_eq, List.mem_append, List.mem_singleton] at hmax_mem
    rcases hmax_mem with hma | rfl
    · have hp : fbar.toList.Pairwise (· ≤ ·) := pairwise_le_deltaWord _
      rw [hfbar_eq, List.pairwise_append] at hp
      exact hp.2.2 xmax hma x (List.mem_singleton_self x)
    · exact le_rfl
  have hdelta_lt_w : epsOrder m (deltaWord (gammaWord w)) w :=
    deltaWord_lt_of_not_pairwise_le m fun hp ↦
      not_subword_inv_of_pairwise_le hp hyx (by rw [hwg, mul_one])
  have hgamma_comp : gammaAlgHom (deltaLinMap (MvPolynomial.monomial u (1 : k) * s₁) *
      MonoidAlgebra.single b (1 : k) - MonoidAlgebra.single a (1 : k) *
        (MonoidAlgebra.single (FreeMonoid.of x * FreeMonoid.of y) (1 : k) -
          MonoidAlgebra.single (FreeMonoid.of y * FreeMonoid.of x) (1 : k))) =
      MvPolynomial.monomial (Finsupp.single y 1 + u) (1 : k) * s₁ := by
    have hgg : gammaAlgHom (MonoidAlgebra.single (FreeMonoid.of x * FreeMonoid.of y) (1 : k) -
        MonoidAlgebra.single (FreeMonoid.of y * FreeMonoid.of x) (1 : k)) = 0 :=
      gammaAlgHom_eq_zero_of_mem_commutatorSetX (mem_commutatorSetX_iff.mpr ⟨x, y, hyx, rfl⟩)
    rw [map_sub, map_mul gammaAlgHom, map_mul gammaAlgHom, hgg, mul_zero, sub_zero,
      gammaAlgHom_deltaLinMap, gammaAlgHom_single, hb_eq, gammaWord_of,
      mul_comm (MvPolynomial.monomial u (1 : k) * s₁), ← mul_assoc,
      MvPolynomial.monomial_mul_monomial, one_mul]
  by_cases hymin : y ≤ xmin
  · have hsorted_yf : (FreeMonoid.of y * fbar).toList.Pairwise (· ≤ ·) := by
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append, List.pairwise_cons]
      refine ⟨fun z hz ↦ le_trans hymin (hminmax z ?_).1, pairwise_le_deltaWord _⟩
      rwa [← gammaWord_deltaWord (u + m.degree s₁), mem_support_gammaWord_iff]
    have hyf_eq : FreeMonoid.of y * fbar = deltaWord (gammaWord w) := by
      rw [eq_deltaWord_of_pairwise_le hsorted_yf]
      congr 1; rw [hwf, hb_eq, gammaWord_mul, gammaWord_mul, add_comm]
    refine trivialModLT_of_gammaAlgHom_eq_liftGen m hS hcomp_lt hs₁ hu (FreeMonoid.of y) 1 1
      (by simpa [fbar, hyf_eq] using hdelta_lt_w) ?_
    simp [hgamma_comp]
  · have huy : u + Finsupp.single y 1 ∈ middleMonomials (m.degree s₁) :=
      add_mem_middleMonomials hu <| mem_middleMonomials_iff.mpr fun z hz ↦ by
        obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hz)
        exact ⟨⟨xmin, Finset.min'_mem _ hdne, not_le.mp hymin⟩,
          ⟨xmax, Finset.max'_mem _ hdne, hx_eq_max ▸ hyx⟩⟩
    have hlw_eq : deltaWord (u + Finsupp.single y 1 + m.degree s₁) = deltaWord (gammaWord w) := by
      congr 1; rw [hwf, hb_eq, gammaWord_mul, gammaWord_deltaWord, gammaWord_of]; abel
    refine trivialModLT_of_gammaAlgHom_eq_liftGen m hS hcomp_lt hs₁ huy 1 1 1
      (by simpa [hlw_eq] using hdelta_lt_w) ?_
    simp [hgamma_comp, add_comm]

private lemma trivialModLT_comp_comm_lift_incl (m : MonomialOrder X)
    {S : Set (MvPolynomial X k)} (hS : m.IsMinimalGroebnerBasis S (Ideal.span S))
    {s₂ : MvPolynomial X k} (hs₂ : s₂ ∈ S) {v : X →₀ ℕ} (hv : v ∈ middleMonomials (m.degree s₂))
    {x y : X} (hyx : y < x) {a b : FreeMonoid X}
    (hw : FreeMonoid.of x * FreeMonoid.of y = a * deltaWord (v + m.degree s₂) * b)
    (hcomp_lt : ∀ z ∈ ((MonoidAlgebra.single (FreeMonoid.of x * FreeMonoid.of y) (1 : k) -
      MonoidAlgebra.single (FreeMonoid.of y * FreeMonoid.of x) (1 : k)) -
        MonoidAlgebra.single a (1 : k) * deltaLinMap (MvPolynomial.monomial v (1 : k) * s₂) *
          MonoidAlgebra.single b (1 : k)).coeff.support,
      epsOrder m z (FreeMonoid.of x * FreeMonoid.of y)) :
    TrivialModLT (isMonomialOrder_epsOrder m) (eisenbudLiftSet m S)
      (FreeMonoid.of x * FreeMonoid.of y)
      ((MonoidAlgebra.single (FreeMonoid.of x * FreeMonoid.of y) (1 : k) -
          MonoidAlgebra.single (FreeMonoid.of y * FreeMonoid.of x) (1 : k)) -
        MonoidAlgebra.single a (1 : k) * deltaLinMap (MvPolynomial.monomial v (1 : k) * s₂) *
          MonoidAlgebra.single b (1 : k)) := by
  set gbar := deltaWord (v + m.degree s₂)
  set w := FreeMonoid.of x * FreeMonoid.of y
  have hyx_lt : epsOrder m (FreeMonoid.of y * FreeMonoid.of x) w := by
    rw [epsOrder_iff]; right; refine ⟨by simp [w, add_comm], ?_⟩
    simp only [w, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append]
    exact List.Lex.rel hyx
  have hgamma_comp : gammaAlgHom ((MonoidAlgebra.single w (1 : k) -
      MonoidAlgebra.single (FreeMonoid.of y * FreeMonoid.of x) (1 : k)) -
        MonoidAlgebra.single a (1 : k) * deltaLinMap (MvPolynomial.monomial v (1 : k) * s₂) *
          MonoidAlgebra.single b (1 : k)) =
      (-1 : k) • (MvPolynomial.monomial (gammaWord (a * b) + v) (1 : k) * s₂) := by
    have hgf : gammaAlgHom (MonoidAlgebra.single w (1 : k) -
        MonoidAlgebra.single (FreeMonoid.of y * FreeMonoid.of x) (1 : k)) = 0 :=
      gammaAlgHom_eq_zero_of_mem_commutatorSetX (mem_commutatorSetX_iff.mpr ⟨x, y, hyx, rfl⟩)
    rw [map_sub, hgf, zero_sub, map_mul gammaAlgHom, map_mul gammaAlgHom, gammaAlgHom_single,
      gammaAlgHom_single, gammaAlgHom_deltaLinMap, mul_right_comm,
      MvPolynomial.monomial_mul_monomial, one_mul, ← mul_assoc,
      MvPolynomial.monomial_mul_monomial, one_mul, gammaWord_mul, neg_one_smul]
  have hwlist : [x, y] = a.toList ++ gbar.toList ++ b.toList := by
    have h := congrArg FreeMonoid.toList hw
    simpa [w, gbar, FreeMonoid.toList_mul, FreeMonoid.toList_of] using h
  have hlen : a.toList.length + gbar.toList.length + b.toList.length = 2 := by
    have h := congrArg List.length hwlist
    simpa [List.length_append, add_assoc] using h.symm
  have hglen_ne2 : gbar.toList.length ≠ 2 := fun hg2 ↦ by
    have ha0 : a = 1 := freeMonoid_ext (List.eq_nil_of_length_eq_zero (by omega))
    have hb0 : b = 1 := freeMonoid_ext (List.eq_nil_of_length_eq_zero (by omega))
    rw [ha0, hb0, one_mul, mul_one] at hw
    exact not_subword_inv_of_pairwise_le (pairwise_le_deltaWord (v + m.degree s₂)) hyx
      (by change gbar = _; rw [← hw, one_mul, mul_one])
  rcases (show gbar.toList.length = 0 ∨ gbar.toList.length = 1 by omega) with hg0 | hg1
  · have hgbar1 : gbar = 1 := freeMonoid_ext (List.eq_nil_of_length_eq_zero hg0)
    have hab : a * b = w := by simpa [w, gbar, hgbar1] using hw.symm
    refine trivialModLT_of_gammaAlgHom_eq_liftGen m hS hcomp_lt hs₂ hv
      (FreeMonoid.of y * FreeMonoid.of x) 1 (-1)
      (by simpa [gbar, hgbar1] using hyx_lt) ?_
    rw [hgamma_comp, hab]; congr 2; simp [w, add_comm]
  · obtain ⟨g₀, hg₀⟩ := List.length_eq_one_iff.mp hg1
    have hgbar : gbar = FreeMonoid.of g₀ := freeMonoid_ext (by simp [hg₀])
    rcases (show a.toList.length = 0 ∨ a.toList.length = 1 by omega) with ha0 | ha1
    · have ha1' : a = 1 := freeMonoid_ext (List.eq_nil_of_length_eq_zero ha0)
      obtain ⟨b₀, hb₀⟩ := List.length_eq_one_iff.mp (show b.toList.length = 1 by omega)
      rw [ha1', FreeMonoid.toList_one, List.nil_append, hg₀, hb₀] at hwlist
      have hgx : g₀ = x := (List.cons.inj hwlist).1.symm
      have hby : b₀ = y := (List.cons.inj (List.cons.inj hwlist).2).1.symm
      have hb_eq : b = FreeMonoid.of y := freeMonoid_ext (by simp [hb₀, hby])
      refine trivialModLT_of_gammaAlgHom_eq_liftGen m hS hcomp_lt hs₂ hv
        (FreeMonoid.of y) 1 (-1) (by simpa [gbar, hgbar, hgx] using hyx_lt) ?_
      rw [hgamma_comp, ha1', hb_eq]; simp
    · have hb0 : b = 1 := freeMonoid_ext (List.eq_nil_of_length_eq_zero (by omega))
      obtain ⟨a₀, ha₀⟩ := List.length_eq_one_iff.mp ha1
      rw [hb0, FreeMonoid.toList_one, List.append_nil, ha₀, hg₀] at hwlist
      have hax : a₀ = x := (List.cons.inj hwlist).1.symm
      have hgy : g₀ = y := (List.cons.inj (List.cons.inj hwlist).2).1.symm
      have ha_eq : a = FreeMonoid.of x := freeMonoid_ext (by simp [ha₀, hax])
      refine trivialModLT_of_gammaAlgHom_eq_liftGen m hS hcomp_lt hs₂ hv
        1 (FreeMonoid.of x) (-1) (by simpa [gbar, hgbar, hgy] using hyx_lt) ?_
      rw [hgamma_comp, ha_eq, hb0]; simp

private lemma trivialModLT_comp_comm_lift_inter (m : MonomialOrder X)
    {S : Set (MvPolynomial X k)} (hS : m.IsMinimalGroebnerBasis S (Ideal.span S))
    {s₂ : MvPolynomial X k} (hs₂ : s₂ ∈ S) {v : X →₀ ℕ} (hv : v ∈ middleMonomials (m.degree s₂))
    {x y : X} (hyx : y < x) {a b w : FreeMonoid X}
    (hwf : w = (FreeMonoid.of x * FreeMonoid.of y) * b)
    (hwg : w = a * deltaWord (v + m.degree s₂))
    (hoverlap : (FreeMonoid.of x * FreeMonoid.of y).toList.length +
      (deltaWord (v + m.degree s₂)).toList.length > w.toList.length)
    (hcomp_lt : ∀ z ∈ ((MonoidAlgebra.single (FreeMonoid.of x * FreeMonoid.of y) (1 : k) -
      MonoidAlgebra.single (FreeMonoid.of y * FreeMonoid.of x) (1 : k)) *
        MonoidAlgebra.single b (1 : k) -
        MonoidAlgebra.single a (1 : k) *
          deltaLinMap (MvPolynomial.monomial v (1 : k) * s₂)).coeff.support,
      epsOrder m z w) :
    TrivialModLT (isMonomialOrder_epsOrder m) (eisenbudLiftSet m S) w
      ((MonoidAlgebra.single (FreeMonoid.of x * FreeMonoid.of y) (1 : k) -
          MonoidAlgebra.single (FreeMonoid.of y * FreeMonoid.of x) (1 : k)) *
          MonoidAlgebra.single b (1 : k) -
        MonoidAlgebra.single a (1 : k) * deltaLinMap (MvPolynomial.monomial v (1 : k) * s₂)) := by
  set gbar := deltaWord (v + m.degree s₂)
  have halen : a.toList.length < 2 := by
    have h1 : w.toList.length = a.toList.length + gbar.toList.length := by
      rw [hwg, FreeMonoid.toList_mul, List.length_append]
    have h2 : (FreeMonoid.of x * FreeMonoid.of y).toList.length = 2 := by simp
    omega
  have halen_ne0 : a.toList.length ≠ 0 := fun ha0 ↦ by
    have ha1 : a = 1 := freeMonoid_ext (List.eq_nil_of_length_eq_zero ha0)
    rw [ha1, one_mul] at hwg
    exact not_subword_inv_of_pairwise_le (pairwise_le_deltaWord (v + m.degree s₂)) hyx
      (by change gbar = _; rw [← hwg, hwf, one_mul])
  obtain ⟨a₀, ha₀⟩ := List.length_eq_one_iff.mp (show a.toList.length = 1 by omega)
  have hcons : x :: y :: b.toList = a₀ :: gbar.toList := by
    simpa [ha₀] using congrArg FreeMonoid.toList (hwf.symm.trans hwg)
  have ha_eq : a = FreeMonoid.of x := freeMonoid_ext (by simp [ha₀, (List.cons.inj hcons).1.symm])
  have hgbar_list : gbar.toList = y :: b.toList := (List.cons.inj hcons).2.symm
  have hgbar_y : y ∈ (v + m.degree s₂).support := by
    rw [← gammaWord_deltaWord (v + m.degree s₂), mem_support_gammaWord_iff]
    change y ∈ gbar.toList; rw [hgbar_list]; exact List.mem_cons_self
  obtain ⟨hdne, hminmax⟩ := min_max_of_add_middle hv ⟨y, hgbar_y⟩
  set ymin := (m.degree s₂).support.min' hdne
  set ymax := (m.degree s₂).support.max' hdne
  have hy_eq_min : y = ymin := by
    refine le_antisymm ?_ (hminmax y hgbar_y).1
    have hmin_mem : ymin ∈ gbar.toList := by
      rw [← mem_support_gammaWord_iff, gammaWord_deltaWord]
      exact mem_support_add_of_right (Finset.min'_mem _ hdne)
    rw [hgbar_list, List.mem_cons] at hmin_mem
    rcases hmin_mem with rfl | hmb
    · exact le_rfl
    · have hp : gbar.toList.Pairwise (· ≤ ·) := pairwise_le_deltaWord _
      rw [hgbar_list, List.pairwise_cons] at hp
      exact hp.1 ymin hmb
  have hdelta_lt_w : epsOrder m (deltaWord (gammaWord w)) w :=
    deltaWord_lt_of_not_pairwise_le m fun hp ↦
      not_subword_inv_of_pairwise_le hp hyx (by rw [hwf, one_mul])
  have hgamma_comp :
      gammaAlgHom ((MonoidAlgebra.single (FreeMonoid.of x * FreeMonoid.of y) (1 : k) -
          MonoidAlgebra.single (FreeMonoid.of y * FreeMonoid.of x) (1 : k)) *
          MonoidAlgebra.single b (1 : k) -
        MonoidAlgebra.single a (1 : k) * deltaLinMap (MvPolynomial.monomial v (1 : k) * s₂)) =
      (-1 : k) • (MvPolynomial.monomial (Finsupp.single x 1 + v) (1 : k) * s₂) := by
    have hgf : gammaAlgHom (MonoidAlgebra.single (FreeMonoid.of x * FreeMonoid.of y) (1 : k) -
        MonoidAlgebra.single (FreeMonoid.of y * FreeMonoid.of x) (1 : k)) = 0 :=
      gammaAlgHom_eq_zero_of_mem_commutatorSetX (mem_commutatorSetX_iff.mpr ⟨x, y, hyx, rfl⟩)
    rw [map_sub, map_mul gammaAlgHom, map_mul gammaAlgHom, hgf, zero_mul, zero_sub,
      gammaAlgHom_deltaLinMap, gammaAlgHom_single, ha_eq, gammaWord_of, ← mul_assoc,
      MvPolynomial.monomial_mul_monomial, one_mul, neg_one_smul]
  by_cases hxmax : ymax ≤ x
  · have hsorted_gx : (gbar * FreeMonoid.of x).toList.Pairwise (· ≤ ·) := by
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.pairwise_append]
      refine ⟨pairwise_le_deltaWord _, List.pairwise_singleton _ _, fun z hz u' hu' ↦ ?_⟩
      rw [List.mem_singleton.mp hu']
      exact le_trans (hminmax z (by
        rwa [← gammaWord_deltaWord (v + m.degree s₂), mem_support_gammaWord_iff])).2 hxmax
    have hgx_eq : gbar * FreeMonoid.of x = deltaWord (gammaWord w) := by
      rw [eq_deltaWord_of_pairwise_le hsorted_gx]
      congr 1; rw [hwg, ha_eq, gammaWord_mul, gammaWord_mul, add_comm]
    refine trivialModLT_of_gammaAlgHom_eq_liftGen m hS hcomp_lt hs₂ hv 1 (FreeMonoid.of x) (-1)
      (by simpa [gbar, hgx_eq] using hdelta_lt_w) ?_
    simp [hgamma_comp]
  · have hvx : v + Finsupp.single x 1 ∈ middleMonomials (m.degree s₂) :=
      add_mem_middleMonomials hv <| mem_middleMonomials_iff.mpr fun z hz ↦ by
        obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hz)
        exact ⟨⟨ymin, Finset.min'_mem _ hdne, hy_eq_min ▸ hyx⟩,
          ⟨ymax, Finset.max'_mem _ hdne, not_le.mp hxmax⟩⟩
    have hlw_eq : deltaWord (v + Finsupp.single x 1 + m.degree s₂) = deltaWord (gammaWord w) := by
      congr 1; rw [hwg, ha_eq, gammaWord_mul, gammaWord_deltaWord, gammaWord_of]; abel
    refine trivialModLT_of_gammaAlgHom_eq_liftGen m hS hcomp_lt hs₂ hvx 1 1 (-1)
      (by simpa [hlw_eq] using hdelta_lt_w) ?_
    simp [hgamma_comp, add_comm]

/-- **Eisenbud–Peeva–Sturmfels lifting theorem**: if `S ⊆ k[X]` is a minimal Gröbner basis with
respect to a commutative monomial order `m : MonomialOrder X`, then
`eisenbudLiftSet m S = {δ(u s) | s ∈ S, u ∈ U(s̄)} ∪ S₁` is a Gröbner–Shirshov basis in the free
associative algebra `k⟨X⟩` with respect to `epsOrder m`. -/
theorem isAssocGroebnerShirshovBasis_eisenbudLiftSet [Nontrivial k] (m : MonomialOrder X)
    {S : Set (MvPolynomial X k)} (hS : m.IsMinimalGroebnerBasis S (Ideal.span S)) :
    IsAssocGroebnerShirshovBasis (isMonomialOrder_epsOrder m) (eisenbudLiftSet m S) := by
  rw [isAssocGroebnerShirshovBasis_iff]
  refine ⟨fun f hf ↦ isMonic_of_mem_eisenbudLiftSet m hS hf, fun f hf g hg w comp hcomp ↦ ?_⟩
  have hcomp_lt := support_assocComp_lt (isMonomialOrder_epsOrder m)
    (isMonic_of_mem_eisenbudLiftSet m hS hf) (isMonic_of_mem_eisenbudLiftSet m hS hg) hcomp
  rcases (mem_eisenbudLiftSet_iff ..).mp hf with ⟨s₁, hs₁, u, hu, rfl⟩ | hf_comm
  · rcases (mem_eisenbudLiftSet_iff ..).mp hg with ⟨s₂, hs₂, v, hv, rfl⟩ | hg_comm
    · have hlwf := leadingWord_liftGen m hS hs₁ u
      have hlwg := leadingWord_liftGen m hS hs₂ v
      cases hcomp with
      | intersection a b w hwf hwg hoverlap =>
        rw [hlwf] at hwf hoverlap; rw [hlwg] at hwg hoverlap
        have hws := pairwise_le_of_overlap (pairwise_le_deltaWord _) (pairwise_le_deltaWord _)
          hwf hwg hoverlap
        have htriv := trivialModLT_comp_lift_lift m hS hs₁ hs₂ (u := u) (v := v) 1 b a 1 w
          (by simpa using hwf) (by simpa using hwg) hws
        simpa only [← MonoidAlgebra.one_def, one_mul, mul_one] using htriv
      | inclusion a b hw =>
        rw [hlwf, hlwg] at hw; rw [hlwf]
        have htriv := trivialModLT_comp_lift_lift m hS hs₁ hs₂ (u := u) (v := v) 1 1 a b
          (deltaWord (u + m.degree s₁)) (by simp) hw (pairwise_le_deltaWord _)
        simpa only [← MonoidAlgebra.one_def, one_mul, mul_one] using htriv
    · rcases mem_commutatorSetX_iff.mp hg_comm with ⟨x, y, hyx, rfl⟩
      have hlwf := leadingWord_liftGen m hS hs₁ u
      have hlwg := (isMonic_and_leadingWord_commutator (k := k) m hyx).2
      cases hcomp with
      | intersection a b w hwf hwg hoverlap =>
        rw [hlwf] at hwf hoverlap; rw [hlwg] at hwg hoverlap
        exact trivialModLT_comp_lift_comm_inter m hS hs₁ hu hyx hwf hwg hoverlap hcomp_lt
      | inclusion a b hw =>
        rw [hlwf, hlwg] at hw
        exact absurd hw (not_subword_inv_of_pairwise_le (pairwise_le_deltaWord _) hyx)
  · rcases (mem_eisenbudLiftSet_iff ..).mp hg with ⟨s₂, hs₂, v, hv, rfl⟩ | hg_comm
    · rcases mem_commutatorSetX_iff.mp hf_comm with ⟨x, y, hyx, rfl⟩
      have hlwf := (isMonic_and_leadingWord_commutator (k := k) m hyx).2
      have hlwg := leadingWord_liftGen m hS hs₂ v
      cases hcomp with
      | intersection a b w hwf hwg hoverlap =>
        rw [hlwf] at hwf hoverlap; rw [hlwg] at hwg hoverlap
        exact trivialModLT_comp_comm_lift_inter m hS hs₂ hv hyx hwf hwg hoverlap hcomp_lt
      | inclusion a b hw =>
        rw [hlwf, hlwg] at hw; rw [hlwf] at hcomp_lt ⊢
        exact trivialModLT_comp_comm_lift_incl m hS hs₂ hv hyx hw hcomp_lt
    · have hgf := gammaAlgHom_eq_zero_of_mem_commutatorSetX hf_comm
      have hgg := gammaAlgHom_eq_zero_of_mem_commutatorSetX hg_comm
      cases hcomp with
      | intersection a b w _ _ _ =>
        exact (trivialModLT_commutatorSetX_of_gammaAlgHom_eq_zero m (by simp [hgf, hgg])
          hcomp_lt).mono (commutatorSetX_subset_eisenbudLiftSet m S) (Or.inr rfl)
      | inclusion a b _ =>
        exact (trivialModLT_commutatorSetX_of_gammaAlgHom_eq_zero m (by simp [hgf, hgg])
          hcomp_lt).mono (commutatorSetX_subset_eisenbudLiftSet m S) (Or.inr rfl)

end MainTheorems

end Papers.arxiv_0804_2115

end
