module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tirdad Sharif, "A tight closure approach to a
result of G. Faltings", arXiv:0806.2808 (v1, 2008-06-17), https://arxiv.org/abs/0806.2808.
Original paper copyright (c) 2008 Tirdad Sharif, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.RingTheory.CohenMacaulay.Equidimensional
public import Papers.arxiv_0806_2808.Defs

import PaperLib.RingTheory.KrullDimension.SystemOfParameters
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Papers.arxiv_0806_2808.FRationalCriterion
import Papers.arxiv_0806_2808.LengthBounds
import Papers.arxiv_0806_2808.PowerSeriesBaseChange
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Sharif's Tight-Closure Isomorphism and Complete Intersection Criterion

This module formalizes Theorem 2.5 of Tirdad Sharif, *A tight closure approach to a result of
G. Faltings* (`arXiv:0806.2808v1`, Section 2). All declarations live under
`namespace Papers.«arxiv-0806.2808»`:

Given local homomorphisms `η : A →+* Q` and `θ : Q →+* B` with `Q` regular of dimension `t = dim A`,
`θ` surjective, `A` Noetherian local, `B` local, a parameter ideal `𝔮` of `A`, and
`d = length_B (B ⧸ 𝔮^* B)`, if there exists `q = p ^ n > d ^ t * t ^ (t - 1)` such that
`length_B (B ⧸ 𝔮^[q] B) ≥ length_A (A ⧸ 𝔮^[q])` and `𝔮^[q]` is tightly closed in `A`, then the
`π : Q ⧸ 𝔮^* Q →+* B ⧸ 𝔮^* B` is bijective. Moreover, when `A` is equidimensional and a homomorphic
image of a Cohen–Macaulay ring, `A` is $F$-rational (hence `𝔮^* = 𝔮`) and `π` is an isomorphism
between complete intersection local rings.

## Main declarations

* `IsLocalRing.canonicalQuotientHom`, `IsLocalRing.canonicalQuotientHom_def`,
  `IsLocalRing.canonicalQuotientHom_mk`: the canonical map
  `Q ⧸ I.map η →+* B ⧸ I.map (θ.comp η)`.
* `IsLocalRing.bijective_canonicalQuotientHom_of_tightClosure`: Part 1 of the main criterion
  (`π : Q ⧸ 𝔮^* Q →+* B ⧸ 𝔮^* B` is bijective).
* `IsLocalRing.isCompleteIntersection_of_tightClosure_of_isEquidimensional`: Part 2 of the main
  criterion (`π` is an isomorphism between complete intersection local rings when `A` is
  equidimensional and a homomorphic image of a Cohen–Macaulay ring).

## Source correspondence

* `main.tex` (`arXiv:0806.2808v1`, Section 2, Theorem 2.5),
  under `namespace Papers.«arxiv-0806.2808»`:
  - Part 1: `IsLocalRing.bijective_canonicalQuotientHom_of_tightClosure`.
  - Part 2: `IsLocalRing.isCompleteIntersection_of_tightClosure_of_isEquidimensional`.
-/

@[expose] public section

universe u v w u'

namespace Papers.arxiv_0806_2808

open scoped Papers.arxiv_0806_2808 Papers.arxiv_0806_2808.IsLocalRing
  Papers.arxiv_0806_2808.MvPowerSeries

namespace IsLocalRing

open _root_.IsLocalRing

section CanonicalQuotientHom

/-- Given ring homomorphisms `η : A →+* Q` and `θ : Q →+* B` and an ideal `I : Ideal A`, the
canonical quotient homomorphism `Q ⧸ I.map η →+* B ⧸ I.map (θ.comp η)` induced by `θ`. -/
def canonicalQuotientHom {A : Type u} {Q : Type v} {B : Type w} [CommRing A] [CommRing Q]
    [CommRing B] (η : A →+* Q) (θ : Q →+* B) (I : Ideal A) :
    (Q ⧸ I.map η) →+* (B ⧸ I.map (θ.comp η)) :=
  Ideal.quotientMap (I.map (θ.comp η)) θ (by rw [← Ideal.map_map]; exact Ideal.le_comap_map)

/-- Definitional formula for `IsLocalRing.canonicalQuotientHom`. -/
theorem canonicalQuotientHom_def {A : Type u} {Q : Type v} {B : Type w} [CommRing A] [CommRing Q]
    [CommRing B] (η : A →+* Q) (θ : Q →+* B) (I : Ideal A) :
    canonicalQuotientHom η θ I =
      Ideal.quotientMap (I.map (θ.comp η)) θ
        (by rw [← Ideal.map_map]; exact Ideal.le_comap_map) := rfl

@[simp, grind =]
theorem canonicalQuotientHom_mk {A : Type u} {Q : Type v} {B : Type w} [CommRing A] [CommRing Q]
    [CommRing B] (η : A →+* Q) (θ : Q →+* B) (I : Ideal A) (x : Q) :
    canonicalQuotientHom η θ I (Ideal.Quotient.mk (I.map η) x) =
      Ideal.Quotient.mk (I.map (θ.comp η)) (θ x) := rfl

end CanonicalQuotientHom

section Helpers

private lemma maximalIdeal_eq_bot_of_isRegularLocalRing_of_dim_zero
    {Q : Type v} [CommRing Q] [IsRegularLocalRing Q] (htQ : ringKrullDim Q = (0 : ℕ)) :
    maximalIdeal Q = ⊥ := by
  have hspan : (maximalIdeal Q).spanFinrank = 0 := by
    have h := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := Q)).trans htQ
    exact_mod_cast h
  obtain ⟨s, hcard, hs⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal Q).fg_of_isNoetherianRing
  have hs0 : s = ∅ := Finset.card_eq_zero.mp (hcard.trans hspan)
  rw [hs0, Finset.coe_empty, Submodule.span_empty] at hs
  exact Ideal.ext fun x ↦ by
    change x ∈ (maximalIdeal Q : Submodule Q Q) ↔ x ∈ (⊥ : Submodule Q Q)
    rw [← hs]

private noncomputable def quotientSupKerEquivOfSurjective {Q : Type v} {B : Type w}
    [CommRing Q] [CommRing B] (θ : Q →+* B) (hθ : Function.Surjective θ) (L : Ideal Q) :
    (Q ⧸ (RingHom.ker θ ⊔ L)) ≃+* (B ⧸ L.map θ) :=
  RingEquiv.ofBijective
    (Ideal.quotientMap (L.map θ) θ (sup_le
      (fun x hx ↦ by rw [Ideal.mem_comap, RingHom.mem_ker.mp hx]; exact (L.map θ).zero_mem)
      Ideal.le_comap_map))
    ⟨(injective_iff_map_eq_zero _).mpr fun q hq ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hq
        obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective θ hθ).mp hq
        rw [Ideal.Quotient.eq_zero_iff_mem, show x = (x - y) + y by ring]
        refine Ideal.add_mem _ (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right hy)
        rw [RingHom.mem_ker, map_sub, hyx, sub_self],
      Ideal.quotientMap_surjective hθ⟩

private lemma length_quotient_sup_ker_eq {Q : Type v} {B : Type w}
    [CommRing Q] [IsLocalRing Q] [CommRing B] [IsLocalRing B]
    (θ : Q →+* B) [IsLocalHom θ] (hθ : Function.Surjective θ) (L : Ideal Q) :
    Module.length Q (Q ⧸ (RingHom.ker θ ⊔ L)) = Module.length B (B ⧸ L.map θ) := by
  let _ : Module Q (B ⧸ L.map θ) := Module.compHom (B ⧸ L.map θ) θ
  let eR : (Q ⧸ (RingHom.ker θ ⊔ L)) ≃+* (B ⧸ L.map θ) :=
    quotientSupKerEquivOfSurjective θ hθ L
  let eL : (Q ⧸ (RingHom.ker θ ⊔ L)) ≃ₗ[Q] (B ⧸ L.map θ) :=
    { eR with
      map_smul' := fun r x ↦ by
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
        change Ideal.Quotient.mk (L.map θ) (θ (r * q)) =
          θ r • Ideal.Quotient.mk (L.map θ) (θ q)
        rw [map_mul]
        rfl }
  have hres : Function.Bijective (ResidueField.map θ) :=
    ResidueField.map_bijective_of_surjective θ hθ
  exact eL.length_eq.trans (length_compHom_eq (M := B ⧸ L.map θ) θ hres)

private lemma maximalIdeal_pow_le_of_length_quotient_le {Q : Type v}
    [CommRing Q] [IsLocalRing Q] [IsNoetherianRing Q]
    (I : Ideal Q) {d : ℕ} (h : Module.length Q (Q ⧸ I) ≤ d) :
    maximalIdeal Q ^ d ≤ I := by
  let f : Q →ₗ[Q] (Q ⧸ I) := (Ideal.Quotient.mkₐ Q I).toLinearMap
  let M : ℕ → Submodule Q (Q ⧸ I) :=
    fun i ↦ Submodule.map f (maximalIdeal Q ^ i : Submodule Q Q)
  have hM_anti : ∀ i : ℕ, M (i + 1) ≤ M i := fun i ↦
    Submodule.map_mono (Ideal.pow_le_pow_right (Nat.le_succ i))
  have hM_succ : ∀ i : ℕ, M (i + 1) = maximalIdeal Q • M i := fun i ↦ by
    dsimp only [M]
    rw [pow_succ', ← Ideal.smul_eq_mul, Submodule.map_smul'']
  have hbot : M d = ⊥ := by
    by_cases hstab : ∃ i < d, M (i + 1) = M i
    · obtain ⟨i, hid, hi⟩ := hstab
      have hle : M i ≤ maximalIdeal Q • M i := by rw [← hM_succ i, hi]
      have hfg : (M i).FG := IsNoetherian.noetherian (M i)
      have hjac : maximalIdeal Q ≤ Ring.jacobson Q := (ringJacobson_eq_maximalIdeal Q).ge
      have hMi : M i = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal Q) (M i)
        hfg hle hjac
      have hMd_le : M d ≤ M i := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hid.le
        clear hid hi hle hfg hMi h
        induction k with
        | zero => simp
        | succ k ih => exact (hM_anti (i + k)).trans ih
      exact le_bot_iff.mp (hMd_le.trans_eq hMi)
    · push Not at hstab
      have hstrict : ∀ i < d, M (i + 1) < M i := fun i hi ↦
        lt_of_le_of_ne (hM_anti i) (hstab i hi)
      by_contra hne
      have hbot_lt : (⊥ : Submodule Q (Q ⧸ I)) < M d := bot_lt_iff_ne_bot.mpr hne
      let s : Fin (d + 2) → Submodule Q (Q ⧸ I) :=
        Fin.cases ⊥ (fun k ↦ M (d - k.1))
      have hs_mono : StrictMono s := by
        refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_
        cases j using Fin.cases with
        | zero =>
          change ⊥ < M (d - 0)
          rw [Nat.sub_zero]
          exact hbot_lt
        | succ k =>
          change M (d - k.1) < M (d - (k.1 + 1))
          rw [show d - k.1 = (d - (k.1 + 1)) + 1 by omega]
          exact hstrict (d - (k.1 + 1)) (by omega)
      let chain : LTSeries (Submodule Q (Q ⧸ I)) :=
        { length := d + 1, toFun := s, step := fun i ↦ hs_mono i.castSucc_lt_succ }
      have hlen_le : ((d + 1 : ℕ) : ℕ∞) ≤ Module.length Q (Q ⧸ I) := by
        rw [Module.length_eq_height]
        exact Order.length_le_height (p := chain) le_top
      have hd1 : ((d + 1 : ℕ) : ℕ∞) ≤ (d : ℕ∞) := hlen_le.trans h
      have hd1' : d + 1 ≤ d := by exact_mod_cast hd1
      omega
  intro x hx
  have hmem : f x ∈ M d := Submodule.mem_map_of_mem hx
  rw [hbot, Submodule.mem_bot] at hmem
  exact (Ideal.Quotient.eq_zero_iff_mem).mp hmem

private lemma sup_pow_le_sup_pow {Q : Type v} [CommRing Q] (J L : Ideal Q) (k : ℕ) :
    (J ⊔ L) ^ k ≤ J ⊔ L ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono_left ih).trans (Ideal.mul_le.mpr fun a ha b hb ↦ ?_)
    rw [Submodule.mem_sup] at ha hb
    obtain ⟨j₁, hj₁, l₁, hl₁, rfl⟩ := ha
    obtain ⟨j₂, hj₂, l₂, hl₂, rfl⟩ := hb
    rw [show (j₁ + l₁) * (j₂ + l₂) = (j₁ * (j₂ + l₂) + l₁ * j₂) + l₁ * l₂ by ring]
    refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.add_mem _
      (Ideal.mul_mem_right _ J hj₁) (Ideal.mul_mem_left _ l₁ hj₂))) ?_
    rw [pow_succ]
    exact Ideal.mem_sup_right (Ideal.mul_mem_mul hl₁ hl₂)

private lemma length_quotient_sup_le_coker_lsmul {Q : Type v} [CommRing Q] [IsLocalRing Q]
    (J L : Ideal Q) {c : ℕ} (hmc : maximalIdeal Q ^ c ≤ J ⊔ L) {u : Q} (hu : u ∈ J) :
    Module.length Q (Q ⧸ (J ⊔ L)) ≤
      Module.length Q
        ((Q ⧸ maximalIdeal Q ^ c) ⧸
          LinearMap.range (LinearMap.lsmul Q (Q ⧸ maximalIdeal Q ^ c) u)) := by
  let P : Submodule Q Q := maximalIdeal Q ^ c
  let JL : Submodule Q Q := J ⊔ L
  let g₀ : (Q ⧸ P) →ₗ[Q] (Q ⧸ JL) := Submodule.mapQ P JL LinearMap.id hmc
  have hg₀_surj : Function.Surjective g₀ := fun y ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  have hrange_le : LinearMap.range (LinearMap.lsmul Q (Q ⧸ P) u) ≤ LinearMap.ker g₀ := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply, ← Submodule.Quotient.mk_smul]
    change Submodule.Quotient.mk (p := JL) (u • x) = 0
    rw [Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact Ideal.mem_sup_left (Ideal.mul_mem_right x J hu)
  let g : ((Q ⧸ P) ⧸ LinearMap.range (LinearMap.lsmul Q (Q ⧸ P) u)) →ₗ[Q] (Q ⧸ JL) :=
    Submodule.liftQ _ g₀ hrange_le
  have hg_surj : Function.Surjective g := fun y ↦ by
    obtain ⟨q, rfl⟩ := hg₀_surj y
    exact ⟨Submodule.Quotient.mk q, rfl⟩
  exact Module.length_le_of_surjective g hg_surj

private lemma maximalIdeal_pow_le_and_ker_le
    {A : Type u} {Q : Type v} {B : Type w}
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing Q] [IsRegularLocalRing Q]
    [CommRing B] [IsLocalRing B]
    (p : ℕ) [Fact p.Prime] [CharP A p]
    {t : ℕ} (𝔮 : Ideal A)
    (h𝔮 : ∃ a : Fin t → A, IsSystemOfParameters A a ∧ 𝔮 = Ideal.span (Set.range a))
    (η : A →+* Q) (θ : Q →+* B) [IsLocalHom η] [IsLocalHom θ]
    (htQ : ringKrullDim Q = t) (hθ : Function.Surjective θ)
    {d n : ℕ}
    (hd : Module.length B (B ⧸ (𝔮.tightClosure p).map (θ.comp η)) = d)
    (hq : d ^ t * t ^ (t - 1) < p ^ n)
    (hlen : Module.length A (A ⧸ (𝔮.frobeniusBracketPow p n)) ≤
      Module.length B (B ⧸ (𝔮.frobeniusBracketPow p n).map (θ.comp η)))
    (htc : (𝔮.frobeniusBracketPow p n).IsTightlyClosed p) :
    maximalIdeal Q ^ d ≤ (𝔮.tightClosure p).map η ∧
      RingHom.ker θ ≤ (𝔮.tightClosure p).map η := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hm_bot : maximalIdeal Q = ⊥ :=
      maximalIdeal_eq_bot_of_isRegularLocalRing_of_dim_zero htQ
    have hker_bot : RingHom.ker θ ≤ (𝔮.tightClosure p).map η := fun u hu ↦ by
      have hum : u ∈ maximalIdeal Q := by
        by_contra hun
        have hunit : IsUnit u := notMem_maximalIdeal.mp hun
        exact (IsUnit.map θ hunit).ne_zero (RingHom.mem_ker.mp hu)
      rw [hm_bot, Ideal.mem_bot] at hum
      rw [hum]
      exact Ideal.zero_mem _
    have hm_d_le : maximalIdeal Q ^ d ≤ (𝔮.tightClosure p).map η := by
      have hd1 : 1 ≤ d := by
        obtain ⟨a, ha, rfl⟩ := h𝔮
        have htc_le : (Ideal.span (Set.range a)).tightClosure p ≤ maximalIdeal A :=
          (Ideal.tightClosure_le_radical p _).trans_eq ha.radical_span_range_eq_maximalIdeal
        have hlocal : IsLocalHom (θ.comp η) := RingHom.isLocalHom_comp θ η
        have hmap_le : ((Ideal.span (Set.range a)).tightClosure p).map (θ.comp η) ≤
            maximalIdeal B :=
          (Ideal.map_mono htc_le).trans (map_maximalIdeal_le (θ.comp η))
        have hnt : Nontrivial
            (B ⧸ ((Ideal.span (Set.range a)).tightClosure p).map (θ.comp η)) :=
          Ideal.Quotient.nontrivial_iff.mpr
            (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hmap_le)
        have hpos : (1 : ℕ∞) ≤ Module.length B
            (B ⧸ ((Ideal.span (Set.range a)).tightClosure p).map (θ.comp η)) :=
          Order.one_le_iff_pos.mpr Module.length_pos
        rw [hd] at hpos
        exact_mod_cast hpos
      rw [hm_bot, ← Ideal.zero_eq_bot, zero_pow (Nat.ne_zero_of_lt hd1)]
      exact bot_le
    exact ⟨hm_d_le, hker_bot⟩
  · obtain ⟨a, ha, rfl⟩ := h𝔮
    set q := p ^ n
    set L : Ideal Q := ((Ideal.span (Set.range a)).tightClosure p).map η
    set J : Ideal Q := RingHom.ker θ
    have hlocal_comp : IsLocalHom (θ.comp η) := RingHom.isLocalHom_comp θ η
    have htc_le : (Ideal.span (Set.range a)).tightClosure p ≤ maximalIdeal A :=
      (Ideal.tightClosure_le_radical p _).trans_eq ha.radical_span_range_eq_maximalIdeal
    have hmap_le_B : ((Ideal.span (Set.range a)).tightClosure p).map (θ.comp η) ≤
        maximalIdeal B :=
      (Ideal.map_mono htc_le).trans (map_maximalIdeal_le (θ.comp η))
    have hnt_B : Nontrivial (B ⧸ ((Ideal.span (Set.range a)).tightClosure p).map (θ.comp η)) :=
      Ideal.Quotient.nontrivial_iff.mpr
        (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hmap_le_B)
    have hd1 : 1 ≤ d := by
      have hpos : (1 : ℕ∞) ≤
          Module.length B (B ⧸ ((Ideal.span (Set.range a)).tightClosure p).map (θ.comp η)) :=
        Order.one_le_iff_pos.mpr Module.length_pos
      rw [hd] at hpos
      exact_mod_cast hpos
    have hlen_QL : Module.length Q (Q ⧸ (J ⊔ L)) = d := by
      have hmap_eq : ((Ideal.span (Set.range a)).tightClosure p).map (θ.comp η) = L.map θ := by
        dsimp only [L]
        rw [Ideal.map_map]
      rw [← hd, hmap_eq, length_quotient_sup_ker_eq θ hθ L]
    have hmd : maximalIdeal Q ^ d ≤ J ⊔ L :=
      maximalIdeal_pow_le_of_length_quotient_le (J ⊔ L) hlen_QL.le
    have hq_pos : 0 < q := expChar_pow_pos A p n
    have hpow_le_fr :
        Ideal.span (Set.range a) ^ (t * q) ≤ (Ideal.span (Set.range a)).frobeniusBracketPow p n :=
      Ideal.pow_mul_le_frobeniusBracketPow_of_span_range a ht p n
    have htc_pow_le : ((Ideal.span (Set.range a)).tightClosure p) ^ (t * q) ≤
        (Ideal.span (Set.range a)).frobeniusBracketPow p n := by
      refine (Ideal.pow_tightClosure_le_tightClosure_pow (Ideal.span (Set.range a)) p (t * q)).trans
        ?_
      refine (Ideal.tightClosure_mono p hpow_le_fr).trans ?_
      rw [(Ideal.isTightlyClosed_def _ p).mp htc]
    have hm_c : maximalIdeal Q ^ (t * d * q) ≤
        J ⊔ ((Ideal.span (Set.range a)).frobeniusBracketPow p n).map η := by
      calc maximalIdeal Q ^ (t * d * q)
          = (maximalIdeal Q ^ d) ^ (t * q) := by
            rw [← pow_mul, show d * (t * q) = t * d * q by ring]
        _ ≤ (J ⊔ L) ^ (t * q) := Ideal.pow_right_mono hmd (t * q)
        _ ≤ J ⊔ L ^ (t * q) := sup_pow_le_sup_pow J L (t * q)
        _ = J ⊔ (((Ideal.span (Set.range a)).tightClosure p) ^ (t * q)).map η := by
            dsimp only [L]; rw [Ideal.map_pow]
        _ ≤ J ⊔ ((Ideal.span (Set.range a)).frobeniusBracketPow p n).map η :=
            sup_le_sup_left (Ideal.map_mono htc_pow_le) J
    have hJ_le : J ≤ maximalIdeal Q ^ (d + 1) := by
      by_contra hnot
      obtain ⟨u, huJ, hu_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
      let c := t * d * q
      have hdc : d ≤ c := by
        dsimp only [c]
        calc d = 1 * d * 1 := by ring
          _ ≤ t * d * q := Nat.mul_le_mul (Nat.mul_le_mul_right d ht) hq_pos
      have hupper : Module.length Q
          ((Q ⧸ maximalIdeal Q ^ c) ⧸
            LinearMap.range (LinearMap.lsmul Q (Q ⧸ maximalIdeal Q ^ c) u)) ≤
          d * c ^ (t - 1) :=
        IsRegularLocalRing.length_quotient_range_lsmul_le_of_notMem_maximalIdeal_pow
          htQ ht hd1 hdc hu_not
      have hmid : Module.length Q
          (Q ⧸ (J ⊔ ((Ideal.span (Set.range a)).frobeniusBracketPow p n).map η)) ≤
          Module.length Q
            ((Q ⧸ maximalIdeal Q ^ c) ⧸
              LinearMap.range (LinearMap.lsmul Q (Q ⧸ maximalIdeal Q ^ c) u)) :=
        length_quotient_sup_le_coker_lsmul J
          (((Ideal.span (Set.range a)).frobeniusBracketPow p n).map η) hm_c huJ
      have hlen_B : Module.length Q
          (Q ⧸ (J ⊔ ((Ideal.span (Set.range a)).frobeniusBracketPow p n).map η)) =
          Module.length B
            (B ⧸ ((Ideal.span (Set.range a)).frobeniusBracketPow p n).map (θ.comp η)) := by
        rw [length_quotient_sup_ker_eq θ hθ, Ideal.map_map]
      have hlow : ((q ^ t : ℕ) : ℕ∞) ≤
          Module.length A (A ⧸ (Ideal.span (Set.range a)).frobeniusBracketPow p n) :=
        pow_le_length_quotient_frobeniusBracketPow p ha n
      have hchain : ((q ^ t : ℕ) : ℕ∞) ≤ ((d * c ^ (t - 1) : ℕ) : ℕ∞) :=
        hlow.trans (hlen.trans (hlen_B.symm.le.trans (hmid.trans hupper)))
      have hnat : q ^ t ≤ d * c ^ (t - 1) := by exact_mod_cast hchain
      have hpow_q : q ^ t = q * q ^ (t - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel ht, pow_add, pow_one, mul_comm]
      have hpow_c : d * c ^ (t - 1) = (d ^ t * t ^ (t - 1)) * q ^ (t - 1) := by
        dsimp only [c]
        rw [mul_pow, mul_pow]
        have hd_pow : d * d ^ (t - 1) = d ^ t := by
          conv_rhs => rw [← Nat.sub_add_cancel ht, pow_add, pow_one, mul_comm]
        calc d * (t ^ (t - 1) * d ^ (t - 1) * q ^ (t - 1))
            = (d * d ^ (t - 1)) * t ^ (t - 1) * q ^ (t - 1) := by ring
          _ = (d ^ t * t ^ (t - 1)) * q ^ (t - 1) := by rw [hd_pow]
      rw [hpow_q, hpow_c] at hnat
      have hq_le : q ≤ d ^ t * t ^ (t - 1) :=
        Nat.le_of_mul_le_mul_right hnat (pow_pos hq_pos (t - 1))
      exact absurd hq (not_lt_of_ge hq_le)
    have hm_d_sub : maximalIdeal Q ^ d ≤ maximalIdeal Q ^ (d + 1) ⊔ L :=
      hmd.trans (sup_le_sup_right hJ_le L)
    let f : Q →ₗ[Q] (Q ⧸ L) := (Ideal.Quotient.mkₐ Q L).toLinearMap
    let N : Submodule Q (Q ⧸ L) := Submodule.map f (maximalIdeal Q ^ d : Submodule Q Q)
    have hN_le : N ≤ maximalIdeal Q • N := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      have hx' := hm_d_sub hx
      rw [Submodule.mem_sup] at hx'
      obtain ⟨u, hu, l, hl, rfl⟩ := hx'
      have hfl : f l = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hl
      rw [map_add, hfl, add_zero]
      have hu' : u ∈ maximalIdeal Q • (maximalIdeal Q ^ d : Submodule Q Q) := by
        simpa [pow_succ', Ideal.smul_eq_mul] using hu
      have hmap_smul : Submodule.map f (maximalIdeal Q • (maximalIdeal Q ^ d : Submodule Q Q)) =
          maximalIdeal Q • N := by
        rw [Submodule.map_smul'']
      exact hmap_smul ▸ Submodule.mem_map_of_mem hu'
    have hN_bot : N = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal Q) N
      (IsNoetherian.noetherian N) hN_le (ringJacobson_eq_maximalIdeal Q).ge
    have hm_d_le_L : maximalIdeal Q ^ d ≤ L := fun x hx ↦ by
      have hfx : f x ∈ N := Submodule.mem_map_of_mem hx
      rw [hN_bot, Submodule.mem_bot] at hfx
      exact (Ideal.Quotient.eq_zero_iff_mem).mp hfx
    exact ⟨hm_d_le_L, hJ_le.trans ((Ideal.pow_le_pow_right (Nat.le_succ d)).trans hm_d_le_L)⟩

end Helpers

section MainCriterion

/-- **Sharif's tight-closure isomorphism criterion**: let `(A, 𝔫, k)` be a Noetherian local ring of
prime characteristic `p` and dimension `t`, let `𝔮` be generated by a system of parameters of `A`,
and let `η : A →+* Q` and `θ : Q →+* B` be local homomorphisms where `Q` is a `t`-dimensional
regular local ring, `B` is local, and `θ` is surjective. If `d = length_B (B ⧸ 𝔮^* B)` and there
exists `q = p ^ n > d ^ t * t ^ (t - 1)` such that
`length_A (A ⧸ 𝔮^[q]) ≤ length_B (B ⧸ 𝔮^[q] B)` and `𝔮^[q]` is tightly closed in `A`, then the
canonical homomorphism `Q ⧸ 𝔮^* Q →+* B ⧸ 𝔮^* B` is bijective. -/
theorem bijective_canonicalQuotientHom_of_tightClosure
    {A : Type u} {Q : Type v} {B : Type w}
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing Q] [IsRegularLocalRing Q]
    [CommRing B] [IsLocalRing B]
    (p : ℕ) [Fact p.Prime] [CharP A p]
    {t : ℕ} (𝔮 : Ideal A)
    (h𝔮 : ∃ a : Fin t → A, IsSystemOfParameters A a ∧ 𝔮 = Ideal.span (Set.range a))
    (η : A →+* Q) (θ : Q →+* B) [IsLocalHom η] [IsLocalHom θ]
    (htQ : ringKrullDim Q = t) (hθ : Function.Surjective θ)
    {d n : ℕ}
    (hd : Module.length B (B ⧸ (𝔮.tightClosure p).map (θ.comp η)) = d)
    (hq : d ^ t * t ^ (t - 1) < p ^ n)
    (hlen : Module.length A (A ⧸ (𝔮.frobeniusBracketPow p n)) ≤
      Module.length B (B ⧸ (𝔮.frobeniusBracketPow p n).map (θ.comp η)))
    (htc : (𝔮.frobeniusBracketPow p n).IsTightlyClosed p) :
    Function.Bijective (canonicalQuotientHom η θ (𝔮.tightClosure p)) := by
  have hker := (maximalIdeal_pow_le_and_ker_le p 𝔮 h𝔮 η θ htQ hθ hd hq hlen htc).2
  refine ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_, Ideal.quotientMap_surjective hθ⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [canonicalQuotientHom_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
  rw [← Ideal.map_map] at hz
  obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective θ hθ).mp hz
  have hxy : x - y ∈ RingHom.ker θ := by rw [RingHom.mem_ker, map_sub, hyx, sub_self]
  rw [Ideal.Quotient.eq_zero_iff_mem, show x = (x - y) + y by ring]
  exact Ideal.add_mem _ (hker hxy) hy

/-- **Sharif's complete intersection criterion**: under the hypotheses of
`IsLocalRing.bijective_canonicalQuotientHom_of_tightClosure`, if in addition `A` is equidimensional
and a homomorphic image of a Cohen–Macaulay ring `C`, then `Q ⧸ 𝔮^* Q` and `B ⧸ 𝔮^* B` are complete
intersection local rings (and `canonicalQuotientHom η θ (𝔮.tightClosure p)` is a ring isomorphism
between them). -/
theorem isCompleteIntersection_of_tightClosure_of_isEquidimensional
    {A : Type u} {Q : Type v} {B : Type w}
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing Q] [IsRegularLocalRing Q]
    [CommRing B] [IsLocalRing B]
    (p : ℕ) [Fact p.Prime] [CharP A p]
    {t : ℕ} (𝔮 : Ideal A)
    (h𝔮 : ∃ a : Fin t → A, IsSystemOfParameters A a ∧ 𝔮 = Ideal.span (Set.range a))
    (η : A →+* Q) (θ : Q →+* B) [IsLocalHom η] [IsLocalHom θ]
    (htQ : ringKrullDim Q = t) (hθ : Function.Surjective θ)
    {d n : ℕ}
    (hd : Module.length B (B ⧸ (𝔮.tightClosure p).map (θ.comp η)) = d)
    (hq : d ^ t * t ^ (t - 1) < p ^ n)
    (hlen : Module.length A (A ⧸ (𝔮.frobeniusBracketPow p n)) ≤
      Module.length B (B ⧸ (𝔮.frobeniusBracketPow p n).map (θ.comp η)))
    (htc : (𝔮.frobeniusBracketPow p n).IsTightlyClosed p)
    (hequi : Ring.IsEquidimensional A)
    (hcm : ∃ (C : Type u') (_ : CommRing C) (_ : TauCeti.Ring.IsCohenMacaulay C)
      (π : C →+* A), Function.Surjective π) :
    Function.Bijective (canonicalQuotientHom η θ (𝔮.tightClosure p)) ∧
      (∃ (_ : IsLocalRing (Q ⧸ (𝔮.tightClosure p).map η)),
        IsCompleteIntersection (Q ⧸ (𝔮.tightClosure p).map η)) ∧
      (∃ (_ : IsLocalRing (B ⧸ (𝔮.tightClosure p).map (θ.comp η))),
        IsCompleteIntersection (B ⧸ (𝔮.tightClosure p).map (θ.comp η))) := by
  have hpair := maximalIdeal_pow_le_and_ker_le p 𝔮 h𝔮 η θ htQ hθ hd hq hlen htc
  have hbij := bijective_canonicalQuotientHom_of_tightClosure p 𝔮 h𝔮 η θ htQ hθ hd hq hlen htc
  obtain ⟨a, ha, rfl⟩ := h𝔮
  have ha_pow : IsSystemOfParameters A (fun i ↦ a i ^ p ^ n) :=
    ha.pow (k := p ^ n) (expChar_pow_pos A p n).ne'
  have hlist_pow : IsListSystemOfParameters A (List.ofFn (fun i ↦ a i ^ p ^ n)) :=
    (isListSystemOfParameters_ofFn_iff _).mpr ha_pow
  have hofList_pow : Ideal.ofList (List.ofFn (fun i ↦ a i ^ p ^ n)) =
      (Ideal.span (Set.range a)).frobeniusBracketPow p n := by
    rw [Ideal.ofList_ofFn, Ideal.frobeniusBracketPow_span,
      show (fun x ↦ x ^ p ^ n) '' Set.range a = Set.range (fun i : Fin t ↦ a i ^ p ^ n) from
        (Set.range_comp _ a).symm]
  have htc_list : (Ideal.ofList (List.ofFn (fun i ↦ a i ^ p ^ n))).IsTightlyClosed p := by
    rwa [hofList_pow]
  have hFR : RingTheory.IsFRationalLocal A p :=
    RingTheory.isFRationalLocal_of_isEquidimensional_of_exists_isTightlyClosed hequi hcm
      ⟨List.ofFn (fun i ↦ a i ^ p ^ n), hlist_pow, htc_list⟩
  have hlist_a : IsListSystemOfParameters A (List.ofFn a) :=
    (isListSystemOfParameters_ofFn_iff a).mpr ha
  have htc_a : (Ideal.span (Set.range a)).IsTightlyClosed p := by
    rw [← Ideal.ofList_ofFn a]
    exact hFR.isTightlyClosed_of_isListSystemOfParameters hlist_a
  have htc_eq : (Ideal.span (Set.range a)).tightClosure p = Ideal.span (Set.range a) :=
    (Ideal.isTightlyClosed_def _ p).mp htc_a
  let L_Q : Ideal Q := ((Ideal.span (Set.range a)).tightClosure p).map η
  have hLQ_eq : L_Q = Ideal.ofList (List.ofFn (fun i ↦ η (a i))) := by
    dsimp only [L_Q]
    rw [htc_eq, Ideal.ofList_ofFn, Ideal.map_span, ← Set.range_comp]
    rfl
  have hLQ_le_m : L_Q ≤ maximalIdeal Q := by
    dsimp only [L_Q]
    rw [htc_eq]
    exact (Ideal.map_mono ha.span_range_le_maximalIdeal).trans (map_maximalIdeal_le η)
  have hm_d : maximalIdeal Q ^ d ≤ L_Q := hpair.1
  have hrad_LQ : L_Q.radical = maximalIdeal Q := by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have htop : (⊤ : Ideal Q) ≤ L_Q := by simpa using hm_d
      exact absurd (top_le_iff.mp (htop.trans hLQ_le_m)) (maximalIdeal.isMaximal Q).ne_top
    · refine le_antisymm ((maximalIdeal.isMaximal Q).isPrime.isRadical.radical_le_iff.mpr hLQ_le_m)
        ?_
      calc maximalIdeal Q
          = (maximalIdeal Q).radical := (maximalIdeal.isMaximal Q).isPrime.radical.symm
        _ = (maximalIdeal Q ^ d).radical := (Ideal.radical_pow _ hd_pos.ne').symm
        _ ≤ L_Q.radical := Ideal.radical_mono hm_d
  have hsop_Q : IsListSystemOfParameters Q (List.ofFn (fun i ↦ η (a i))) := by
    rw [isListSystemOfParameters_iff_ofList]
    refine ⟨inferInstance, hLQ_eq ▸ hrad_LQ, ?_⟩
    rw [List.length_ofFn, htQ]
  have hCM_Q : TauCeti.Ring.IsCohenMacaulay Q :=
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr TauCeti.IsRegularLocalRing.isCohenMacaulay
  have hreg_Q : RingTheory.Sequence.IsRegular Q (List.ofFn (fun i ↦ η (a i))) :=
    hsop_Q.isRegular
  have hLQ_ne_top : L_Q ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal Q).ne_top hLQ_le_m
  have hnt_Q : Nontrivial (Q ⧸ L_Q) := Ideal.Quotient.nontrivial_iff.mpr hLQ_ne_top
  let _ : IsLocalRing (Q ⧸ L_Q) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have _ : IsNoetherianRing (Q ⧸ L_Q) := Ideal.Quotient.isNoetherianRing L_Q
  have hprim_Q : IsMaximalPrimary L_Q := isMaximalPrimary_iff.mpr hrad_LQ
  have _ : IsArtinianRing (Q ⧸ L_Q) :=
    (isMaximalPrimary_iff_isArtinianRing_quotient hLQ_ne_top).mp hprim_Q
  let eComp : AdicCompletion (maximalIdeal (Q ⧸ L_Q)) (Q ⧸ L_Q) ≃+*
      (Q ⧸ Ideal.ofList (List.ofFn (fun i ↦ η (a i)))) :=
    (AdicCompletion.ofAlgEquiv (maximalIdeal (Q ⧸ L_Q))).symm.toRingEquiv.trans
      (Ideal.quotEquivOfEq hLQ_eq)
  have hCI_Q : IsCompleteIntersection (Q ⧸ L_Q) :=
    ⟨inferInstance, Q, inferInstance, inferInstance, List.ofFn (fun i ↦ η (a i)), hreg_Q, ⟨eComp⟩⟩
  let L_B : Ideal B := ((Ideal.span (Set.range a)).tightClosure p).map (θ.comp η)
  have hlocal_comp : IsLocalHom (θ.comp η) := RingHom.isLocalHom_comp θ η
  have hLB_le_m : L_B ≤ maximalIdeal B :=
    (Ideal.map_mono ((Ideal.tightClosure_le_radical p _).trans_eq
      ha.radical_span_range_eq_maximalIdeal)).trans (map_maximalIdeal_le (θ.comp η))
  have hnt_B : Nontrivial (B ⧸ L_B) :=
    Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hLB_le_m)
  let _ : IsLocalRing (B ⧸ L_B) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hCI_B : IsCompleteIntersection (B ⧸ L_B) :=
    IsCompleteIntersection.of_ringEquiv_hetero
      (RingEquiv.ofBijective (canonicalQuotientHom η θ _) hbij) hCI_Q
  exact ⟨hbij, ⟨inferInstance, hCI_Q⟩, ⟨inferInstance, hCI_B⟩⟩

end MainCriterion

end IsLocalRing

end Papers.arxiv_0806_2808
