module

public import PaperLib.RingTheory.Ideal.SemistarOperation.Bridge
public import PaperLib.RingTheory.Ideal.SemistarOperation.ZeroDivisor
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.KrullDimension.Basic

import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Zero-Divisor Semistar Minimal Primes and Eventually Constant $\mathbb{Z}/2\mathbb{Z}$ Sequences

This module formalizes Remark 2.12(1) and Remark 2.12(2) of Parviz Sahandi,
*Minimal prime ideals and semistar operations* (`arXiv:0809.1307v2`, submitted `2008-09-08`,
revised `2008-12-08`, `main.tex`, lines 462–514; public domain
under `https://creativecommons.org/publicdomain/`):

1. **Minimal-prime finiteness for rings with zero divisors** (Remark 2.12(1)):
   Over an arbitrary commutative ring $R$ with total quotient ring $K$ (`IsFractionRing R K`,
   without domain assumptions), we re-export
   `PaperLib.RingTheory.SemistarOperation.toRingStarOperation`
   (realizing Remark 2.12(1)'s observation that every semistar operation on an integral domain
   satisfies axioms $*_1$–$*_3$), show that the radical of a quasi-$s$-ideal is a quasi-$s$-ideal
   when $s$ is finitary, prove the Gilmer–Heinzer / Sahandi minimal-prime finiteness theorem for
   quasi-$s$-ideals whose minimal primes are radicals of $s$-finite ideals, specialize it to
   `PaperLib.RingTheory.tRingStarOperation` (and to `PaperLib.RingTheory.vRingStarOperation` when
   finitary), and exhibit non-domain witnesses on `ℤ × ℤ` (`⊥` and
   `Ideal.span {((2 : ℤ), (0 : ℤ))}`).
2. **Eventually constant sequences over $\mathbb{Z}/2\mathbb{Z}$** (Remark 2.12(2)):
   We construct `EventConstZModTwo : Subring (ℕ → ZMod 2)` of eventually constant binary
   sequences, show that it is a zero-dimensional Boolean ring in which every ideal is radical,
   classify `minimalPrimes EventConstZModTwo` completely into the principal coordinate primes
   `eventConstCoordPrime i` ($P_i = \{a \mid a(i) = 0\}$) and `eventConstLimitPrime`
   ($P_\infty = \{a \mid \exists N,\, \forall n \ge N,\, a(n) = 0\}$), show that the minimal
   prime spectrum is infinite, and prove that each $P_i$ is principal whereas $P_\infty$ is the
   unique minimal prime that is neither finitely generated nor the radical of a finitely generated
   ideal.

## Main declarations

All declarations live in `namespace Papers.arxiv_0809_1307`:

- **Remark 2.12(1) — Rings with zero divisors**:
  - `PaperLib.RingTheory.SemistarOperation.toRingStarOperation` (re-exported from
    `PaperLib.RingTheory.Ideal.SemistarOperation.Bridge`)
  - `ringStar_isQuasiIdeal_of_le`, `ringStar_isQuasiIdeal_radical`,
    `ringStar_finite_minimalPrimes_of_forall_eq_radical`
  - `tRingStarOperation_finite_minimalPrimes_of_isQuasiIdeal`,
    `vRingStarOperation_finite_minimalPrimes_of_isQuasiIdeal`
  - `isQuasiIdeal_bot_vRingStarOperation_intProdInt`,
    `isQuasiIdeal_bot_tRingStarOperation_intProdInt`,
    `minimalPrimes_intProdInt_eq`, `finite_minimalPrimes_intProdInt`,
    `intProdTwoZeroIdeal`, `isQuasiIdeal_intProdTwoZeroIdeal_vRingStarOperation`,
    `isQuasiIdeal_intProdTwoZeroIdeal_tRingStarOperation`,
    `minimalPrimes_intProdTwoZeroIdeal_eq`, `finite_minimalPrimes_intProdTwoZeroIdeal`
- **Remark 2.12(2) — Eventually constant $\mathbb{Z}/2\mathbb{Z}$ sequences**:
  - `EventConstZModTwo`, `mem_eventConstZModTwo_iff`, `eventConstBasis`, `eventConstLimit`
  - `isBooleanRing_eventConstZModTwo`, `instBooleanRingEventConstZModTwo` (scoped),
    `krullDimLE_zero_eventConstZModTwo`, `isRadical_of_eventConstZModTwo`
  - `eventConstCoordPrime`, `eventConstLimitPrime`
  - `isPrime_eventConstCoordPrime`, `mem_minimalPrimes_eventConstCoordPrime`,
    `isPrime_eventConstLimitPrime`, `mem_minimalPrimes_eventConstLimitPrime`
  - `minimalPrimes_eventConstZModTwo_eq`, `infinite_minimalPrimes_eventConstZModTwo`
  - `isPrincipal_eventConstCoordPrime`, `not_fg_eventConstLimitPrime`,
    `not_exists_fg_radical_eq_eventConstLimitPrime`,
    `not_exists_fg_radical_eq_iff_eq_eventConstLimitPrime`

## Source correspondence

- `main.tex`:
  - Remark 2.12(1) (`lines 462–490`, extending Lemma 2.1 and Theorem 2.3 to rings with zero
    divisors, and `line 482` embedding domain semistar operations): `ringStar_isQuasiIdeal_radical`,
    `ringStar_finite_minimalPrimes_of_forall_eq_radical`,
    `tRingStarOperation_finite_minimalPrimes_of_isQuasiIdeal`,
    `vRingStarOperation_finite_minimalPrimes_of_isQuasiIdeal`, and the `ℤ × ℤ` witnesses.
  - Remark 2.12(2) (`lines 505–514`): `EventConstZModTwo`, `eventConstCoordPrime`,
    `eventConstLimitPrime`, `minimalPrimes_eventConstZModTwo_eq`,
    `infinite_minimalPrimes_eventConstZModTwo`, `isPrincipal_eventConstCoordPrime`,
    `not_exists_fg_radical_eq_eventConstLimitPrime`,
    `not_exists_fg_radical_eq_iff_eq_eventConstLimitPrime`.

## Formalization notes

Remark 2.12(1) (`lines 484–490`) cites the $v$-operation directly when asserting that Theorem 2.3
holds for commutative rings with zero divisors. Because Theorem 2.3 requires the operation to be of
finite type (`IsFinitary`), the unconditional specialization holds for the $t$-operation
`tRingStarOperation = (vRingStarOperation R K).finitary` (while the $v$-operation specialization
additionally requires `(vRingStarOperation R K).IsFinitary`).
-/

public section

open scoped nonZeroDivisors

namespace Papers.arxiv_0809_1307

open PaperLib.RingTheory

/-! ### Minimal-prime finiteness for `RingStarOperation` on rings with zero divisors -/


section ZeroDivisorMinimalPrimes

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] [IsFractionRing R K]

/-- If `s₁ ≤ s₂` are `RingStarOperation`s, then every quasi-`s₂`-ideal is a quasi-`s₁`-ideal. -/
theorem ringStar_isQuasiIdeal_of_le {s₁ s₂ : RingStarOperation R K} (hle : s₁ ≤ s₂)
    {I : Ideal R} (hI : s₂.IsQuasiIdeal I) : s₁.IsQuasiIdeal I := by
  rw [RingStarOperation.isQuasiIdeal_iff] at hI ⊢
  refine le_antisymm (fun r hr ↦ ?_) (s₁.le_idealClosure I)
  rw [← hI, RingStarOperation.mem_idealClosure_iff]
  exact hle _ (RingStarOperation.mem_idealClosure_iff.mp hr)

/-- If `s` is finitary and `I` is a quasi-`s`-ideal, then `I.radical` is also a quasi-`s`-ideal. -/
theorem ringStar_isQuasiIdeal_radical {s : RingStarOperation R K} (hs : s.IsFinitary)
    {I : Ideal R} (hI : s.IsQuasiIdeal I) : s.IsQuasiIdeal I.radical := by
  rw [← Ideal.sInf_minimalPrimes]
  exact RingStarOperation.IsQuasiIdeal.sInf fun _ hP ↦
    RingStarOperation.IsQuasiIdeal.of_mem_minimalPrimes hs hI hP

private lemma star_map_prod_coeSubmodule_eq {s : RingStarOperation R K} {α : Type*}
    {f g : α → Ideal R} {L : List α}
    (hEq : ∀ a ∈ L, s (IsLocalization.coeSubmodule K (f a)) =
      s (IsLocalization.coeSubmodule K (g a))) :
    s (IsLocalization.coeSubmodule K (L.map f).prod) =
      s (IsLocalization.coeSubmodule K (L.map g).prod) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      IsLocalization.coeSubmodule_mul, IsLocalization.coeSubmodule_mul, ← s.map_mul,
      hEq a List.mem_cons_self, ih fun b hb ↦ hEq b (List.mem_cons_of_mem a hb), s.map_mul]

private lemma fg_map_prod {α : Type*} {f : α → Ideal R} {L : List α}
    (hL : ∀ a ∈ L, (f a).FG) : (L.map f).prod.FG := by
  induction L with
  | nil => rw [List.map_nil, List.prod_nil, Ideal.one_eq_top]; exact ⟨{1}, by simp⟩
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons]
    exact Ideal.FG.mul (hL a List.mem_cons_self)
      (ih fun b hb ↦ hL b (List.mem_cons_of_mem a hb))

private lemma map_prod_le_map_prod {α : Type*} {f g : α → Ideal R} {L : List α}
    (hle : ∀ a ∈ L, f a ≤ g a) : (L.map f).prod ≤ (L.map g).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact Ideal.mul_mono (hle a List.mem_cons_self)
      (ih fun b hb ↦ hle b (List.mem_cons_of_mem a hb))

private lemma list_prod_le_radical_map_prod {f : Ideal R → Ideal R} {L : List (Ideal R)}
    (hLne : L ≠ []) (hrad : ∀ P ∈ L, P = (f P).radical) : L.prod ≤ (L.map f).prod.radical := by
  induction L with
  | nil => exact absurd rfl hLne
  | cons P L ih =>
    by_cases hLnil : L = []
    · subst hLnil; simpa using (hrad P List.mem_cons_self).le
    · rw [List.prod_cons, List.map_cons, List.prod_cons, Ideal.radical_mul]
      exact Ideal.mul_le_inf.trans (inf_le_inf (hrad P List.mem_cons_self).le
        (ih hLnil fun Q hQ ↦ hrad Q (List.mem_cons_of_mem P hQ)))

private lemma mem_list_of_prod_le_minimalPrime {I P : Ideal R} (hP : P ∈ I.minimalPrimes)
    {L : List (Ideal R)} (hLne : L ≠ []) (hL : ∀ Q ∈ L, Q ∈ I.minimalPrimes)
    (hle : L.prod ≤ P) : P ∈ L := by
  induction L with
  | nil => exact absurd rfl hLne
  | cons Q L ih =>
    by_cases hLnil : L = []
    · subst hLnil
      simp only [List.prod_cons, List.prod_nil, mul_one] at hle
      exact (hle.antisymm (hP.2 (hL Q List.mem_cons_self).1 hle)) ▸ List.mem_cons_self
    · rw [List.prod_cons] at hle
      rcases hP.isPrime.mul_le.mp hle with hQP | hLP
      · exact (hQP.antisymm (hP.2 (hL Q List.mem_cons_self).1 hQP)) ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem Q (ih hLnil (fun R hR ↦ hL R (List.mem_cons_of_mem Q hR)) hLP)

private lemma exists_mem_span_le_of_directedOn {c : Set (Ideal R)} (hc : c.Nonempty)
    (hdir : DirectedOn (· ≤ ·) c) (T : Finset R) (hT : Ideal.span (T : Set R) ≤ sSup c) :
    ∃ K ∈ c, Ideal.span (T : Set R) ≤ K := by
  classical
  induction T using Finset.induction_on with
  | empty => obtain ⟨K₀, hK₀⟩ := hc; exact ⟨K₀, hK₀, by simp⟩
  | insert a T _ ih =>
    obtain ⟨K₁, hK₁c, hK₁⟩ := ih ((Ideal.span_mono (Finset.subset_insert a T)).trans hT)
    have haSup : a ∈ sSup c :=
      hT (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self a T)))
    obtain ⟨K₂, hK₂c, haK₂⟩ := (Submodule.mem_sSup_of_directed hc hdir).mp haSup
    obtain ⟨K₀, hK₀c, h₁, h₂⟩ := hdir K₁ hK₁c K₂ hK₂c
    refine ⟨K₀, hK₀c, Ideal.span_le.mpr fun r hr ↦ ?_⟩
    rcases Set.mem_insert_iff.mp (Finset.coe_insert a T ▸ hr) with rfl | hrT
    · exact h₂ haK₂
    · exact h₁ (hK₁ (Ideal.subset_span hrT))

private lemma exists_maximal_nonProd_radical_quasiIdeal {s : RingStarOperation R K}
    (hs : s.IsFinitary) {I : Ideal R} (hI : s.IsQuasiIdeal I) (hIrad : I.IsRadical)
    (hfin : ∀ P ∈ I.minimalPrimes,
      ∃ L : Ideal R, s.IsStarFinite (IsLocalization.coeSubmodule K L) ∧ P = L.radical)
    (S : Set (Ideal R))
    (hS : S = { C | ∃ L : List (Ideal R),
      L ≠ [] ∧ (∀ P ∈ L, P ∈ I.minimalPrimes) ∧ C = L.prod })
    (hCI : ∀ C ∈ S, ¬ C ≤ I) :
    ∃ Q, I ≤ Q ∧ Maximal (· ∈ { J : Ideal R |
      J.IsRadical ∧ s.IsQuasiIdeal J ∧ I ≤ J ∧ ∀ C ∈ S, ¬ C ≤ J }) Q := by
  classical
  have hchoose : ∀ P : Ideal R, P ∈ I.minimalPrimes → ∃ L F : Ideal R,
      F.FG ∧ F ≤ L ∧ P = L.radical ∧
        s (IsLocalization.coeSubmodule K L) = s (IsLocalization.coeSubmodule K F) := by
    intro P hP
    obtain ⟨L, hLfin, hPL⟩ := hfin P hP
    obtain ⟨F, hFFG, hFL, hEq⟩ :=
      (RingStarOperation.isStarFinite_map_iff_exists_ideal_fg_le hs).mp hLfin
    exact ⟨L, F, hFFG, hFL, hPL, hEq⟩
  let L₀ : Ideal R → Ideal R := fun P ↦
    if hP : P ∈ I.minimalPrimes then (hchoose P hP).choose else P
  let F₀ : Ideal R → Ideal R := fun P ↦
    if hP : P ∈ I.minimalPrimes then (hchoose P hP).choose_spec.choose else P
  have hL₀_rad : ∀ {P}, P ∈ I.minimalPrimes → P = (L₀ P).radical := fun hP ↦ by
    simp only [L₀, hP, reduceDIte]; exact (hchoose _ hP).choose_spec.choose_spec.2.2.1
  have hF₀_fg : ∀ {P}, P ∈ I.minimalPrimes → (F₀ P).FG := fun hP ↦ by
    simp only [F₀, hP, reduceDIte]; exact (hchoose _ hP).choose_spec.choose_spec.1
  have hF₀_le : ∀ {P}, P ∈ I.minimalPrimes → F₀ P ≤ L₀ P := fun hP ↦ by
    simp only [F₀, L₀, hP, reduceDIte]; exact (hchoose _ hP).choose_spec.choose_spec.2.1
  have hL₀_eq : ∀ {P}, P ∈ I.minimalPrimes →
      s (IsLocalization.coeSubmodule K (L₀ P)) = s (IsLocalization.coeSubmodule K (F₀ P)) :=
    fun hP ↦ by
      simp only [L₀, F₀, hP, reduceDIte]; exact (hchoose _ hP).choose_spec.choose_spec.2.2.2
  let 𝒜 : Set (Ideal R) := { J | J.IsRadical ∧ s.IsQuasiIdeal J ∧ I ≤ J ∧ ∀ C ∈ S, ¬ C ≤ J }
  refine zorn_le_nonempty₀ 𝒜 (fun c hc hchain y hyc ↦ ?_) I ⟨hIrad, hI, le_rfl, hCI⟩
  refine ⟨sSup c, ⟨?_, ?_, (hc hyc).2.2.1.trans (le_sSup hyc), ?_⟩, fun _ hz ↦ le_sSup hz⟩
  · rintro x ⟨n, hx⟩
    obtain ⟨J, hJc, hxJ⟩ := (Submodule.mem_sSup_of_directed ⟨y, hyc⟩ hchain.directedOn).mp hx
    exact (le_sSup hJc) ((hc hJc).1 ⟨n, hxJ⟩)
  · have hne : Nonempty c := ⟨⟨y, hyc⟩⟩
    rw [sSup_eq_iSup']
    exact RingStarOperation.IsQuasiIdeal.iSup_of_directed hs
      hchain.directedOn.directed_val fun J ↦ (hc J.2).2.1
  · intro C hCS hCsup
    rw [hS] at hCS
    obtain ⟨L, hLne, hLmem, rfl⟩ := hCS
    have hFL : (L.map F₀).prod ≤ (L.map L₀).prod :=
      map_prod_le_map_prod fun P hP ↦ hF₀_le (hLmem P hP)
    have hLP : (L.map L₀).prod ≤ L.prod :=
      (map_prod_le_map_prod (f := L₀) (g := id) fun P hP ↦
        Ideal.le_radical.trans_eq (hL₀_rad (hLmem P hP)).symm).trans_eq
        (congrArg List.prod (List.map_id L))
    obtain ⟨T, hTF⟩ := fg_map_prod (f := F₀) fun P hP ↦ hF₀_fg (hLmem P hP)
    obtain ⟨K₀, hK₀c, hTK₀⟩ := exists_mem_span_le_of_directedOn ⟨y, hyc⟩ hchain.directedOn T
      (hTF ▸ hFL.trans (hLP.trans hCsup))
    have hEq_s := star_map_prod_coeSubmodule_eq (s := s) (f := L₀) (g := F₀) (L := L)
      fun P hP ↦ hL₀_eq (hLmem P hP)
    have hLK₀ : (L.map L₀).prod ≤ K₀ := fun r hr ↦ by
      rw [← RingStarOperation.isQuasiIdeal_iff.mp (hc hK₀c).2.1,
        RingStarOperation.mem_idealClosure_iff]
      have hcoe := s.le_self _ ((IsLocalization.mem_coeSubmodule K _).mpr ⟨r, hr, rfl⟩)
      rw [hEq_s] at hcoe
      exact s.mono (IsLocalization.coeSubmodule_mono K (hTF ▸ hTK₀)) hcoe
    have hCL : L.prod ≤ (L.map L₀).prod.radical :=
      list_prod_le_radical_map_prod hLne fun P hP ↦ hL₀_rad (hLmem P hP)
    exact (hc hK₀c).2.2.2 L.prod (hS ▸ ⟨L, hLne, hLmem, rfl⟩)
      (hCL.trans ((hc hK₀c).1.radical_le_iff.mpr hLK₀))

private lemma isPrime_of_maximal_nonProd_radical_quasiIdeal {s : RingStarOperation R K}
    (hs : s.IsFinitary) {I Q : Ideal R} (htop : I ≠ ⊤)
    (S : Set (Ideal R)) (hS_mem : ∀ P ∈ I.minimalPrimes, P ∈ S)
    (hS_mul : ∀ {C₁ C₂ : Ideal R}, C₁ ∈ S → C₂ ∈ S → C₁ * C₂ ∈ S)
    (hQ_max : Maximal (· ∈ { J : Ideal R |
      J.IsRadical ∧ s.IsQuasiIdeal J ∧ I ≤ J ∧ ∀ C ∈ S, ¬ C ≤ J }) Q) :
    Q.IsPrime := by
  have hQ_mem := hQ_max.prop
  refine ⟨fun hQtop ↦ ?_, fun {a b} hab ↦ ?_⟩
  · obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes htop
    exact hQ_mem.2.2.2 P (hS_mem P hP) (hQtop ▸ le_top)
  · by_contra hnot
    rw [not_or] at hnot
    have hC_of_notMem : ∀ {x : R}, x ∉ Q →
        ∃ C ∈ S, C ≤ (s.idealClosure (Q ⊔ Ideal.span {x})).radical := by
      intro x hxQ
      let Qx₀ := s.idealClosure (Q ⊔ Ideal.span {x})
      have hQx_q : s.IsQuasiIdeal Qx₀.radical :=
        ringStar_isQuasiIdeal_radical hs (s.isQuasiIdeal_idealClosure _)
      have hQQx : Q < Qx₀.radical := lt_of_le_of_ne
        (le_sup_left.trans ((s.le_idealClosure _).trans Ideal.le_radical))
        fun heq ↦ hxQ (heq ▸ Ideal.le_radical (s.le_idealClosure _
          (Submodule.mem_sup_right (Ideal.mem_span_singleton_self x))))
      by_contra hno
      push Not at hno
      exact hQQx.ne (hQ_max.eq_of_ge
        ⟨Ideal.radical_isRadical Qx₀, hQx_q, hQ_mem.2.2.1.trans hQQx.le, hno⟩ hQQx.le).symm
    obtain ⟨C₁, hC₁S, hC₁Q⟩ := hC_of_notMem hnot.1
    obtain ⟨C₂, hC₂S, hC₂Q⟩ := hC_of_notMem hnot.2
    have hprod_le_Q : (Q ⊔ Ideal.span {a}) * (Q ⊔ Ideal.span {b}) ≤ Q := by
      rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
      refine sup_le (sup_le Ideal.mul_le_right Ideal.mul_le_left) (sup_le Ideal.mul_le_right ?_)
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
      exact hab
    have hQ₁₀Q₂₀ : s.idealClosure (Q ⊔ Ideal.span {a}) * s.idealClosure (Q ⊔ Ideal.span {b}) ≤
        Q := by
      rw [Ideal.mul_le]
      intro r hr t ht
      rw [← RingStarOperation.isQuasiIdeal_iff.mp hQ_mem.2.1,
        RingStarOperation.mem_idealClosure_iff, _root_.map_mul]
      have hmul : algebraMap R K r * algebraMap R K t ∈
          s (IsLocalization.coeSubmodule K ((Q ⊔ Ideal.span {a}) * (Q ⊔ Ideal.span {b}))) := by
        rw [IsLocalization.coeSubmodule_mul, ← s.map_mul]
        exact s.le_self _ (Submodule.mul_mem_mul (RingStarOperation.mem_idealClosure_iff.mp hr)
          (RingStarOperation.mem_idealClosure_iff.mp ht))
      exact s.mono (IsLocalization.coeSubmodule_mono K hprod_le_Q) hmul
    have hQ₁Q₂ : (s.idealClosure (Q ⊔ Ideal.span {a})).radical *
        (s.idealClosure (Q ⊔ Ideal.span {b})).radical ≤ Q := by
      calc _ ≤ _ ⊓ _ := Ideal.mul_le_inf
        _ = (s.idealClosure (Q ⊔ Ideal.span {a}) * s.idealClosure (Q ⊔ Ideal.span {b})).radical :=
            (Ideal.radical_mul _ _).symm
        _ ≤ Q.radical := Ideal.radical_mono hQ₁₀Q₂₀
        _ = Q := hQ_mem.1.radical
    exact hQ_mem.2.2.2 (C₁ * C₂) (hS_mul hC₁S hC₂S) ((Ideal.mul_mono hC₁Q hC₂Q).trans hQ₁Q₂)

private lemma finite_minimalPrimes_of_isRadical_ne_top {s : RingStarOperation R K}
    (hs : s.IsFinitary) {I : Ideal R} (hI : s.IsQuasiIdeal I)
    (hIrad : I.IsRadical) (htop : I ≠ ⊤)
    (hfin : ∀ P ∈ I.minimalPrimes,
      ∃ L : Ideal R, s.IsStarFinite (IsLocalization.coeSubmodule K L) ∧ P = L.radical) :
    I.minimalPrimes.Finite := by
  let S : Set (Ideal R) :=
    { C | ∃ L : List (Ideal R), L ≠ [] ∧ (∀ P ∈ L, P ∈ I.minimalPrimes) ∧ C = L.prod }
  by_cases hCI : ∃ C ∈ S, C ≤ I
  · obtain ⟨C, ⟨L, hLne, hLmem, rfl⟩, hle⟩ := hCI
    exact (L.finite_toSet).subset fun P hP ↦
      mem_list_of_prod_le_minimalPrime hP hLne hLmem (hle.trans hP.le)
  · push Not at hCI
    obtain ⟨Q, hIQ, hQ_max⟩ :=
      exists_maximal_nonProd_radical_quasiIdeal hs hI hIrad hfin S rfl hCI
    have hS_mem : ∀ P ∈ I.minimalPrimes, P ∈ S := fun P hP ↦
      ⟨[P], by simp, fun Q hQ ↦ (List.mem_singleton.mp hQ) ▸ hP, by simp⟩
    have hS_mul : ∀ {C₁ C₂ : Ideal R}, C₁ ∈ S → C₂ ∈ S → C₁ * C₂ ∈ S := by
      rintro _ _ ⟨L₁, hL₁ne, hL₁mem, rfl⟩ ⟨L₂, hL₂ne, hL₂mem, rfl⟩
      exact ⟨L₁ ++ L₂, List.append_ne_nil_of_left_ne_nil hL₁ne L₂,
        fun P hP ↦ (List.mem_append.mp hP).elim (hL₁mem P) (hL₂mem P), List.prod_append.symm⟩
    have hQ_prime := isPrime_of_maximal_nonProd_radical_quasiIdeal hs htop S hS_mem hS_mul hQ_max
    obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (I := I) (J := Q) hIQ
    exact False.elim (hQ_max.prop.2.2.2 P (hS_mem P hP) hPQ)

/-- **Remark 2.12(1)** (`main.tex:462–490`, Sahandi's minimal-prime finiteness theorem for rings
with zero divisors): if `s` is finitary, `I` is a quasi-`s`-ideal, and every minimal prime ideal
over `I` is the radical of an ideal whose extension to `K` is `s`-finite, then `I.minimalPrimes`
is finite. -/
theorem ringStar_finite_minimalPrimes_of_forall_eq_radical {s : RingStarOperation R K}
    (hs : s.IsFinitary) {I : Ideal R} (hI : s.IsQuasiIdeal I)
    (hfin : ∀ P ∈ I.minimalPrimes,
      ∃ L : Ideal R, s.IsStarFinite (IsLocalization.coeSubmodule K L) ∧ P = L.radical) :
    I.minimalPrimes.Finite := by
  by_cases htop : I = ⊤
  · subst htop; rw [Ideal.minimalPrimes_top]; exact Set.finite_empty
  · rw [← Ideal.radical_minimalPrimes]
    refine finite_minimalPrimes_of_isRadical_ne_top hs (ringStar_isQuasiIdeal_radical hs hI)
      (Ideal.radical_isRadical I) (by rwa [ne_eq, Ideal.radical_eq_top]) ?_
    rwa [Ideal.radical_minimalPrimes]

end ZeroDivisorMinimalPrimes


section Specializations

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] [IsFractionRing R K]

/-- **Remark 2.12(1)** (`main.tex:462–490`): Specialization of minimal-prime finiteness to
`tRingStarOperation R K`: if `I` is a quasi-$t$-ideal and every minimal prime over `I` is the
radical of a $t$-finite ideal, then `I.minimalPrimes` is finite. -/
theorem tRingStarOperation_finite_minimalPrimes_of_isQuasiIdeal
    {I : Ideal R} (hI : (tRingStarOperation R K).IsQuasiIdeal I)
    (hfin : ∀ P ∈ I.minimalPrimes, ∃ L : Ideal R,
      (tRingStarOperation R K).IsStarFinite (IsLocalization.coeSubmodule K L) ∧ P = L.radical) :
    I.minimalPrimes.Finite :=
  ringStar_finite_minimalPrimes_of_forall_eq_radical
    (isFinitary_tRingStarOperation R K) hI hfin

/-- **Remark 2.12(1)** (`main.tex:462–490`): Specialization of minimal-prime finiteness to
`vRingStarOperation R K` when it is finitary. -/
theorem vRingStarOperation_finite_minimalPrimes_of_isQuasiIdeal
    (hv : (vRingStarOperation R K).IsFinitary)
    {I : Ideal R} (hI : (vRingStarOperation R K).IsQuasiIdeal I)
    (hfin : ∀ P ∈ I.minimalPrimes, ∃ L : Ideal R,
      (vRingStarOperation R K).IsStarFinite (IsLocalization.coeSubmodule K L) ∧ P = L.radical) :
    I.minimalPrimes.Finite :=
  ringStar_finite_minimalPrimes_of_forall_eq_radical hv hI hfin

end Specializations

/-! ### Non-domain witnesses on `ℤ × ℤ` -/

section IntProdIntWitness

private lemma pair_mem_nonZeroDivisors_of_ne_zero {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a, b) ∈ (ℤ × ℤ)⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  rintro ⟨c, d⟩ hcd
  have hfst := congrArg Prod.fst hcd
  have hsnd := congrArg Prod.snd hcd
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_zero, Prod.snd_zero] at hfst hsnd
  exact Prod.ext ((mul_eq_zero.mp hfst).resolve_left ha) ((mul_eq_zero.mp hsnd).resolve_left hb)

private lemma nat_dvd_zero_of_abs_lt {r : ℤ} {n : ℕ} (hn : r.natAbs < n)
    (hdvd : (n : ℤ) ∣ r) : r = 0 := by
  by_contra hr0
  have hpos : (0 : ℤ) < r.natAbs := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hr0)
  have hle : n ≤ r.natAbs := by exact_mod_cast Int.le_of_dvd hpos (Int.dvd_natAbs.mpr hdvd)
  omega

/-- The zero ideal `⊥ : Ideal (ℤ × ℤ)` is a quasi-$v$-ideal in the non-domain `ℤ × ℤ`. -/
theorem isQuasiIdeal_bot_vRingStarOperation_intProdInt :
    (vRingStarOperation (ℤ × ℤ) (FractionRing (ℤ × ℤ))).IsQuasiIdeal ⊥ := by
  rw [RingStarOperation.isQuasiIdeal_iff]
  refine le_antisymm ?_ ((vRingStarOperation (ℤ × ℤ) (FractionRing (ℤ × ℤ))).le_idealClosure ⊥)
  rintro ⟨r₁, r₂⟩ hr
  rw [RingStarOperation.mem_idealClosure_iff, IsLocalization.coeSubmodule_bot,
    vRingStarOperation_apply, mem_ringColon_iff] at hr
  let n : ℕ := max r₁.natAbs r₂.natAbs + 1
  have hnn : ((n : ℤ), (n : ℤ)) ∈ (ℤ × ℤ)⁰ :=
    pair_mem_nonZeroDivisors_of_ne_zero (by omega) (by omega)
  have hy : IsLocalization.mk' (FractionRing (ℤ × ℤ)) ((1 : ℤ), (1 : ℤ))
      ⟨((n : ℤ), (n : ℤ)), hnn⟩ ∈ ringColon (⊥ : Submodule (ℤ × ℤ) (FractionRing (ℤ × ℤ))) := by
    rw [mem_ringColon_iff]; intro z hz
    rw [(Submodule.mem_bot (ℤ × ℤ)).mp hz, mul_zero]; exact Submodule.zero_mem _
  obtain ⟨⟨u, v⟩, huv⟩ := Submodule.mem_one.mp (hr _ hy)
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.eq_mk'_iff_mul_eq, ← map_mul] at huv
  have heq := IsFractionRing.injective (ℤ × ℤ) (FractionRing (ℤ × ℤ)) huv
  exact Ideal.mem_bot.mpr (Prod.ext
    (nat_dvd_zero_of_abs_lt (n := n) (by omega)
      ⟨u, by simpa [mul_comm] using (congrArg Prod.fst heq).symm⟩)
    (nat_dvd_zero_of_abs_lt (n := n) (by omega)
      ⟨v, by simpa [mul_comm] using (congrArg Prod.snd heq).symm⟩))

/-- The zero ideal `⊥ : Ideal (ℤ × ℤ)` is a quasi-$t$-ideal in the non-domain `ℤ × ℤ`. -/
theorem isQuasiIdeal_bot_tRingStarOperation_intProdInt :
    (tRingStarOperation (ℤ × ℤ) (FractionRing (ℤ × ℤ))).IsQuasiIdeal ⊥ := by
  rw [tRingStarOperation_def]
  exact ringStar_isQuasiIdeal_of_le (RingStarOperation.finitary_le _)
    isQuasiIdeal_bot_vRingStarOperation_intProdInt

/-- The minimal primes of `ℤ × ℤ` are precisely `{(⊥ : Ideal ℤ).prod ⊤, (⊤ : Ideal ℤ).prod ⊥}`. -/
theorem minimalPrimes_intProdInt_eq :
    minimalPrimes (ℤ × ℤ) = {Ideal.prod (⊥ : Ideal ℤ) ⊤, Ideal.prod ⊤ (⊥ : Ideal ℤ)} := by
  ext P
  simp only [minimalPrimes, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hp₁ : (Ideal.prod (⊥ : Ideal ℤ) (⊤ : Ideal ℤ)).IsPrime := Ideal.isPrime_ideal_prod_top
  have hp₂ : (Ideal.prod (⊤ : Ideal ℤ) (⊥ : Ideal ℤ)).IsPrime := Ideal.isPrime_ideal_prod_top'
  constructor
  · intro hP
    rcases (Ideal.ideal_prod_prime P).mp hP.isPrime with ⟨p, _, rfl⟩ | ⟨q, _, rfl⟩
    · left; have hle := Ideal.prod_mono (bot_le : ⊥ ≤ p) (le_rfl : (⊤ : Ideal ℤ) ≤ ⊤)
      exact le_antisymm (hP.2 ⟨hp₁, bot_le⟩ hle) hle
    · right; have hle := Ideal.prod_mono (le_rfl : (⊤ : Ideal ℤ) ≤ ⊤) (bot_le : ⊥ ≤ q)
      exact le_antisymm (hP.2 ⟨hp₂, bot_le⟩ hle) hle
  · rintro (rfl | rfl)
    · refine ⟨⟨hp₁, bot_le⟩, fun Q ⟨hQ, _⟩ hQP ↦ ?_⟩
      rcases (Ideal.ideal_prod_prime Q).mp hQ with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact Ideal.prod_mono bot_le le_rfl
      · exfalso
        have h1 : ((1 : ℤ), (0 : ℤ)) ∈ Ideal.prod (⊥ : Ideal ℤ) ⊤ :=
          hQP ⟨Submodule.mem_top, Ideal.zero_mem _⟩
        simp only [Ideal.mem_prod] at h1
        have h10 : (1 : ℤ) = 0 := Ideal.mem_bot.mp h1.1
        omega
    · refine ⟨⟨hp₂, bot_le⟩, fun Q ⟨hQ, _⟩ hQP ↦ ?_⟩
      rcases (Ideal.ideal_prod_prime Q).mp hQ with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exfalso
        have h1 : ((0 : ℤ), (1 : ℤ)) ∈ Ideal.prod (⊤ : Ideal ℤ) ⊥ :=
          hQP ⟨Ideal.zero_mem _, Submodule.mem_top⟩
        simp only [Ideal.mem_prod] at h1
        have h10 : (1 : ℤ) = 0 := Ideal.mem_bot.mp h1.2
        omega
      · exact Ideal.prod_mono le_rfl bot_le

private lemma prod_top_bot_eq_span :
    Ideal.prod (⊤ : Ideal ℤ) (⊥ : Ideal ℤ) = Ideal.span {((1, 0) : ℤ × ℤ)} := by
  ext ⟨a, b⟩
  simp only [Ideal.mem_prod, Submodule.mem_top, Ideal.mem_bot, true_and, Ideal.mem_span_singleton']
  exact ⟨fun hb ↦ ⟨(a, 0), by ext <;> simp [hb]⟩,
    fun ⟨⟨_, _⟩, huv⟩ ↦ by simpa using (congrArg Prod.snd huv).symm⟩

/-- Concrete non-domain finiteness witness: `(minimalPrimes (ℤ × ℤ)).Finite`, obtained via
`tRingStarOperation_finite_minimalPrimes_of_isQuasiIdeal`. -/
theorem finite_minimalPrimes_intProdInt : (minimalPrimes (ℤ × ℤ)).Finite := by
  refine tRingStarOperation_finite_minimalPrimes_of_isQuasiIdeal
    (K := FractionRing (ℤ × ℤ)) isQuasiIdeal_bot_tRingStarOperation_intProdInt fun P hP ↦ ?_
  have hmem : P ∈ ({Ideal.prod (⊥ : Ideal ℤ) ⊤, Ideal.prod ⊤ (⊥ : Ideal ℤ)} :
      Set (Ideal (ℤ × ℤ))) := minimalPrimes_intProdInt_eq ▸ hP
  rcases hmem with rfl | rfl
  · refine ⟨Ideal.span {((0, 1) : ℤ × ℤ)},
      ⟨IsLocalization.coeSubmodule _ (Ideal.span {((0, 1) : ℤ × ℤ)}),
        (IsLocalization.coeSubmodule_fg _ (IsFractionRing.injective _ _) _).mpr
          ⟨{((0, 1) : ℤ × ℤ)}, by simp⟩, rfl⟩, ?_⟩
    have heq : Ideal.prod (⊥ : Ideal ℤ) (⊤ : Ideal ℤ) = Ideal.span {((0, 1) : ℤ × ℤ)} := by
      ext ⟨a, b⟩
      simp only [Ideal.mem_prod, Ideal.mem_bot, Submodule.mem_top, and_true,
        Ideal.mem_span_singleton']
      exact ⟨fun ha ↦ ⟨(0, b), by ext <;> simp [ha]⟩,
        fun ⟨⟨_, _⟩, huv⟩ ↦ by simpa using (congrArg Prod.fst huv).symm⟩
    rw [← heq]
    exact (Ideal.isPrime_ideal_prod_top (R := ℤ) (S := ℤ) (I := ⊥)).radical.symm
  · refine ⟨Ideal.span {((1, 0) : ℤ × ℤ)},
      ⟨IsLocalization.coeSubmodule _ (Ideal.span {((1, 0) : ℤ × ℤ)}),
        (IsLocalization.coeSubmodule_fg _ (IsFractionRing.injective _ _) _).mpr
          ⟨{((1, 0) : ℤ × ℤ)}, by simp⟩, rfl⟩, ?_⟩
    rw [← prod_top_bot_eq_span]
    exact (Ideal.isPrime_ideal_prod_top' (R := ℤ) (S := ℤ) (I := ⊥)).radical.symm

/-- The nonzero proper ideal `Ideal.span {((2 : ℤ), (0 : ℤ))}` of the non-domain `ℤ × ℤ`. -/
@[expose] def intProdTwoZeroIdeal : Ideal (ℤ × ℤ) := Ideal.span {((2 : ℤ), (0 : ℤ))}

/-- Definitional unfolding of `intProdTwoZeroIdeal`. -/
theorem intProdTwoZeroIdeal_def :
    intProdTwoZeroIdeal = Ideal.span {((2 : ℤ), (0 : ℤ))} := rfl

/-- Membership characterization for `intProdTwoZeroIdeal`. -/
@[grind =] theorem mem_intProdTwoZeroIdeal_iff {x : ℤ × ℤ} :
    x ∈ intProdTwoZeroIdeal ↔ ∃ k : ℤ, x = (k * 2, 0) := by
  rw [intProdTwoZeroIdeal_def, Ideal.mem_span_singleton']
  exact ⟨fun ⟨⟨a, _⟩, h⟩ ↦ ⟨a, by simpa [Prod.ext_iff] using h.symm⟩,
    fun ⟨k, hk⟩ ↦ ⟨(k, 0), by simp [hk]⟩⟩

/-- `intProdTwoZeroIdeal` is nonzero and proper (`≠ ⊥`, `≠ ⊤`). -/
theorem intProdTwoZeroIdeal_ne_bot_and_ne_top :
    intProdTwoZeroIdeal ≠ ⊥ ∧ intProdTwoZeroIdeal ≠ ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : ((2 : ℤ), (0 : ℤ)) ∈ (⊥ : Ideal (ℤ × ℤ)) :=
      h ▸ mem_intProdTwoZeroIdeal_iff.mpr ⟨1, by simp⟩
    have h0 : (2 : ℤ) = 0 := by simpa using congrArg Prod.fst (Ideal.mem_bot.mp hmem)
    omega
  · obtain ⟨k, hk⟩ := mem_intProdTwoZeroIdeal_iff.mp (h.symm ▸ Submodule.mem_top (x := (1, 0)))
    have h1 : (1 : ℤ) = k * 2 := by simpa using congrArg Prod.fst hk
    omega

/-- `intProdTwoZeroIdeal` is a quasi-$v$-ideal in the non-domain `ℤ × ℤ`. -/
theorem isQuasiIdeal_intProdTwoZeroIdeal_vRingStarOperation :
    (vRingStarOperation (ℤ × ℤ) (FractionRing (ℤ × ℤ))).IsQuasiIdeal intProdTwoZeroIdeal := by
  rw [RingStarOperation.isQuasiIdeal_iff]
  refine le_antisymm ?_
    ((vRingStarOperation (ℤ × ℤ) (FractionRing (ℤ × ℤ))).le_idealClosure intProdTwoZeroIdeal)
  rintro ⟨r₁, r₂⟩ hr
  rw [RingStarOperation.mem_idealClosure_iff, vRingStarOperation_apply, mem_ringColon_iff] at hr
  have h21 : ((2 : ℤ), (1 : ℤ)) ∈ (ℤ × ℤ)⁰ :=
    pair_mem_nonZeroDivisors_of_ne_zero (by omega) (by omega)
  have hx₁ : IsLocalization.mk' (FractionRing (ℤ × ℤ)) ((1 : ℤ), (0 : ℤ)) ⟨(2, 1), h21⟩ ∈
      ringColon (IsLocalization.coeSubmodule (FractionRing (ℤ × ℤ)) intProdTwoZeroIdeal) := by
    rw [mem_ringColon_iff]; rintro _ hy_mem
    obtain ⟨y, hy, rfl⟩ := (IsLocalization.mem_coeSubmodule _ _).mp hy_mem
    obtain ⟨k, rfl⟩ := mem_intProdTwoZeroIdeal_iff.mp hy
    refine Submodule.mem_one.mpr ⟨(k, 0), ?_⟩
    change algebraMap _ _ (k, 0) =
      IsLocalization.mk' (FractionRing (ℤ × ℤ)) (1, 0) ⟨(2, 1), h21⟩ * algebraMap _ _ (k * 2, 0)
    rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.eq_mk'_iff_mul_eq, ← map_mul]
    congr 1; ext <;> simp [mul_comm]
  obtain ⟨⟨u₁, _⟩, huv₁⟩ := Submodule.mem_one.mp (hr _ hx₁)
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.eq_mk'_iff_mul_eq, ← map_mul] at huv₁
  have hr₁ : r₁ = u₁ * 2 := by
    simpa using (congrArg Prod.fst
      (IsFractionRing.injective (ℤ × ℤ) (FractionRing (ℤ × ℤ)) huv₁)).symm
  let n : ℕ := r₂.natAbs + 1
  have h1n : ((1 : ℤ), (n : ℤ)) ∈ (ℤ × ℤ)⁰ :=
    pair_mem_nonZeroDivisors_of_ne_zero (by omega) (by omega)
  have hx₂ : IsLocalization.mk' (FractionRing (ℤ × ℤ)) ((0 : ℤ), (1 : ℤ)) ⟨(1, (n : ℤ)), h1n⟩ ∈
      ringColon (IsLocalization.coeSubmodule (FractionRing (ℤ × ℤ)) intProdTwoZeroIdeal) := by
    rw [mem_ringColon_iff]; rintro _ hy_mem
    obtain ⟨y, hy, rfl⟩ := (IsLocalization.mem_coeSubmodule _ _).mp hy_mem
    obtain ⟨k, rfl⟩ := mem_intProdTwoZeroIdeal_iff.mp hy
    refine Submodule.mem_one.mpr ⟨(0, 0), ?_⟩
    change algebraMap _ _ (0, 0) =
      IsLocalization.mk' (FractionRing (ℤ × ℤ)) (0, 1) ⟨(1, (n : ℤ)), h1n⟩ *
        algebraMap _ _ (k * 2, 0)
    rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.eq_mk'_iff_mul_eq, ← map_mul]
    congr 1; ext <;> simp
  obtain ⟨⟨_, v₂⟩, huv₂⟩ := Submodule.mem_one.mp (hr _ hx₂)
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.eq_mk'_iff_mul_eq, ← map_mul] at huv₂
  have hr₂ : r₂ = 0 := nat_dvd_zero_of_abs_lt (n := n) (by omega) ⟨v₂, by
    simpa [mul_comm] using
      (congrArg Prod.snd (IsFractionRing.injective (ℤ × ℤ) (FractionRing (ℤ × ℤ)) huv₂)).symm⟩
  exact mem_intProdTwoZeroIdeal_iff.mpr ⟨u₁, Prod.ext hr₁ hr₂⟩

/-- `intProdTwoZeroIdeal` is a quasi-$t$-ideal in the non-domain `ℤ × ℤ`. -/
theorem isQuasiIdeal_intProdTwoZeroIdeal_tRingStarOperation :
    (tRingStarOperation (ℤ × ℤ) (FractionRing (ℤ × ℤ))).IsQuasiIdeal intProdTwoZeroIdeal := by
  rw [tRingStarOperation_def]
  exact ringStar_isQuasiIdeal_of_le (RingStarOperation.finitary_le _)
    isQuasiIdeal_intProdTwoZeroIdeal_vRingStarOperation

private lemma isPrime_span_two_int : (Ideal.span {(2 : ℤ)}).IsPrime := by
  refine ⟨fun h ↦ ?_, fun {a b} hab ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp (h ▸ Submodule.mem_top (x := (1 : ℤ))); omega
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp hab
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha
    · left; exact Ideal.mem_span_singleton'.mpr ⟨a / 2, by omega⟩
    · rcases hb with hb | hb
      · right; exact Ideal.mem_span_singleton'.mpr ⟨b / 2, by omega⟩
      · exfalso
        have h1 : (a - 2 * (a / 2)) * (b - 2 * (b / 2)) = 1 := by
          rw [show a - 2 * (a / 2) = 1 by omega, show b - 2 * (b / 2) = 1 by omega, mul_one]
        have h2 : 2 ∣ (a - 2 * (a / 2)) * (b - 2 * (b / 2)) :=
          ⟨k - a * (b / 2) - b * (a / 2) + 2 * (a / 2) * (b / 2), by linarith⟩
        omega

/-- The minimal primes over `intProdTwoZeroIdeal` are precisely
`{(Ideal.span {(2 : ℤ)}).prod ⊤, (⊤ : Ideal ℤ).prod ⊥}`. -/
theorem minimalPrimes_intProdTwoZeroIdeal_eq :
    intProdTwoZeroIdeal.minimalPrimes =
      {Ideal.prod (Ideal.span {(2 : ℤ)}) ⊤, Ideal.prod ⊤ (⊥ : Ideal ℤ)} := by
  ext P
  simp only [Ideal.minimalPrimes, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hp2 : (Ideal.span {(2 : ℤ)}).IsPrime := isPrime_span_two_int
  have hp₁ : (Ideal.prod (Ideal.span {(2 : ℤ)}) (⊤ : Ideal ℤ)).IsPrime :=
    Ideal.isPrime_ideal_prod_top
  have hp₂ : (Ideal.prod (⊤ : Ideal ℤ) (⊥ : Ideal ℤ)).IsPrime := Ideal.isPrime_ideal_prod_top'
  have h20 : ((2 : ℤ), (0 : ℤ)) ∈ intProdTwoZeroIdeal :=
    mem_intProdTwoZeroIdeal_iff.mpr ⟨1, by simp⟩
  have hle₁ : intProdTwoZeroIdeal ≤ Ideal.prod (Ideal.span {(2 : ℤ)}) ⊤ := by
    rintro x hx; obtain ⟨k, rfl⟩ := mem_intProdTwoZeroIdeal_iff.mp hx
    exact ⟨Ideal.mem_span_singleton'.mpr ⟨k, rfl⟩, Submodule.mem_top⟩
  have hle₂ : intProdTwoZeroIdeal ≤ Ideal.prod ⊤ (⊥ : Ideal ℤ) := by
    rintro x hx; obtain ⟨k, rfl⟩ := mem_intProdTwoZeroIdeal_iff.mp hx
    exact ⟨Submodule.mem_top, Ideal.mem_bot.mpr rfl⟩
  constructor
  · intro hP
    rcases (Ideal.ideal_prod_prime P).mp hP.isPrime with ⟨p, _, rfl⟩ | ⟨q, _, rfl⟩
    · left
      have h2p : Ideal.span {(2 : ℤ)} ≤ p :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hP.le h20).1)
      have hle : Ideal.prod (Ideal.span {(2 : ℤ)}) (⊤ : Ideal ℤ) ≤ Ideal.prod p ⊤ :=
        Ideal.prod_mono h2p le_rfl
      exact le_antisymm (hP.2 ⟨hp₁, hle₁⟩ hle) hle
    · right
      have hle : Ideal.prod (⊤ : Ideal ℤ) ⊥ ≤ Ideal.prod ⊤ q := Ideal.prod_mono le_rfl bot_le
      exact le_antisymm (hP.2 ⟨hp₂, hle₂⟩ hle) hle
  · rintro (rfl | rfl)
    · refine ⟨⟨hp₁, hle₁⟩, fun Q ⟨hQ, hIQ⟩ hQP ↦ ?_⟩
      rcases (Ideal.ideal_prod_prime Q).mp hQ with ⟨p, _, rfl⟩ | ⟨q, _, rfl⟩
      · exact Ideal.prod_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hIQ h20).1)) le_rfl
      · exfalso
        have h1 : ((1 : ℤ), (0 : ℤ)) ∈ Ideal.prod (Ideal.span {(2 : ℤ)}) ⊤ :=
          hQP ⟨Submodule.mem_top, Ideal.zero_mem _⟩
        simp only [Ideal.mem_prod] at h1
        obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp h1.1
        omega
    · refine ⟨⟨hp₂, hle₂⟩, fun Q ⟨hQ, _⟩ hQP ↦ ?_⟩
      rcases (Ideal.ideal_prod_prime Q).mp hQ with ⟨p, _, rfl⟩ | ⟨q, _, rfl⟩
      · exfalso
        have h1 : ((0 : ℤ), (1 : ℤ)) ∈ Ideal.prod (⊤ : Ideal ℤ) ⊥ :=
          hQP ⟨Ideal.zero_mem _, Submodule.mem_top⟩
        simp only [Ideal.mem_prod] at h1
        have h10 : (1 : ℤ) = 0 := Ideal.mem_bot.mp h1.2
        omega
      · exact Ideal.prod_mono le_rfl bot_le

/-- Concrete non-domain finiteness witness on a nonzero proper non-prime quasi-$t$-ideal:
`intProdTwoZeroIdeal.minimalPrimes.Finite`, obtained via
`tRingStarOperation_finite_minimalPrimes_of_isQuasiIdeal`. -/
theorem finite_minimalPrimes_intProdTwoZeroIdeal :
    intProdTwoZeroIdeal.minimalPrimes.Finite := by
  refine tRingStarOperation_finite_minimalPrimes_of_isQuasiIdeal
    (K := FractionRing (ℤ × ℤ)) isQuasiIdeal_intProdTwoZeroIdeal_tRingStarOperation fun P hP ↦ ?_
  have hmem : P ∈ ({Ideal.prod (Ideal.span {(2 : ℤ)}) ⊤, Ideal.prod ⊤ (⊥ : Ideal ℤ)} :
      Set (Ideal (ℤ × ℤ))) := minimalPrimes_intProdTwoZeroIdeal_eq ▸ hP
  rcases hmem with rfl | rfl
  · have hp2 : (Ideal.span {(2 : ℤ)}).IsPrime := isPrime_span_two_int
    let L : Ideal (ℤ × ℤ) := Ideal.span {((2, 0) : ℤ × ℤ), ((0, 1) : ℤ × ℤ)}
    refine ⟨L, ⟨IsLocalization.coeSubmodule _ L,
      (IsLocalization.coeSubmodule_fg _ (IsFractionRing.injective _ _) _).mpr
        ⟨{((2, 0) : ℤ × ℤ), ((0, 1) : ℤ × ℤ)}, by simp [L]⟩, rfl⟩, ?_⟩
    have heq : Ideal.prod (Ideal.span {(2 : ℤ)}) (⊤ : Ideal ℤ) = L := by
      ext ⟨a, b⟩
      simp only [Ideal.mem_prod, Ideal.mem_span_singleton', Submodule.mem_top, and_true, L,
        Ideal.mem_span_pair]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨(k, 0), (0, b), by ext <;> simp [hk]⟩,
        fun ⟨⟨u₁, _⟩, ⟨_, _⟩, h⟩ ↦ ⟨u₁, by simpa [mul_comm] using congrArg Prod.fst h⟩⟩
    rw [← heq]
    exact (Ideal.isPrime_ideal_prod_top (R := ℤ) (S := ℤ)
      (I := Ideal.span {(2 : ℤ)})).radical.symm
  · refine ⟨Ideal.span {((1, 0) : ℤ × ℤ)},
      ⟨IsLocalization.coeSubmodule _ (Ideal.span {((1, 0) : ℤ × ℤ)}),
        (IsLocalization.coeSubmodule_fg _ (IsFractionRing.injective _ _) _).mpr
          ⟨{((1, 0) : ℤ × ℤ)}, by simp⟩, rfl⟩, ?_⟩
    rw [← prod_top_bot_eq_span]
    exact (Ideal.isPrime_ideal_prod_top' (R := ℤ) (S := ℤ) (I := ⊥)).radical.symm

end IntProdIntWitness


/-! ### Eventually constant sequences in `ZMod 2` -/


section EventConstRing

/-- The subring of `ℕ → ZMod 2` consisting of all eventually constant sequences. -/
@[expose] def EventConstZModTwo : Subring (ℕ → ZMod 2) where
  carrier := { a : ℕ → ZMod 2 | ∃ N : ℕ, ∀ n ≥ N, a n = a N }
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  one_mem' := ⟨0, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro a b ⟨N₁, ha⟩ ⟨N₂, hb⟩
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    simp only [Pi.add_apply]
    rw [ha n (le_trans (le_max_left _ _) hn), ha (max N₁ N₂) (le_max_left _ _),
      hb n (le_trans (le_max_right _ _) hn), hb (max N₁ N₂) (le_max_right _ _)]
  neg_mem' := by
    rintro a ⟨N, ha⟩
    exact ⟨N, fun n hn ↦ by simp only [Pi.neg_apply]; rw [ha n hn]⟩
  mul_mem' := by
    rintro a b ⟨N₁, ha⟩ ⟨N₂, hb⟩
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    simp only [Pi.mul_apply]
    rw [ha n (le_trans (le_max_left _ _) hn), ha (max N₁ N₂) (le_max_left _ _),
      hb n (le_trans (le_max_right _ _) hn), hb (max N₁ N₂) (le_max_right _ _)]

/-- Definitional unfolding of `EventConstZModTwo`. -/
theorem eventConstZModTwo_def :
    (EventConstZModTwo : Set (ℕ → ZMod 2)) =
      { a : ℕ → ZMod 2 | ∃ N : ℕ, ∀ n ≥ N, a n = a N } := rfl

/-- Membership characterization for `EventConstZModTwo`: a sequence lies in
`EventConstZModTwo` if and only if it is eventually constant. -/
@[grind =] theorem mem_eventConstZModTwo_iff {a : ℕ → ZMod 2} :
    a ∈ EventConstZModTwo ↔ ∃ N : ℕ, ∀ n ≥ N, a n = a N := Iff.rfl

/-- The `i`-th standard basis sequence in `EventConstZModTwo`, equal to `1` at `i` and `0`
elsewhere. -/
@[expose] def eventConstBasis (i : ℕ) : EventConstZModTwo :=
  ⟨fun n ↦ if n = i then 1 else 0, ⟨i + 1, fun n hn ↦ by simp [show n ≠ i by omega]⟩⟩

/-- Definitional unfolding of `eventConstBasis`. -/
theorem eventConstBasis_def (i : ℕ) :
    (eventConstBasis i : ℕ → ZMod 2) = fun n ↦ if n = i then 1 else 0 := rfl

/-- Evaluation of the `i`-th standard basis element `eventConstBasis i` at index `n`. -/
@[simp, grind =] theorem eventConstBasis_apply (i n : ℕ) :
    (eventConstBasis i : ℕ → ZMod 2) n = if n = i then 1 else 0 := rfl

/-- The eventual limit value of a sequence `a : EventConstZModTwo` in `ZMod 2`. -/
@[expose] noncomputable def eventConstLimit (a : EventConstZModTwo) : ZMod 2 :=
  (a : ℕ → ZMod 2) (Classical.choose ((mem_eventConstZModTwo_iff).mp a.2))

/-- Definitional unfolding of `eventConstLimit`. -/
theorem eventConstLimit_def (a : EventConstZModTwo) :
    eventConstLimit a =
      (a : ℕ → ZMod 2) (Classical.choose ((mem_eventConstZModTwo_iff).mp a.2)) := rfl

/-- Every sequence `a : EventConstZModTwo` eventually equals `eventConstLimit a`. -/
theorem eventConstLimit_spec (a : EventConstZModTwo) :
    ∃ N : ℕ, ∀ n ≥ N, (a : ℕ → ZMod 2) n = eventConstLimit a :=
  ⟨_, Classical.choose_spec ((mem_eventConstZModTwo_iff).mp a.2)⟩

/-- If `a : EventConstZModTwo` is eventually equal to `c : ZMod 2`, then
`eventConstLimit a = c`. -/
theorem eq_eventConstLimit_of_forall_ge {a : EventConstZModTwo} {N : ℕ} {c : ZMod 2}
    (h : ∀ n ≥ N, (a : ℕ → ZMod 2) n = c) : eventConstLimit a = c := by
  obtain ⟨M, hM⟩ := eventConstLimit_spec a
  exact (hM (max N M) (le_max_right N M)).symm.trans (h (max N M) (le_max_left N M))

/-- Characterization of `eventConstLimit a = c` in terms of eventual equality. -/
theorem eventConstLimit_eq_iff {a : EventConstZModTwo} {c : ZMod 2} :
    eventConstLimit a = c ↔ ∃ N : ℕ, ∀ n ≥ N, (a : ℕ → ZMod 2) n = c :=
  ⟨fun h ↦ let ⟨N, hN⟩ := eventConstLimit_spec a; ⟨N, fun n hn ↦ (hN n hn).trans h⟩,
    fun ⟨_, h⟩ ↦ eq_eventConstLimit_of_forall_ge h⟩

/-- The eventual limit of `0 : EventConstZModTwo` is `0`. -/
@[simp, grind =] theorem eventConstLimit_zero : eventConstLimit 0 = 0 :=
  eq_eventConstLimit_of_forall_ge (N := 0) fun _ _ ↦ rfl

/-- The eventual limit of `1 : EventConstZModTwo` is `1`. -/
@[simp, grind =] theorem eventConstLimit_one : eventConstLimit 1 = 1 :=
  eq_eventConstLimit_of_forall_ge (N := 0) fun _ _ ↦ rfl

/-- The eventual limit preserves addition on `EventConstZModTwo`. -/
@[simp, grind =] theorem eventConstLimit_add (a b : EventConstZModTwo) :
    eventConstLimit (a + b) = eventConstLimit a + eventConstLimit b := by
  obtain ⟨N₁, ha⟩ := eventConstLimit_spec a
  obtain ⟨N₂, hb⟩ := eventConstLimit_spec b
  refine eq_eventConstLimit_of_forall_ge (N := max N₁ N₂) fun n hn ↦ ?_
  simp only [Subring.coe_add, Pi.add_apply]
  rw [ha n (le_trans (le_max_left _ _) hn), hb n (le_trans (le_max_right _ _) hn)]

/-- The eventual limit preserves multiplication on `EventConstZModTwo`. -/
@[simp, grind =] theorem eventConstLimit_mul (a b : EventConstZModTwo) :
    eventConstLimit (a * b) = eventConstLimit a * eventConstLimit b := by
  obtain ⟨N₁, ha⟩ := eventConstLimit_spec a
  obtain ⟨N₂, hb⟩ := eventConstLimit_spec b
  refine eq_eventConstLimit_of_forall_ge (N := max N₁ N₂) fun n hn ↦ ?_
  simp only [Subring.coe_mul, Pi.mul_apply]
  rw [ha n (le_trans (le_max_left _ _) hn), hb n (le_trans (le_max_right _ _) hn)]

/-- The eventual limit preserves negation on `EventConstZModTwo`. -/
@[simp, grind =] theorem eventConstLimit_neg (a : EventConstZModTwo) :
    eventConstLimit (-a) = -eventConstLimit a := by
  obtain ⟨N, ha⟩ := eventConstLimit_spec a
  refine eq_eventConstLimit_of_forall_ge (N := N) fun n hn ↦ ?_
  simp only [Subring.coe_neg, Pi.neg_apply]; rw [ha n hn]

/-- The eventual limit of every standard basis element `eventConstBasis i` is `0`. -/
@[simp, grind =] theorem eventConstLimit_eventConstBasis (i : ℕ) :
    eventConstLimit (eventConstBasis i) = 0 :=
  eq_eventConstLimit_of_forall_ge (N := i + 1) fun n hn ↦ by simp [show n ≠ i by omega]

private lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by fin_cases x <;> rfl

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_mul_eq_zero {x y : ZMod 2} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  fin_cases x <;> fin_cases y
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd h (by decide)

/-- Every element of `EventConstZModTwo` is idempotent: `x * x = x`. -/
theorem isBooleanRing_eventConstZModTwo : ∀ x : EventConstZModTwo, x * x = x := fun x ↦ by
  ext n; exact zmod2_mul_self ((x : ℕ → ZMod 2) n)

/-- `EventConstZModTwo` is a Boolean ring. -/
scoped instance instBooleanRingEventConstZModTwo : BooleanRing EventConstZModTwo where
  isIdempotentElem x := isBooleanRing_eventConstZModTwo x

/-- Every prime ideal of `EventConstZModTwo` is maximal (`Ring.KrullDimLE 0`). -/
theorem krullDimLE_zero_eventConstZModTwo : Ring.KrullDimLE 0 EventConstZModTwo := by
  rw [Ring.krullDimLE_zero_iff]
  intro P hP
  refine ⟨hP.ne_top, fun Q hPQ ↦ ?_⟩
  obtain ⟨x, hxQ, hxP⟩ := IsConcreteLE.exists_of_lt hPQ
  have hmul : x * (1 - x) = 0 := by
    rw [mul_sub, mul_one, isBooleanRing_eventConstZModTwo x, sub_self]
  have h1xP : 1 - x ∈ P := (hP.mem_or_mem (hmul ▸ P.zero_mem)).resolve_left hxP
  exact (Ideal.eq_top_iff_one Q).mpr
    (by simpa only [sub_add_cancel] using Q.add_mem (hPQ.le h1xP) hxQ)

/-- Every ideal of `EventConstZModTwo` is radical. -/
theorem isRadical_of_eventConstZModTwo (I : Ideal EventConstZModTwo) : I.IsRadical := by
  rw [Ideal.isRadical_iff_pow_one_lt 2 (by omega)]
  intro x hx
  rwa [sq, isBooleanRing_eventConstZModTwo x] at hx

end EventConstRing

section MinimalPrimesClassification

/-- The coordinate prime ideal `P_i = { a ∈ EventConstZModTwo | a i = 0 }`. -/
@[expose] def eventConstCoordPrime (i : ℕ) : Ideal EventConstZModTwo where
  carrier := { a : EventConstZModTwo | (a : ℕ → ZMod 2) i = 0 }
  zero_mem' := rfl
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add, Pi.add_apply] at *; simp [ha, hb]
  smul_mem' c a ha := by
    change (c : ℕ → ZMod 2) i * (a : ℕ → ZMod 2) i = 0; rw [ha, mul_zero]

/-- Definitional unfolding of `eventConstCoordPrime`. -/
theorem eventConstCoordPrime_def (i : ℕ) :
    (eventConstCoordPrime i : Set EventConstZModTwo) =
      { a : EventConstZModTwo | (a : ℕ → ZMod 2) i = 0 } := rfl

/-- Membership characterization for `eventConstCoordPrime`. -/
@[simp, grind =] theorem mem_eventConstCoordPrime_iff {i : ℕ} {a : EventConstZModTwo} :
    a ∈ eventConstCoordPrime i ↔ (a : ℕ → ZMod 2) i = 0 := Iff.rfl

/-- The limit prime ideal `P_∞ = { a ∈ EventConstZModTwo | ∃ N, ∀ n ≥ N, a n = 0 }`. -/
@[expose] def eventConstLimitPrime : Ideal EventConstZModTwo where
  carrier := { a : EventConstZModTwo | ∃ N : ℕ, ∀ n ≥ N, (a : ℕ → ZMod 2) n = 0 }
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro a b ⟨N₁, ha⟩ ⟨N₂, hb⟩
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    simp only [Subring.coe_add, Pi.add_apply]
    rw [ha n (le_trans (le_max_left _ _) hn), hb n (le_trans (le_max_right _ _) hn), add_zero]
  smul_mem' := by
    rintro c a ⟨N, ha⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    change (c : ℕ → ZMod 2) n * (a : ℕ → ZMod 2) n = 0; rw [ha n hn, mul_zero]

/-- Definitional unfolding of `eventConstLimitPrime`. -/
theorem eventConstLimitPrime_def :
    (eventConstLimitPrime : Set EventConstZModTwo) =
      { a : EventConstZModTwo | ∃ N : ℕ, ∀ n ≥ N, (a : ℕ → ZMod 2) n = 0 } := rfl

/-- Membership characterization for `eventConstLimitPrime`. -/
@[grind =] theorem mem_eventConstLimitPrime_iff {a : EventConstZModTwo} :
    a ∈ eventConstLimitPrime ↔ ∃ N : ℕ, ∀ n ≥ N, (a : ℕ → ZMod 2) n = 0 := Iff.rfl

/-- Membership in `eventConstLimitPrime` is equivalent to `eventConstLimit a = 0`. -/
theorem mem_eventConstLimitPrime_iff_eventConstLimit_eq_zero {a : EventConstZModTwo} :
    a ∈ eventConstLimitPrime ↔ eventConstLimit a = 0 :=
  eventConstLimit_eq_iff.symm

/-- Every coordinate ideal `eventConstCoordPrime i` is prime. -/
theorem isPrime_eventConstCoordPrime (i : ℕ) : (eventConstCoordPrime i).IsPrime where
  ne_top' := fun h ↦ by
    have h0 : (1 : ZMod 2) = 0 :=
      mem_eventConstCoordPrime_iff.mp (h ▸ (Submodule.mem_top : (1 : EventConstZModTwo) ∈ ⊤))
    exact absurd h0 (by decide)
  mem_or_mem' {a b} hab := zmod2_mul_eq_zero (mem_eventConstCoordPrime_iff.mp hab)

/-- Every coordinate ideal `eventConstCoordPrime i` is a minimal prime of
`EventConstZModTwo`. -/
theorem mem_minimalPrimes_eventConstCoordPrime (i : ℕ) :
    eventConstCoordPrime i ∈ minimalPrimes EventConstZModTwo := by
  have hkd : Ring.KrullDimLE 0 EventConstZModTwo := krullDimLE_zero_eventConstZModTwo
  have hp : (eventConstCoordPrime i).IsPrime := isPrime_eventConstCoordPrime i
  exact Ideal.mem_minimalPrimes_of_krullDimLE_zero (eventConstCoordPrime i)

/-- The limit ideal `eventConstLimitPrime` is prime. -/
theorem isPrime_eventConstLimitPrime : eventConstLimitPrime.IsPrime where
  ne_top' := fun h ↦ by
    obtain ⟨N, hN⟩ :=
      mem_eventConstLimitPrime_iff.mp (h ▸ (Submodule.mem_top : (1 : EventConstZModTwo) ∈ ⊤))
    have h0 : (1 : ZMod 2) = 0 := hN N le_rfl
    exact absurd h0 (by decide)
  mem_or_mem' {a b} hab := by
    simp only [mem_eventConstLimitPrime_iff_eventConstLimit_eq_zero, eventConstLimit_mul] at hab ⊢
    exact zmod2_mul_eq_zero hab

/-- The limit ideal `eventConstLimitPrime` is a minimal prime of `EventConstZModTwo`. -/
theorem mem_minimalPrimes_eventConstLimitPrime :
    eventConstLimitPrime ∈ minimalPrimes EventConstZModTwo := by
  have hkd : Ring.KrullDimLE 0 EventConstZModTwo := krullDimLE_zero_eventConstZModTwo
  have hp : eventConstLimitPrime.IsPrime := isPrime_eventConstLimitPrime
  exact Ideal.mem_minimalPrimes_of_krullDimLE_zero eventConstLimitPrime

private lemma eq_finset_sum_basis_of_forall_ge_zero {b : EventConstZModTwo} {N : ℕ}
    (hb : ∀ n ≥ N, (b : ℕ → ZMod 2) n = 0) :
    b = ∑ i ∈ Finset.range N, (if (b : ℕ → ZMod 2) i = 1 then eventConstBasis i else 0) := by
  classical
  ext n
  have hsum : ((∑ i ∈ Finset.range N,
      if (b : ℕ → ZMod 2) i = 1 then eventConstBasis i else 0 : EventConstZModTwo) :
      ℕ → ZMod 2) n =
      ∑ i ∈ Finset.range N,
        ((if (b : ℕ → ZMod 2) i = 1 then eventConstBasis i else 0 : EventConstZModTwo) :
          ℕ → ZMod 2) n := by
    change EventConstZModTwo.subtype
      (∑ i ∈ Finset.range N, if (b : ℕ → ZMod 2) i = 1 then eventConstBasis i else 0) n = _
    rw [map_sum, Finset.sum_apply]; rfl
  rw [hsum]
  by_cases hn : n < N
  · rw [Finset.sum_eq_single n]
    · rcases zmod2_eq_zero_or_one ((b : ℕ → ZMod 2) n) with h0 | h1
      · simp [h0, show (0 : ZMod 2) ≠ 1 by decide]
      · simp [h1]
    · intro i _ hni; split_ifs <;> simp [Ne.symm hni]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr hn) hmem
  · rw [hb n (Nat.le_of_not_lt hn), Finset.sum_eq_zero]
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    split_ifs <;> simp [show n ≠ i by omega]

/-- **Remark 2.12(2)** (`main.tex:505–514`): Complete classification of minimal prime ideals of
`EventConstZModTwo`: every minimal prime (in fact every prime ideal) is either a coordinate prime
`eventConstCoordPrime i` or the limit prime `eventConstLimitPrime`. -/
theorem minimalPrimes_eventConstZModTwo_eq :
    minimalPrimes EventConstZModTwo = Set.range eventConstCoordPrime ∪ {eventConstLimitPrime} := by
  ext P
  refine ⟨fun hP ↦ ?_, ?_⟩
  · have hPprime : P.IsPrime := hP.isPrime
    by_cases hex : ∃ i : ℕ, eventConstBasis i ∉ P
    · obtain ⟨i, hi⟩ := hex
      left
      refine ⟨i, le_antisymm ?_ ?_⟩
      · intro a ha
        have hmul0 : a * eventConstBasis i = 0 := by
          ext n
          simp only [Subring.coe_mul, Pi.mul_apply, eventConstBasis_apply, ZeroMemClass.coe_zero,
            Pi.zero_apply]
          by_cases hni : n = i
          · subst hni; simp [mem_eventConstCoordPrime_iff.mp ha]
          · simp [hni]
        exact (hPprime.mem_or_mem (hmul0 ▸ P.zero_mem)).resolve_right hi
      · intro a ha
        rw [mem_eventConstCoordPrime_iff]
        by_contra hai0
        have hai1 := (zmod2_eq_zero_or_one ((a : ℕ → ZMod 2) i)).resolve_left hai0
        have hmul_eq : a * eventConstBasis i = eventConstBasis i := by
          ext n
          simp only [Subring.coe_mul, Pi.mul_apply, eventConstBasis_apply]
          by_cases hni : n = i
          · subst hni; simp [hai1]
          · simp [hni]
        exact hi (hmul_eq ▸ P.mul_mem_right (eventConstBasis i) ha)
    · push Not at hex
      right
      refine le_antisymm ?_ ?_
      · intro a ha
        rw [mem_eventConstLimitPrime_iff_eventConstLimit_eq_zero]
        by_contra hlim0
        have hlim1 := (zmod2_eq_zero_or_one (eventConstLimit a)).resolve_left hlim0
        obtain ⟨N, hN⟩ := eventConstLimit_spec a
        have h1a : 1 - a ∈ P := by
          have hzero : ∀ n ≥ N, ((1 - a : EventConstZModTwo) : ℕ → ZMod 2) n = 0 := fun n hn ↦ by
            simp only [AddSubgroupClass.coe_sub, OneMemClass.coe_one, Pi.sub_apply, Pi.one_apply]
            rw [hN n hn, hlim1, sub_self]
          rw [eq_finset_sum_basis_of_forall_ge_zero hzero]
          refine P.sum_mem fun i _ ↦ ?_
          split_ifs
          · exact hex i
          · exact P.zero_mem
        exact hPprime.ne_top ((Ideal.eq_top_iff_one P).mpr
          (by simpa only [sub_add_cancel] using P.add_mem h1a ha))
      · intro b hb
        obtain ⟨N, hN⟩ := mem_eventConstLimitPrime_iff.mp hb
        rw [eq_finset_sum_basis_of_forall_ge_zero hN]
        refine P.sum_mem fun i _ ↦ ?_
        split_ifs
        · exact hex i
        · exact P.zero_mem
  · rintro (⟨i, rfl⟩ | rfl)
    · exact mem_minimalPrimes_eventConstCoordPrime i
    · exact mem_minimalPrimes_eventConstLimitPrime

/-- Distinct indices `i ≠ j` yield distinct coordinate primes `eventConstCoordPrime i ≠
eventConstCoordPrime j`. -/
theorem eventConstCoordPrime_injective : Function.Injective eventConstCoordPrime := by
  intro i j hij
  by_contra hne
  have hmem : eventConstBasis j ∈ eventConstCoordPrime i := by
    rw [mem_eventConstCoordPrime_iff, eventConstBasis_apply]; simp [hne]
  rw [hij, mem_eventConstCoordPrime_iff, eventConstBasis_apply] at hmem
  simp only [↓reduceIte] at hmem
  exact absurd hmem (by decide)

/-- The limit prime `eventConstLimitPrime` is distinct from every coordinate prime
`eventConstCoordPrime i`. -/
theorem eventConstLimitPrime_ne_eventConstCoordPrime (i : ℕ) :
    eventConstLimitPrime ≠ eventConstCoordPrime i := by
  intro h
  have hmem : eventConstBasis i ∈ eventConstLimitPrime :=
    mem_eventConstLimitPrime_iff.mpr ⟨i + 1, fun n hn ↦ by
      rw [eventConstBasis_apply]; simp [show n ≠ i by omega]⟩
  rw [h, mem_eventConstCoordPrime_iff, eventConstBasis_apply] at hmem
  simp only [↓reduceIte] at hmem
  exact absurd hmem (by decide)

/-- **Remark 2.12(2)** (`main.tex:505–514`): `EventConstZModTwo` has infinitely many minimal prime
ideals. -/
theorem infinite_minimalPrimes_eventConstZModTwo :
    (minimalPrimes EventConstZModTwo).Infinite := by
  rw [minimalPrimes_eventConstZModTwo_eq]
  exact (Set.infinite_range_of_injective eventConstCoordPrime_injective).mono Set.subset_union_left

/-- Explicit principal generator for `eventConstCoordPrime i`:
`eventConstCoordPrime i = Ideal.span {1 - eventConstBasis i}`. -/
theorem eventConstCoordPrime_eq_span (i : ℕ) :
    eventConstCoordPrime i = Ideal.span {1 - eventConstBasis i} := by
  refine le_antisymm ?_
    (by rw [Ideal.span_singleton_le_iff_mem, mem_eventConstCoordPrime_iff]; simp)
  intro a ha
  rw [Ideal.mem_span_singleton']
  refine ⟨a, ?_⟩
  ext n
  simp only [Subring.coe_mul, AddSubgroupClass.coe_sub, OneMemClass.coe_one, Pi.mul_apply,
    Pi.sub_apply, Pi.one_apply, eventConstBasis_apply]
  by_cases hni : n = i
  · subst hni; simp [mem_eventConstCoordPrime_iff.mp ha]
  · simp [hni]

/-- **Remark 2.12(2)** (`main.tex:505–514`): Every coordinate minimal prime
`eventConstCoordPrime i` is principal. -/
theorem isPrincipal_eventConstCoordPrime (i : ℕ) : (eventConstCoordPrime i).IsPrincipal := by
  rw [eventConstCoordPrime_eq_span i]
  infer_instance

/-- **Remark 2.12(2)** (`main.tex:505–514`): The limit minimal prime `eventConstLimitPrime` is
not finitely generated. -/
theorem not_fg_eventConstLimitPrime : ¬ eventConstLimitPrime.FG := by
  rintro ⟨S, hS⟩
  have hmem : ∀ s : S, ∃ N : ℕ, ∀ n ≥ N, ((s : EventConstZModTwo) : ℕ → ZMod 2) n = 0 :=
    fun s ↦ mem_eventConstLimitPrime_iff.mp (hS ▸ Ideal.subset_span s.2)
  choose N hN using hmem
  let M : ℕ := S.attach.sup N
  have hspan_le : eventConstLimitPrime ≤
      { carrier := { a : EventConstZModTwo | ∀ n ≥ M, (a : ℕ → ZMod 2) n = 0 }
        zero_mem' := fun _ _ ↦ rfl
        add_mem' := fun ha hb n hn ↦ by
          simp only [Subring.coe_add, Pi.add_apply]; rw [ha n hn, hb n hn, add_zero]
        smul_mem' := fun c a ha n hn ↦ by
          change (c : ℕ → ZMod 2) n * (a : ℕ → ZMod 2) n = 0; rw [ha n hn, mul_zero] :
        Ideal EventConstZModTwo } := by
    rw [← hS, Ideal.span_le]
    intro s hs n hn
    exact hN ⟨s, hs⟩ n ((Finset.le_sup (Finset.mem_attach S ⟨s, hs⟩)).trans hn)
  have hbM : eventConstBasis M ∈ eventConstLimitPrime :=
    mem_eventConstLimitPrime_iff.mpr ⟨M + 1, fun n hn ↦ by
      rw [eventConstBasis_apply]; simp [show n ≠ M by omega]⟩
  have hzero := hspan_le hbM M le_rfl
  rw [eventConstBasis_apply] at hzero
  simp only [↓reduceIte] at hzero
  exact absurd hzero (by decide)

/-- The limit minimal prime `eventConstLimitPrime` is not the radical of any finitely
generated ideal of `EventConstZModTwo`. -/
theorem not_exists_fg_radical_eq_eventConstLimitPrime :
    ¬ ∃ J : Ideal EventConstZModTwo, J.FG ∧ eventConstLimitPrime = J.radical := by
  rintro ⟨J, hJfg, hJrad⟩
  rw [(isRadical_of_eventConstZModTwo J).radical] at hJrad
  exact not_fg_eventConstLimitPrime (hJrad ▸ hJfg)

/-- **Remark 2.12(2)** (`main.tex:505–514`): Among the infinitely many minimal primes of
`EventConstZModTwo`, `eventConstLimitPrime` is the unique one that is not the radical of a
finitely generated ideal. -/
theorem not_exists_fg_radical_eq_iff_eq_eventConstLimitPrime
    {P : Ideal EventConstZModTwo} (hP : P ∈ minimalPrimes EventConstZModTwo) :
    (¬ ∃ J : Ideal EventConstZModTwo, J.FG ∧ P = J.radical) ↔ P = eventConstLimitPrime := by
  refine ⟨fun hnot ↦ ?_, fun hPe ↦ hPe ▸ not_exists_fg_radical_eq_eventConstLimitPrime⟩
  rw [minimalPrimes_eventConstZModTwo_eq] at hP
  rcases hP with ⟨i, rfl⟩ | rfl
  · exfalso
    refine hnot ⟨eventConstCoordPrime i, ⟨{1 - eventConstBasis i}, ?_⟩, ?_⟩
    · rw [Finset.coe_singleton, eventConstCoordPrime_eq_span i]
    · exact (isPrime_eventConstCoordPrime i).radical.symm
  · rfl

end MinimalPrimesClassification


end Papers.arxiv_0809_1307
