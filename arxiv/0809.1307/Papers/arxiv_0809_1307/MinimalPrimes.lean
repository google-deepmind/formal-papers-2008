module

public import PaperLib.RingTheory.Ideal.SemistarOperation.Basic

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Tactic.Positivity
import TauCeti.RingTheory.HahnSeries.Valuation

/-!
# Minimal Prime Ideals and Semistar Operations (`arXiv:0809.1307v2`)

Formalization of Sections 1 and 2 of Parviz Sahandi, *Minimal prime ideals and semistar operations*
(`arXiv:0809.1307v2`, submitted `2008-09-08`, revised `2008-12-08`,
`https://arxiv.org/abs/0809.1307`, public domain
`https://creativecommons.org/publicdomain/`), built on `Mathlib`, `TauCeti`, and
`PaperLib.RingTheory.Ideal.SemistarOperation.Basic`.

## Main declarations

All declarations live in `namespace Papers.arxiv_0809_1307`:

- **Section 1**:
  - `starMin`, `starMin_def`, `mem_starMin_iff`, `starMin_bot`,
    `starMin_subset_minimalPrimes_idealClosure`, `starMin_eq_minimalPrimes_of_isQuasiIdeal`
- **Section 2 — Radical quasi-$\star$-ideals & overring ideals (Lemma 2.1 & Remark 2.2)**:
  - `isQuasiIdeal_radical`
  - `idealInOneSubalgebra`, `idealInOneSubalgebra_def`, `mem_idealInOneSubalgebra_iff`,
    `comap_idealInOneSubalgebra`, `comap_radical_idealInOneSubalgebra_eq`,
    `comap_radical_idealInOneSubalgebra`
- **Section 2 — Main theorem and corollaries (Theorem 2.3 & Corollaries 2.4–2.6)**:
  - `finite_minimalPrimes_of_forall_eq_radical`
  - `finite_minimalPrimes_of_forall_eq_radical_fg`
  - `tSemistarOperation_finite_minimalPrimes_of_isQuasiIdeal`
  - `finite_minimalPrimes_of_isNoetherianRing_subalgebra`
- **Section 2 — Stable operations & $\star$-Noetherian domains (Lemma 2.7 & Corollaries 2.8–2.9)**:
  - `starMin_eq_minimalPrimes_idealClosure_of_isStable`
  - `comap_radical_idealInOneSubalgebra_eq_sInf_starMin`
  - `finite_starMin_of_isStable`
  - `IsSemistarNoetherian`, `isSemistarNoetherian_def`, `isSemistarNoetherian_iff`,
    `IsSemistarNoetherian.isSemistarFinite`, `IsSemistarNoetherian.finite_starMin`
- **Joint intended-domain non-vacuity witnesses**:
  - `exists_nonNoetherian_theorem_gh_witness`,
    `exists_nonNoetherian_subalgebra_minimalPrimes_witness`
- **Comparison with `PaperLib`'s `SemistarOperation.semistarMinimalPrimes`** (poset-minimal
  quasi-$\star$-primes containing `I`, distinct from Sahandi's `starMin`):
  - `semistarMinimalPrimes_subset_minimalPrimes_idealClosure`,
    `semistarMinimalPrimes_eq_minimalPrimes_idealClosure_of_isStable`,
    `comap_radical_idealInOneSubalgebra_eq_sInf_semistarMinimalPrimes`,
    `comap_radical_idealInOneSubalgebra_eq_sInf_semistarMinimalPrimes_of_isFinitary`,
    `finite_semistarMinimalPrimes_of_isStable`, `finite_semistarMinimalPrimes_of_isFinitary`,
    `IsSemistarNoetherian.finite_semistarMinimalPrimes`,
    `exists_not_semistarMinimalPrimes_subset_minimalPrimes_idealClosure`

## Source correspondence

- **Section 1**: `starMin`, `starMin_bot`, `starMin_subset_minimalPrimes_idealClosure`,
  `starMin_eq_minimalPrimes_of_isQuasiIdeal`.
- **Lemma 2.1**: `isQuasiIdeal_radical`.
- **Remark 2.2**: `idealInOneSubalgebra`, `comap_radical_idealInOneSubalgebra`.
- **Theorem 2.3**: `finite_minimalPrimes_of_forall_eq_radical`.
- **Corollary 2.4**: `finite_minimalPrimes_of_forall_eq_radical_fg`.
- **Corollary 2.5**: `tSemistarOperation_finite_minimalPrimes_of_isQuasiIdeal`.
- **Corollary 2.6**: `finite_minimalPrimes_of_isNoetherianRing_subalgebra`.
- **Lemma 2.7**: `starMin_eq_minimalPrimes_idealClosure_of_isStable`,
  `comap_radical_idealInOneSubalgebra_eq_sInf_starMin`.
- **Corollary 2.8**: `finite_starMin_of_isStable`.
- **Corollary 2.9**: `IsSemistarNoetherian`, `IsSemistarNoetherian.isSemistarFinite`,
  `IsSemistarNoetherian.finite_starMin`.

## Formalization notes

- **Lemma 2.7 & Corollaries 2.8–2.9**: The paper states Lemma 2.7 and Corollary 2.8 with
  `IsStable`, `I ≠ (0)`, and `I⋆ ∩ R ≠ R`, and Corollary 2.9 with `IsStable` (and prints `D`
  for `R` at line 389). Lemma 2.7 genuinely requires `s.IsStable` and `s.IsFinitary`; Lemma 2.7
  and Corollary 2.8 hold without the nondegeneracy restrictions `I ≠ ⊥` and `s.idealClosure I ≠ ⊤`,
  and Corollary 2.9 holds even without `s.IsStable` or `s.IsFinitary`.
- **Comparison with `SemistarOperation.semistarMinimalPrimes`**: Sahandi's $\star$-$\mathrm{Min}(I)$
  is `starMin s I = { P ∈ I.minimalPrimes | s.IsQuasiIdeal P }` (`main.tex:195–196, 343–344`),
  for which `starMin_subset_minimalPrimes_idealClosure` holds unconditionally. For `PaperLib`'s
  poset-minimal definition `s.semistarMinimalPrimes I`, the corresponding inclusion fails without
  `s.IsFinitary` (`exists_not_semistarMinimalPrimes_subset_minimalPrimes_idealClosure`), while
  equality with `(s.idealClosure I).minimalPrimes` holds for every finitary `s` without stability.
-/

public section

open scoped nonZeroDivisors Pointwise

namespace Papers.arxiv_0809_1307

open PaperLib.RingTheory

section Section1AndLemma21AndRemark22

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Section 1** (`main.tex:195–196, 343–344`): Sahandi's $\star$-$\mathrm{Min}(I)$, the set of
quasi-$\star$-prime ideals minimal over `I`. This differs in general from
`SemistarOperation.semistarMinimalPrimes s I` (minimal elements of the poset of quasi-$\star$-primes
containing `I`). -/
def starMin (s : SemistarOperation R K) (I : Ideal R) : Set (Ideal R) :=
  { P ∈ I.minimalPrimes | s.IsQuasiIdeal P }

/-- Definitional unfolding of `starMin`. -/
theorem starMin_def (s : SemistarOperation R K) (I : Ideal R) :
    starMin s I = { P ∈ I.minimalPrimes | s.IsQuasiIdeal P } := by rfl

@[simp, grind =] theorem mem_starMin_iff {s : SemistarOperation R K} {I P : Ideal R} :
    P ∈ starMin s I ↔ P ∈ I.minimalPrimes ∧ s.IsQuasiIdeal P := by rfl

/-- **Section 1** (`main.tex:197–198`): For the identity semistar operation `⊥ = d`,
`starMin ⊥ I = I.minimalPrimes`. -/
theorem starMin_bot (I : Ideal R) : starMin (⊥ : SemistarOperation R K) I = I.minimalPrimes := by
  ext P
  refine ⟨fun hP ↦ hP.1, fun hP ↦ ⟨hP, SemistarOperation.isQuasiIdeal_iff_le.mpr fun x hx ↦ ?_⟩⟩
  rw [SemistarOperation.mem_idealClosure_iff, SemistarOperation.bot_apply] at hx
  obtain ⟨y, hyP, hyx⟩ := Submodule.mem_map.mp hx
  exact IsFractionRing.injective R K hyx ▸ hyP

/-- **Section 1** (`main.tex:198–199`): Unconditionally (without assuming `s.IsFinitary`), every
quasi-$\star$-prime minimal over `I` is a minimal prime over `s.idealClosure I`. -/
theorem starMin_subset_minimalPrimes_idealClosure (s : SemistarOperation R K) (I : Ideal R) :
    starMin s I ⊆ (s.idealClosure I).minimalPrimes := by
  rintro P ⟨hPmin, hPq⟩
  refine ⟨⟨hPmin.isPrime,
    (s.idealClosure_mono hPmin.le).trans_eq (SemistarOperation.isQuasiIdeal_iff.mp hPq)⟩,
    fun Q ⟨hQp, hIcQ⟩ hQP ↦ hPmin.2 ⟨hQp, (s.le_idealClosure I).trans hIcQ⟩ hQP⟩

/-- **Section 1** (`main.tex:199–202`): For a finitary semistar operation `s` and a
quasi-$\star$-ideal `I`, `starMin s I = I.minimalPrimes`. -/
theorem starMin_eq_minimalPrimes_of_isQuasiIdeal {s : SemistarOperation R K} (hs : s.IsFinitary)
    {I : Ideal R} (hI : s.IsQuasiIdeal I) :
    starMin s I = I.minimalPrimes := by
  ext P
  exact ⟨fun hP ↦ hP.1, fun hP ↦ ⟨hP, SemistarOperation.IsQuasiIdeal.of_mem_minimalPrimes hs hI hP⟩⟩

/-- Comparison lemma for `PaperLib`'s `s.semistarMinimalPrimes`: when `s` is finitary,
`s.semistarMinimalPrimes I ⊆ (s.idealClosure I).minimalPrimes`. -/
theorem semistarMinimalPrimes_subset_minimalPrimes_idealClosure
    {s : SemistarOperation R K} (hs : s.IsFinitary) (I : Ideal R) :
    s.semistarMinimalPrimes I ⊆ (s.idealClosure I).minimalPrimes :=
  (SemistarOperation.semistarMinimalPrimes_eq_minimalPrimes_idealClosure_of_isFinitary hs I).subset

/-- **Lemma 2.1** (`main.tex:213–216`): For a finitary semistar operation `s`, the
radical of every quasi-$\star$-ideal `I` is again a quasi-$\star$-ideal. -/
theorem isQuasiIdeal_radical {s : SemistarOperation R K} (hs : s.IsFinitary) {I : Ideal R}
    (hI : s.IsQuasiIdeal I) : s.IsQuasiIdeal I.radical := by
  refine SemistarOperation.isQuasiIdeal_iff_le.mpr fun x hx ↦ ?_
  rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
  intro P hP
  have hrad_le : I.radical ≤ P := by
    simpa only [hP.isPrime.isRadical.radical] using Ideal.radical_mono hP.le
  have hP_q : s.IsQuasiIdeal P := SemistarOperation.IsQuasiIdeal.of_mem_minimalPrimes hs hI hP
  rw [← SemistarOperation.isQuasiIdeal_iff.mp hP_q]
  exact s.idealClosure_mono hrad_le hx

/-- **Remark 2.2** (`main.tex:226–234`): For an ideal `I : Ideal R`, the extension $I^\star$
viewed as an ideal of the overring `s.oneSubalgebra` ($R^\star$). -/
@[expose] def idealInOneSubalgebra (s : SemistarOperation R K) (I : Ideal R) :
    Ideal s.oneSubalgebra where
  carrier := { a : s.oneSubalgebra | (a : K) ∈ s (Submodule.map (Algebra.linearMap R K) I) }
  add_mem' ha hb := (s (Submodule.map (Algebra.linearMap R K) I)).add_mem ha hb
  zero_mem' := (s (Submodule.map (Algebra.linearMap R K) I)).zero_mem
  smul_mem' a _ hx := s.map_ideal_isIdeal_oneSubalgebra I a.2 hx

/-- Definitional unfolding of `idealInOneSubalgebra`. -/
theorem idealInOneSubalgebra_def (s : SemistarOperation R K) (I : Ideal R) :
    (idealInOneSubalgebra s I : Set s.oneSubalgebra) =
      { a : s.oneSubalgebra | (a : K) ∈ s (Submodule.map (Algebra.linearMap R K) I) } := by
  rfl

@[simp, grind =] theorem mem_idealInOneSubalgebra_iff {s : SemistarOperation R K} {I : Ideal R}
    {a : s.oneSubalgebra} :
    a ∈ idealInOneSubalgebra s I ↔ (a : K) ∈ s (Submodule.map (Algebra.linearMap R K) I) :=
  Iff.rfl

@[simp, grind =] theorem comap_idealInOneSubalgebra (s : SemistarOperation R K) (I : Ideal R) :
    (idealInOneSubalgebra s I).comap (algebraMap R s.oneSubalgebra) = s.idealClosure I := by
  ext r
  rw [Ideal.mem_comap, mem_idealInOneSubalgebra_iff, SemistarOperation.mem_idealClosure_iff]
  rfl

/-- Contraction of the radical of `idealInOneSubalgebra s I` along `R →+* s.oneSubalgebra` equals
the radical of `s.idealClosure I`. -/
theorem comap_radical_idealInOneSubalgebra_eq (s : SemistarOperation R K) (I : Ideal R) :
    (idealInOneSubalgebra s I).radical.comap (algebraMap R s.oneSubalgebra) =
      (s.idealClosure I).radical := by
  rw [Ideal.comap_radical, comap_idealInOneSubalgebra]

/-- **Remark 2.2** (`main.tex:226–234`): When `I` is a quasi-$\star$-ideal, contracting
$\sqrt{I^\star}$ to `R` recovers $\sqrt{I}$. -/
theorem comap_radical_idealInOneSubalgebra {s : SemistarOperation R K} {I : Ideal R}
    (hI : s.IsQuasiIdeal I) :
    (idealInOneSubalgebra s I).radical.comap (algebraMap R s.oneSubalgebra) = I.radical := by
  rw [comap_radical_idealInOneSubalgebra_eq, SemistarOperation.isQuasiIdeal_iff.mp hI]

end Section1AndLemma21AndRemark22

section MainTheorem

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

omit [IsDomain R] in
private lemma list_prod_le_iff_of_isPrime {l : List (Ideal R)} {P : Ideal R} (hP : P.IsPrime) :
    l.prod ≤ P ↔ ∃ Q ∈ l, Q ≤ P := by
  induction l with
  | nil =>
    simp only [List.prod_nil, Ideal.one_eq_top, List.not_mem_nil, false_and, exists_false,
      iff_false]
    exact fun htop ↦ hP.ne_top (top_le_iff.mp htop)
  | cons A l ih =>
    rw [List.prod_cons, hP.mul_le, ih]
    simp only [List.mem_cons, exists_eq_or_imp]

omit [IsDomain R] in
private lemma list_prod_le_radical_of_forall_eq {α : Type*} (l : List α) (g L : α → Ideal R)
    (hL : ∀ a ∈ l, g a = (L a).radical) :
    (l.map g).prod ≤ (l.map L).prod.radical := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [Ideal.radical_mul]
    have ha : g a = (L a).radical := hL a (by simp)
    have hl : (l.map g).prod ≤ (l.map L).prod.radical := ih fun b hb ↦ hL b (by simp [hb])
    exact le_inf (Ideal.mul_le_left.trans_eq ha) (Ideal.mul_le_right.trans hl)

private lemma map_list_prod_apply_eq {α : Type*} (s : SemistarOperation R K) (l : List α)
    (f g : α → Ideal R)
    (hfg : ∀ a ∈ l,
      s (Submodule.map (Algebra.linearMap R K) (f a)) =
        s (Submodule.map (Algebra.linearMap R K) (g a))) :
    s (Submodule.map (Algebra.linearMap R K) (l.map f).prod) =
      s (Submodule.map (Algebra.linearMap R K) (l.map g).prod) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    have hm1 : Submodule.map (Algebra.linearMap R K) (f a * (l.map f).prod) =
        Submodule.map (Algebra.linearMap R K) (f a) *
          Submodule.map (Algebra.linearMap R K) (l.map f).prod :=
      Submodule.map_mul (f a) (l.map f).prod (Algebra.ofId R K)
    have hm2 : Submodule.map (Algebra.linearMap R K) (g a * (l.map g).prod) =
        Submodule.map (Algebra.linearMap R K) (g a) *
          Submodule.map (Algebra.linearMap R K) (l.map g).prod :=
      Submodule.map_mul (g a) (l.map g).prod (Algebra.ofId R K)
    rw [hm1, hm2, ← s.map_mul, hfg a (by simp), ih fun b hb ↦ hfg b (by simp [hb]), s.map_mul]

omit [IsDomain R] in
private lemma list_prod_fg {l : List (Ideal R)} (hl : ∀ I ∈ l, I.FG) : l.prod.FG := by
  induction l with
  | nil => rw [List.prod_nil, Ideal.one_eq_top]; exact ⟨{1}, by simp⟩
  | cons A l ih =>
    rw [List.prod_cons]
    exact Ideal.FG.mul (hl A (by simp)) (ih fun I hI ↦ hl I (by simp [hI]))

omit [IsDomain R] in
private lemma isRadical_sSup_of_isChain {c : Set (Ideal R)} (hc : c.Nonempty)
    (hch : IsChain (· ≤ ·) c) (hrad : ∀ J ∈ c, J.IsRadical) : (sSup c).IsRadical := by
  intro x ⟨n, hxn⟩
  have : Nonempty c := hc.to_subtype
  have hmem : x ^ n ∈ ⨆ J : c, J.1 := by simpa only [← sSup_eq_iSup'] using hxn
  obtain ⟨⟨J, hJc⟩, hxJ⟩ := (Submodule.mem_iSup_of_directed (fun J : c ↦ J.1)
    hch.directedOn.directed_val).mp hmem
  exact le_sSup hJc (hrad J hJc ⟨n, hxJ⟩)

private lemma exists_mem_chain_map_le {s : SemistarOperation R K} (hs : s.IsFinitary)
    {c : Set (Ideal R)} (hc : c.Nonempty) (hch : IsChain (· ≤ ·) c)
    {F : Ideal R} (hFFG : F.FG)
    (hFs : Submodule.map (Algebra.linearMap R K) F ≤
      s (Submodule.map (Algebra.linearMap R K) (sSup c))) :
    ∃ K₀ ∈ c, Submodule.map (Algebra.linearMap R K) F ≤
      s (Submodule.map (Algebra.linearMap R K) K₀) := by
  classical
  have : Nonempty c := hc.to_subtype
  have hmap_sup : Submodule.map (Algebra.linearMap R K) (sSup c) =
      ⨆ J : c, Submodule.map (Algebra.linearMap R K) J.1 := by
    rw [sSup_eq_iSup', Submodule.map_iSup]
  have hdir_map : Directed (· ≤ ·) (fun J : c ↦ Submodule.map (Algebra.linearMap R K) J.1) :=
    hch.directedOn.directed_val.mono_comp (· ≤ ·) fun _ _ h ↦ Submodule.map_mono h
  have hdir_s : Directed (· ≤ ·)
      (fun J : c ↦ s (Submodule.map (Algebra.linearMap R K) J.1)) :=
    hdir_map.mono_comp (· ≤ ·) fun _ _ h ↦ s.mono h
  rw [hmap_sup, SemistarOperation.iSup_apply_of_directed hs hdir_map] at hFs
  obtain ⟨T, hT⟩ := hFFG
  have hmemT : ∀ t : T, ∃ J : c,
      Algebra.linearMap R K t.1 ∈ s (Submodule.map (Algebra.linearMap R K) J.1) := fun t ↦
    (Submodule.mem_iSup_of_directed _ hdir_s).mp
      (hFs (Submodule.mem_map_of_mem (hT ▸ Ideal.subset_span t.2)))
  choose J hJ using hmemT
  obtain ⟨K₀, hK₀⟩ := hch.directedOn.directed_val.finset_le (T.attach.image J)
  refine ⟨K₀.1, K₀.2, ?_⟩
  rw [← hT, Ideal.span, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨t, ht, rfl⟩
  have hle : J ⟨t, ht⟩ ≤ K₀ :=
    hK₀ _ (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach T _, rfl⟩)
  exact s.mono (Submodule.map_mono hle) (hJ ⟨t, ht⟩)

private lemma finite_minimalPrimes_of_isRadical {s : SemistarOperation R K} (hs : s.IsFinitary)
    {I : Ideal R} (hItop : I ≠ ⊤) (hIrad : I.IsRadical) (hI : s.IsQuasiIdeal I)
    (hfin : ∀ P ∈ I.minimalPrimes,
      ∃ L : Ideal R, s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) L) ∧ P = L.radical) :
    I.minimalPrimes.Finite := by
  classical
  let S : Set (Ideal R) :=
    { C | ∃ l : List I.minimalPrimes, l ≠ [] ∧ C = (l.map Subtype.val).prod }
  have hS_ne : S.Nonempty := by
    obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hItop
    exact ⟨P, [⟨P, hP⟩], by simp, by simp⟩
  have hS_mul : ∀ {C₁ C₂ : Ideal R}, C₁ ∈ S → C₂ ∈ S → C₁ * C₂ ∈ S := by
    rintro C₁ C₂ ⟨l₁, hl₁ne, rfl⟩ ⟨l₂, _, rfl⟩
    exact ⟨l₁ ++ l₂, List.append_ne_nil_of_left_ne_nil hl₁ne l₂, by simp⟩
  by_cases hC_le : ∃ C ∈ S,
      s (Submodule.map (Algebra.linearMap R K) C) ≤ s (Submodule.map (Algebra.linearMap R K) I)
  · obtain ⟨C, ⟨l, _, rfl⟩, hCle⟩ := hC_le
    have hCI : (l.map Subtype.val).prod ≤ I := by
      calc (l.map Subtype.val).prod ≤ s.idealClosure (l.map Subtype.val).prod :=
            s.le_idealClosure _
        _ ≤ s.idealClosure I := fun _ hx ↦ hCle hx
        _ = I := SemistarOperation.isQuasiIdeal_iff.mp hI
    refine Set.Finite.subset (l.map Subtype.val).finite_toSet fun P hP ↦ ?_
    obtain ⟨Q, hQl, hQP⟩ := (list_prod_le_iff_of_isPrime hP.isPrime).mp (hCI.trans hP.le)
    obtain ⟨Q', _, rfl⟩ := List.mem_map.mp hQl
    have hPQ : P = Q'.1 := le_antisymm (hP.2 ⟨Q'.2.isPrime, Q'.2.le⟩ hQP) hQP
    exact hPQ ▸ hQl
  · push Not at hC_le
    let 𝒜 : Set (Ideal R) :=
      { J | J.IsRadical ∧ s.IsQuasiIdeal J ∧ I ≤ J ∧
        ∀ C ∈ S, ¬ (s (Submodule.map (Algebra.linearMap R K) C) ≤
          s (Submodule.map (Algebra.linearMap R K) J)) }
    have hI𝒜 : I ∈ 𝒜 := ⟨hIrad, hI, le_rfl, hC_le⟩
    have hzorn : ∀ c ⊆ 𝒜, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ 𝒜, ∀ z ∈ c, z ≤ ub := by
      intro c hc𝒜 hch y hy
      have hcne : c.Nonempty := ⟨y, hy⟩
      refine ⟨sSup c, ⟨isRadical_sSup_of_isChain hcne hch fun J hJ ↦ (hc𝒜 hJ).1,
        SemistarOperation.IsQuasiIdeal.sSup_of_isChain hs hcne hch fun J hJ ↦ (hc𝒜 hJ).2.1,
        (hc𝒜 hy).2.2.1.trans (le_sSup hy), ?_⟩, fun J hJ ↦ le_sSup hJ⟩
      rintro C ⟨l, hlne, rfl⟩ hCsup
      choose L hLfin hLrad using fun P : I.minimalPrimes ↦ hfin P.1 P.2
      have hF_ex : ∀ P : I.minimalPrimes, ∃ F : Ideal R, F.FG ∧ F ≤ L P ∧
          s (Submodule.map (Algebra.linearMap R K) (L P)) =
            s (Submodule.map (Algebra.linearMap R K) F) := fun P ↦
        (SemistarOperation.isSemistarFinite_map_iff_exists_ideal_fg_le hs (L P)).mp (hLfin P)
      choose F hFFG hFL hFeq using hF_ex
      have hF_fg : (l.map F).prod.FG := list_prod_fg fun A hA ↦ by
        obtain ⟨P, _, rfl⟩ := List.mem_map.mp hA
        exact hFFG P
      have hFleC : ∀ m : List I.minimalPrimes, (m.map F).prod ≤ (m.map Subtype.val).prod := by
        intro m
        induction m with
        | nil => rfl
        | cons P m' ih =>
          simp only [List.map_cons, List.prod_cons]
          exact Ideal.mul_mono ((hFL P).trans (by rw [hLrad P]; exact Ideal.le_radical)) ih
      have hFs : Submodule.map (Algebra.linearMap R K) (l.map F).prod ≤
          s (Submodule.map (Algebra.linearMap R K) (sSup c)) :=
        (Submodule.map_mono (hFleC l)).trans ((s.le_self _).trans hCsup)
      obtain ⟨K₀, hK₀c, hFK₀⟩ := exists_mem_chain_map_le hs hcne hch hF_fg hFs
      have hLs_eq : s (Submodule.map (Algebra.linearMap R K) (l.map L).prod) =
          s (Submodule.map (Algebra.linearMap R K) (l.map F).prod) :=
        map_list_prod_apply_eq s l L F fun P _ ↦ hFeq P
      have hLK₀ : (l.map L).prod ≤ K₀ := by
        calc (l.map L).prod ≤ s.idealClosure (l.map L).prod := s.le_idealClosure _
          _ ≤ s.idealClosure K₀ := fun _ hx ↦ by
            rw [SemistarOperation.mem_idealClosure_iff, hLs_eq] at hx
            exact (s.mono hFK₀).trans_eq (s.idempotent _) hx
          _ = K₀ := SemistarOperation.isQuasiIdeal_iff.mp (hc𝒜 hK₀c).2.1
      have hLprod : (l.map Subtype.val).prod ≤ (l.map L).prod.radical :=
        list_prod_le_radical_of_forall_eq l Subtype.val L fun P _ ↦ hLrad P
      have hCK₀ : (l.map Subtype.val).prod ≤ K₀ :=
        hLprod.trans ((Ideal.radical_mono hLK₀).trans_eq (hc𝒜 hK₀c).1.radical)
      exact (hc𝒜 hK₀c).2.2.2 _ ⟨l, hlne, rfl⟩ (s.mono (Submodule.map_mono hCK₀))
    obtain ⟨Q, _, hQmax⟩ := zorn_le_nonempty₀ 𝒜 hzorn I hI𝒜
    have hQ𝒜 := hQmax.prop
    have hQ_ne_top : Q ≠ ⊤ := fun hQt ↦ by
      obtain ⟨C, hCS⟩ := hS_ne
      exact hQ𝒜.2.2.2 C hCS (s.mono (Submodule.map_mono (hQt ▸ le_top)))
    have hQ_prime : Q.IsPrime := by
      refine ⟨hQ_ne_top, fun {a b} hab ↦ ?_⟩
      by_contra! hnot
      have hC_ex : ∀ x, x ∉ Q → ∃ C ∈ S, C ≤ (s.idealClosure (Q ⊔ Ideal.span {x})).radical :=
        fun x hxQ ↦ by
          let Jx := (s.idealClosure (Q ⊔ Ideal.span {x})).radical
          have hQx : Q < Jx := (le_sup_left.trans
            ((s.le_idealClosure _).trans Ideal.le_radical)).lt_of_ne fun h ↦
              hxQ (h ▸ Ideal.le_radical (s.le_idealClosure _
                (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))))
          have hJx_ex : ∃ C ∈ S,
              s (Submodule.map (Algebra.linearMap R K) C) ≤
                s (Submodule.map (Algebra.linearMap R K) Jx) := by
            by_contra! hno
            exact hQx.not_ge (hQmax.le_of_ge ⟨Ideal.radical_isRadical _,
              isQuasiIdeal_radical hs (s.idealClosure_isQuasiIdeal _),
              hQ𝒜.2.2.1.trans hQx.le, hno⟩ hQx.le)
          obtain ⟨C, hCS, hCle⟩ := hJx_ex
          refine ⟨C, hCS, ?_⟩
          calc C ≤ s.idealClosure C := s.le_idealClosure _
            _ ≤ s.idealClosure Jx := fun _ hx ↦ hCle hx
            _ = Jx := SemistarOperation.isQuasiIdeal_iff.mp
              (isQuasiIdeal_radical hs (s.idealClosure_isQuasiIdeal _))
      obtain ⟨C₁, hC₁S, hC₁Ja⟩ := hC_ex a hnot.1
      obtain ⟨C₂, hC₂S, hC₂Jb⟩ := hC_ex b hnot.2
      have hJaJb_Q : (s.idealClosure (Q ⊔ Ideal.span {a})).radical *
          (s.idealClosure (Q ⊔ Ideal.span {b})).radical ≤ Q := by
        rw [Ideal.mul_le]
        intro x ⟨m, hxm⟩ y ⟨n, hyn⟩
        let k := max m n
        have hxk : x ^ k ∈ s.idealClosure (Q ⊔ Ideal.span {a}) :=
          (s.idealClosure (Q ⊔ Ideal.span {a})).pow_mem_of_pow_mem hxm (le_max_left m n)
        have hyk : y ^ k ∈ s.idealClosure (Q ⊔ Ideal.span {b}) :=
          (s.idealClosure (Q ⊔ Ideal.span {b})).pow_mem_of_pow_mem hyn (le_max_right m n)
        have hprod_le : (Q ⊔ Ideal.span {a}) * (Q ⊔ Ideal.span {b}) ≤ Q := by
          rw [Ideal.mul_le]
          intro u hu v hv
          rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
          rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
          obtain ⟨ra, rfl⟩ := Ideal.mem_span_singleton.mp hu₂
          obtain ⟨rb, rfl⟩ := Ideal.mem_span_singleton.mp hv₂
          have h1 : u₁ * (v₁ + b * rb) ∈ Q := Q.mul_mem_right _ hu₁
          have h2 : a * ra * v₁ ∈ Q := Q.mul_mem_left _ hv₁
          have h3 : a * ra * (b * rb) ∈ Q := by
            rw [show a * ra * (b * rb) = (a * b) * (ra * rb) by ring]
            exact Q.mul_mem_right _ hab
          have h4 : (u₁ + a * ra) * (v₁ + b * rb) =
              u₁ * (v₁ + b * rb) + (a * ra * v₁ + a * ra * (b * rb)) := by ring
          rw [h4]
          exact Q.add_mem h1 (Q.add_mem h2 h3)
        have hxyk_mem : (x * y) ^ k ∈ Q := by
          rw [← SemistarOperation.isQuasiIdeal_iff.mp hQ𝒜.2.1,
            SemistarOperation.mem_idealClosure_iff]
          have hmul_mem : algebraMap R K ((x * y) ^ k) ∈
              s (Submodule.map (Algebra.linearMap R K) (Q ⊔ Ideal.span {a})) *
                s (Submodule.map (Algebra.linearMap R K) (Q ⊔ Ideal.span {b})) := by
            rw [mul_pow, _root_.map_mul]
            exact Submodule.mul_mem_mul hxk hyk
          have hmulmap :
              Submodule.map (Algebra.linearMap R K) (Q ⊔ Ideal.span {a}) *
                Submodule.map (Algebra.linearMap R K) (Q ⊔ Ideal.span {b}) =
                Submodule.map (Algebra.linearMap R K)
                  ((Q ⊔ Ideal.span {a}) * (Q ⊔ Ideal.span {b})) :=
            (Submodule.map_mul _ _ (Algebra.ofId R K)).symm
          have hle_s :
              s (Submodule.map (Algebra.linearMap R K) (Q ⊔ Ideal.span {a})) *
                s (Submodule.map (Algebra.linearMap R K) (Q ⊔ Ideal.span {b})) ≤
                  s (Submodule.map (Algebra.linearMap R K) Q) := by
            calc
              s (Submodule.map (Algebra.linearMap R K) (Q ⊔ Ideal.span {a})) *
                  s (Submodule.map (Algebra.linearMap R K) (Q ⊔ Ideal.span {b}))
                ≤ s (s (Submodule.map (Algebra.linearMap R K) (Q ⊔ Ideal.span {a})) *
                    s (Submodule.map (Algebra.linearMap R K) (Q ⊔ Ideal.span {b}))) :=
                  s.le_self _
              _ = s (Submodule.map (Algebra.linearMap R K) (Q ⊔ Ideal.span {a}) *
                    Submodule.map (Algebra.linearMap R K) (Q ⊔ Ideal.span {b})) :=
                  s.map_mul _ _
              _ = s (Submodule.map (Algebra.linearMap R K)
                    ((Q ⊔ Ideal.span {a}) * (Q ⊔ Ideal.span {b}))) := by rw [hmulmap]
              _ ≤ s (Submodule.map (Algebra.linearMap R K) Q) :=
                  s.mono (Submodule.map_mono hprod_le)
          exact hle_s hmul_mem
        exact hQ𝒜.1 ⟨k, hxyk_mem⟩
      exact hQ𝒜.2.2.2 (C₁ * C₂) (hS_mul hC₁S hC₂S)
        (s.mono (Submodule.map_mono ((Ideal.mul_mono hC₁Ja hC₂Jb).trans hJaJb_Q)))
    obtain ⟨P, hPmin, hPQ⟩ := Ideal.exists_minimalPrimes_le (J := Q) hQ𝒜.2.2.1
    exact False.elim (hQ𝒜.2.2.2 P ⟨[⟨P, hPmin⟩], by simp, by simp⟩
      (s.mono (Submodule.map_mono hPQ)))

/-- **Theorem 2.3** (`main.tex:238–242`): Let `s` be a finitary semistar operation
and `I` a quasi-$\star$-ideal of `R`. If every minimal prime ideal of `I` is the radical of a
$\star$-finite ideal, then `I.minimalPrimes` is finite. -/
theorem finite_minimalPrimes_of_forall_eq_radical
    {s : SemistarOperation R K} (hs : s.IsFinitary) {I : Ideal R} (hI : s.IsQuasiIdeal I)
    (hfin : ∀ P ∈ I.minimalPrimes,
      ∃ L : Ideal R, s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) L) ∧ P = L.radical) :
    I.minimalPrimes.Finite := by
  by_cases hItop : I = ⊤
  · rw [hItop, Ideal.minimalPrimes_top]
    exact Set.finite_empty
  · rw [← Ideal.radical_minimalPrimes]
    refine finite_minimalPrimes_of_isRadical hs
      (mt Ideal.radical_eq_top.mp hItop) (Ideal.radical_isRadical I) (isQuasiIdeal_radical hs hI) ?_
    simpa only [Ideal.radical_minimalPrimes] using hfin

end MainTheorem


section Corollaries24And26

/-- **Corollary 2.4** (`main.tex:308–313`, Gilmer–Heinzer / Anderson): if every minimal prime
ideal of an ideal `I` of an integral domain `R` is the radical of a finitely generated ideal, then
`I.minimalPrimes` is finite. -/
theorem finite_minimalPrimes_of_forall_eq_radical_fg {R : Type*} [CommRing R] [IsDomain R]
    {I : Ideal R} (hfin : ∀ P ∈ I.minimalPrimes, ∃ L : Ideal R, L.FG ∧ P = L.radical) :
    I.minimalPrimes.Finite := by
  let s : SemistarOperation R (FractionRing R) := ⊥
  have hI : s.IsQuasiIdeal I := by
    rw [SemistarOperation.isQuasiIdeal_iff]
    ext r
    simp only [s, SemistarOperation.mem_idealClosure_iff,
      SemistarOperation.bot_apply, Submodule.mem_map, Algebra.linearMap_apply]
    exact ⟨fun ⟨a, ha, hfa⟩ ↦ IsFractionRing.injective R (FractionRing R) hfa ▸ ha,
      fun hr ↦ ⟨r, hr, rfl⟩⟩
  refine finite_minimalPrimes_of_forall_eq_radical SemistarOperation.isFinitary_bot hI ?_
  intro P hP
  obtain ⟨L, hLFG, hPL⟩ := hfin P hP
  exact ⟨L, SemistarOperation.IsSemistarFinite.of_fg s (Submodule.FG.map _ hLFG), hPL⟩

end Corollaries24And26


section Corollary25

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Corollary 2.5** (`main.tex:320–323`): If `I` is a quasi-$t$-ideal of `R` such that every
minimal prime ideal of `I` is the radical of a $t$-finite ideal, then `I.minimalPrimes` is
finite. -/
theorem tSemistarOperation_finite_minimalPrimes_of_isQuasiIdeal {I : Ideal R}
    (hI : (tSemistarOperation R K).IsQuasiIdeal I)
    (hfin : ∀ P ∈ I.minimalPrimes,
      ∃ L : Ideal R,
        (tSemistarOperation R K).IsSemistarFinite (Submodule.map (Algebra.linearMap R K) L) ∧
          P = L.radical) :
    I.minimalPrimes.Finite :=
  finite_minimalPrimes_of_forall_eq_radical isFinitary_tSemistarOperation hI hfin

end Corollary25


section Corollary26

private lemma exists_finset_subset_span_eq {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : Ideal R) (hFG : (P.map f).FG) :
    ∃ T : Finset R, (T : Set R) ⊆ P ∧ (Ideal.span (T : Set R)).map f = P.map f := by
  classical
  obtain ⟨U, hU⟩ := hFG
  have hsub : ∀ u : U, ∃ Tu : Finset R, (Tu : Set R) ⊆ P ∧
      u.1 ∈ Ideal.span (f '' (Tu : Set R)) := fun u ↦ by
    have hu : u.1 ∈ Ideal.span (f '' (P : Set R)) := by
      have hmem : u.1 ∈ P.map f := hU ▸ Ideal.subset_span u.2
      exact hmem
    obtain ⟨g, A, hAsub, _, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hu
    have hA_pre : ∀ a : A, ∃ r ∈ P, f r = a.1 := fun a ↦ hAsub a.2
    choose r hrP hrf using hA_pre
    refine ⟨A.attach.image r, fun x hx ↦ ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨a, _, rfl⟩ := hx
      exact hrP a
    · rw [← hsum]
      exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ (g a)
        (Ideal.subset_span ⟨r ⟨a, ‹_›⟩, Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_attach A _)), hrf ⟨a, ‹_›⟩⟩)
  choose Tu hTuP hTu_mem using hsub
  refine ⟨U.attach.biUnion Tu, fun x hx ↦ ?_, le_antisymm ?_ ?_⟩
  · rw [Finset.coe_biUnion, Set.mem_iUnion₂] at hx
    obtain ⟨u, _, hxu⟩ := hx
    exact hTuP u hxu
  · refine Ideal.map_mono (Ideal.span_le.mpr fun x hx ↦ ?_)
    rw [Finset.coe_biUnion, Set.mem_iUnion₂] at hx
    obtain ⟨u, _, hxu⟩ := hx
    exact hTuP u hxu
  · rw [← hU, Ideal.span_le]
    intro u hu
    rw [Ideal.map_span]
    exact Ideal.span_mono (Set.image_mono (Finset.subset_biUnion_of_mem Tu
      (Finset.mem_attach U ⟨u, hu⟩))) (hTu_mem ⟨u, hu⟩)

private lemma ofSubalgebra_map_ideal {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Subalgebra R K) (J : Ideal R) :
    SemistarOperation.ofSubalgebra S (Submodule.map (Algebra.linearMap R K) J) =
      (Submodule.map (Algebra.linearMap S K) (J.map (algebraMap R S))).restrictScalars R := by
  rw [SemistarOperation.ofSubalgebra_apply]
  refine SetLike.ext fun x ↦ ?_
  change x ∈ Submodule.span S (Submodule.map (Algebra.linearMap R K) J : Set K) ↔
    x ∈ Submodule.map (Algebra.linearMap S K) (J.map (algebraMap R S))
  have hle1 : Submodule.span S (Submodule.map (Algebra.linearMap R K) J : Set K) ≤
      Submodule.map (Algebra.linearMap S K) (J.map (algebraMap R S)) :=
    Submodule.span_le.mpr fun _ ⟨r, hr, hrx⟩ ↦
      hrx ▸ Submodule.mem_map.mpr ⟨algebraMap R S r, Ideal.mem_map_of_mem _ hr, rfl⟩
  have hle2 : Submodule.map (Algebra.linearMap S K) (J.map (algebraMap R S)) ≤
      Submodule.span S (Submodule.map (Algebra.linearMap R K) J : Set K) :=
    Submodule.map_le_iff_le_comap.mpr <| Ideal.map_le_iff_le_comap.mpr fun r hr ↦
      Submodule.subset_span (Submodule.mem_map_of_mem hr)
  exact ⟨fun hx ↦ hle1 hx, fun hx ↦ hle2 hx⟩

/-- **Corollary 2.6** (`main.tex:325–328`): If `R` has a Noetherian overring `S : Subalgebra R K`
and `I` is an ideal of `R` contracted from `S`
(`(I.map (algebraMap R S)).comap (algebraMap R S) = I`), then `I.minimalPrimes` is finite. -/
theorem finite_minimalPrimes_of_isNoetherianRing_subalgebra {R K : Type*} [CommRing R]
    [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] {S : Subalgebra R K}
    [IsNoetherianRing S] {I : Ideal R}
    (hI : (I.map (algebraMap R S)).comap (algebraMap R S) = I) :
    I.minimalPrimes.Finite := by
  let s := SemistarOperation.ofSubalgebra S
  have hI_q : s.IsQuasiIdeal I := by
    rw [SemistarOperation.isQuasiIdeal_iff]
    calc s.idealClosure I
        = (I.map (algebraMap R S)).comap (algebraMap R S) := by
          ext r
          rw [SemistarOperation.mem_idealClosure_iff, ofSubalgebra_map_ideal,
            Submodule.restrictScalars_mem, Ideal.mem_comap]
          exact ⟨fun ⟨a, ha, hfa⟩ ↦ (Subtype.val_injective hfa : a = algebraMap R S r) ▸ ha,
            fun hr ↦ ⟨algebraMap R S r, hr, rfl⟩⟩
      _ = I := hI
  refine finite_minimalPrimes_of_forall_eq_radical
    (SemistarOperation.isFinitary_ofSubalgebra S) hI_q ?_
  intro P hP
  obtain ⟨T, _, hTP⟩ := exists_finset_subset_span_eq (algebraMap R S) P
    (IsNoetherian.noetherian (P.map (algebraMap R S)))
  refine ⟨P, ?_, hP.isPrime.isRadical.radical.symm⟩
  rw [SemistarOperation.isSemistarFinite_iff]
  refine ⟨Submodule.map (Algebra.linearMap R K) (Ideal.span (T : Set R)),
    Submodule.FG.map _ ⟨T, rfl⟩, ?_⟩
  change s (Submodule.map (Algebra.linearMap R K) P) =
    s (Submodule.map (Algebra.linearMap R K) (Ideal.span (T : Set R)))
  rw [ofSubalgebra_map_ideal, ofSubalgebra_map_ideal, hTP]

end Corollary26


section StabilityAndNoetherian

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Lemma 2.7** (`main.tex:346–352`): For a stable finitary semistar operation `s` and an ideal
`I : Ideal R`, Sahandi's $\star$-$\mathrm{Min}(I)$ (`starMin s I`) coincides with the minimal primes
over `s.idealClosure I`. -/
theorem starMin_eq_minimalPrimes_idealClosure_of_isStable
    {s : SemistarOperation R K} (hs : s.IsFinitary) (hst : s.IsStable) (I : Ideal R) :
    starMin s I = (s.idealClosure I).minimalPrimes := by
  refine le_antisymm (starMin_subset_minimalPrimes_idealClosure s I) fun P hP ↦ ?_
  have hPp : P.IsPrime := hP.isPrime
  have hPq : s.IsQuasiIdeal P :=
    SemistarOperation.IsQuasiIdeal.of_mem_minimalPrimes hs (s.idealClosure_isQuasiIdeal I) hP
  have hIP : I ≤ P := (s.le_idealClosure I).trans hP.le
  obtain ⟨Q, hQmin, hQP⟩ := Ideal.exists_minimalPrimes_le hIP
  have hQq : s.IsQuasiIdeal Q :=
    SemistarOperation.IsQuasiIdeal.of_le_isPrime_of_isStable hst hQmin.isPrime hPp hPq hQP
  have hIcQ : s.idealClosure I ≤ Q :=
    (s.idealClosure_mono hQmin.le).trans_eq (SemistarOperation.isQuasiIdeal_iff.mp hQq)
  have hQP_eq : Q = P := le_antisymm hQP (hP.2 ⟨hQmin.isPrime, hIcQ⟩ hQP)
  exact ⟨hQP_eq ▸ hQmin, hPq⟩

/-- **Lemma 2.7** (`main.tex:346–352`): For a stable finitary semistar operation `s` and an ideal
`I : Ideal R`, contracting $\sqrt{I^\star}$ to `R` equals both `(s.idealClosure I).radical` and
`sInf (starMin s I)`. -/
theorem comap_radical_idealInOneSubalgebra_eq_sInf_starMin
    {s : SemistarOperation R K} (hs : s.IsFinitary) (hst : s.IsStable) (I : Ideal R) :
    (idealInOneSubalgebra s I).radical.comap (algebraMap R s.oneSubalgebra) =
        (s.idealClosure I).radical ∧
      (s.idealClosure I).radical = sInf (starMin s I) := by
  refine ⟨comap_radical_idealInOneSubalgebra_eq s I, ?_⟩
  rw [starMin_eq_minimalPrimes_idealClosure_of_isStable hs hst I, Ideal.sInf_minimalPrimes]

/-- **Corollary 2.8** (`main.tex:365–370`): For a stable finitary semistar operation `s` and an
ideal `I : Ideal R`, if every quasi-$\star$-prime minimal over `I` is the radical of a
$\star$-finite ideal, then `starMin s I` is finite. -/
theorem finite_starMin_of_isStable
    {s : SemistarOperation R K} (hs : s.IsFinitary) (hst : s.IsStable) {I : Ideal R}
    (hfin : ∀ P ∈ starMin s I,
      ∃ L : Ideal R, s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) L) ∧ P = L.radical) :
    (starMin s I).Finite := by
  rw [starMin_eq_minimalPrimes_idealClosure_of_isStable hs hst I] at hfin ⊢
  exact finite_minimalPrimes_of_forall_eq_radical hs (s.idealClosure_isQuasiIdeal I) hfin

/-- **Section 2** (`main.tex:379–381`): A domain `R` is *$\star$-Noetherian*
(`IsSemistarNoetherian s`) if the poset of quasi-$\star$-ideals satisfies the ascending chain
condition (`WellFoundedGT`). -/
def IsSemistarNoetherian (s : SemistarOperation R K) : Prop :=
  WellFoundedGT { I : Ideal R // s.IsQuasiIdeal I }

/-- Definitional unfolding of `IsSemistarNoetherian`. -/
theorem isSemistarNoetherian_def (s : SemistarOperation R K) :
    IsSemistarNoetherian s ↔ WellFoundedGT { I : Ideal R // s.IsQuasiIdeal I } := Iff.rfl

@[simp, grind =] theorem isSemistarNoetherian_iff {s : SemistarOperation R K} :
    IsSemistarNoetherian s ↔ WellFoundedGT { I : Ideal R // s.IsQuasiIdeal I } := Iff.rfl

/-- Every quasi-$\star$-ideal of a $\star$-Noetherian domain is $\star$-finite. -/
theorem IsSemistarNoetherian.isSemistarFinite {s : SemistarOperation R K}
    (hnoeth : IsSemistarNoetherian s) {I : Ideal R} (hI : s.IsQuasiIdeal I) :
    s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) I) := by
  let S : Set { J : Ideal R // s.IsQuasiIdeal J } :=
    { J | J.1 ≤ I ∧ ∃ F : Ideal R, F.FG ∧ F ≤ J.1 ∧
      s (Submodule.map (Algebra.linearMap R K) J.1) =
        s (Submodule.map (Algebra.linearMap R K) F) }
  have hbot : (⟨⊥, s.isQuasiIdeal_bot⟩ : { J : Ideal R // s.IsQuasiIdeal J }) ∈ S :=
    ⟨bot_le, ⊥, Submodule.fg_bot, le_rfl, rfl⟩
  obtain ⟨M, hMS, hMmax⟩ := hnoeth.exists_maximal S ⟨_, hbot⟩
  obtain ⟨hMI, F, hFFG, hFM, hMF⟩ := hMS
  have hMeqI : M.1 = I := by
    by_contra hne
    have hlt : M.1 < I := hMI.lt_of_ne hne
    obtain ⟨a, haI, haM⟩ := IsConcreteLE.exists_of_lt hlt
    let J₀ : Ideal R := s.idealClosure (F ⊔ Ideal.span {a})
    let J : { J : Ideal R // s.IsQuasiIdeal J } := ⟨J₀, s.idealClosure_isQuasiIdeal _⟩
    have hJ_le_I : J₀ ≤ I := by
      rw [← SemistarOperation.isQuasiIdeal_iff.mp hI]
      exact s.idealClosure_mono (sup_le (hFM.trans hMI) (Ideal.span_le.mpr
        (Set.singleton_subset_iff.mpr haI)))
    have hJ_mem : J ∈ S :=
      ⟨hJ_le_I, F ⊔ Ideal.span {a}, Submodule.FG.sup hFFG (Submodule.fg_span_singleton a),
        s.le_idealClosure _, s.map_idealClosure_apply _⟩
    have hM_le_J : M ≤ J := by
      change M.1 ≤ J₀
      rw [← SemistarOperation.isQuasiIdeal_iff.mp M.2]
      intro r hr
      rw [SemistarOperation.mem_idealClosure_iff, hMF] at hr
      rw [SemistarOperation.mem_idealClosure_iff]
      exact s.mono (Submodule.map_mono le_sup_left) hr
    have haJ : a ∈ J₀ :=
      s.le_idealClosure _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))
    have hltMJ : M < J := hM_le_J.lt_of_ne fun heq ↦ haM (heq ▸ haJ)
    exact hltMJ.not_ge (hMmax hJ_mem hltMJ.le)
  rw [← hMeqI, SemistarOperation.isSemistarFinite_iff]
  exact ⟨Submodule.map (Algebra.linearMap R K) F, Submodule.FG.map _ hFFG, hMF⟩

/-- **Corollary 2.9** (`main.tex:387–390`, Picozza): if `s` is a stable finitary semistar
operation on a $\star$-Noetherian domain `R`, then `starMin s I` is finite for every
`I : Ideal R`. -/
theorem IsSemistarNoetherian.finite_starMin {s : SemistarOperation R K}
    (hs : s.IsFinitary) (hst : s.IsStable) (hnoeth : IsSemistarNoetherian s) (I : Ideal R) :
    (starMin s I).Finite :=
  finite_starMin_of_isStable hs hst fun P hP ↦
    ⟨P, hnoeth.isSemistarFinite hP.2, hP.1.isPrime.isRadical.radical.symm⟩

/-- Comparison lemma for `PaperLib`'s `s.semistarMinimalPrimes` (which equals
`(s.idealClosure I).minimalPrimes` for every finitary `s`, even without `hst`). -/
theorem semistarMinimalPrimes_eq_minimalPrimes_idealClosure_of_isStable
    {s : SemistarOperation R K} (hs : s.IsFinitary) (hst : s.IsStable) (I : Ideal R) :
    s.semistarMinimalPrimes I = (s.idealClosure I).minimalPrimes := by
  have _ := hst
  exact SemistarOperation.semistarMinimalPrimes_eq_minimalPrimes_idealClosure_of_isFinitary hs I

/-- Comparison lemma for `PaperLib`'s `s.semistarMinimalPrimes`: contraction of $\sqrt{I^\star}$
equals `(s.idealClosure I).radical` and `sInf (s.semistarMinimalPrimes I)` for finitary `s`. -/
theorem comap_radical_idealInOneSubalgebra_eq_sInf_semistarMinimalPrimes_of_isFinitary
    {s : SemistarOperation R K} (hs : s.IsFinitary) (I : Ideal R) :
    (idealInOneSubalgebra s I).radical.comap (algebraMap R s.oneSubalgebra) =
        (s.idealClosure I).radical ∧
      (s.idealClosure I).radical = sInf (s.semistarMinimalPrimes I) := by
  refine ⟨comap_radical_idealInOneSubalgebra_eq s I, ?_⟩
  rw [SemistarOperation.semistarMinimalPrimes_eq_minimalPrimes_idealClosure_of_isFinitary hs I,
    Ideal.sInf_minimalPrimes]

/-- Comparison lemma for `PaperLib`'s `s.semistarMinimalPrimes` with `IsStable`. -/
theorem comap_radical_idealInOneSubalgebra_eq_sInf_semistarMinimalPrimes
    {s : SemistarOperation R K} (hs : s.IsFinitary) (hst : s.IsStable) (I : Ideal R) :
    (idealInOneSubalgebra s I).radical.comap (algebraMap R s.oneSubalgebra) =
        (s.idealClosure I).radical ∧
      (s.idealClosure I).radical = sInf (s.semistarMinimalPrimes I) := by
  have _ := hst
  exact comap_radical_idealInOneSubalgebra_eq_sInf_semistarMinimalPrimes_of_isFinitary hs I

/-- Comparison lemma for `PaperLib`'s `s.semistarMinimalPrimes` under `s.IsFinitary`. -/
theorem finite_semistarMinimalPrimes_of_isFinitary
    {s : SemistarOperation R K} (hs : s.IsFinitary) {I : Ideal R}
    (hfin : ∀ P ∈ s.semistarMinimalPrimes I,
      ∃ L : Ideal R, s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) L) ∧ P = L.radical) :
    (s.semistarMinimalPrimes I).Finite := by
  rw [SemistarOperation.semistarMinimalPrimes_eq_minimalPrimes_idealClosure_of_isFinitary
    hs I] at hfin ⊢
  exact finite_minimalPrimes_of_forall_eq_radical hs (s.idealClosure_isQuasiIdeal I) hfin

/-- Comparison lemma for `PaperLib`'s `s.semistarMinimalPrimes` with `IsStable`. -/
theorem finite_semistarMinimalPrimes_of_isStable
    {s : SemistarOperation R K} (hs : s.IsFinitary) (hst : s.IsStable) {I : Ideal R}
    (hfin : ∀ P ∈ s.semistarMinimalPrimes I,
      ∃ L : Ideal R, s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) L) ∧ P = L.radical) :
    (s.semistarMinimalPrimes I).Finite := by
  have _ := hst
  exact finite_semistarMinimalPrimes_of_isFinitary hs hfin

/-- Comparison lemma for `PaperLib`'s `s.semistarMinimalPrimes` on $\star$-Noetherian domains. -/
theorem IsSemistarNoetherian.finite_semistarMinimalPrimes {s : SemistarOperation R K}
    (hs : s.IsFinitary) (hst : s.IsStable) (hnoeth : IsSemistarNoetherian s) (I : Ideal R) :
    (s.semistarMinimalPrimes I).Finite := by
  refine finite_semistarMinimalPrimes_of_isStable hs hst fun P hP ↦ ?_
  rw [SemistarOperation.mem_semistarMinimalPrimes_iff] at hP
  exact ⟨P, hnoeth.isSemistarFinite hP.1.2.1, hP.1.1.isRadical.radical.symm⟩

end StabilityAndNoetherian

section HahnPolyInfrastructure

private noncomputable abbrev HahnW := (HahnSeries.valuation ℚ ℚ).integer
private noncomputable abbrev HahnPoly := Polynomial HahnW
private noncomputable abbrev HahnPolyFrac := FractionRing HahnPoly

private noncomputable def hahnRatOne : HahnW :=
  ⟨HahnSeries.single (1 : ℚ) (1 : ℚ), by
    rw [Valuation.mem_integer_iff, HahnSeries.valuation_single _ one_ne_zero,
      ← WithZero.exp_zero, WithZero.exp_le_exp]
    norm_num⟩

private lemma hahnRatOne_ne_zero : hahnRatOne ≠ 0 := fun h0 ↦
  HahnSeries.single_ne_zero (one_ne_zero : (1 : ℚ) ≠ 0) (congrArg Subtype.val h0)

private lemma single_mem_hahnRatInteger {q : ℚ} (hq : 0 ≤ q) :
    HahnSeries.single q (1 : ℚ) ∈ HahnW := by
  rw [Valuation.mem_integer_iff, HahnSeries.valuation_single _ one_ne_zero,
    ← WithZero.exp_zero, WithZero.exp_le_exp]
  linarith

private lemma mem_maximalIdeal_hahnRatInteger_iff (w : HahnW) :
    w ∈ IsLocalRing.maximalIdeal HahnW ↔
      HahnSeries.valuation ℚ ℚ (w : HahnSeries ℚ ℚ) < 1 := by
  have hv := Valuation.integer.integers (HahnSeries.valuation ℚ ℚ)
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hv.isUnit_iff_valuation_eq_one]
  exact ⟨fun hne ↦ lt_of_le_of_ne w.2 hne, fun hlt ↦ ne_of_lt hlt⟩

private lemma hahnRatOne_mem_maximalIdeal :
    hahnRatOne ∈ IsLocalRing.maximalIdeal HahnW := by
  rw [mem_maximalIdeal_hahnRatInteger_iff]
  change HahnSeries.valuation ℚ ℚ (HahnSeries.single (1 : ℚ) (1 : ℚ)) < 1
  rw [HahnSeries.valuation_single _ one_ne_zero, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

private lemma mem_hahnRatInteger_of_forall_maximalIdeal_mul {z : HahnSeries ℚ ℚ}
    (hz : ∀ m ∈ IsLocalRing.maximalIdeal HahnW, z * (m : HahnSeries ℚ ℚ) ∈ HahnW) :
    z ∈ HahnW := by
  by_contra hznot
  rw [Valuation.mem_integer_iff, not_le] at hznot
  have hz0 : z ≠ 0 := by rintro rfl; rw [map_zero] at hznot; exact not_lt_of_ge zero_le_one hznot
  rw [HahnSeries.valuation_eq_exp_neg_order hz0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hznot
  let q : ℚ := -z.order / 2
  let m : HahnW := ⟨HahnSeries.single q (1 : ℚ), single_mem_hahnRatInteger (by dsimp [q]; linarith)⟩
  have hm_max : m ∈ IsLocalRing.maximalIdeal HahnW := by
    rw [mem_maximalIdeal_hahnRatInteger_iff]
    change HahnSeries.valuation ℚ ℚ (HahnSeries.single q (1 : ℚ)) < 1
    rw [HahnSeries.valuation_single _ one_ne_zero, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    dsimp [q]; linarith
  have hzm : HahnSeries.valuation ℚ ℚ (z * (m : HahnSeries ℚ ℚ)) ≤ 1 := hz m hm_max
  rw [Valuation.map_mul, HahnSeries.valuation_eq_exp_neg_order hz0] at hzm
  change WithZero.exp (-z.order) * HahnSeries.valuation ℚ ℚ (HahnSeries.single q (1 : ℚ)) ≤ 1
    at hzm
  rw [HahnSeries.valuation_single _ one_ne_zero, ← WithZero.exp_add, ← WithZero.exp_zero,
    WithZero.exp_le_exp] at hzm
  dsimp [q] at hzm; linarith

private lemma exists_pow_dvd_hahnRatOne {m : HahnW}
    (hm : m ∈ IsLocalRing.maximalIdeal HahnW) : ∃ n : ℕ, 0 < n ∧ hahnRatOne ∣ m ^ n := by
  have hv := Valuation.integer.integers (HahnSeries.valuation ℚ ℚ)
  by_cases hm0 : m = 0
  · exact ⟨1, Nat.one_pos, by rw [hm0, pow_one]; exact dvd_zero _⟩
  · have hmK0 : (m : HahnSeries ℚ ℚ) ≠ 0 := fun h ↦ hm0 (Subtype.ext h)
    have hlt : HahnSeries.valuation ℚ ℚ (m : HahnSeries ℚ ℚ) < 1 :=
      (mem_maximalIdeal_hahnRatInteger_iff m).mp hm
    rw [HahnSeries.valuation_eq_exp_neg_order hmK0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
    obtain ⟨n, hn⟩ := Archimedean.arch (1 : ℚ) (by linarith : 0 < (m : HahnSeries ℚ ℚ).order)
    refine ⟨n, Nat.pos_of_ne_zero fun hn0 ↦ by rw [hn0, zero_nsmul] at hn; linarith, ?_⟩
    rw [Valuation.Integers.dvd_iff_le hv]
    change HahnSeries.valuation ℚ ℚ ((m : HahnSeries ℚ ℚ) ^ n) ≤
      HahnSeries.valuation ℚ ℚ (HahnSeries.single (1 : ℚ) (1 : ℚ))
    rw [_root_.map_pow (HahnSeries.valuation ℚ ℚ), HahnSeries.valuation_eq_exp_neg_order hmK0,
      ← WithZero.exp_nsmul, HahnSeries.valuation_single _ one_ne_zero, WithZero.exp_le_exp,
      smul_neg, neg_le_neg_iff]
    exact hn

private noncomputable def hahnPolyQ : Ideal HahnPoly :=
  Ideal.map Polynomial.C (IsLocalRing.maximalIdeal HahnW)

private noncomputable def hahnPolyP : Ideal HahnPoly := hahnPolyQ ⊔ Ideal.span {Polynomial.X}

private noncomputable def hahnPolyI : Ideal HahnPoly := Ideal.span {Polynomial.C hahnRatOne}

private lemma hahnPolyQ_isPrime : hahnPolyQ.IsPrime := Ideal.isPrime_map_C_of_isPrime

private lemma hahnPolyI_le_hahnPolyQ : hahnPolyI ≤ hahnPolyQ :=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (Ideal.mem_map_of_mem _ hahnRatOne_mem_maximalIdeal))

private lemma hahnPolyQ_lt_hahnPolyP : hahnPolyQ < hahnPolyP := by
  refine le_sup_left.lt_of_ne fun heq ↦ ?_
  have h1 := (Ideal.mem_map_C_iff.mp
    (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self Polynomial.X))) 1
  rw [Polynomial.coeff_X_one] at h1
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

private lemma mem_hahnPolyP_iff (f : HahnPoly) :
    f ∈ hahnPolyP ↔ f.coeff 0 ∈ IsLocalRing.maximalIdeal HahnW := by
  constructor
  · intro hf
    rcases Submodule.mem_sup.mp hf with ⟨q, hq, x, hx, rfl⟩
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero]
    exact (Ideal.mem_map_C_iff.mp hq) 0
  · intro h0
    rw [← Polynomial.X_mul_divX_add f]
    exact Ideal.add_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨f.divX, rfl⟩))
      (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ h0))

private lemma hahnPolyP_isPrime : hahnPolyP.IsPrime := by
  let : Field (HahnW ⧸ IsLocalRing.maximalIdeal HahnW) := Ideal.Quotient.field _
  let φ : HahnPoly →+* (HahnW ⧸ IsLocalRing.maximalIdeal HahnW) :=
    (Ideal.Quotient.mk (IsLocalRing.maximalIdeal HahnW)).comp Polynomial.constantCoeff
  have hker : RingHom.ker φ = hahnPolyP := by
    ext f; rw [RingHom.mem_ker, mem_hahnPolyP_iff]; exact Ideal.Quotient.eq_zero_iff_mem
  have hsurj : Function.Surjective φ := fun z ↦ by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Polynomial.C w, congrArg (Ideal.Quotient.mk _)
      (by simp [Polynomial.constantCoeff_apply])⟩
  rw [← hker]
  exact (RingHom.ker_isMaximal_of_surjective φ hsurj).isPrime

private lemma hahnPolyQ_le_of_isPrime_of_hahnPolyI_le {P' : Ideal HahnPoly}
    (hP' : P'.IsPrime) (hIP' : hahnPolyI ≤ P') : hahnPolyQ ≤ P' := fun f hf ↦
  Ideal.polynomial_mem_ideal_of_coeff_mem_ideal P' f fun n ↦ by
    obtain ⟨k, _, q, hq⟩ := exists_pow_dvd_hahnRatOne (Ideal.mem_map_C_iff.mp hf n)
    refine hP'.mem_of_pow_mem k ?_
    rw [← _root_.map_pow Polynomial.C (f.coeff n) k, hq, _root_.map_mul]
    exact P'.mul_mem_right _ (hIP' (Ideal.mem_span_singleton_self _))

private lemma hahnPolyQ_mem_minimalPrimes : hahnPolyQ ∈ hahnPolyI.minimalPrimes :=
  ⟨⟨hahnPolyQ_isPrime, hahnPolyI_le_hahnPolyQ⟩,
    fun _ ⟨hP'p, hIP'⟩ _ ↦ hahnPolyQ_le_of_isPrime_of_hahnPolyI_le hP'p hIP'⟩

private lemma hahnPolyI_minimalPrimes_eq_singleton : hahnPolyI.minimalPrimes = {hahnPolyQ} := by
  ext P'
  refine ⟨fun hP' ↦ le_antisymm
    (hP'.2 ⟨hahnPolyQ_isPrime, hahnPolyI_le_hahnPolyQ⟩
      (hahnPolyQ_le_of_isPrime_of_hahnPolyI_le hP'.1.1 hP'.1.2))
    (hahnPolyQ_le_of_isPrime_of_hahnPolyI_le hP'.1.1 hP'.1.2),
    fun h ↦ h ▸ hahnPolyQ_mem_minimalPrimes⟩

private lemma hahnPolyQ_not_fg : ¬ hahnPolyQ.FG := by
  classical
  let W := (HahnSeries.valuation ℚ ℚ).integer
  have hmap : Ideal.map (Polynomial.constantCoeff : Polynomial W →+* W) hahnPolyQ =
      IsLocalRing.maximalIdeal W := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun f hf ↦ Ideal.mem_map_C_iff.mp hf 0)
      fun w hw ↦ ?_
    have hmem : Polynomial.constantCoeff (Polynomial.C w) ∈
        Ideal.map (Polynomial.constantCoeff : Polynomial HahnW →+* HahnW) hahnPolyQ :=
      Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem Polynomial.C hw)
    simpa [Polynomial.constantCoeff_apply] using hmem
  intro hQfg
  obtain ⟨T, hT⟩ := hmap ▸ hQfg.map (Polynomial.constantCoeff : Polynomial W →+* W)
  let S := T.filter (· ≠ 0)
  by_cases hS : S.Nonempty
  · let vals : Finset (WithZero (Multiplicative ℚ)) :=
      S.image fun t : W ↦ HahnSeries.valuation ℚ ℚ (t : HahnSeries ℚ ℚ)
    have hvals_ne : vals.Nonempty := hS.image _
    let M := vals.max' hvals_ne
    have hM_lt : M < 1 := (Finset.max'_lt_iff _ hvals_ne).mpr fun v hv ↦ by
      obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hv
      exact (mem_maximalIdeal_hahnRatInteger_iff t).mp
        (hT ▸ Ideal.subset_span (Finset.mem_filter.mp htS).1)
    have hM_ne : M ≠ 0 := by
      obtain ⟨t, htS⟩ := hS
      have htv0 : HahnSeries.valuation ℚ ℚ (t : HahnSeries ℚ ℚ) ≠ 0 := by
        rw [ne_eq, HahnSeries.valuation_eq_zero_iff]
        exact fun h ↦ (Finset.mem_filter.mp htS).2 (Subtype.ext h)
      exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr htv0)
        (Finset.le_max' vals _ (Finset.mem_image_of_mem _ htS)))
    obtain ⟨q₀, hq₀⟩ := WithZero.ne_zero_iff_exists.mp hM_ne
    let q : ℚ := -(Multiplicative.toAdd q₀)
    have hq_exp : M = WithZero.exp (-q) := by rw [← hq₀]; simp [q, WithZero.exp]
    have hq_pos : 0 < q := by
      rw [hq_exp, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hM_lt; linarith
    have hspan_le : ∀ w ∈ Ideal.span (T : Set W),
        HahnSeries.valuation ℚ ℚ (w : HahnSeries ℚ ℚ) ≤ M := fun w hw ↦ by
      refine Submodule.span_induction ?_ (by rw [ZeroMemClass.coe_zero, map_zero]; exact bot_le)
        (fun _ _ _ _ ha hb ↦ (Valuation.map_add _ _ _).trans (max_le ha hb))
        (fun r a _ ha ↦ by
          change HahnSeries.valuation ℚ ℚ ((r : HahnSeries ℚ ℚ) * (a : HahnSeries ℚ ℚ)) ≤ M
          rw [Valuation.map_mul]; exact mul_le_of_le_one_of_le r.2 ha) hw
      intro t ht
      by_cases ht0 : t = 0
      · rw [ht0, ZeroMemClass.coe_zero, map_zero]; exact bot_le
      · exact Finset.le_max' vals _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ht, ht0⟩))
    let y : W := ⟨HahnSeries.single (q / 2) (1 : ℚ), single_mem_hahnRatInteger (by linarith)⟩
    have hy_max : y ∈ IsLocalRing.maximalIdeal W := by
      rw [mem_maximalIdeal_hahnRatInteger_iff]
      change HahnSeries.valuation ℚ ℚ (HahnSeries.single (q / 2) (1 : ℚ)) < 1
      rw [HahnSeries.valuation_single _ one_ne_zero, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      linarith
    have hyle := hspan_le y (hT.symm ▸ hy_max)
    change HahnSeries.valuation ℚ ℚ (HahnSeries.single (q / 2) (1 : ℚ)) ≤ M at hyle
    rw [HahnSeries.valuation_single _ one_ne_zero, hq_exp, WithZero.exp_le_exp] at hyle
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hT0 : ∀ t ∈ (T : Set W), t ∈ (⊥ : Ideal W) := fun t ht ↦ by
      by_contra ht0
      have htS : t ∈ S := Finset.mem_filter.mpr ⟨ht, fun h0 ↦ ht0 (h0 ▸ (⊥ : Ideal W).zero_mem)⟩
      rw [hS] at htS
      exact Finset.notMem_empty t htS
    exact hahnRatOne_ne_zero (Ideal.mem_bot.mp ((hT ▸ Ideal.span_le.mpr hT0)
      hahnRatOne_mem_maximalIdeal))

private lemma hahnPoly_not_isNoetherianRing : ¬ IsNoetherianRing HahnPoly :=
  fun _ ↦ hahnPolyQ_not_fg (IsNoetherian.noetherian hahnPolyQ)

private lemma hahnPoly_one_mem_of_le_smul {J : Ideal HahnPoly}
    (hJ_ne : Polynomial.C hahnRatOne ∈ J)
    (hlift : ∀ (a b : HahnPoly) (h : Polynomial (HahnSeries ℚ ℚ)),
      a ≠ 0 → (∀ u ∈ J, ∃ r, b * u = a * r) →
      Polynomial.mapRingHom (algebraMap HahnW (HahnSeries ℚ ℚ)) b =
        Polynomial.mapRingHom (algebraMap HahnW (HahnSeries ℚ ℚ)) a * h →
      ∀ n : ℕ, h.coeff n ∈ HahnW)
    {c : HahnPolyFrac}
    (hc : Submodule.map (Algebra.linearMap HahnPoly HahnPolyFrac) J ≤
      c • (1 : Submodule HahnPoly HahnPolyFrac)) :
    (1 : HahnPolyFrac) ∈ c • (1 : Submodule HahnPoly HahnPolyFrac) := by
  let F := HahnSeries ℚ ℚ
  let polyMap := Polynomial.mapRingHom (algebraMap HahnW F)
  have hpolyInj : Function.Injective polyMap :=
    Polynomial.map_injective _ (Valuation.integer.integers _).hom_inj
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, Submodule.zero_eq_bot, le_bot_iff] at hc
    have hmem : algebraMap HahnPoly HahnPolyFrac (Polynomial.C hahnRatOne) ∈
        (⊥ : Submodule HahnPoly HahnPolyFrac) := hc ▸ Submodule.mem_map_of_mem hJ_ne
    rw [Submodule.mem_bot] at hmem
    exact hahnRatOne_ne_zero (Polynomial.C_eq_zero.mp
      (IsFractionRing.injective HahnPoly HahnPolyFrac (hmem.trans (_root_.map_zero _).symm)))
  obtain ⟨a, b, hbmem, hcab⟩ := IsFractionRing.div_surjective HahnPoly c
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hbmem
  have ha0 : a ≠ 0 := by
    rintro rfl; rw [_root_.map_zero, zero_div] at hcab; exact hc0 hcab.symm
  have hmul : ∀ u ∈ J, ∃ r : HahnPoly, b * u = a * r := fun u hu ↦ by
    obtain ⟨y, hy1, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ c 1).mp
      (hc (Submodule.mem_map_of_mem hu))
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hy1
    refine ⟨r, IsFractionRing.injective HahnPoly HahnPolyFrac ?_⟩
    have hbK : algebraMap HahnPoly HahnPolyFrac b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective HahnPoly HahnPolyFrac)).mpr hb0
    have heq : algebraMap HahnPoly HahnPolyFrac u =
        (algebraMap HahnPoly HahnPolyFrac a / algebraMap HahnPoly HahnPolyFrac b) *
          algebraMap HahnPoly HahnPolyFrac r := by
      calc algebraMap HahnPoly HahnPolyFrac u = Algebra.linearMap HahnPoly HahnPolyFrac u := rfl
        _ = c • algebraMap HahnPoly HahnPolyFrac r := hy.symm
        _ = (algebraMap HahnPoly HahnPolyFrac a / algebraMap HahnPoly HahnPolyFrac b) *
              algebraMap HahnPoly HahnPolyFrac r := by rw [← hcab]; rfl
    rw [_root_.map_mul, _root_.map_mul, heq]
    field_simp [hbK]
  obtain ⟨r₁, hr₁⟩ := hmul (Polynomial.C hahnRatOne) hJ_ne
  have hdvd : polyMap a ∣ polyMap b := by
    have h1 : polyMap (b * Polynomial.C hahnRatOne) = polyMap (a * r₁) := congrArg polyMap hr₁
    rw [RingHom.map_mul, RingHom.map_mul] at h1
    dsimp only [polyMap] at h1
    rw [Polynomial.coe_mapRingHom, Polynomial.map_C] at h1
    have hu : IsUnit (Polynomial.C ((algebraMap HahnW F) hahnRatOne)) :=
      (IsUnit.mk0 ((algebraMap HahnW F) hahnRatOne)
        fun h ↦ hahnRatOne_ne_zero (Subtype.ext h)).map Polynomial.C
    exact hu.dvd_mul_right.mp ⟨polyMap r₁, h1⟩
  obtain ⟨h, hh⟩ := hdvd
  have hLifts : h ∈ Polynomial.lifts (algebraMap HahnW F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n ↦ ⟨⟨h.coeff n, hlift a b h ha0 hmul hh n⟩, rfl⟩
  obtain ⟨h₀, hh₀⟩ := hLifts
  have hb_eq : b = a * h₀ := hpolyInj (by
    rw [RingHom.map_mul, hh]
    change polyMap a * h = polyMap a * polyMap h₀
    rw [← hh₀])
  refine (Submodule.mem_smul_iff_inv_mul_mem hc0).mpr (Submodule.mem_one.mpr ⟨h₀, Eq.symm ?_⟩)
  have haK0 : algebraMap HahnPoly HahnPolyFrac a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective HahnPoly HahnPolyFrac)).mpr ha0
  calc c⁻¹ * 1 = algebraMap HahnPoly HahnPolyFrac b / algebraMap HahnPoly HahnPolyFrac a := by
        rw [← hcab, inv_div, mul_one]
    _ = algebraMap HahnPoly HahnPolyFrac h₀ := by
        rw [hb_eq, _root_.map_mul, mul_div_cancel_left₀ _ haK0]

private lemma hahnPolyI_isQuasiIdeal_of_isSemistar
    {s : SemistarOperation (Polynomial (HahnSeries.valuation ℚ ℚ).integer)
      (FractionRing (Polynomial (HahnSeries.valuation ℚ ℚ).integer))}
    (hs : s.IsSemistar) : s.IsQuasiIdeal hahnPolyI := by
  let R := Polynomial (HahnSeries.valuation ℚ ℚ).integer
  let K := FractionRing R
  refine SemistarOperation.isQuasiIdeal_iff_le.mpr fun r hr ↦ ?_
  rw [SemistarOperation.mem_idealClosure_iff] at hr
  have hmapI : Submodule.map (Algebra.linearMap R K) hahnPolyI =
      (algebraMap R K (Polynomial.C hahnRatOne)) • (1 : Submodule R K) := by
    rw [hahnPolyI, Ideal.span, Submodule.map_span, Set.image_singleton,
      Submodule.smul_one_eq_span]
    rfl
  rw [hmapI, s.map_smul, SemistarOperation.isSemistar_iff.mp hs, ← hmapI] at hr
  obtain ⟨p, hpI, hfp⟩ := Submodule.mem_map.mp hr
  exact IsFractionRing.injective R K hfp ▸ hpI

private lemma vSemistarFun_map_hahnPolyQ :
    (1 : HahnPolyFrac) ∈ vSemistarOperation HahnPoly HahnPolyFrac
      (Submodule.map (Algebra.linearMap HahnPoly HahnPolyFrac) hahnPolyQ) := by
  let F := HahnSeries ℚ ℚ; let polyMap := Polynomial.mapRingHom (algebraMap HahnW F)
  have hpolyInj : Function.Injective polyMap :=
    Polynomial.map_injective _ (Valuation.integer.integers _).hom_inj
  rw [vSemistarOperation_apply, vSemistarFun_def, Submodule.mem_iInf]
  intro c; rw [Submodule.mem_iInf]; intro hc
  refine hahnPoly_one_mem_of_le_smul (hahnPolyI_le_hahnPolyQ (Ideal.mem_span_singleton_self _))
    (fun a b h ha0 hmul hh n ↦ mem_hahnRatInteger_of_forall_maximalIdeal_mul fun m hm ↦ ?_) hc
  obtain ⟨rm, hrm⟩ := hmul (Polynomial.C m) (Ideal.mem_map_of_mem _ hm)
  have hF : polyMap a * (h * Polynomial.C (m : F)) = polyMap a * polyMap rm := by
    calc polyMap a * (h * Polynomial.C (m : F)) = (polyMap a * h) * Polynomial.C (m : F) := by ring
      _ = polyMap b * Polynomial.C ((algebraMap HahnW F) m) := by rw [← hh]; rfl
      _ = polyMap (b * Polynomial.C m) := by
        simp only [polyMap, Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C]
      _ = polyMap (a * rm) := by rw [hrm]
      _ = polyMap a * polyMap rm := RingHom.map_mul polyMap a rm
  have haF : polyMap a ≠ 0 := (map_ne_zero_iff polyMap hpolyInj).mpr ha0
  have heq := congrArg (fun p : Polynomial F ↦ p.coeff n) (mul_left_cancel₀ haF hF)
  rw [Polynomial.coeff_mul_C] at heq; rw [heq]
  simp only [polyMap, Polynomial.coe_mapRingHom, Polynomial.coeff_map]; exact (rm.coeff n).2

end HahnPolyInfrastructure

section SemistarMinimalPrimesSeparation

private noncomputable def sepStarFun (E : Submodule HahnPoly HahnPolyFrac) :
    Submodule HahnPoly HahnPolyFrac :=
  let mapP := Submodule.map (Algebra.linearMap HahnPoly HahnPolyFrac) hahnPolyP
  (⨅ (c : HahnPolyFrac) (_ : E ≤ c • mapP), c • mapP) ⊓ vSemistarOperation HahnPoly HahnPolyFrac E

private noncomputable def sepStarOp : SemistarOperation HahnPoly HahnPolyFrac where
  toClosureOperator := ClosureOperator.mk' sepStarFun
    (fun _ _ hEF ↦ inf_le_inf (iInf₂_mono' fun c hc ↦ ⟨c, hEF.trans hc, le_rfl⟩)
      ((vSemistarOperation HahnPoly HahnPolyFrac).mono hEF))
    (fun E ↦ le_inf (le_iInf₂ fun _ hc ↦ hc) ((vSemistarOperation HahnPoly HahnPolyFrac).le_self E))
    (fun E ↦ inf_le_inf
      (le_iInf₂ fun c hc ↦ iInf₂_le c ((inf_le_left : sepStarFun E ≤ _).trans (iInf₂_le c hc)))
      (((vSemistarOperation HahnPoly HahnPolyFrac).mono inf_le_right).trans_eq
        ((vSemistarOperation HahnPoly HahnPolyFrac).idempotent E)))
  map_bot' :=
    le_bot_iff.mp (inf_le_right.trans_eq (vSemistarOperation HahnPoly HahnPolyFrac).map_bot)
  map_smul' x E := by
    let mapP := Submodule.map (Algebra.linearMap HahnPoly HahnPolyFrac) hahnPolyP
    let s1 : Submodule HahnPoly HahnPolyFrac → Submodule HahnPoly HahnPolyFrac :=
      fun A ↦ ⨅ (c : HahnPolyFrac) (_ : A ≤ c • mapP), c • mapP
    change sepStarFun (x • E) = x • sepStarFun E
    by_cases hx : x = 0
    · have hbot : sepStarFun ⊥ = ⊥ :=
        le_bot_iff.mp (inf_le_right.trans_eq (vSemistarOperation HahnPoly HahnPolyFrac).map_bot)
      rw [hx, zero_smul, Submodule.zero_eq_bot, hbot, zero_smul, Submodule.zero_eq_bot]
    · have hle : ∀ (a : HahnPolyFrac) (_ : a ≠ 0) (A : Submodule HahnPoly HahnPolyFrac),
          a • s1 A ≤ s1 (a • A) := fun a ha A ↦ le_iInf₂ fun y hy ↦ by
        have hAy : A ≤ (a⁻¹ * y) • mapP := fun z hz ↦ by
          simpa only [← mul_smul, inv_mul_cancel₀ ha, one_smul] using
            Submodule.smul_mem_pointwise_smul (a • z) a⁻¹ (y • mapP)
              (hy (Submodule.smul_mem_pointwise_smul z a A hz))
        calc a • s1 A ≤ a • ((a⁻¹ * y) • mapP) := smul_mono_right a (iInf₂_le (a⁻¹ * y) hAy)
          _ = y • mapP := by rw [← mul_smul, mul_inv_cancel_left₀ ha]
      have hs1 : s1 (x • E) = x • s1 E := le_antisymm (by
        have hinv := hle x⁻¹ (inv_ne_zero hx) (x • E)
        rw [← mul_smul, inv_mul_cancel₀ hx, one_smul] at hinv
        calc s1 (x • E) = x • (x⁻¹ • s1 (x • E)) := by rw [← mul_smul, mul_inv_cancel₀ hx, one_smul]
          _ ≤ x • s1 E := smul_mono_right x hinv) (hle x hx E)
      have hsmul_inf : x • (s1 E ⊓ vSemistarOperation HahnPoly HahnPolyFrac E) =
          (x • s1 E) ⊓ (x • vSemistarOperation HahnPoly HahnPolyFrac E) :=
        le_antisymm (le_inf (smul_mono_right x inf_le_left) (smul_mono_right x inf_le_right))
          fun z ⟨hzA, hzB⟩ ↦ (Submodule.mem_smul_iff_inv_mul_mem hx).mpr
            ⟨(Submodule.mem_smul_iff_inv_mul_mem hx).mp hzA,
              (Submodule.mem_smul_iff_inv_mul_mem hx).mp hzB⟩
      change s1 (x • E) ⊓ vSemistarOperation HahnPoly HahnPolyFrac (x • E) =
        x • (s1 E ⊓ vSemistarOperation HahnPoly HahnPolyFrac E)
      rw [hs1, (vSemistarOperation HahnPoly HahnPolyFrac).map_smul x E, hsmul_inf]

/-- Comparison lemma separating `PaperLib`'s `s.semistarMinimalPrimes I` from Sahandi's
`starMin s I`: unlike `starMin_subset_minimalPrimes_idealClosure` (which holds unconditionally),
without `s.IsFinitary` the inclusion `s.semistarMinimalPrimes I ⊆ (s.idealClosure I).minimalPrimes`
can fail even when `s.IsSemistar`. -/
theorem exists_not_semistarMinimalPrimes_subset_minimalPrimes_idealClosure :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R)
      (K : Type) (_ : Field K) (_ : Algebra R K) (_ : IsFractionRing R K)
      (s : SemistarOperation R K) (I : Ideal R),
      s.IsSemistar ∧ ¬ (s.semistarMinimalPrimes I ⊆ (s.idealClosure I).minimalPrimes) := by
  classical
  let s := sepStarOp
  have hs_star : s.IsSemistar := by
    rw [SemistarOperation.isSemistar_iff]
    exact le_antisymm (inf_le_right.trans_eq vSemistarOperation_one_eq_one) (s.le_self 1)
  have hP_q : s.IsQuasiIdeal hahnPolyP := by
    refine SemistarOperation.isQuasiIdeal_iff_le.mpr fun r hr ↦ ?_
    rw [SemistarOperation.mem_idealClosure_iff] at hr
    have h1 : sepStarFun (Submodule.map (Algebra.linearMap HahnPoly HahnPolyFrac) hahnPolyP) ≤
        (1 : HahnPolyFrac) • Submodule.map (Algebra.linearMap HahnPoly HahnPolyFrac) hahnPolyP :=
      inf_le_left.trans (iInf₂_le (1 : HahnPolyFrac) (by rw [one_smul]))
    rw [one_smul] at h1
    obtain ⟨p, hpP, hfp⟩ := Submodule.mem_map.mp (h1 hr)
    exact IsFractionRing.injective HahnPoly HahnPolyFrac hfp ▸ hpP
  have hI_q : s.IsQuasiIdeal hahnPolyI := hahnPolyI_isQuasiIdeal_of_isSemistar hs_star
  have hQ_not_q : ¬ s.IsQuasiIdeal hahnPolyQ := by
    intro hQq
    have hX_s : algebraMap HahnPoly HahnPolyFrac Polynomial.X ∈
        sepStarFun (Submodule.map (Algebra.linearMap HahnPoly HahnPolyFrac) hahnPolyQ) := by
      refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
      · rw [Submodule.mem_iInf]; intro c; rw [Submodule.mem_iInf]; intro hc
        have hP_le_one : Submodule.map (Algebra.linearMap HahnPoly HahnPolyFrac) hahnPolyP ≤
            (1 : Submodule HahnPoly HahnPolyFrac) :=
          (Submodule.map_mono le_top).trans (by rw [Submodule.map_top, Submodule.one_eq_range])
        have h1c : (1 : HahnPolyFrac) ∈ c • (1 : Submodule HahnPoly HahnPolyFrac) := by
          have hv1 := vSemistarFun_map_hahnPolyQ
          rw [vSemistarOperation_apply, vSemistarFun_def, Submodule.mem_iInf] at hv1
          exact (Submodule.mem_iInf _).mp (hv1 c) (hc.trans (smul_mono_right c hP_le_one))
        have hc0 : c ≠ 0 := by rintro rfl; simp at h1c
        obtain ⟨r, hr⟩ := Submodule.mem_one.mp ((Submodule.mem_smul_iff_inv_mul_mem hc0).mp h1c)
        refine (Submodule.mem_smul_iff_inv_mul_mem hc0).mpr ?_
        have hr' : c⁻¹ * (1 : HahnPolyFrac) = algebraMap HahnPoly HahnPolyFrac r := by
          simpa only [Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one] using hr.symm
        have hmul : c⁻¹ * algebraMap HahnPoly HahnPolyFrac Polynomial.X =
            algebraMap HahnPoly HahnPolyFrac (Polynomial.X * r) := by
          have hmul' := congrArg (· * algebraMap HahnPoly HahnPolyFrac Polynomial.X) hr'
          simpa only [mul_one, _root_.map_mul, mul_comm] using hmul'
        rw [hmul]
        exact Submodule.mem_map_of_mem
          (hahnPolyP.mul_mem_right r (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
      · have hXv := (vSemistarOperation HahnPoly HahnPolyFrac
          (Submodule.map (Algebra.linearMap HahnPoly HahnPolyFrac) hahnPolyQ)).smul_mem
            Polynomial.X vSemistarFun_map_hahnPolyQ
        simpa only [Algebra.smul_def, mul_one] using hXv
    have hXQ : Polynomial.X ∈ hahnPolyQ := by
      rw [← SemistarOperation.isQuasiIdeal_iff.mp hQq, SemistarOperation.mem_idealClosure_iff]
      exact hX_s
    exact hahnPolyQ_lt_hahnPolyP.not_ge
      (sup_le le_rfl (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hXQ)))
  have hP_mem : hahnPolyP ∈ s.semistarMinimalPrimes hahnPolyI := by
    rw [SemistarOperation.mem_semistarMinimalPrimes_iff]
    refine ⟨⟨hahnPolyP_isPrime, hP_q, hahnPolyI_le_hahnPolyQ.trans hahnPolyQ_lt_hahnPolyP.le⟩,
      fun P' ⟨hP'p, hP'q, hIP'⟩ hP'P ↦ ?_⟩
    have hQP' := hahnPolyQ_le_of_isPrime_of_hahnPolyI_le hP'p hIP'
    by_contra hnot
    have hP'Q_lt : hahnPolyQ < P' := hQP'.lt_of_ne fun h ↦ hQ_not_q (h ▸ hP'q)
    obtain ⟨f0, hf0P', hf0Q⟩ := IsConcreteLE.exists_of_lt hP'Q_lt
    have hex : ∃ n : ℕ, ∃ f : HahnPoly, f.natDegree = n ∧ f ∈ P' ∧ f ∉ hahnPolyQ :=
      ⟨f0.natDegree, f0, rfl, hf0P', hf0Q⟩
    obtain ⟨f, hfm, hfP', hfQ⟩ := Nat.find_spec hex
    have hfc0 : Polynomial.C (f.coeff 0) ∈ hahnPolyQ :=
      Ideal.mem_map_of_mem _ ((mem_hahnPolyP_iff f).mp (hP'P hfP'))
    have hXdiv : Polynomial.X * f.divX ∈ P' := by
      have heq := Polynomial.X_mul_divX_add f
      rw [← add_sub_cancel_right (Polynomial.X * f.divX) (Polynomial.C (f.coeff 0)), heq]
      exact P'.sub_mem hfP' (hQP' hfc0)
    rcases hP'p.mem_or_mem hXdiv with hXP' | hdivP'
    · exact hnot (sup_le hQP' (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hXP')))
    · have hdivQ : f.divX ∉ hahnPolyQ := fun hq ↦ hfQ <| by
        rw [← Polynomial.X_mul_divX_add f]
        exact hahnPolyQ.add_mem (hahnPolyQ.mul_mem_left _ hq) hfc0
      have hdiv0 : f.divX ≠ 0 := fun h0 ↦ hdivQ (h0 ▸ hahnPolyQ.zero_mem)
      have hdeg : f.divX.natDegree < Nat.find hex := by
        have hdeg_f : f.natDegree = (Polynomial.X * f.divX + Polynomial.C (f.coeff 0)).natDegree :=
          congrArg Polynomial.natDegree (Polynomial.X_mul_divX_add f).symm
        rw [← hfm, hdeg_f, Polynomial.natDegree_add_C, Polynomial.natDegree_X_mul hdiv0]
        exact Nat.lt_succ_self _
      exact Nat.find_min hex hdeg ⟨f.divX, rfl, hdivP', hdivQ⟩
  refine ⟨HahnPoly, inferInstance, inferInstance, HahnPolyFrac, inferInstance, inferInstance,
    inferInstance, s, hahnPolyI, hs_star, fun hsub ↦ ?_⟩
  have hP_min_I := hsub hP_mem
  rw [SemistarOperation.isQuasiIdeal_iff.mp hI_q] at hP_min_I
  exact hahnPolyQ_lt_hahnPolyP.not_ge
    (hP_min_I.2 ⟨hahnPolyQ_isPrime, hahnPolyI_le_hahnPolyQ⟩ hahnPolyQ_lt_hahnPolyP.le)

end SemistarMinimalPrimesSeparation

section Witnesses

/-- Joint intended-domain non-vacuity witness for minimal-prime finiteness: on the non-Noetherian
polynomial domain `R = W[X]` over `W = (HahnSeries.valuation ℚ ℚ).integer`, with the nontrivial
finitary semistar operation `s = tSemistarOperation R K`, the nonzero proper ideal `I = (C(t))` is
a quasi-$t$-ideal whose unique minimal prime `Q = 𝔪_W[X]` is not finitely generated, yet all
finiteness hypotheses hold simultaneously. -/
theorem exists_nonNoetherian_theorem_gh_witness :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R)
      (K : Type) (_ : Field K) (_ : Algebra R K) (_ : IsFractionRing R K)
      (s : SemistarOperation R K) (I : Ideal R),
      ¬ IsNoetherianRing R ∧ s ≠ ⊥ ∧ s.IsFinitary ∧ I ≠ ⊥ ∧ I ≠ ⊤ ∧ s.IsQuasiIdeal I ∧
        I.minimalPrimes.Nonempty ∧ (∀ P ∈ I.minimalPrimes, ¬ P.FG) ∧
        (∀ P ∈ I.minimalPrimes, ∃ L : Ideal R,
          s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) L) ∧ P = L.radical) := by
  let F := HahnSeries ℚ ℚ
  let t := tSemistarOperation HahnPoly HahnPolyFrac
  have hI0 : hahnPolyI ≠ ⊥ := fun h0 ↦ hahnRatOne_ne_zero (Polynomial.C_eq_zero.mp
    (Ideal.mem_bot.mp (h0 ▸ Ideal.mem_span_singleton_self _)))
  have hItop : hahnPolyI ≠ ⊤ := fun htop ↦
    hahnPolyQ_isPrime.ne_top (top_le_iff.mp (htop ▸ hahnPolyI_le_hahnPolyQ))
  have ht_ne : t ≠ ⊥ := by
    intro hbot
    let J : Ideal HahnPoly := Ideal.span {Polynomial.C hahnRatOne, Polynomial.X}
    have hJC : Polynomial.C hahnRatOne ∈ J := Ideal.subset_span (Set.mem_insert _ _)
    have hJX : Polynomial.X ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    let polyMap := Polynomial.mapRingHom (algebraMap HahnW F)
    have hpolyInj : Function.Injective polyMap :=
      Polynomial.map_injective _ (Valuation.integer.integers _).hom_inj
    have hJfg : (Submodule.map (Algebra.linearMap HahnPoly HahnPolyFrac) J).FG := by
      classical
      exact Submodule.FG.map _ ⟨{Polynomial.C hahnRatOne, Polynomial.X}, by simp [J]⟩
    have h1_in : (1 : HahnPolyFrac) ∈
        t (Submodule.map (Algebra.linearMap HahnPoly HahnPolyFrac) J) := by
      dsimp only [t]
      rw [tSemistarOperation_def, SemistarOperation.finitary_apply_of_fg _ hJfg,
        vSemistarOperation_apply,
        vSemistarFun_def, Submodule.mem_iInf]
      intro c
      rw [Submodule.mem_iInf]
      refine hahnPoly_one_mem_of_le_smul hJC (fun a b h ha0 hmul hh n ↦ ?_)
      obtain ⟨r₂, hr₂⟩ := hmul Polynomial.X hJX
      have haF : polyMap a ≠ 0 := (map_ne_zero_iff polyMap hpolyInj).mpr ha0
      have hF : polyMap a * (h * Polynomial.X) = polyMap a * polyMap r₂ := by
        calc polyMap a * (h * Polynomial.X) = (polyMap a * h) * Polynomial.X := by ring
          _ = polyMap b * Polynomial.X := by rw [← hh]
          _ = polyMap (b * Polynomial.X) := by
            simp only [polyMap, Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_X]
          _ = polyMap (a * r₂) := by rw [hr₂]
          _ = polyMap a * polyMap r₂ := RingHom.map_mul polyMap a r₂
      have hnc := congrArg (fun p : Polynomial F ↦ p.coeff (n + 1)) (mul_left_cancel₀ haF hF)
      rw [Polynomial.coeff_mul_X] at hnc
      have hnc' : (polyMap r₂).coeff (n + 1) = (algebraMap HahnW F) (r₂.coeff (n + 1)) := by
        simp only [polyMap, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
      rw [hnc, hnc']
      exact (r₂.coeff (n + 1)).2
    rw [hbot, SemistarOperation.bot_apply] at h1_in
    obtain ⟨u, huJ, hu1⟩ := Submodule.mem_map.mp h1_in
    have h1J : (1 : HahnPoly) ∈ J :=
      (IsFractionRing.injective HahnPoly HahnPolyFrac (hu1.trans (_root_.map_one _).symm)) ▸ huJ
    exact hahnPolyP_isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (Ideal.span_le.mpr (by
      rintro x (rfl | rfl)
      · exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hahnRatOne_mem_maximalIdeal)
      · exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self Polynomial.X)) h1J))
  have hIq : t.IsQuasiIdeal hahnPolyI :=
    hahnPolyI_isQuasiIdeal_of_isSemistar isSemistar_tSemistarOperation
  have hIrad : hahnPolyI.radical = hahnPolyQ := by
    rw [← Ideal.sInf_minimalPrimes, hahnPolyI_minimalPrimes_eq_singleton, sInf_singleton]
  refine ⟨HahnPoly, inferInstance, inferInstance, HahnPolyFrac, inferInstance, inferInstance,
    inferInstance, t, hahnPolyI, hahnPoly_not_isNoetherianRing, ht_ne,
    isFinitary_tSemistarOperation, hI0, hItop, hIq, ⟨hahnPolyQ, hahnPolyQ_mem_minimalPrimes⟩,
    ?_, ?_⟩
  · intro P hP
    rw [hahnPolyI_minimalPrimes_eq_singleton, Set.mem_singleton_iff] at hP
    exact hP ▸ hahnPolyQ_not_fg
  · intro P hP
    rw [hahnPolyI_minimalPrimes_eq_singleton, Set.mem_singleton_iff] at hP
    refine ⟨hahnPolyI, SemistarOperation.IsSemistarFinite.of_fg t (Submodule.FG.map _
      (Submodule.fg_span_singleton _)), hP ▸ hIrad.symm⟩

end Witnesses

section Corollary26Witness

private def intAddXRatPolySubring : Subring (Polynomial ℚ) where
  carrier := { f : Polynomial ℚ | ∃ n : ℤ, f.coeff 0 = n }
  mul_mem' := by rintro a b ⟨m, hm⟩ ⟨n, hn⟩; exact ⟨m * n, by simp [hm, hn]⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by rintro a b ⟨m, hm⟩ ⟨n, hn⟩; exact ⟨m + n, by simp [hm, hn]⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by rintro a ⟨m, hm⟩; exact ⟨-m, by simp [hm]⟩

private lemma isFractionRing_intAddXRatPoly :
    IsFractionRing intAddXRatPolySubring (FractionRing (Polynomial ℚ)) := by
  let R := intAddXRatPolySubring
  let K := FractionRing (Polynomial ℚ)
  have hinj : Function.Injective (algebraMap R K) :=
    (IsFractionRing.injective (Polynomial ℚ) K).comp Subtype.val_injective
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr hinj
  refine IsFractionRing.of_field R K fun z ↦ ?_
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (Polynomial ℚ) z
  refine ⟨⟨Polynomial.X * a, ⟨0, by simp⟩⟩, ⟨Polynomial.X * b, ⟨0, by simp⟩⟩, ?_⟩
  have hXK0 : algebraMap (Polynomial ℚ) K Polynomial.X ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) K)).mpr Polynomial.X_ne_zero
  change algebraMap (Polynomial ℚ) K a / algebraMap (Polynomial ℚ) K b =
    algebraMap (Polynomial ℚ) K (Polynomial.X * a) /
      algebraMap (Polynomial ℚ) K (Polynomial.X * b)
  rw [map_mul, map_mul, mul_div_mul_left _ _ hXK0]

/-- Concrete intended-domain non-vacuity witness: on the non-Noetherian domain
$R = \mathbb{Z} + X\mathbb{Q}[X]$ inside $K = \mathrm{Frac}(\mathbb{Q}[X])$ with the Noetherian
overring $S = \mathbb{Q}[X]$, the non-finitely-generated ideal $I = X\mathbb{Q}[X]$ satisfies
$(IS) \cap R = I$, so `I.minimalPrimes` is finite. -/
theorem exists_nonNoetherian_subalgebra_minimalPrimes_witness :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R)
      (K : Type) (_ : Field K) (_ : Algebra R K) (_ : IsFractionRing R K)
      (S : Subalgebra R K) (_ : IsNoetherianRing S) (I : Ideal R),
      ¬ IsNoetherianRing R ∧ I ≠ ⊥ ∧ I ≠ ⊤ ∧ ¬ I.FG ∧
        (I.map (algebraMap R S)).comap (algebraMap R S) = I := by
  let R := intAddXRatPolySubring
  let K := FractionRing (Polynomial ℚ)
  have : IsFractionRing R K := isFractionRing_intAddXRatPoly
  let f : Polynomial ℚ →ₐ[R] K :=
    { toRingHom := algebraMap (Polynomial ℚ) K, commutes' := fun _ ↦ rfl }
  let S : Subalgebra R K := f.range
  let heq : Polynomial ℚ ≃+* S :=
    RingEquiv.ofBijective (f.rangeRestrict : Polynomial ℚ →+* S)
      ⟨fun _ _ h ↦ IsFractionRing.injective (Polynomial ℚ) K (congrArg Subtype.val h),
        fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
  have : IsNoetherianRing S := isNoetherianRing_of_ringEquiv (Polynomial ℚ) heq
  let I : Ideal R :=
    { carrier := { p : R | p.1.coeff 0 = 0 }
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ by
        simp only [Set.mem_ofPred_eq, Subring.coe_add, Polynomial.coeff_add] at ha hb ⊢
        rw [ha, hb, add_zero]
      smul_mem' := fun r a ha ↦ by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul,
          Polynomial.mul_coeff_zero] at ha ⊢
        rw [ha, mul_zero] }
  have hI_not_fg : ¬ I.FG := by
    intro ⟨T, hT⟩
    let halfPow : ℕ → R := fun n ↦
      ⟨Polynomial.C ((1 : ℚ) / 2 ^ n) * Polynomial.X, ⟨0, by simp⟩⟩
    have hmem : ∀ n : ℕ, halfPow n ∈ I := fun n ↦ by
      change ((halfPow n).1).coeff 0 = 0; simp [halfPow]
    have hcoeff1 : ∀ n : ℕ, (halfPow n).1.coeff 1 = 1 / 2 ^ n := fun n ↦ by simp [halfPow]
    let D : ℕ := T.attach.prod fun t ↦ if t.1.1.coeff 1 = 0 then 1 else (t.1.1.coeff 1).den
    have hDpos : 0 < D := Nat.pos_of_ne_zero <| (Finset.prod_ne_zero_iff).mpr fun t _ ↦ by
      split_ifs <;> [exact one_ne_zero; exact (t.1.1.coeff 1).den_nz]
    have hmul_int : ∀ p ∈ Ideal.span (T : Set R), ∃ k : ℤ, (p.1.coeff 1) * D = k := by
      intro p hp
      refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hp
      · intro t ht
        by_cases ht0 : t.1.coeff 1 = 0
        · exact ⟨0, by simp [ht0]⟩
        · have hdvd := Finset.dvd_prod_of_mem
            (fun u : T ↦ if u.1.1.coeff 1 = 0 then 1 else (u.1.1.coeff 1).den)
            (Finset.mem_attach T ⟨t, ht⟩)
          simp only [ht0, ↓reduceIte] at hdvd
          obtain ⟨q, hq⟩ := hdvd
          have hD_eq : D = (t.1.coeff 1).den * q := hq
          refine ⟨(t.1.coeff 1).num * (q : ℤ), ?_⟩
          rw [hD_eq, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]; push_cast; ring
      · rintro a b _ _ ⟨ka, hka⟩ ⟨kb, hkb⟩
        exact ⟨ka + kb, by
          rw [Subring.coe_add, Polynomial.coeff_add, add_mul, hka, hkb]; push_cast; rfl⟩
      · rintro r a ha ⟨ka, hka⟩
        obtain ⟨n, hn⟩ := r.2
        refine ⟨n * ka, ?_⟩
        have h1 : (r.1 * a.1).coeff 1 = r.1.coeff 0 * a.1.coeff 1 + r.1.coeff 1 * a.1.coeff 0 := by
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
            Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
        have ha0 : a.1.coeff 0 = 0 := (hT.symm ▸ ha : a ∈ I)
        rw [smul_eq_mul, Subring.coe_mul, h1, ha0, mul_zero, add_zero, hn, mul_assoc, hka]
        push_cast; ring
    obtain ⟨k, hk⟩ := hmul_int (halfPow (D + 1)) (hT.symm ▸ hmem (D + 1))
    rw [hcoeff1] at hk
    have hpow_le : (D : ℚ) < (2 : ℚ) ^ (D + 1) := by
      have hnat : D < 2 ^ (D + 1) := (Nat.lt_two_pow_self).trans
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self D))
      exact_mod_cast hnat
    have hk0 : k ≠ 0 := by
      rintro rfl; rw [Int.cast_zero, mul_eq_zero] at hk
      rcases hk with h0 | h0
      · exact (one_div_ne_zero (pow_ne_zero _ (by norm_num))) h0
      · exact hDpos.ne' (Nat.cast_eq_zero.mp h0)
    have hk1 : (1 : ℚ) ≤ |(k : ℚ)| := by
      have hk_abs : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      exact_mod_cast hk_abs
    have hlt1 : |(1 / (2 : ℚ) ^ (D + 1)) * (D : ℚ)| < 1 := by
      rw [abs_of_pos (by positivity), one_div, inv_mul_lt_one₀ (by positivity)]
      exact hpow_le
    rw [hk] at hlt1; linarith
  have hnot_noeth : ¬ IsNoetherianRing R := fun _ ↦ hI_not_fg (IsNoetherian.noetherian I)
  have hI0 : I ≠ ⊥ := fun hbot ↦ by
    have hX : (⟨Polynomial.X, ⟨0, by simp⟩⟩ : R) ∈ I := by
      change Polynomial.X.coeff 0 = 0; exact Polynomial.coeff_X_zero
    rw [hbot, Ideal.mem_bot, Subtype.ext_iff] at hX; exact Polynomial.X_ne_zero hX
  have hItop : I ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
    change (1 : Polynomial ℚ).coeff 0 = 0 at h1; simp at h1
  have hcomap : (I.map (algebraMap R S)).comap (algebraMap R S) = I := by
    have hheq : ∀ u : Polynomial ℚ, ((heq u : S) : K) = algebraMap (Polynomial ℚ) K u :=
      fun _ ↦ rfl
    refine le_antisymm (fun p hp ↦ ?_) Ideal.le_comap_map
    rw [Ideal.mem_comap] at hp
    have hmemS : algebraMap R S p ∈ Ideal.span {heq Polynomial.X} := by
      refine Ideal.map_le_iff_le_comap.mpr (fun q hq ↦ ?_) hp
      rw [Ideal.mem_comap, Ideal.mem_span_singleton]
      obtain ⟨g, hg⟩ := Polynomial.X_dvd_iff.mpr hq
      refine ⟨heq g, Subtype.ext ?_⟩
      change (algebraMap R S q : K) = (heq Polynomial.X * heq g : S)
      have hL : (algebraMap R S q : K) = algebraMap (Polynomial ℚ) K q.1 := rfl
      rw [hL, Subalgebra.coe_mul, hheq, hheq, hg, map_mul]
    obtain ⟨gS, hgS⟩ := Ideal.mem_span_singleton.mp hmemS
    obtain ⟨g, rfl⟩ := heq.surjective gS
    have hpeq : p.1 = Polynomial.X * g := by
      apply IsFractionRing.injective (Polynomial ℚ) K
      have hval := congrArg Subtype.val hgS
      have hL : (algebraMap R S p : K) = algebraMap (Polynomial ℚ) K p.1 := rfl
      rw [Subalgebra.coe_mul, hheq, hheq, ← map_mul] at hval; rw [← hL, hval]
    change p.1.coeff 0 = 0; rw [hpeq, Polynomial.coeff_X_mul_zero]
  exact ⟨R, inferInstance, inferInstance, K, inferInstance, inferInstance, inferInstance,
    S, inferInstance, I, hnot_noeth, hI0, hItop, hI_not_fg, hcomap⟩

end Corollary26Witness

end Papers.arxiv_0809_1307
