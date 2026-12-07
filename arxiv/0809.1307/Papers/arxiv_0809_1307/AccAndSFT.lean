module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Papers.arxiv_0809_1307.MinimalPrimes
public import Papers.arxiv_0809_1307.ZeroDivisorAndBoolean
public import TauCeti.RingTheory.HahnSeries.Valuation

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# ACC on Radical Quasi-$\star$-Ideals and $\star$-SFT Rings (`arXiv:0809.1307v2`)

Formalization of the second half of Section 2 of Parviz Sahandi,
*Minimal prime ideals and semistar operations* (`arXiv:0809.1307v2`, submitted `2008-09-08`,
revised `2008-12-08`, `https://arxiv.org/abs/0809.1307`, public domain
`https://creativecommons.org/publicdomain/`), built on `Mathlib`, `TauCeti`,
`PaperLib.RingTheory.Ideal.SemistarOperation.Basic`, `Papers.arxiv_0809_1307.MinimalPrimes`,
and `Papers.arxiv_0809_1307.ZeroDivisorAndBoolean`.

## Main declarations

All declarations live in `namespace Papers.arxiv_0809_1307`:

- **ACC on radical quasi-$\star$-ideals (Proposition 2.10 & Corollary 2.11)**:
  - `IsAccRadicalQuasiIdeal`, `isAccRadicalQuasiIdeal_def`, `isAccRadicalQuasiIdeal_iff`,
    `isAccRadicalQuasiIdeal_iff_chain_stabilizes`, `IsSemistarNoetherian.isAccRadicalQuasiIdeal`
  - `accRadicalQuasiIdeal_tfae`, `isAccRadicalQuasiIdeal_iff_forall_isQuasiPrime`,
    `isAccRadicalQuasiIdeal_iff_forall_isQuasiIdeal`,
    `IsAccRadicalQuasiIdeal.exists_radical_eq_of_isQuasiPrime`,
    `IsAccRadicalQuasiIdeal.exists_isSemistarFinite_radical_eq`
  - `finite_starMin_of_isAccRadicalQuasiIdeal`,
    `finite_semistarMinimalPrimes_of_isAccRadicalQuasiIdeal`,
    `IsAccRadicalQuasiIdeal.finite_minimalPrimes_of_isQuasiIdeal`
- **Classical SFT ideals/rings, $\star$-Noetherian $\implies$ $\star$-SFT, and $\star$-SFT theorems
  (Propositions 2.13, 2.15 & Corollary 2.14)**:
  - `IsSFT`, `isSFT_def`, `isSFT_iff`, `IsSFT.of_fg`, `isSFT_iff_isSemistarSFTIdeal_bot`
  - `IsSFTRing`, `isSFTRing_def`, `isSFTRing_iff`, `isSFTRing_of_isNoetherianRing`,
    `isSFTRing_iff_isSemistarSFTRing_bot`
  - `isSemistarSFTIdeal_iff_finitary`, `isSemistarSFTRing_iff_finitary`, `isQuasiIdeal_of_le`,
    `IsSemistarNoetherian.isSemistarSFTRing`
  - `isSemistarSFTRing_isAccRadicalQuasiIdeal`, `isSemistarSFTRing_toIsAccRadicalQuasiIdeal`
  - `isSemistarSFTRing_finite_minimalPrimes_of_isQuasiIdeal`,
    `isSemistarSFTRing_finite_starMin`, `isSemistarSFTRing_finite_semistarMinimalPrimes`,
    `isQuasiIdeal_finite_minimalPrimes_of_isSemistarSFTRing`,
    `IsSemistarNoetherian.finite_starMin_unconditional`
  - `isSemistarSFTRing_iff_forall_quasiPrime`
- **Structural families and concrete positive/negative separation witnesses**:
  - `IsSemistarNoetherian.of_isNoetherianRing`, `isSemistarSFTRing_of_isNoetherianRing`,
    `isSemistarNoetherian_ofSubalgebra_of_isNoetherianRing`,
    `isSemistarSFTRing_ofSubalgebra_of_isNoetherianRing`,
    `isAccRadicalQuasiIdeal_ofSubalgebra_of_isNoetherianRing`
  - `isSFTRing_int`, `tSemistarOperation_isSemistarSFTRing_int`,
    `tSemistarOperation_isAccRadicalQuasiIdeal_int`,
    `tSemistarOperation_finite_minimalPrimes_of_isQuasiIdeal_int`, `isSFTRing_polynomial_int`,
    `tSemistarOperation_isSemistarSFTRing_polynomial_int`,
    `tSemistarOperation_isAccRadicalQuasiIdeal_polynomial_int`,
    `tSemistarOperation_finite_minimalPrimes_of_isQuasiIdeal_polynomial_int`
  - `exists_nonNoetherian_isSemistarSFTRing_witness`, `not_isSFTRing_hahnRatInteger`,
    `not_isSemistarSFTRing_bot_hahnRatInteger`, `isAccRadicalQuasiIdeal_bot_hahnRatInteger`,
    `not_isAccRadicalQuasiIdeal_bot_mvPolynomial_nat_rat`, `not_isSFTRing_mvPolynomial_nat_rat`,
    `not_isSFTRing_eventConstZModTwo`

## Source correspondence

- `main.tex`:
  - **Proposition 2.10 (lines 395–450)**: `accRadicalQuasiIdeal_tfae`.
  - **Corollary 2.11 (lines 452–460)**:
    `finite_starMin_of_isAccRadicalQuasiIdeal`.
  - **Arnold (1973) SFT definitions & $\star$-Noetherian $\implies$ $\star$-SFT (lines 519–537)**:
    `IsSFT`, `IsSFTRing`, `isSFT_iff_isSemistarSFTIdeal_bot`,
    `isSFTRing_iff_isSemistarSFTRing_bot`, `IsSemistarNoetherian.isSemistarSFTRing`.
  - **Proposition 2.13 (lines 538–549)**: `isSemistarSFTRing_isAccRadicalQuasiIdeal`.
  - **Corollary 2.14 (lines 551–552)**: `isSemistarSFTRing_finite_minimalPrimes_of_isQuasiIdeal`,
    `isSemistarSFTRing_finite_starMin`,
    `isQuasiIdeal_finite_minimalPrimes_of_isSemistarSFTRing`.
  - **Proposition 2.15 (lines 557–580)**: `isSemistarSFTRing_iff_forall_quasiPrime`.

## Formalization notes

- **Proof of Proposition 2.10 (`(3) ⇒ (1)`, line 445)**: the source starts the ascending chain with
  $I_1 = \sqrt{(x)}$ for $0 \neq x \in P$. When $\star$ is not a `(semi)star` operation ($R^\star
  \neq R$), $\sqrt{(x)}$ need not be a quasi-$\star$-ideal (for instance, on $\mathbb{Z}$ with
  $\star = \mathrm{ofSubalgebra}(\mathbb{Z}[1/2])$, $P = (3)$ is a quasi-$\star$-prime and
  $x = 6 \in P \setminus \{0\}$, yet $\sqrt{(6)} = (6)$ satisfies $(6)^\star \cap \mathbb{Z} =
  (3) \neq (6)$). Replacing $I_1$ by $\sqrt{(x)^\star \cap R}$ (or starting from $I_0 = (0)$)
  repairs the chain without altering the statement.
- **Corollary 2.14 (line 551)**: the statement omits repeating the finite-type assumption from
  Proposition 2.13; the conclusion holds both with `s.IsFinitary`
  (`isSemistarSFTRing_finite_minimalPrimes_of_isQuasiIdeal`) and without it
  (`isQuasiIdeal_finite_minimalPrimes_of_isSemistarSFTRing`), since `s.IsSemistarSFTRing`
  transfers to `s.finitary` and every quasi-$s$-ideal is a quasi-$s_f$-ideal.
- **Proof of Proposition 2.15 (line 576)**: $(L_1)^\star (L_1)^\star \subseteq (L_1 L_2)^\star$
  is a typographical slip for $(L_1)^\star (L_2)^\star \subseteq (L_1 L_2)^\star$.
-/

public section

open scoped nonZeroDivisors Pointwise

namespace Papers.arxiv_0809_1307

open PaperLib.RingTheory

section AccRadicalQuasiIdeal

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Proposition 2.10(3)** (`main.tex:402–403`): A domain `R` satisfies the ascending chain
condition on radical quasi-$\star$-ideals for `s : SemistarOperation R K` if the poset of ideals
that are both quasi-$\star$-ideals and radical is `WellFoundedGT`. -/
def IsAccRadicalQuasiIdeal (s : SemistarOperation R K) : Prop :=
  WellFoundedGT { I : Ideal R // s.IsQuasiIdeal I ∧ I.IsRadical }

/-- Definitional unfolding of `IsAccRadicalQuasiIdeal`. -/
theorem isAccRadicalQuasiIdeal_def (s : SemistarOperation R K) :
    IsAccRadicalQuasiIdeal s ↔
      WellFoundedGT { I : Ideal R // s.IsQuasiIdeal I ∧ I.IsRadical } :=
  Iff.rfl

@[simp, grind =] theorem isAccRadicalQuasiIdeal_iff {s : SemistarOperation R K} :
    IsAccRadicalQuasiIdeal s ↔
      WellFoundedGT { I : Ideal R // s.IsQuasiIdeal I ∧ I.IsRadical } :=
  Iff.rfl

/-- `IsAccRadicalQuasiIdeal s` holds iff every monotone `ℕ`-chain of radical quasi-$\star$-ideals
stabilizes. -/
theorem isAccRadicalQuasiIdeal_iff_chain_stabilizes {s : SemistarOperation R K} :
    IsAccRadicalQuasiIdeal s ↔
      ∀ f : ℕ → Ideal R, Monotone f → (∀ n, s.IsQuasiIdeal (f n)) → (∀ n, (f n).IsRadical) →
        ∃ n, ∀ m, n ≤ m → f n = f m := by
  rw [isAccRadicalQuasiIdeal_iff, wellFoundedGT_iff_monotone_chain_condition]
  constructor
  · intro h f hf hq hrad
    obtain ⟨n, hn⟩ := h ⟨fun n ↦ ⟨f n, hq n, hrad n⟩, fun _ _ hle ↦ hf hle⟩
    exact ⟨n, fun m hm ↦ congrArg Subtype.val (hn m hm)⟩
  · intro h a
    obtain ⟨n, hn⟩ :=
      h (fun n ↦ (a n).1) (fun _ _ hle ↦ a.mono hle) (fun n ↦ (a n).2.1) (fun n ↦ (a n).2.2)
    exact ⟨n, fun m hm ↦ Subtype.ext (hn m hm)⟩

/-- Every $\star$-Noetherian domain satisfies the ascending chain condition on radical
quasi-$\star$-ideals. -/
theorem IsSemistarNoetherian.isAccRadicalQuasiIdeal {s : SemistarOperation R K}
    (hN : IsSemistarNoetherian s) : IsAccRadicalQuasiIdeal s := by
  rw [isAccRadicalQuasiIdeal_iff_chain_stabilizes]
  intro f hf hq _
  have hwf : WellFoundedGT { I : Ideal R // s.IsQuasiIdeal I } := isSemistarNoetherian_iff.mp hN
  let chain : ℕ →o { I : Ideal R // s.IsQuasiIdeal I } :=
    ⟨fun n ↦ ⟨f n, hq n⟩, fun _ _ hle ↦ hf hle⟩
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition chain
  exact ⟨n, fun m hm ↦ congrArg Subtype.val (hn m hm)⟩

end AccRadicalQuasiIdeal

section Proposition210AndCorollary211

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

omit [IsDomain R] [IsFractionRing R K] in
private lemma map_ideal_mul (I J : Ideal R) :
    Submodule.map (Algebra.linearMap R K) (I * J) =
      Submodule.map (Algebra.linearMap R K) I * Submodule.map (Algebra.linearMap R K) J :=
  Submodule.map_mul I J (Algebra.ofId R K)

omit [IsDomain R] in
private lemma isRadical_sSup_of_isChain {c : Set (Ideal R)} (hc : c.Nonempty)
    (hch : IsChain (· ≤ ·) c) (hrad : ∀ J ∈ c, J.IsRadical) : (sSup c).IsRadical := by
  intro x ⟨n, hxn⟩
  obtain ⟨J, hJc, hxJ⟩ := (Submodule.mem_sSup_of_directed hc hch.directedOn).mp hxn
  exact le_sSup hJc (hrad J hJc ⟨n, hxJ⟩)

omit [IsDomain R] in
private lemma exists_mem_chain_fg_le {c : Set (Ideal R)} (hc : c.Nonempty)
    (hch : IsChain (· ≤ ·) c) {F : Ideal R} (hFFG : F.FG) (hFc : F ≤ sSup c) :
    ∃ K₀ ∈ c, F ≤ K₀ := by
  classical
  obtain ⟨T, hT⟩ := hFFG
  have hmem : ∀ t : T, ∃ K₀ ∈ c, t.1 ∈ K₀ := fun t ↦
    (Submodule.mem_sSup_of_directed hc hch.directedOn).mp (hFc (hT ▸ Ideal.subset_span t.2))
  choose K₀ hK₀c htK₀ using hmem
  have : Nonempty c := hc.to_subtype
  obtain ⟨⟨M, hMc⟩, hM⟩ := hch.directedOn.directed_val.finset_le
    (T.attach.image fun t ↦ ⟨K₀ t, hK₀c t⟩)
  refine ⟨M, hMc, ?_⟩
  rw [← hT, Ideal.span_le]
  exact fun t ht ↦ hM _ (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach T _, rfl⟩) (htK₀ ⟨t, ht⟩)

private lemma isSemistarFinite_map_mul {s : SemistarOperation R K} (hs : s.IsFinitary)
    {L N : Ideal R}
    (hL : s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) L))
    (hN : s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) N)) :
    s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) (L * N)) := by
  obtain ⟨F₁, hF₁FG, hF₁L, hF₁eq⟩ :=
    (SemistarOperation.isSemistarFinite_map_iff_exists_ideal_fg_le hs L).mp hL
  obtain ⟨F₂, hF₂FG, hF₂N, hF₂eq⟩ :=
    (SemistarOperation.isSemistarFinite_map_iff_exists_ideal_fg_le hs N).mp hN
  refine (SemistarOperation.isSemistarFinite_map_iff_exists_ideal_fg_le hs (L * N)).mpr
    ⟨F₁ * F₂, Ideal.FG.mul hF₁FG hF₂FG, Ideal.mul_mono hF₁L hF₂N, ?_⟩
  rw [map_ideal_mul, map_ideal_mul, ← s.map_mul, hF₁eq, hF₂eq, s.map_mul]

private lemma mul_idealClosure_sup_singleton_le {s : SemistarOperation R K} {P : Ideal R}
    (hPq : s.IsQuasiIdeal P) {a b : R} (hab : a * b ∈ P) :
    s.idealClosure (P ⊔ Ideal.span {a}) * s.idealClosure (P ⊔ Ideal.span {b}) ≤ P := by
  rw [Ideal.mul_le]
  intro x hx y hy
  have hprod_le : (P ⊔ Ideal.span {a}) * (P ⊔ Ideal.span {b}) ≤ P := by
    rw [Ideal.mul_le]
    intro u hu v hv
    rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    obtain ⟨ra, rfl⟩ := Ideal.mem_span_singleton.mp hu₂
    obtain ⟨rb, rfl⟩ := Ideal.mem_span_singleton.mp hv₂
    have h1 : u₁ * (v₁ + b * rb) ∈ P := P.mul_mem_right _ hu₁
    have h2 : a * ra * v₁ ∈ P := P.mul_mem_left _ hv₁
    have h3 : a * ra * (b * rb) ∈ P :=
      (show a * ra * (b * rb) = (a * b) * (ra * rb) by ring) ▸ P.mul_mem_right _ hab
    rw [show (u₁ + a * ra) * (v₁ + b * rb) =
      u₁ * (v₁ + b * rb) + (a * ra * v₁ + a * ra * (b * rb)) by ring]
    exact P.add_mem h1 (P.add_mem h2 h3)
  rw [← SemistarOperation.isQuasiIdeal_iff.mp hPq,
    SemistarOperation.mem_idealClosure_iff, _root_.map_mul]
  have hle :
      s (Submodule.map (Algebra.linearMap R K) (P ⊔ Ideal.span {a})) *
        s (Submodule.map (Algebra.linearMap R K) (P ⊔ Ideal.span {b})) ≤
          s (Submodule.map (Algebra.linearMap R K) P) :=
    (s.le_self _).trans_eq (s.map_mul _ _) |>.trans
      (by rw [← map_ideal_mul]; exact s.mono (Submodule.map_mono hprod_le))
  exact hle (Submodule.mul_mem_mul hx hy)

private lemma mul_radical_idealClosure_sup_singleton_le {s : SemistarOperation R K}
    {P : Ideal R} (hPq : s.IsQuasiIdeal P) (hPrad : P.IsRadical) {a b : R} (hab : a * b ∈ P) :
    (s.idealClosure (P ⊔ Ideal.span {a})).radical *
      (s.idealClosure (P ⊔ Ideal.span {b})).radical ≤ P := by
  rw [Ideal.mul_le]
  intro x ⟨m, hxm⟩ y ⟨n, hyn⟩
  let k := max m n
  have hxk : x ^ k ∈ s.idealClosure (P ⊔ Ideal.span {a}) :=
    (s.idealClosure (P ⊔ Ideal.span {a})).pow_mem_of_pow_mem hxm (le_max_left m n)
  have hyk : y ^ k ∈ s.idealClosure (P ⊔ Ideal.span {b}) :=
    (s.idealClosure (P ⊔ Ideal.span {b})).pow_mem_of_pow_mem hyn (le_max_right m n)
  have hxyk : (x * y) ^ k ∈ P := by
    rw [mul_pow]
    exact mul_idealClosure_sup_singleton_le hPq hab (Ideal.mul_mem_mul hxk hyk)
  exact hPrad ⟨k, hxyk⟩

private lemma acc_one_to_two {s : SemistarOperation R K} (hs : s.IsFinitary)
    (h1 : ∀ P : Ideal R, s.IsQuasiPrime P →
      ∃ L : Ideal R, s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) L) ∧
        P = L.radical)
    {I : Ideal R} (hIq : s.IsQuasiIdeal I) (hIrad : I.IsRadical) :
    ∃ L : Ideal R, s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) L) ∧
      I = L.radical := by
  by_contra hnot
  let 𝒜 : Set (Ideal R) :=
    { J | J.IsRadical ∧ s.IsQuasiIdeal J ∧
      ¬ ∃ L : Ideal R, s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) L) ∧
        J = L.radical }
  have hzorn : ∀ c ⊆ 𝒜, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ 𝒜, ∀ z ∈ c, z ≤ ub := by
    intro c hc𝒜 hch y hy
    have hcne : c.Nonempty := ⟨y, hy⟩
    refine ⟨sSup c, ⟨isRadical_sSup_of_isChain hcne hch fun J hJ ↦ (hc𝒜 hJ).1,
      SemistarOperation.IsQuasiIdeal.sSup_of_isChain hs hcne hch fun J hJ ↦ (hc𝒜 hJ).2.1, ?_⟩,
      fun J hJ ↦ le_sSup hJ⟩
    rintro ⟨L, hLfin, hLrad⟩
    obtain ⟨F, hFFG, hFL, hFeq⟩ :=
      (SemistarOperation.isSemistarFinite_map_iff_exists_ideal_fg_le hs L).mp hLfin
    obtain ⟨J, hJc, hFJ⟩ := exists_mem_chain_fg_le hcne hch hFFG
      (hFL.trans (Ideal.le_radical.trans hLrad.symm.le))
    have hLJ : L ≤ J :=
      (s.le_idealClosure L).trans
        ((by ext r; simp only [SemistarOperation.mem_idealClosure_iff, hFeq] :
          s.idealClosure L = s.idealClosure F).le.trans
          ((s.idealClosure_mono hFJ).trans_eq
            (SemistarOperation.isQuasiIdeal_iff.mp (hc𝒜 hJc).2.1)))
    exact (hc𝒜 hJc).2.2 ⟨L, hLfin, le_antisymm ((le_sSup hJc).trans_eq hLrad)
      ((Ideal.radical_mono hLJ).trans_eq (hc𝒜 hJc).1.radical)⟩
  obtain ⟨P, _, hPmax⟩ := zorn_le_nonempty₀ 𝒜 hzorn I ⟨hIrad, hIq, hnot⟩
  have hP𝒜 := hPmax.prop
  have hP_ne_top : P ≠ ⊤ := fun hPt ↦ hP𝒜.2.2
    ⟨⊤, SemistarOperation.IsSemistarFinite.of_fg s (Submodule.FG.map _ ⟨{1}, by simp⟩),
      by rw [hPt, Ideal.radical_top]⟩
  have hPprime : P.IsPrime := by
    refine ⟨hP_ne_top, fun {a b} hab ↦ ?_⟩
    by_contra! hnot_mem
    have hex_rad : ∀ x, x ∉ P →
        ∃ L : Ideal R,
          s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) L) ∧
            (s.idealClosure (P ⊔ Ideal.span {x})).radical = L.radical :=
      fun x hxP ↦ by
        let Jx := (s.idealClosure (P ⊔ Ideal.span {x})).radical
        have hPx : P < Jx :=
          (le_sup_left.trans ((s.le_idealClosure _).trans Ideal.le_radical)).lt_of_ne
            fun h ↦ hxP (h ▸ Ideal.le_radical (s.le_idealClosure _
              (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))))
        by_contra hno
        exact hPx.not_ge (hPmax.le_of_ge
          ⟨Ideal.radical_isRadical _,
            isQuasiIdeal_radical hs (s.idealClosure_isQuasiIdeal _), hno⟩ hPx.le)
    obtain ⟨L, hLfin, hLrad⟩ := hex_rad a hnot_mem.1
    obtain ⟨N, hNfin, hNrad⟩ := hex_rad b hnot_mem.2
    have hP_le : P ≤ (L * N).radical := by
      rw [Ideal.radical_mul, ← hLrad, ← hNrad]
      exact le_inf (le_sup_left.trans ((s.le_idealClosure _).trans Ideal.le_radical))
        (le_sup_left.trans ((s.le_idealClosure _).trans Ideal.le_radical))
    have hLN_le : (L * N).radical ≤ P := by
      rw [← hP𝒜.1.radical]
      refine Ideal.radical_mono ?_
      calc L * N ≤ L.radical * N.radical := Ideal.mul_mono Ideal.le_radical Ideal.le_radical
        _ = (s.idealClosure (P ⊔ Ideal.span {a})).radical *
            (s.idealClosure (P ⊔ Ideal.span {b})).radical := by rw [hLrad, hNrad]
        _ ≤ P := mul_radical_idealClosure_sup_singleton_le hP𝒜.2.1 hP𝒜.1 hab
    exact hP𝒜.2.2 ⟨L * N, isSemistarFinite_map_mul hs hLfin hNfin, le_antisymm hP_le hLN_le⟩
  exact hP𝒜.2.2 (h1 P (SemistarOperation.isQuasiPrime_iff.mpr ⟨hPprime, hP𝒜.2.1⟩))

private lemma acc_two_to_three {s : SemistarOperation R K} (hs : s.IsFinitary)
    (h2 : ∀ I : Ideal R, s.IsQuasiIdeal I → I.IsRadical →
      ∃ L : Ideal R, s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) L) ∧
        I = L.radical) :
    IsAccRadicalQuasiIdeal s := by
  rw [isAccRadicalQuasiIdeal_iff_chain_stabilizes]
  intro f hf hq hrad
  have hdir : Directed (· ≤ ·) f :=
    fun i j ↦ ⟨max i j, hf (le_max_left i j), hf (le_max_right i j)⟩
  let J := ⨆ n, f n
  have hJq : s.IsQuasiIdeal J := SemistarOperation.IsQuasiIdeal.iSup_of_directed hs hdir hq
  have hJrad : J.IsRadical := fun x ⟨k, hxk⟩ ↦ by
    obtain ⟨n, hxn⟩ := (Submodule.mem_iSup_of_directed f hdir).mp hxk
    exact Submodule.mem_iSup_of_mem n (hrad n ⟨k, hxn⟩)
  obtain ⟨L, hLfin, hLrad⟩ := h2 J hJq hJrad
  obtain ⟨F, hFFG, hFL, hFeq⟩ :=
    (SemistarOperation.isSemistarFinite_map_iff_exists_ideal_fg_le hs L).mp hLfin
  obtain ⟨T, hT⟩ := hFFG
  have hFT : ∀ t : T, ∃ n, t.1 ∈ f n := fun t ↦
    (Submodule.mem_iSup_of_directed f hdir).mp
      ((hFL.trans (Ideal.le_radical.trans hLrad.symm.le)) (hT ▸ Ideal.subset_span t.2))
  classical
  choose idx hidx using hFT
  let n₀ : ℕ := T.attach.sup idx
  have hFn₀ : F ≤ f n₀ := by
    rw [← hT, Ideal.span_le]
    exact fun t ht ↦ hf (Finset.le_sup (f := idx) (Finset.mem_attach T ⟨t, ht⟩)) (hidx ⟨t, ht⟩)
  have hLn₀ : L ≤ f n₀ :=
    (s.le_idealClosure L).trans
      ((by ext r; simp only [SemistarOperation.mem_idealClosure_iff, hFeq] :
      s.idealClosure L = s.idealClosure F).le.trans
        ((s.idealClosure_mono hFn₀).trans_eq (SemistarOperation.isQuasiIdeal_iff.mp (hq n₀))))
  have hJn₀ : J ≤ f n₀ := hLrad.symm ▸ (Ideal.radical_mono hLn₀).trans_eq (hrad n₀).radical
  exact ⟨n₀, fun m hm ↦ le_antisymm (hf hm) ((le_iSup f m).trans hJn₀)⟩

private lemma acc_three_to_one {s : SemistarOperation R K} (hs : s.IsFinitary)
    (hacc : IsAccRadicalQuasiIdeal s) {P : Ideal R} (hP : s.IsQuasiPrime P) :
    ∃ L : Ideal R, s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) L) ∧
      P = L.radical := by
  obtain ⟨hPp, hPq⟩ := SemistarOperation.isQuasiPrime_iff.mp hP
  by_contra! hnot
  have hex : ∀ J : Ideal R, J.FG → J ≤ P → ∃ x ∈ P, x ∉ (s.idealClosure J).radical :=
    fun J hJFG hJP ↦ by
      have hle : (s.idealClosure J).radical ≤ P := by
        rw [← hPp.isRadical.radical]
        exact Ideal.radical_mono
          ((s.idealClosure_mono hJP).trans_eq (SemistarOperation.isQuasiIdeal_iff.mp hPq))
      refine IsConcreteLE.exists_of_lt
        (hle.lt_of_ne fun heq ↦ hnot (s.idealClosure J) ?_ heq.symm)
      exact SemistarOperation.isSemistarFinite_iff.mpr ⟨Submodule.map (Algebra.linearMap R K) J,
        Submodule.FG.map _ hJFG, s.map_idealClosure_apply J⟩
  let step : { J : Ideal R // J.FG ∧ J ≤ P } → { J : Ideal R // J.FG ∧ J ≤ P } :=
    fun J ↦ by
      classical
      let x := Classical.choose (hex J.1 J.2.1 J.2.2)
      have hx := Classical.choose_spec (hex J.1 J.2.1 J.2.2)
      exact ⟨J.1 ⊔ Ideal.span {x}, Submodule.FG.sup J.2.1 (Submodule.fg_span_singleton x),
        sup_le J.2.2 (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx.1))⟩
  let seq : ℕ → { J : Ideal R // J.FG ∧ J ≤ P } :=
    fun n ↦ step^[n] ⟨⊥, Submodule.fg_bot, bot_le⟩
  let G : ℕ → Ideal R := fun n ↦ (s.idealClosure (seq n).1).radical
  have hGmono : Monotone G := monotone_nat_of_le_succ fun n ↦ by
    dsimp only [G, seq]
    rw [Function.iterate_succ_apply']
    exact Ideal.radical_mono (s.idealClosure_mono le_sup_left)
  obtain ⟨n, hn⟩ := isAccRadicalQuasiIdeal_iff_chain_stabilizes.mp hacc G hGmono
    (fun n ↦ isQuasiIdeal_radical hs (s.idealClosure_isQuasiIdeal _))
    (fun n ↦ Ideal.radical_isRadical _)
  have hne : G n ≠ G (n + 1) := by
    let x := Classical.choose (hex (seq n).1 (seq n).2.1 (seq n).2.2)
    have hx := Classical.choose_spec (hex (seq n).1 (seq n).2.1 (seq n).2.2)
    have hx_mem_step : x ∈ (step (seq n)).1 :=
      Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)
    have hx_mem_succ : x ∈ (seq (n + 1)).1 := by
      simpa only [seq, Function.iterate_succ_apply'] using hx_mem_step
    have hx_mem_G : x ∈ G (n + 1) := Ideal.le_radical (s.le_idealClosure _ hx_mem_succ)
    intro heq
    have hx_mem_Gn : x ∈ G n := heq ▸ hx_mem_G
    exact hx.2 hx_mem_Gn
  exact hne (hn (n + 1) (Nat.le_succ n))

/-- **Proposition 2.10** (`main.tex:395–405`): Equivalent characterizations of the
ascending chain condition on radical quasi-$\star$-ideals for a finitary semistar operation `s`:
every quasi-$\star$-prime is the radical of a $\star$-finite ideal, every radical
quasi-$\star$-ideal is the radical of a $\star$-finite ideal, and `IsAccRadicalQuasiIdeal s`. -/
theorem accRadicalQuasiIdeal_tfae {s : SemistarOperation R K} (hs : s.IsFinitary) :
    List.TFAE
      [∀ P : Ideal R, s.IsQuasiPrime P →
        ∃ L : Ideal R, s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) L) ∧ P = L.radical,
       ∀ I : Ideal R, s.IsQuasiIdeal I → I.IsRadical →
        ∃ L : Ideal R, s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) L) ∧ I = L.radical,
       IsAccRadicalQuasiIdeal s] := by
  tfae_have 1 → 2 := fun h1 _ hIq hIrad ↦ acc_one_to_two hs h1 hIq hIrad
  tfae_have 2 → 3 := fun h2 ↦ acc_two_to_three hs h2
  tfae_have 3 → 1 := fun hacc _ hP ↦ acc_three_to_one hs hacc hP
  tfae_finish

/-- Equivalence between `IsAccRadicalQuasiIdeal s` and every quasi-$\star$-prime being the radical
of a $\star$-finite ideal, when `s` is finitary. -/
theorem isAccRadicalQuasiIdeal_iff_forall_isQuasiPrime {s : SemistarOperation R K}
    (hs : s.IsFinitary) :
    IsAccRadicalQuasiIdeal s ↔
      ∀ P : Ideal R, s.IsQuasiPrime P →
        ∃ L : Ideal R, s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) L) ∧
          P = L.radical :=
  (accRadicalQuasiIdeal_tfae hs).out 3 1

/-- Equivalence between `IsAccRadicalQuasiIdeal s` and every radical quasi-$\star$-ideal being the
radical of a $\star$-finite ideal, when `s` is finitary. -/
theorem isAccRadicalQuasiIdeal_iff_forall_isQuasiIdeal {s : SemistarOperation R K}
    (hs : s.IsFinitary) :
    IsAccRadicalQuasiIdeal s ↔
      ∀ I : Ideal R, s.IsQuasiIdeal I → I.IsRadical →
        ∃ L : Ideal R, s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) L) ∧
          I = L.radical :=
  (accRadicalQuasiIdeal_tfae hs).out 3 2

/-- Under `s.IsFinitary` and `IsAccRadicalQuasiIdeal s`, every quasi-$\star$-prime `P` is the
radical of a $\star$-finite ideal. -/
theorem IsAccRadicalQuasiIdeal.exists_radical_eq_of_isQuasiPrime
    {s : SemistarOperation R K} (hacc : IsAccRadicalQuasiIdeal s) (hs : s.IsFinitary)
    {P : Ideal R} (hP : s.IsQuasiPrime P) :
    ∃ L : Ideal R, s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) L) ∧ P = L.radical :=
  (isAccRadicalQuasiIdeal_iff_forall_isQuasiPrime hs).mp hacc P hP

/-- Under `s.IsFinitary` and `IsAccRadicalQuasiIdeal s`, every radical quasi-$\star$-ideal `I`
is the radical of a $\star$-finite ideal. -/
theorem IsAccRadicalQuasiIdeal.exists_isSemistarFinite_radical_eq
    {s : SemistarOperation R K} (hacc : IsAccRadicalQuasiIdeal s) (hs : s.IsFinitary)
    {I : Ideal R} (hIq : s.IsQuasiIdeal I) (hIrad : I.IsRadical) :
    ∃ L : Ideal R, s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) L) ∧ I = L.radical :=
  (isAccRadicalQuasiIdeal_iff_forall_isQuasiIdeal hs).mp hacc I hIq hIrad

/-- **Corollary 2.11** (`main.tex:452–456`): If `s` is finitary and satisfies
`IsAccRadicalQuasiIdeal s`, then `starMin s I` is finite for every ideal `I` of `R`. -/
theorem finite_starMin_of_isAccRadicalQuasiIdeal {s : SemistarOperation R K}
    (hs : s.IsFinitary) (hacc : IsAccRadicalQuasiIdeal s) (I : Ideal R) :
    (starMin s I).Finite := by
  refine Set.Finite.subset ?_ (starMin_subset_minimalPrimes_idealClosure s I)
  refine finite_minimalPrimes_of_forall_eq_radical hs (s.idealClosure_isQuasiIdeal I) fun P hP ↦ ?_
  exact (isAccRadicalQuasiIdeal_iff_forall_isQuasiPrime hs).mp hacc P
    (SemistarOperation.isQuasiPrime_iff.mpr
      ⟨hP.isPrime, SemistarOperation.IsQuasiIdeal.of_mem_minimalPrimes hs
        (s.idealClosure_isQuasiIdeal I) hP⟩)

/-- **Corollary 2.11** (`main.tex:452–456`): If `s` is finitary and satisfies
`IsAccRadicalQuasiIdeal s`, then every quasi-$\star$-ideal `I` of `R` has finitely many minimal
prime ideals. -/
theorem IsAccRadicalQuasiIdeal.finite_minimalPrimes_of_isQuasiIdeal {s : SemistarOperation R K}
    (hs : s.IsFinitary) (hacc : IsAccRadicalQuasiIdeal s) {I : Ideal R} (hI : s.IsQuasiIdeal I) :
    I.minimalPrimes.Finite := by
  rw [← starMin_eq_minimalPrimes_of_isQuasiIdeal hs hI]
  exact finite_starMin_of_isAccRadicalQuasiIdeal hs hacc I

/-- Comparison lemma for `PaperLib`'s `s.semistarMinimalPrimes`: if `s` is finitary and
satisfies `IsAccRadicalQuasiIdeal s`, then `s.semistarMinimalPrimes I` is finite for every
`I : Ideal R`. -/
theorem finite_semistarMinimalPrimes_of_isAccRadicalQuasiIdeal {s : SemistarOperation R K}
    (hs : s.IsFinitary) (hacc : IsAccRadicalQuasiIdeal s) (I : Ideal R) :
    (s.semistarMinimalPrimes I).Finite := by
  refine finite_semistarMinimalPrimes_of_isFinitary hs fun P hP ↦ ?_
  rw [SemistarOperation.mem_semistarMinimalPrimes_iff] at hP
  exact (isAccRadicalQuasiIdeal_iff_forall_isQuasiPrime hs).mp hacc P
    (SemistarOperation.isQuasiPrime_iff.mpr ⟨hP.1.1, hP.1.2.1⟩)

end Proposition210AndCorollary211


section ClassicalSFT


/-- An ideal `I` of a commutative ring `R` is an *ideal of strong finite type* (`IsSFT`) if there
exist a finitely generated subideal `J ≤ I` and a positive integer `k` such that `a ^ k ∈ J` for
every `a ∈ I`. -/
def IsSFT {R : Type*} [CommRing R] (I : Ideal R) : Prop :=
  ∃ J : Ideal R, J.FG ∧ J ≤ I ∧ ∃ k : ℕ, 0 < k ∧ ∀ a ∈ I, a ^ k ∈ J

/-- Definitional unfolding of `IsSFT`. -/
theorem isSFT_def {R : Type*} [CommRing R] (I : Ideal R) :
    IsSFT I ↔ ∃ J : Ideal R, J.FG ∧ J ≤ I ∧ ∃ k : ℕ, 0 < k ∧ ∀ a ∈ I, a ^ k ∈ J :=
  Iff.rfl

@[grind =] theorem isSFT_iff {R : Type*} [CommRing R] {I : Ideal R} :
    IsSFT I ↔ ∃ J : Ideal R, J.FG ∧ J ≤ I ∧ ∃ k : ℕ, 0 < k ∧ ∀ a ∈ I, a ^ k ∈ J :=
  Iff.rfl

/-- Every finitely generated ideal of a commutative ring is an SFT-ideal. -/
theorem IsSFT.of_fg {R : Type*} [CommRing R] {I : Ideal R} (hI : I.FG) : IsSFT I :=
  ⟨I, hI, le_rfl, 1, Nat.one_pos, fun a ha ↦ by simpa only [pow_one] using ha⟩

/-- Over an integral domain `R` with fraction field `K`, an ideal `I` is an SFT-ideal if and only
if it is a $\star$-SFT-ideal for the identity semistar operation `⊥ = d`. -/
theorem isSFT_iff_isSemistarSFTIdeal_bot {R : Type*} [CommRing R] [IsDomain R] {I : Ideal R}
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    IsSFT I ↔ (⊥ : SemistarOperation R K).IsSemistarSFTIdeal I := by
  rw [isSFT_iff, SemistarOperation.isSemistarSFTIdeal_iff]
  have hbotf : (⊥ : SemistarOperation R K).finitary = ⊥ :=
    SemistarOperation.isFinitary_iff.mp SemistarOperation.isFinitary_bot
  refine ⟨?_, ?_⟩
  · rintro ⟨J, hJFG, hJI, k, hk, hpow⟩
    refine ⟨J, hJFG, hJI, k, hk, fun a ha ↦ ?_⟩
    rw [hbotf, SemistarOperation.bot_apply] at ha
    rw [SemistarOperation.bot_apply]
    obtain ⟨r, hrI, rfl⟩ := Submodule.mem_map.mp ha
    change algebraMap R K r ^ k ∈ Submodule.map (Algebra.linearMap R K) J
    rw [← _root_.map_pow]
    exact Submodule.mem_map_of_mem (hpow r hrI)
  · rintro ⟨J, hJFG, hJI, k, hk, hpow⟩
    refine ⟨J, hJFG, hJI, k, hk, fun r hrI ↦ ?_⟩
    have hmem : (algebraMap R K r) ^ k ∈
        (⊥ : SemistarOperation R K) (Submodule.map (Algebra.linearMap R K) J) := by
      refine hpow (algebraMap R K r) ?_
      rw [hbotf, SemistarOperation.bot_apply]
      exact Submodule.mem_map_of_mem hrI
    rw [SemistarOperation.bot_apply, ← _root_.map_pow] at hmem
    obtain ⟨s, hsJ, hsr⟩ := Submodule.mem_map.mp hmem
    exact IsFractionRing.injective R K hsr ▸ hsJ



/-- A commutative ring `R` is an *SFT-ring* (`IsSFTRing R`) if every ideal of `R` is an
SFT-ideal. -/
def IsSFTRing (R : Type*) [CommRing R] : Prop :=
  ∀ I : Ideal R, IsSFT I

/-- Definitional unfolding of `IsSFTRing`. -/
theorem isSFTRing_def (R : Type*) [CommRing R] :
    IsSFTRing R ↔ ∀ I : Ideal R, IsSFT I :=
  Iff.rfl

@[grind =] theorem isSFTRing_iff {R : Type*} [CommRing R] :
    IsSFTRing R ↔ ∀ I : Ideal R, IsSFT I :=
  Iff.rfl

/-- Every Noetherian commutative ring is an SFT-ring. -/
theorem isSFTRing_of_isNoetherianRing (R : Type*) [CommRing R] [IsNoetherianRing R] :
    IsSFTRing R := fun I ↦
  IsSFT.of_fg (IsNoetherian.noetherian I)

/-- An integral domain `R` with fraction field `K` is an SFT-ring if and only if it is a
$\star$-SFT-ring for the identity semistar operation `⊥ = d`. -/
theorem isSFTRing_iff_isSemistarSFTRing_bot {R : Type*} [CommRing R] [IsDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    IsSFTRing R ↔ (⊥ : SemistarOperation R K).IsSemistarSFTRing := by
  rw [isSFTRing_iff, SemistarOperation.isSemistarSFTRing_iff_forall]
  exact forall_congr' fun I ↦ isSFT_iff_isSemistarSFTIdeal_bot (I := I) K


end ClassicalSFT


section SemistarSFT

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- An ideal `I` is a $\star$-SFT-ideal for `s` if and only if it is a $\star_f$-SFT-ideal for
the finitary companion `s.finitary`. -/
theorem isSemistarSFTIdeal_iff_finitary {s : SemistarOperation R K} {I : Ideal R} :
    s.IsSemistarSFTIdeal I ↔ s.finitary.IsSemistarSFTIdeal I := by
  rw [SemistarOperation.isSemistarSFTIdeal_iff, SemistarOperation.isSemistarSFTIdeal_iff]
  refine exists_congr fun J ↦ and_congr_right fun hJFG ↦ and_congr_right fun _ ↦
    exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  rw [s.finitary_finitary, s.finitary_apply_of_fg (Submodule.FG.map _ hJFG)]

/-- A domain `R` is a $\star$-SFT-ring for `s` if and only if it is a $\star_f$-SFT-ring for
`s.finitary`. -/
theorem isSemistarSFTRing_iff_finitary {s : SemistarOperation R K} :
    s.IsSemistarSFTRing ↔ s.finitary.IsSemistarSFTRing := by
  rw [SemistarOperation.isSemistarSFTRing_iff_forall,
    SemistarOperation.isSemistarSFTRing_iff_forall]
  exact forall_congr' fun I ↦ isSemistarSFTIdeal_iff_finitary

/-- If `s₁ ≤ s₂` are semistar operations, then every quasi-$s₂$-ideal is a quasi-$s₁$-ideal. -/
theorem isQuasiIdeal_of_le {s₁ s₂ : SemistarOperation R K} (hle : s₁ ≤ s₂) {I : Ideal R}
    (hI : s₂.IsQuasiIdeal I) : s₁.IsQuasiIdeal I := by
  refine SemistarOperation.isQuasiIdeal_iff_le.mpr fun r hr ↦ ?_
  rw [← SemistarOperation.isQuasiIdeal_iff.mp hI, SemistarOperation.mem_idealClosure_iff]
  exact hle _ (SemistarOperation.mem_idealClosure_iff.mp hr)

/-- **Section 2** (`main.tex:535–536`): Every $\star$-Noetherian domain is a $\star$-SFT-ring. -/
theorem IsSemistarNoetherian.isSemistarSFTRing {s : SemistarOperation R K}
    (hN : IsSemistarNoetherian s) : s.IsSemistarSFTRing := by
  classical
  rw [SemistarOperation.isSemistarSFTRing_iff_forall]
  intro I
  let S : Set { L : Ideal R // s.IsQuasiIdeal L } :=
    { L | ∃ J : Ideal R, J.FG ∧ J ≤ I ∧ L.1 = s.idealClosure J }
  have hbot : (⟨⊥, s.isQuasiIdeal_bot⟩ : { L : Ideal R // s.IsQuasiIdeal L }) ∈ S :=
    ⟨⊥, Submodule.fg_bot, bot_le, s.idealClosure_bot.symm⟩
  obtain ⟨M, ⟨J₀, hJ₀FG, hJ₀I, hMeq⟩, hMmax⟩ :=
    (isSemistarNoetherian_iff.mp hN).exists_maximal S ⟨_, hbot⟩
  refine SemistarOperation.isSemistarSFTIdeal_iff.mpr
    ⟨J₀, hJ₀FG, hJ₀I, 1, Nat.one_pos, fun a ha ↦ ?_⟩
  obtain ⟨F, hFI, hFFG, haF⟩ := SemistarOperation.mem_finitary_iff.mp ha
  obtain ⟨U, hU⟩ := hFFG
  choose r hrI hrU using fun u : U ↦
    Submodule.mem_map.mp (hFI (hU ▸ Submodule.subset_span u.2))
  let J₁ : Ideal R := Ideal.span (U.attach.image r : Set R)
  have hJ₁I : J₁ ≤ I := Ideal.span_le.mpr fun x hx ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact hrI u
  let L₁ : { L : Ideal R // s.IsQuasiIdeal L } :=
    ⟨s.idealClosure (J₀ ⊔ J₁), s.idealClosure_isQuasiIdeal _⟩
  have hL₁S : L₁ ∈ S :=
    ⟨J₀ ⊔ J₁, Submodule.FG.sup hJ₀FG ⟨U.attach.image r, rfl⟩, sup_le hJ₀I hJ₁I, rfl⟩
  have hML₁ : M ≤ L₁ := by
    change M.1 ≤ L₁.1
    rw [hMeq]
    exact s.idealClosure_mono le_sup_left
  have hL₁M : L₁ ≤ M := hMmax hL₁S hML₁
  have hJ₁M : J₁ ≤ s.idealClosure J₀ :=
    le_sup_right.trans
      ((s.le_idealClosure _).trans ((show L₁.1 ≤ M.1 from hL₁M).trans_eq hMeq))
  have hFJ₁ : F ≤ Submodule.map (Algebra.linearMap R K) J₁ := by
    rw [← hU, Submodule.span_le]
    intro y hy
    exact Submodule.mem_map.mpr ⟨r ⟨y, hy⟩, Ideal.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach U _, rfl⟩)), hrU ⟨y, hy⟩⟩
  have hJ₁sJ₀ : Submodule.map (Algebra.linearMap R K) J₁ ≤
      s (Submodule.map (Algebra.linearMap R K) J₀) := by
    rintro _ ⟨x, hx, rfl⟩
    exact SemistarOperation.mem_idealClosure_iff.mp (hJ₁M hx)
  rw [pow_one]
  exact ((s.mono (hFJ₁.trans hJ₁sJ₀)).trans_eq (s.idempotent _)) haF

omit [IsDomain R] [IsFractionRing R K] in
private lemma fg_finset_sup {α : Type*} (T : Finset α) (f : α → Submodule R K)
    (hf : ∀ a ∈ T, (f a).FG) : (T.sup f).FG := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact Submodule.fg_bot
  | insert a T _ ih =>
    rw [Finset.sup_insert]
    exact (hf a (Finset.mem_insert_self a T)).sup
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma exists_ideal_fg_le_map_s {s : SemistarOperation R K} (hs : s.IsFinitary)
    {I J : Ideal R} (hJFG : J.FG) (hJI : J ≤ s.idealClosure I) :
    ∃ J₀ : Ideal R, J₀.FG ∧ J₀ ≤ I ∧
      Submodule.map (Algebra.linearMap R K) J ≤ s (Submodule.map (Algebra.linearMap R K) J₀) := by
  classical
  obtain ⟨T, hT⟩ := hJFG
  have hTmem : ∀ t : T, ∃ F : Submodule R K,
      F ≤ Submodule.map (Algebra.linearMap R K) I ∧ F.FG ∧ Algebra.linearMap R K t.1 ∈ s F :=
    fun t ↦ SemistarOperation.mem_finitary_iff.mp <| by
      rw [SemistarOperation.isFinitary_iff.mp hs]
      exact SemistarOperation.mem_idealClosure_iff.mp (hJI (hT ▸ Ideal.subset_span t.2))
  choose F hFI hFFG hFt using hTmem
  let F₀ : Submodule R K := T.attach.sup F
  have hF₀FG : F₀.FG := fg_finset_sup T.attach F fun t _ ↦ hFFG t
  obtain ⟨U, hU⟩ := hF₀FG
  choose r hrI hrU using fun u : U ↦
    Submodule.mem_map.mp ((Finset.sup_le fun t _ ↦ hFI t) (hU ▸ Submodule.subset_span u.2))
  let S : Finset R := U.attach.image r
  have hSF₀ : Submodule.map (Algebra.linearMap R K) (Ideal.span (S : Set R)) = F₀ := by
    rw [Ideal.span, Submodule.map_span, ← hU]
    congr 1; ext y; constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      rw [hrU u]; exact u.2
    · exact fun hy ↦ ⟨r ⟨y, hy⟩, Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach U _, rfl⟩), hrU ⟨y, hy⟩⟩
  refine ⟨Ideal.span (S : Set R), ⟨S, rfl⟩, Ideal.span_le.mpr fun a ha ↦ ?_, ?_⟩
  · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    exact hrI u
  · rw [← hT, Ideal.span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    rw [hSF₀]
    exact s.mono (Finset.le_sup (f := F) (Finset.mem_attach T ⟨t, ht⟩)) (hFt ⟨t, ht⟩)

/-- For a finitary semistar operation `s`, an ideal `I` is a $\star$-SFT-ideal if and only if
its ideal closure `s.idealClosure I` is a $\star$-SFT-ideal. -/
theorem isSemistarSFTIdeal_idealClosure_iff {s : SemistarOperation R K} (hs : s.IsFinitary)
    {I : Ideal R} :
    s.IsSemistarSFTIdeal (s.idealClosure I) ↔ s.IsSemistarSFTIdeal I := by
  rw [SemistarOperation.isSemistarSFTIdeal_iff, SemistarOperation.isSemistarSFTIdeal_iff]
  constructor
  · rintro ⟨J, hJFG, hJI, k, hk, hpow⟩
    obtain ⟨J₀, hJ₀FG, hJ₀I, hJJ₀⟩ := exists_ideal_fg_le_map_s hs hJFG hJI
    refine ⟨J₀, hJ₀FG, hJ₀I, k, hk, fun a ha ↦ ?_⟩
    have ha' : a ∈ s.finitary (Submodule.map (Algebra.linearMap R K) (s.idealClosure I)) :=
      s.finitary.mono (Submodule.map_mono (s.le_idealClosure I)) ha
    exact ((s.mono hJJ₀).trans_eq (s.idempotent _)) (hpow a ha')
  · rintro ⟨J, hJFG, hJI, k, hk, hpow⟩
    refine ⟨J, hJFG, hJI.trans (s.le_idealClosure I), k, hk, fun a ha ↦ ?_⟩
    rw [SemistarOperation.isFinitary_iff.mp hs, s.map_idealClosure_apply,
      ← SemistarOperation.isFinitary_iff.mp hs] at ha
    exact hpow a ha

/-- For a finitary semistar operation `s`, any radical quasi-$\star$-ideal `I` that is a
$\star$-SFT-ideal is the radical of a $\star$-finite ideal (`s.idealClosure J`). -/
theorem isSemistarSFTIdeal_exists_isSemistarFinite_radical_eq {s : SemistarOperation R K}
    (hs : s.IsFinitary) {I : Ideal R} (hIq : s.IsQuasiIdeal I) (hIrad : I.IsRadical)
    (hsft : s.IsSemistarSFTIdeal I) :
    ∃ L : Ideal R, s.IsSemistarFinite (Submodule.map (Algebra.linearMap R K) L) ∧
      I = L.radical := by
  obtain ⟨J, hJFG, hJI, k, hk, hpow⟩ := SemistarOperation.isSemistarSFTIdeal_iff.mp hsft
  refine ⟨s.idealClosure J, ?_, le_antisymm ?_ ?_⟩
  · exact SemistarOperation.isSemistarFinite_iff.mpr
      ⟨Submodule.map (Algebra.linearMap R K) J, Submodule.FG.map _ hJFG, s.map_idealClosure_apply J⟩
  · intro x hx
    refine ⟨k, ?_⟩
    rw [SemistarOperation.mem_idealClosure_iff, _root_.map_pow]
    refine hpow (algebraMap R K x) ?_
    rw [SemistarOperation.isFinitary_iff.mp hs]
    exact s.le_self _ (Submodule.mem_map_of_mem hx)
  · rw [← hIrad.radical]
    exact Ideal.radical_mono
      ((s.idealClosure_mono hJI).trans_eq (SemistarOperation.isQuasiIdeal_iff.mp hIq))

/-- **Proposition 2.13** (`main.tex:538–541`): If `s` is finitary and `R` is a $\star$-SFT-ring,
then `R` satisfies the ascending chain condition on radical quasi-$\star$-ideals
(`IsAccRadicalQuasiIdeal s`). -/
theorem isSemistarSFTRing_isAccRadicalQuasiIdeal {s : SemistarOperation R K} (hs : s.IsFinitary)
    (hsft : s.IsSemistarSFTRing) : IsAccRadicalQuasiIdeal s := by
  refine (isAccRadicalQuasiIdeal_iff_forall_isQuasiPrime hs).mpr fun P hP ↦ ?_
  obtain ⟨hPp, hPq⟩ := SemistarOperation.isQuasiPrime_iff.mp hP
  exact isSemistarSFTIdeal_exists_isSemistarFinite_radical_eq hs hPq hPp.isRadical
    (SemistarOperation.isSemistarSFTRing_iff_forall.mp hsft P)

/-- **Proposition 2.13** (`main.tex:538–541`): Unconditional version of
`isSemistarSFTRing_isAccRadicalQuasiIdeal` without assuming `s.IsFinitary`. -/
theorem isSemistarSFTRing_toIsAccRadicalQuasiIdeal {s : SemistarOperation R K}
    (hsft : s.IsSemistarSFTRing) : IsAccRadicalQuasiIdeal s := by
  have hf := isSemistarSFTRing_isAccRadicalQuasiIdeal s.isFinitary_finitary
    (isSemistarSFTRing_iff_finitary.mp hsft)
  rw [isAccRadicalQuasiIdeal_iff_chain_stabilizes] at hf ⊢
  exact fun f hmono hq hrad ↦ hf f hmono (fun n ↦ isQuasiIdeal_of_le s.finitary_le (hq n)) hrad

/-- **Corollary 2.14** (`main.tex:551–552`): Every quasi-$\star$-ideal of a finitary
$\star$-SFT-ring has finitely many minimal prime ideals. -/
theorem isSemistarSFTRing_finite_minimalPrimes_of_isQuasiIdeal {s : SemistarOperation R K}
    (hs : s.IsFinitary) (hsft : s.IsSemistarSFTRing) {I : Ideal R} (hI : s.IsQuasiIdeal I) :
    I.minimalPrimes.Finite :=
  (isSemistarSFTRing_isAccRadicalQuasiIdeal hs hsft).finite_minimalPrimes_of_isQuasiIdeal hs hI

/-- **Corollary 2.14** (`main.tex:551–552`): Every ideal `I` of a finitary $\star$-SFT-ring has
finitely many minimal quasi-$\star$-prime ideals (`starMin s I`). -/
theorem isSemistarSFTRing_finite_starMin {s : SemistarOperation R K}
    (hs : s.IsFinitary) (hsft : s.IsSemistarSFTRing) (I : Ideal R) :
    (starMin s I).Finite :=
  finite_starMin_of_isAccRadicalQuasiIdeal hs (isSemistarSFTRing_isAccRadicalQuasiIdeal hs hsft) I

/-- Comparison lemma for `PaperLib`'s `s.semistarMinimalPrimes`: every ideal `I` of a finitary
$\star$-SFT-ring has finitely many poset-minimal quasi-$\star$-primes. -/
theorem isSemistarSFTRing_finite_semistarMinimalPrimes {s : SemistarOperation R K}
    (hs : s.IsFinitary) (hsft : s.IsSemistarSFTRing) (I : Ideal R) :
    (s.semistarMinimalPrimes I).Finite :=
  finite_semistarMinimalPrimes_of_isAccRadicalQuasiIdeal hs
    (isSemistarSFTRing_isAccRadicalQuasiIdeal hs hsft) I

/-- **Corollary 2.14** (`main.tex:551–552`): Unconditional form without assuming `s.IsFinitary`:
every quasi-$s$-ideal of an $s$-SFT-ring has finitely many minimal prime ideals. -/
theorem isQuasiIdeal_finite_minimalPrimes_of_isSemistarSFTRing {s : SemistarOperation R K}
    (hsft : s.IsSemistarSFTRing) {I : Ideal R} (hI : s.IsQuasiIdeal I) :
    I.minimalPrimes.Finite :=
  isSemistarSFTRing_finite_minimalPrimes_of_isQuasiIdeal s.isFinitary_finitary
    (isSemistarSFTRing_iff_finitary.mp hsft) (isQuasiIdeal_of_le s.finitary_le hI)

/-- **Corollary 2.9** (`main.tex:387–390`, unconditional variant): every ideal `I` of a
$\star$-Noetherian domain `R` has finitely many minimal quasi-$\star$-prime ideals `starMin s I`,
even without assuming `s.IsFinitary` or `s.IsStable`. -/
theorem IsSemistarNoetherian.finite_starMin_unconditional {s : SemistarOperation R K}
    (hN : IsSemistarNoetherian s) (I : Ideal R) : (starMin s I).Finite := by
  refine (isSemistarSFTRing_finite_starMin s.isFinitary_finitary
    (isSemistarSFTRing_iff_finitary.mp hN.isSemistarSFTRing) I).subset fun P hP ↦ ?_
  rw [mem_starMin_iff] at hP ⊢
  exact ⟨hP.1, isQuasiIdeal_of_le s.finitary_le hP.2⟩

/-- **Proposition 2.15** (`main.tex:557–560`): For a finitary semistar operation `s`, `R` is a
$\star$-SFT-ring if and only if every quasi-$\star$-prime of `R` is a $\star$-SFT-ideal. -/
theorem isSemistarSFTRing_iff_forall_quasiPrime {s : SemistarOperation R K} (hs : s.IsFinitary) :
    s.IsSemistarSFTRing ↔ ∀ P : Ideal R, s.IsQuasiPrime P → s.IsSemistarSFTIdeal P := by
  refine ⟨fun h P _ ↦ SemistarOperation.isSemistarSFTRing_iff_forall.mp h P, fun h ↦ ?_⟩
  by_contra hnot
  rw [SemistarOperation.isSemistarSFTRing_iff_forall] at hnot
  push Not at hnot
  obtain ⟨I₀, hI₀⟩ := hnot
  let 𝒜 : Set (Ideal R) := { I | s.IsQuasiIdeal I ∧ ¬ s.IsSemistarSFTIdeal I }
  have hI₀𝒜 : s.idealClosure I₀ ∈ 𝒜 :=
    ⟨s.idealClosure_isQuasiIdeal I₀, mt (isSemistarSFTIdeal_idealClosure_iff hs).mp hI₀⟩
  have hzorn : ∀ c ⊆ 𝒜, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ 𝒜, ∀ z ∈ c, z ≤ ub := by
    intro c hc𝒜 hch y hy
    have hcne : c.Nonempty := ⟨y, hy⟩
    refine ⟨sSup c,
      ⟨SemistarOperation.IsQuasiIdeal.sSup_of_isChain hs hcne hch fun J hJ ↦ (hc𝒜 hJ).1, ?_⟩,
      fun J hJ ↦ le_sSup hJ⟩
    intro hsft_sup
    obtain ⟨L, hLFG, hLsup, k, hk, hpow⟩ := SemistarOperation.isSemistarSFTIdeal_iff.mp hsft_sup
    obtain ⟨K₀, hK₀c, hLK₀⟩ := exists_mem_chain_fg_le hcne hch hLFG hLsup
    refine (hc𝒜 hK₀c).2 (SemistarOperation.isSemistarSFTIdeal_iff.mpr
      ⟨L, hLFG, hLK₀, k, hk, fun a ha ↦ ?_⟩)
    exact hpow a (s.finitary.mono (Submodule.map_mono (le_sSup hK₀c)) ha)
  obtain ⟨P, _, hPmax⟩ := zorn_le_nonempty₀ 𝒜 hzorn (s.idealClosure I₀) hI₀𝒜
  have hP𝒜 := hPmax.prop
  have hP_ne_top : P ≠ ⊤ := by
    intro hPt
    subst hPt
    exact hP𝒜.2 <| SemistarOperation.isSemistarSFTIdeal_iff.mpr
      ⟨⊤, ⟨{1}, by simp⟩, le_rfl, 1, Nat.one_pos, fun a ha ↦ by
        rw [pow_one]; exact s.finitary_le _ ha⟩
  have hPprime : P.IsPrime := by
    refine ⟨hP_ne_top, fun {a₁ a₂} ha₁₂ ↦ ?_⟩
    by_contra! hnot_mem
    have hsft_sup : ∀ a, a ∉ P → s.IsSemistarSFTIdeal (s.idealClosure (P ⊔ Ideal.span {a})) :=
      fun a haP ↦ by
        let Ia := s.idealClosure (P ⊔ Ideal.span {a})
        have hlt : P < Ia := (le_sup_left.trans (s.le_idealClosure _)).lt_of_ne fun heq ↦
          haP (heq ▸ s.le_idealClosure _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)))
        by_contra hno
        exact hlt.not_ge (hPmax.le_of_ge ⟨s.idealClosure_isQuasiIdeal _, hno⟩ hlt.le)
    obtain ⟨L₁, hL₁FG, hL₁le, k₁, hk₁, hpow₁⟩ :=
      SemistarOperation.isSemistarSFTIdeal_iff.mp (hsft_sup a₁ hnot_mem.1)
    obtain ⟨L₂, hL₂FG, hL₂le, k₂, hk₂, hpow₂⟩ :=
      SemistarOperation.isSemistarSFTIdeal_iff.mp (hsft_sup a₂ hnot_mem.2)
    refine hP𝒜.2 (SemistarOperation.isSemistarSFTIdeal_iff.mpr ⟨L₁ * L₂, Ideal.FG.mul hL₁FG hL₂FG,
      (Ideal.mul_mono hL₁le hL₂le).trans (mul_idealClosure_sup_singleton_le hP𝒜.1 ha₁₂),
      k₁ + k₂, Nat.add_pos_left hk₁ k₂, fun c hc ↦ ?_⟩)
    have hc₁ : c ∈ s.finitary (Submodule.map (Algebra.linearMap R K)
        (s.idealClosure (P ⊔ Ideal.span {a₁}))) :=
      s.finitary.mono (Submodule.map_mono (le_sup_left.trans (s.le_idealClosure _))) hc
    have hc₂ : c ∈ s.finitary (Submodule.map (Algebra.linearMap R K)
        (s.idealClosure (P ⊔ Ideal.span {a₂}))) :=
      s.finitary.mono (Submodule.map_mono (le_sup_left.trans (s.le_idealClosure _))) hc
    rw [pow_add, map_ideal_mul]
    exact ((s.le_self _).trans_eq (s.map_mul _ _))
      (Submodule.mul_mem_mul (hpow₁ c hc₁) (hpow₂ c hc₂))
  exact hP𝒜.2 (h P (SemistarOperation.isQuasiPrime_iff.mpr ⟨hPprime, hP𝒜.1⟩))

end SemistarSFT

section StructuralFamilies

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- Over a Noetherian domain `R`, every semistar operation `s` satisfies
`IsSemistarNoetherian s`. -/
theorem IsSemistarNoetherian.of_isNoetherianRing [IsNoetherianRing R] (s : SemistarOperation R K) :
    IsSemistarNoetherian s := by
  rw [isSemistarNoetherian_iff, wellFoundedGT_iff_monotone_chain_condition]
  intro a
  let chain : ℕ →o Ideal R := ⟨fun n ↦ (a n).1, fun _ _ h ↦ a.mono h⟩
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition chain
  exact ⟨n, fun m hm ↦ Subtype.ext (hn m hm)⟩

/-- Over a Noetherian domain `R`, every semistar operation `s` makes `R` a $\star$-SFT-ring. -/
theorem isSemistarSFTRing_of_isNoetherianRing [IsNoetherianRing R] (s : SemistarOperation R K) :
    s.IsSemistarSFTRing := by
  rw [SemistarOperation.isSemistarSFTRing_iff_forall]
  intro I
  exact SemistarOperation.isSemistarSFTIdeal_iff.mpr
    ⟨I, IsNoetherian.noetherian I, le_rfl, 1, Nat.one_pos,
    fun a ha ↦ by rw [pow_one]; exact s.finitary_le _ ha⟩

/-- If `S : Subalgebra R K` is a Noetherian overring of `R`, then
`SemistarOperation.ofSubalgebra S` satisfies `IsSemistarNoetherian`. -/
theorem isSemistarNoetherian_ofSubalgebra_of_isNoetherianRing {S : Subalgebra R K}
    [IsNoetherianRing S] : IsSemistarNoetherian (SemistarOperation.ofSubalgebra S) := by
  have hcomap : ∀ I : Ideal R,
      (SemistarOperation.ofSubalgebra S).idealClosure I =
        (I.map (algebraMap R S)).comap (algebraMap R S) := by
    intro I
    ext r
    rw [SemistarOperation.mem_idealClosure_iff, SemistarOperation.ofSubalgebra_apply,
      Submodule.restrictScalars_mem, Ideal.mem_comap]
    constructor
    · intro hr
      have hsub : Submodule.span S (Submodule.map (Algebra.linearMap R K) I : Set K) ≤
          Submodule.map (Algebra.linearMap S K) (I.map (algebraMap R S)) :=
        Submodule.span_le.mpr fun _ ⟨a, ha, hax⟩ ↦
          hax ▸ Submodule.mem_map.mpr ⟨algebraMap R S a, Ideal.mem_map_of_mem _ ha, rfl⟩
      obtain ⟨s, hs, hsr⟩ := Submodule.mem_map.mp (hsub hr)
      exact (Subtype.val_injective hsr : s = algebraMap R S r) ▸ hs
    · intro hr
      have hsub : Submodule.map (Algebra.linearMap S K) (I.map (algebraMap R S)) ≤
          Submodule.span S (Submodule.map (Algebra.linearMap R K) I : Set K) :=
        Submodule.map_le_iff_le_comap.mpr <| Ideal.map_le_iff_le_comap.mpr fun a ha ↦
          Submodule.subset_span (Submodule.mem_map_of_mem ha)
      exact hsub (Submodule.mem_map.mpr ⟨algebraMap R S r, hr, rfl⟩)
  rw [isSemistarNoetherian_iff, wellFoundedGT_iff_monotone_chain_condition]
  intro a
  let chain : ℕ →o Ideal S :=
    ⟨fun n ↦ (a n).1.map (algebraMap R S), fun _ _ h ↦ Ideal.map_mono (a.mono h)⟩
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition chain
  refine ⟨n, fun m hm ↦ Subtype.ext ?_⟩
  have hmn : (a n).1.map (algebraMap R S) = (a m).1.map (algebraMap R S) := hn m hm
  rw [← SemistarOperation.isQuasiIdeal_iff.mp (a n).2,
    ← SemistarOperation.isQuasiIdeal_iff.mp (a m).2, hcomap, hcomap, hmn]

/-- If `S : Subalgebra R K` is a Noetherian overring of `R`, then `R` is a
`(SemistarOperation.ofSubalgebra S)`-SFT-ring. -/
theorem isSemistarSFTRing_ofSubalgebra_of_isNoetherianRing {S : Subalgebra R K}
    [IsNoetherianRing S] : (SemistarOperation.ofSubalgebra S).IsSemistarSFTRing :=
  (isSemistarNoetherian_ofSubalgebra_of_isNoetherianRing (S := S)).isSemistarSFTRing

/-- If `S : Subalgebra R K` is a Noetherian overring of `R`, then
`SemistarOperation.ofSubalgebra S` satisfies `IsAccRadicalQuasiIdeal`. -/
theorem isAccRadicalQuasiIdeal_ofSubalgebra_of_isNoetherianRing {S : Subalgebra R K}
    [IsNoetherianRing S] : IsAccRadicalQuasiIdeal (SemistarOperation.ofSubalgebra S) :=
  (isSemistarNoetherian_ofSubalgebra_of_isNoetherianRing (S := S)).isAccRadicalQuasiIdeal

end StructuralFamilies


section ConcreteWitnesses

/-- The ring of integers `ℤ` is a classical SFT-ring. -/
theorem isSFTRing_int : IsSFTRing ℤ :=
  isSFTRing_of_isNoetherianRing ℤ

/-- Over `ℤ`, the $t$-semistar operation `tSemistarOperation ℤ ℚ` makes `ℤ` a $t$-SFT-ring. -/
theorem tSemistarOperation_isSemistarSFTRing_int :
    (tSemistarOperation ℤ ℚ).IsSemistarSFTRing :=
  isSemistarSFTRing_of_isNoetherianRing _

/-- Over `ℤ`, `tSemistarOperation ℤ ℚ` satisfies `IsAccRadicalQuasiIdeal`. -/
theorem tSemistarOperation_isAccRadicalQuasiIdeal_int :
    IsAccRadicalQuasiIdeal (tSemistarOperation ℤ ℚ) :=
  isSemistarSFTRing_isAccRadicalQuasiIdeal isFinitary_tSemistarOperation
    tSemistarOperation_isSemistarSFTRing_int

/-- Every quasi-$t$-ideal of `ℤ` has finitely many minimal prime ideals. -/
theorem tSemistarOperation_finite_minimalPrimes_of_isQuasiIdeal_int {I : Ideal ℤ}
    (hI : (tSemistarOperation ℤ ℚ).IsQuasiIdeal I) : I.minimalPrimes.Finite :=
  isSemistarSFTRing_finite_minimalPrimes_of_isQuasiIdeal isFinitary_tSemistarOperation
    tSemistarOperation_isSemistarSFTRing_int hI

/-- The polynomial ring `Polynomial ℤ` is a classical SFT-ring. -/
theorem isSFTRing_polynomial_int : IsSFTRing (Polynomial ℤ) :=
  isSFTRing_of_isNoetherianRing (Polynomial ℤ)

/-- Over `Polynomial ℤ`, `tSemistarOperation` makes `Polynomial ℤ` a $t$-SFT-ring. -/
theorem tSemistarOperation_isSemistarSFTRing_polynomial_int :
    (tSemistarOperation (Polynomial ℤ) (FractionRing (Polynomial ℤ))).IsSemistarSFTRing :=
  isSemistarSFTRing_of_isNoetherianRing _

/-- Over `Polynomial ℤ`, `tSemistarOperation` satisfies `IsAccRadicalQuasiIdeal`. -/
theorem tSemistarOperation_isAccRadicalQuasiIdeal_polynomial_int :
    IsAccRadicalQuasiIdeal (tSemistarOperation (Polynomial ℤ)
      (FractionRing (Polynomial ℤ))) :=
  isSemistarSFTRing_isAccRadicalQuasiIdeal isFinitary_tSemistarOperation
    tSemistarOperation_isSemistarSFTRing_polynomial_int

/-- Every quasi-$t$-ideal of `Polynomial ℤ` has finitely many minimal prime ideals. -/
theorem tSemistarOperation_finite_minimalPrimes_of_isQuasiIdeal_polynomial_int
    {I : Ideal (Polynomial ℤ)}
    (hI : (tSemistarOperation (Polynomial ℤ)
      (FractionRing (Polynomial ℤ))).IsQuasiIdeal I) :
    I.minimalPrimes.Finite :=
  isSemistarSFTRing_finite_minimalPrimes_of_isQuasiIdeal isFinitary_tSemistarOperation
    tSemistarOperation_isSemistarSFTRing_polynomial_int hI

private def intAddXRatPoly : Subring (Polynomial ℚ) where
  carrier := { f : Polynomial ℚ | ∃ n : ℤ, f.coeff 0 = n }
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m * n, by rw [Polynomial.mul_coeff_zero, hm, hn, Int.cast_mul]⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, by rw [Polynomial.coeff_add, hm, hn, Int.cast_add]⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro a ⟨m, hm⟩
    exact ⟨-m, by rw [Polynomial.coeff_neg, hm, Int.cast_neg]⟩

private lemma isFractionRing_intAddXRatPoly :
    IsFractionRing intAddXRatPoly (FractionRing (Polynomial ℚ)) := by
  let R := intAddXRatPoly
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

private def xRatPolyIdeal : Ideal intAddXRatPoly where
  carrier := { p : intAddXRatPoly | p.1.coeff 0 = 0 }
  zero_mem' := by simp
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add, Polynomial.coeff_add] at ha hb ⊢
    rw [ha, hb, add_zero]
  smul_mem' _ _ ha := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul,
      Polynomial.mul_coeff_zero] at ha ⊢
    rw [ha, mul_zero]

private lemma not_fg_xRatPolyIdeal : ¬ xRatPolyIdeal.FG := by
  intro ⟨T, hT⟩
  let halfPow : ℕ → intAddXRatPoly := fun n ↦
    ⟨Polynomial.C ((1 : ℚ) / 2 ^ n) * Polynomial.X, ⟨0, by simp⟩⟩
  have hmem : ∀ n : ℕ, halfPow n ∈ xRatPolyIdeal := fun n ↦ by
    change ((halfPow n).1).coeff 0 = 0; simp [halfPow]
  let D : ℕ := T.attach.prod fun t ↦ if t.1.1.coeff 1 = 0 then 1 else (t.1.1.coeff 1).den
  have hDnz : D ≠ 0 := (Finset.prod_ne_zero_iff).mpr fun t _ ↦ by
    split_ifs <;> [exact one_ne_zero; exact (t.1.1.coeff 1).den_nz]
  have hmul_int : ∀ p ∈ Ideal.span (T : Set intAddXRatPoly),
      ∃ k : ℤ, (p.1.coeff 1) * D = k := by
    intro p hp
    refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hp
    · intro t ht
      by_cases ht0 : t.1.coeff 1 = 0
      · exact ⟨0, by simp [ht0]⟩
      · obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem
          (fun u : T ↦ if u.1.1.coeff 1 = 0 then 1 else (u.1.1.coeff 1).den)
          (Finset.mem_attach T ⟨t, ht⟩)
        simp only [ht0, ↓reduceIte] at hq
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
      have ha0 : a.1.coeff 0 = 0 := (hT.symm ▸ ha : a ∈ xRatPolyIdeal)
      rw [smul_eq_mul, Subring.coe_mul, h1, ha0, mul_zero, add_zero, hn, mul_assoc, hka]
      push_cast; ring
  obtain ⟨k, hk⟩ := hmul_int (halfPow (D + 1)) (hT.symm ▸ hmem (D + 1))
  have hcoeff1 : (halfPow (D + 1)).1.coeff 1 = 1 / 2 ^ (D + 1) := by simp [halfPow]
  rw [hcoeff1] at hk
  have hDpos : (0 : ℚ) < D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hDnz)
  have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ (D + 1) := pow_pos (by norm_num) (D + 1)
  have hk0 : k ≠ 0 := by
    rintro rfl; rw [Int.cast_zero, mul_eq_zero] at hk
    rcases hk with h0 | h0
    · exact (one_div_ne_zero hpow_pos.ne') h0
    · exact hDpos.ne' h0
  have hlt1 : (1 / (2 : ℚ) ^ (D + 1)) * D < 1 := by
    rw [one_div, inv_mul_lt_one₀ hpow_pos]
    exact_mod_cast (Nat.lt_two_pow_self.trans
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self D)))
  have hk1 : (1 : ℚ) ≤ |(k : ℚ)| := by exact_mod_cast Int.one_le_abs hk0
  have hpos_val : 0 < (1 / (2 : ℚ) ^ (D + 1)) * D := mul_pos (one_div_pos.mpr hpow_pos) hDpos
  have h_abs : |(k : ℚ)| = (1 / (2 : ℚ) ^ (D + 1)) * D := by rw [← hk, abs_of_pos hpos_val]
  linarith

/-- Non-Noetherian $\star$-SFT witness: on `R = ℤ + X ℚ[X]` inside `K = Frac(ℚ[X])` with the
overring semistar operation `s = SemistarOperation.ofSubalgebra ℚ[X]`, `R` is not Noetherian,
`s ≠ ⊥`, `s ≠ ⊤`,
`s` is finitary, `s`-Noetherian, `s`-SFT, and satisfies `IsAccRadicalQuasiIdeal s`, and the
non-finitely generated ideal `P = X ℚ[X]` is a quasi-$\star$-prime. -/
theorem exists_nonNoetherian_isSemistarSFTRing_witness :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R)
      (K : Type) (_ : Field K) (_ : Algebra R K) (_ : IsFractionRing R K)
      (s : SemistarOperation R K) (P : Ideal R),
      ¬ IsNoetherianRing R ∧ s ≠ ⊥ ∧ s ≠ ⊤ ∧ s.IsFinitary ∧ IsSemistarNoetherian s ∧
        s.IsSemistarSFTRing ∧ IsAccRadicalQuasiIdeal s ∧ s.IsQuasiPrime P ∧ ¬ P.FG ∧
        (∀ I : Ideal R, s.IsQuasiIdeal I → I.minimalPrimes.Finite) := by
  let R := intAddXRatPoly
  let K := FractionRing (Polynomial ℚ)
  have : IsFractionRing R K := isFractionRing_intAddXRatPoly
  let f : Polynomial ℚ →ₐ[R] K :=
    { toRingHom := algebraMap (Polynomial ℚ) K
      commutes' := fun _ ↦ rfl }
  let S : Subalgebra R K := f.range
  let heq : Polynomial ℚ ≃+* S :=
    RingEquiv.ofBijective (f.rangeRestrict : Polynomial ℚ →+* S)
      ⟨fun _ _ h ↦ IsFractionRing.injective (Polynomial ℚ) K (congrArg Subtype.val h),
        fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
  have : IsNoetherianRing S := isNoetherianRing_of_ringEquiv (Polynomial ℚ) heq
  let s : SemistarOperation R K := SemistarOperation.ofSubalgebra S
  let P : Ideal R := xRatPolyIdeal
  have hP_not_fg : ¬ P.FG := not_fg_xRatPolyIdeal
  have hnot_noeth : ¬ IsNoetherianRing R := fun _ ↦ hP_not_fg (IsNoetherian.noetherian P)
  have hs_ne_bot : s ≠ ⊥ := fun hbot ↦ by
    have h1 := DFunLike.congr_fun hbot 1
    rw [SemistarOperation.ofSubalgebra_one, SemistarOperation.bot_apply] at h1
    have hhalf : algebraMap (Polynomial ℚ) K (Polynomial.C (1 / 2 : ℚ)) ∈
        (1 : Submodule R K) := by
      rw [← h1]
      exact ⟨Polynomial.C (1 / 2 : ℚ), rfl⟩
    obtain ⟨⟨r, n, hn⟩, hr⟩ := Submodule.mem_one.mp hhalf
    have hreq : r = Polynomial.C (1 / 2 : ℚ) := IsFractionRing.injective (Polynomial ℚ) K hr
    rw [hreq, Polynomial.coeff_C_zero] at hn
    have hz : (2 : ℤ) * n = 1 := by exact_mod_cast (by linarith : (2 : ℚ) * (n : ℚ) = 1)
    omega
  have hs_ne_top : s ≠ ⊤ := fun htop ↦ by
    have h1 := DFunLike.congr_fun htop 1
    have h1_ne : (1 : Submodule R K) ≠ ⊥ := fun h0 ↦
      one_ne_zero ((Submodule.mem_bot R).mp (h0 ▸ Submodule.one_le.mp le_rfl))
    rw [SemistarOperation.ofSubalgebra_one, SemistarOperation.top_apply_of_ne_bot h1_ne] at h1
    obtain ⟨g, hg⟩ := (h1.symm ▸ Submodule.mem_top :
      (algebraMap (Polynomial ℚ) K Polynomial.X)⁻¹ ∈ Subalgebra.toSubmodule S)
    have hg' : algebraMap (Polynomial ℚ) K g = (algebraMap (Polynomial ℚ) K Polynomial.X)⁻¹ := hg
    have hXK0 : algebraMap (Polynomial ℚ) K Polynomial.X ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) K)).mpr Polynomial.X_ne_zero
    have hmul : Polynomial.X * g = 1 := IsFractionRing.injective (Polynomial ℚ) K (by
      rw [_root_.map_mul, _root_.map_one, hg', mul_inv_cancel₀ hXK0])
    have hg0 : g ≠ 0 := fun hg0 ↦ by simp [hg0] at hmul
    have hdeg := congrArg Polynomial.natDegree hmul
    rw [Polynomial.natDegree_X_mul hg0, Polynomial.natDegree_one] at hdeg
    omega
  have hP_prime : P.IsPrime := by
    refine ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
    · have h1 : (1 : R) ∈ P := htop ▸ Submodule.mem_top
      change (1 : Polynomial ℚ).coeff 0 = 0 at h1; simp at h1
    · change (a.1 * b.1).coeff 0 = 0 at hab
      rwa [Polynomial.mul_coeff_zero, mul_eq_zero] at hab
  have hP_q : s.IsQuasiIdeal P := by
    refine SemistarOperation.isQuasiIdeal_iff_le.mpr fun p hp ↦ ?_
    rw [SemistarOperation.mem_idealClosure_iff, SemistarOperation.ofSubalgebra_apply] at hp
    have hheq : ∀ u : Polynomial ℚ, (algebraMap S K (heq u) : K) = algebraMap (Polynomial ℚ) K u :=
      fun _ ↦ rfl
    have hsub : Submodule.span S (Submodule.map (Algebra.linearMap R K) P : Set K) ≤
        Submodule.map (Algebra.linearMap S K) (Ideal.span {heq Polynomial.X}) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨q, hqP, rfl⟩
      obtain ⟨g, hg⟩ := Polynomial.X_dvd_iff.mpr hqP
      refine Submodule.mem_map.mpr ⟨heq Polynomial.X * heq g,
        Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _), ?_⟩
      change (algebraMap S K (heq Polynomial.X * heq g) : K) = algebraMap (Polynomial ℚ) K q.1
      rw [_root_.map_mul, hheq, hheq, ← _root_.map_mul, hg]
    obtain ⟨gS, hgS, hgp⟩ := Submodule.mem_map.mp (hsub hp)
    obtain ⟨m, hm⟩ := Ideal.mem_span_singleton.mp hgS
    obtain ⟨u, rfl⟩ := heq.surjective m
    have hpeq : p.1 = Polynomial.X * u := by
      apply IsFractionRing.injective (Polynomial ℚ) K
      have h1 : algebraMap (Polynomial ℚ) K p.1 =
          (algebraMap S K (heq Polynomial.X * heq u) : K) := by
        rw [← hm]; exact hgp.symm
      rwa [_root_.map_mul, hheq, hheq, ← _root_.map_mul] at h1
    change p.1.coeff 0 = 0
    rw [hpeq, Polynomial.coeff_X_mul_zero]
  have hs_noeth := isSemistarNoetherian_ofSubalgebra_of_isNoetherianRing (S := S)
  have hs_sft := isSemistarSFTRing_ofSubalgebra_of_isNoetherianRing (S := S)
  refine ⟨R, inferInstance, inferInstance, K, inferInstance, inferInstance, inferInstance,
    s, P, hnot_noeth, hs_ne_bot, hs_ne_top, SemistarOperation.isFinitary_ofSubalgebra S,
    hs_noeth, hs_sft,
    isAccRadicalQuasiIdeal_ofSubalgebra_of_isNoetherianRing (S := S),
    SemistarOperation.isQuasiPrime_iff.mpr ⟨hP_prime, hP_q⟩, hP_not_fg,
    fun I hI ↦ isSemistarSFTRing_finite_minimalPrimes_of_isQuasiIdeal
      (SemistarOperation.isFinitary_ofSubalgebra S) hs_sft hI⟩

private lemma mem_maximalIdeal_hahnRatInteger_iff (w : (HahnSeries.valuation ℚ ℚ).integer) :
    w ∈ IsLocalRing.maximalIdeal (HahnSeries.valuation ℚ ℚ).integer ↔
      HahnSeries.valuation ℚ ℚ (w : HahnSeries ℚ ℚ) < 1 := by
  have hv := Valuation.integer.integers (HahnSeries.valuation ℚ ℚ)
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hv.isUnit_iff_valuation_eq_one]
  exact ⟨fun hne ↦ lt_of_le_of_ne w.2 hne, fun hlt ↦ ne_of_lt hlt⟩

private lemma single_mem_hahnRatInteger {q : ℚ} (hq : 0 ≤ q) :
    HahnSeries.single q (1 : ℚ) ∈ (HahnSeries.valuation ℚ ℚ).integer := by
  rw [Valuation.mem_integer_iff, HahnSeries.valuation_single _ one_ne_zero,
    ← WithZero.exp_zero, WithZero.exp_le_exp]
  linarith

private lemma single_mem_maximalIdeal_hahnRatInteger {q : ℚ} (hq : 0 < q) :
    (⟨HahnSeries.single q (1 : ℚ), single_mem_hahnRatInteger hq.le⟩ :
      (HahnSeries.valuation ℚ ℚ).integer) ∈
        IsLocalRing.maximalIdeal (HahnSeries.valuation ℚ ℚ).integer := by
  rw [mem_maximalIdeal_hahnRatInteger_iff]
  change HahnSeries.valuation ℚ ℚ (HahnSeries.single q (1 : ℚ)) < 1
  rw [HahnSeries.valuation_single _ one_ne_zero, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  linarith

private lemma hahnSingle_pow (r : ℚ) (n : ℕ) :
    (HahnSeries.single r (1 : ℚ)) ^ n = HahnSeries.single (n * r) (1 : ℚ) := by
  induction n with
  | zero => simp [HahnSeries.single_zero_one]
  | succ m ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul,
      show (m : ℚ) * r + r = ((m + 1 : ℕ) : ℚ) * r by push_cast; ring]

/-- The maximal ideal of `(HahnSeries.valuation ℚ ℚ).integer` is not an SFT-ideal, so
`(HahnSeries.valuation ℚ ℚ).integer` is not a classical SFT-ring. -/
theorem not_isSFTRing_hahnRatInteger :
    ¬ IsSFTRing (HahnSeries.valuation ℚ ℚ).integer := by
  classical
  let W := (HahnSeries.valuation ℚ ℚ).integer
  intro hsft
  obtain ⟨J, ⟨T, hT⟩, hJM, k, hkpos, hpow⟩ :=
    (isSFTRing_iff.mp hsft) (IsLocalRing.maximalIdeal W)
  let S := T.filter (· ≠ 0)
  by_cases hS : S.Nonempty
  · let vals : Finset (WithZero (Multiplicative ℚ)) :=
      S.image fun t : W ↦ HahnSeries.valuation ℚ ℚ (t : HahnSeries ℚ ℚ)
    let M := vals.max' (hS.image _)
    have hM_lt : M < 1 := (Finset.max'_lt_iff _ (hS.image _)).mpr fun v hv ↦ by
      obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hv
      exact (mem_maximalIdeal_hahnRatInteger_iff t).mp
        (hJM (hT ▸ Ideal.subset_span (Finset.mem_filter.mp htS).1))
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
    let IM : Ideal W :=
      { carrier := { w : W | HahnSeries.valuation ℚ ℚ (w : HahnSeries ℚ ℚ) ≤ M }
        zero_mem' := by
          change HahnSeries.valuation ℚ ℚ ((0 : W) : HahnSeries ℚ ℚ) ≤ M
          rw [ZeroMemClass.coe_zero, _root_.map_zero]; exact bot_le
        add_mem' := fun {a b} ha hb ↦ by
          change HahnSeries.valuation ℚ ℚ ((a + b : W) : HahnSeries ℚ ℚ) ≤ M
          rw [Subring.coe_add]; exact (Valuation.map_add _ _ _).trans (max_le ha hb)
        smul_mem' := fun r a ha ↦ by
          change HahnSeries.valuation ℚ ℚ ((r : HahnSeries ℚ ℚ) * (a : HahnSeries ℚ ℚ)) ≤ M
          rw [Valuation.map_mul]; exact mul_le_of_le_one_of_le r.2 ha }
    have hJIM : J ≤ IM := hT ▸ Ideal.span_le.mpr fun t ht ↦ by
      by_cases ht0 : t = 0
      · rw [ht0]; exact IM.zero_mem
      · exact Finset.le_max' vals _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ht, ht0⟩))
    have hk_rat : (0 : ℚ) < 2 * k := by
      have : (0 : ℚ) < k := Nat.cast_pos.mpr hkpos
      linarith
    have hq_div_pos : 0 < q / (2 * k) := div_pos hq_pos hk_rat
    let a : W := ⟨HahnSeries.single (q / (2 * k)) (1 : ℚ), single_mem_hahnRatInteger hq_div_pos.le⟩
    have hval : HahnSeries.valuation ℚ ℚ ((a ^ k : W) : HahnSeries ℚ ℚ) ≤ M :=
      hJIM (hpow a (single_mem_maximalIdeal_hahnRatInteger hq_div_pos))
    have hpow_coe : ((a ^ k : W) : HahnSeries ℚ ℚ) =
        HahnSeries.single (k * (q / (2 * k))) (1 : ℚ) := by
      rw [Subring.coe_pow]
      exact hahnSingle_pow (q / (2 * k)) k
    rw [hpow_coe, HahnSeries.valuation_single _ one_ne_zero, hq_exp, WithZero.exp_le_exp] at hval
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
    have hkq : (k : ℚ) * (q / (2 * k)) = q / 2 := by field_simp [hk0]
    rw [hkq] at hval; linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hT0 : ∀ t ∈ (T : Set W), t ∈ (⊥ : Ideal W) := fun t ht ↦ by
      by_contra ht0
      have htS : t ∈ S := Finset.mem_filter.mpr ⟨ht, fun h0 ↦ ht0 (h0 ▸ (⊥ : Ideal W).zero_mem)⟩
      rw [hS] at htS; exact Finset.notMem_empty t htS
    let a : W := ⟨HahnSeries.single (1 : ℚ) (1 : ℚ), single_mem_hahnRatInteger zero_le_one⟩
    have hak : a ^ k = 0 := Ideal.mem_bot.mp ((hT ▸ Ideal.span_le.mpr hT0)
      (hpow a (single_mem_maximalIdeal_hahnRatInteger zero_lt_one)))
    exact HahnSeries.single_ne_zero (one_ne_zero : (1 : ℚ) ≠ 0)
      (congrArg Subtype.val (eq_zero_of_pow_eq_zero hak))

/-- `(HahnSeries.valuation ℚ ℚ).integer` is NOT a $d$-SFT-ring (`⊥ = d`). -/
theorem not_isSemistarSFTRing_bot_hahnRatInteger :
    ¬ (⊥ : SemistarOperation (HahnSeries.valuation ℚ ℚ).integer
      (HahnSeries ℚ ℚ)).IsSemistarSFTRing :=
  fun h ↦ not_isSFTRing_hahnRatInteger
    ((isSFTRing_iff_isSemistarSFTRing_bot (HahnSeries ℚ ℚ)).mpr h)

/-- `(HahnSeries.valuation ℚ ℚ).integer` satisfies `IsAccRadicalQuasiIdeal` for `⊥ = d`
even though it is not a $d$-SFT-ring, showing that the ascending chain condition on radical
quasi-$\star$-ideals does not imply the $\star$-SFT-ring property. -/
theorem isAccRadicalQuasiIdeal_bot_hahnRatInteger :
    IsAccRadicalQuasiIdeal (⊥ : SemistarOperation (HahnSeries.valuation ℚ ℚ).integer
      (HahnSeries ℚ ℚ)) := by
  let W := (HahnSeries.valuation ℚ ℚ).integer
  refine (isAccRadicalQuasiIdeal_iff_forall_isQuasiPrime
    SemistarOperation.isFinitary_bot).mpr fun P hP ↦ ?_
  obtain ⟨hPp, _⟩ := SemistarOperation.isQuasiPrime_iff.mp hP
  by_cases hP0 : P = ⊥
  · subst hP0
    exact ⟨⊥, SemistarOperation.IsSemistarFinite.of_fg _ (Submodule.FG.map _ Submodule.fg_bot),
      hPp.isRadical.radical.symm⟩
  · obtain ⟨x, hxP, hx0⟩ := (Submodule.ne_bot_iff P).mp hP0
    refine ⟨Ideal.span {x}, SemistarOperation.IsSemistarFinite.of_fg _ (Submodule.FG.map _
      (Submodule.fg_span_singleton x)), ?_⟩
    have hPM : P ≤ IsLocalRing.maximalIdeal W := IsLocalRing.le_maximalIdeal hPp.ne_top
    have hxK0 : (x : HahnSeries ℚ ℚ) ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
    have hMP : IsLocalRing.maximalIdeal W ≤ (Ideal.span {x}).radical := fun y hy ↦ by
      by_cases hy0 : y = 0
      · rw [hy0]; exact Ideal.zero_mem _
      · have hyK0 : (y : HahnSeries ℚ ℚ) ≠ 0 := fun h ↦ hy0 (Subtype.ext h)
        have hyval : HahnSeries.valuation ℚ ℚ (y : HahnSeries ℚ ℚ) < 1 :=
          (mem_maximalIdeal_hahnRatInteger_iff y).mp hy
        have hy_ord : 0 < (y : HahnSeries ℚ ℚ).order := by
          rw [HahnSeries.valuation_eq_exp_neg_order hyK0, ← WithZero.exp_zero,
            WithZero.exp_lt_exp] at hyval
          linarith
        obtain ⟨n, hn⟩ := Archimedean.arch (x : HahnSeries ℚ ℚ).order hy_ord
        refine ⟨n, Ideal.mem_span_singleton.mpr ?_⟩
        rw [Valuation.Integers.dvd_iff_le (Valuation.integer.integers (HahnSeries.valuation ℚ ℚ))]
        change HahnSeries.valuation ℚ ℚ ((y : HahnSeries ℚ ℚ) ^ n) ≤
          HahnSeries.valuation ℚ ℚ (x : HahnSeries ℚ ℚ)
        rw [_root_.map_pow (HahnSeries.valuation ℚ ℚ), HahnSeries.valuation_eq_exp_neg_order hyK0,
          HahnSeries.valuation_eq_exp_neg_order hxK0, ← WithZero.exp_nsmul, WithZero.exp_le_exp,
          smul_neg, neg_le_neg_iff]
        exact hn
    have hradP : (Ideal.span {x}).radical ≤ P := by
      rw [← hPp.isRadical.radical]
      exact Ideal.radical_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxP))
    exact le_antisymm (hPM.trans hMP) hradP

/-- Negative witness on an integral domain: `MvPolynomial ℕ ℚ` fails `IsAccRadicalQuasiIdeal`
for `⊥ = d`. -/
theorem not_isAccRadicalQuasiIdeal_bot_mvPolynomial_nat_rat :
    ¬ IsAccRadicalQuasiIdeal (⊥ : SemistarOperation (MvPolynomial ℕ ℚ)
      (FractionRing (MvPolynomial ℕ ℚ))) := by
  intro hacc
  let evalTrunc : ℕ → MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ := fun n ↦
    MvPolynomial.aeval fun k ↦ if k < n then 0 else MvPolynomial.X k
  let P : ℕ → Ideal (MvPolynomial ℕ ℚ) := fun n ↦ RingHom.ker (evalTrunc n).toRingHom
  have hPmono : Monotone P := monotone_nat_of_le_succ fun n f hf ↦ by
    let dropN : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
      MvPolynomial.aeval fun k ↦ if k = n then 0 else MvPolynomial.X k
    have hcomp : dropN.comp (evalTrunc n) = evalTrunc (n + 1) := by
      ext k
      simp only [AlgHom.coe_comp, Function.comp_apply, evalTrunc, MvPolynomial.aeval_X]
      by_cases hkn : k < n
      · simp [hkn, show k < n + 1 by omega]
      · by_cases hkeq : k = n
        · subst hkeq; simp [dropN]
        · simp [dropN, hkn, hkeq, show ¬ (k < n + 1) by omega]
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe] at hf ⊢
    change (evalTrunc (n + 1)) f = 0
    rw [← hcomp, AlgHom.comp_apply, show (evalTrunc n) f = 0 from hf, _root_.map_zero]
  have hPq : ∀ n, (⊥ : SemistarOperation (MvPolynomial ℕ ℚ)
      (FractionRing (MvPolynomial ℕ ℚ))).IsQuasiIdeal (P n) := fun n ↦ by
    rw [SemistarOperation.isQuasiIdeal_iff]
    ext r
    simp only [SemistarOperation.mem_idealClosure_iff, SemistarOperation.bot_apply,
      Submodule.mem_map, Algebra.linearMap_apply]
    exact ⟨fun ⟨a, ha, hfa⟩ ↦ IsFractionRing.injective _ _ hfa ▸ ha, fun hr ↦ ⟨r, hr, rfl⟩⟩
  obtain ⟨n, hn⟩ := isAccRadicalQuasiIdeal_iff_chain_stabilizes.mp hacc P hPmono hPq
    fun n ↦ (RingHom.ker_isPrime (evalTrunc n).toRingHom).isRadical
  have hXin : MvPolynomial.X n ∈ P (n + 1) := by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe]
    change (evalTrunc (n + 1)) (MvPolynomial.X n) = 0; simp [evalTrunc]
  have hXout : MvPolynomial.X n ∉ P n := by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe]
    change (evalTrunc n) (MvPolynomial.X n) ≠ 0; simp [evalTrunc]
  exact hXout (hn (n + 1) (Nat.le_succ n) ▸ hXin)

/-- `MvPolynomial ℕ ℚ` is not a classical SFT-ring. -/
theorem not_isSFTRing_mvPolynomial_nat_rat : ¬ IsSFTRing (MvPolynomial ℕ ℚ) := fun hsft ↦
  not_isAccRadicalQuasiIdeal_bot_mvPolynomial_nat_rat
    (isSemistarSFTRing_isAccRadicalQuasiIdeal SemistarOperation.isFinitary_bot
      ((isSFTRing_iff_isSemistarSFTRing_bot (FractionRing (MvPolynomial ℕ ℚ))).mp hsft))

/-- Negative witness on a commutative ring with zero divisors: `EventConstZModTwo` is not a
classical SFT-ring. -/
theorem not_isSFTRing_eventConstZModTwo : ¬ IsSFTRing EventConstZModTwo := by
  intro hsft
  obtain ⟨J, hJFG, hJP, k, hkpos, hpow⟩ := isSFTRing_iff.mp hsft eventConstLimitPrime
  have hPJ : eventConstLimitPrime ≤ J := fun a ha ↦ by
    have hpow_a := hpow a ha
    have hidem : a ^ k = a := by
      clear hpow_a hpow hJP hJFG hsft
      induction k with
      | zero => omega
      | succ m ih =>
        rcases m with _ | m
        · simp
        · rw [pow_succ, ih (by omega), isBooleanRing_eventConstZModTwo a]
    exact hidem ▸ hpow_a
  exact not_fg_eventConstLimitPrime (le_antisymm hPJ hJP ▸ hJFG)

end ConcreteWitnesses

end Papers.arxiv_0809_1307
