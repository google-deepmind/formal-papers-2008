# Minimal Prime Ideals and Semistar Operations (`arXiv:0809.1307v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Minimal Prime Ideals and Semistar Operations*
- **Author**: Parviz Sahandi
- **Source**: [`arXiv:0809.1307v2`](https://arxiv.org/abs/0809.1307) (submitted `2008-09-08`,
  revised `2008-12-08`, category `math.AC`)
- **Source paper license**: Public domain dedication (`CC-PDDC`,
  `https://creativecommons.org/publicdomain/`), as recorded in `formalization.yaml`; provided
  without warranties.
- **Modifications / adaptation notice**: The Lean 4 modules in `Papers/arxiv_0809_1307/` and this
  `README.md` (including `## Formalization Notes`) are an AI-generated Lean 4 formalization
  adapted from the source preprint. No endorsement by or affiliation with the original author is
  implied.

## Scope

This formalization covers **every** definition, lemma, proposition, theorem, corollary, and remark in
the compiled body of `main.tex` (Sections 1–2), built unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) — no external axioms, no open-conjecture assumptions,
and no unformalized sections.

Foundational reusable carriers and lemmas for semistar operations on integral domains
(`PaperLib.RingTheory.SemistarOperation`) and generalized star-like operations on commutative rings
with zero divisors (`PaperLib.RingTheory.RingStarOperation`) are placed in
`PaperLib.RingTheory.Ideal.SemistarOperation.{Basic, ZeroDivisor, Bridge}`. All paper-specific
declarations live in `namespace Papers.arxiv_0809_1307`.

## Formalization Notes

**Source**: Parviz Sahandi, *Minimal prime ideals and semistar operations*, `arXiv:0809.1307v2`
(`main.tex`).

One compiled statement in `main.tex` requires an additional finite-type hypothesis as stated; it
has a compiling Lean 4 counterexample on a genuine carrier satisfying every stated assumption
together with repaired finite-type theorems.

---

### Zero-Divisor Remark via the $v$-Operation Without Finite Type (Remark 2.12(1))

1. **Exact source location**:
   `main.tex`, Section 2, Remark 2.12(1) (lines 484–490):
   *"It is routine to see that [HP, Lemma 3.3] the $v$-operation satisfies, these axioms, where $E^v = (E^{-1})^{-1}$, in which $E^{-1} = (R : E) = \{x \in T(R) \mid x E \subseteq R\}$, for $E \in \mathcal{F}(R)$. By this operation Theorem 2.3, is true for rings with zero divisors."*
2. **Mathematical explanation and counterexample**:
   While the $v$-operation $E \mapsto (E^{-1})^{-1}$ satisfies axioms $*_1$–$*_3$ on any commutative
   ring $R$ with total quotient ring $T(R)$, it need not be of finite type, and Theorem 2.3
   cannot be applied to $v$ without passing to $v_f = t$ (or assuming $v$ is of finite type).

   Explicitly, let $R = \mathrm{EventConstInt} \subseteq \mathbb{Z}^{\mathbb{N}}$ be the commutative
   ring (with zero divisors) of eventually constant integer sequences, and let $I = (2) \subseteq R$.
   Since $2 \in R^0$ is regular, $I$ is a quasi-$v$-ideal ($I^v \cap R = I$). Its minimal primes are
   $P_i = \{a \in R \mid 2 \mid a(i)\} = (1 + e_i)$ ($i \in \mathbb{N}$) and
   $P_\infty = \{a \in R \mid \exists N,\, \forall n \ge N,\, 2 \mid a(n)\}$. Each $P_i$ is
   principal, and $P_\infty$ contains every basis idempotent $e_i$, which forces $(P_\infty)^{-1} = R$
   and hence $P_\infty^v = R^v = R = (1)^v$. Thus every minimal prime of $I$ is the radical of a
   $v$-finite ideal, yet $\mathrm{Min}(I) = \{P_i \mid i \in \mathbb{N}\} \cup \{P_\infty\}$ is
   infinite.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_0809_1307.exists_vRingStarOperation_infinite_minimalPrimes` (paired with
   `Papers.arxiv_0809_1307.not_isFinitary_vRingStarOperation_eventConstInt`) in
   [`ZeroDivisorCounterexample.lean`](Papers/arxiv_0809_1307/ZeroDivisorCounterexample.lean).
4. **Amended theorems**:
   - `Papers.arxiv_0809_1307.ringStar_finite_minimalPrimes_of_forall_eq_radical`
     ([`ZeroDivisorAndBoolean.lean`](Papers/arxiv_0809_1307/ZeroDivisorAndBoolean.lean)), proving Theorem 2.3 for any
     finitary `RingStarOperation` on an arbitrary commutative ring $R$;
   - `Papers.arxiv_0809_1307.tRingStarOperation_finite_minimalPrimes_of_isQuasiIdeal`
     (unconditional specialization to $t = v_f$); and
   - `Papers.arxiv_0809_1307.vRingStarOperation_finite_minimalPrimes_of_isQuasiIdeal`
     (specialization to $v$ under the explicit finite-type assumption
     `(vRingStarOperation R K).IsFinitary`).

---

### Additional Proof Details & Typographical Slips

- **Proof of Theorem 2.3**: Line 287 prints $J + aR$ for $Q + aR$, and line 294 prints equality in
  place of $\sqrt{A}\sqrt{B} \subseteq \sqrt{AB}$; the inclusion
  $\sqrt{A}\sqrt{B} \subseteq \sqrt{AB}$ suffices directly for the chain in lines 291–298.
- **Lemma 2.7, Corollary 2.8, and Corollary 2.9**: Lines 347–348 and 366–367 include the
  nondegeneracy restrictions $I \neq (0)$ and $I^\star \cap R \neq R$, and line 389 prints $D$ for
  the domain $R$. Lemma 2.7 genuinely relies on `s.IsStable` and `s.IsFinitary` for
  $\star$-$\mathrm{Min}(I) = \mathrm{Min}(I^\star \cap R)$; both Lemma 2.7 and Corollary 2.8 hold
  without the nondegeneracy restrictions on $I$, and Corollary 2.9 holds even without `s.IsStable`
  or `s.IsFinitary` (via passing to $\star_f$ and $\star\text{-}\mathrm{Min}(I) \subseteq
  \star_f\text{-}\mathrm{Min}(I)$, formalized in
  `IsSemistarNoetherian.finite_starMin_unconditional`).
- **Proof of Proposition 2.10 (`(3) ⇒ (1)`, line 445)**: Starting the strictly ascending chain at
  $I_1 = \sqrt{(x)}$ need not produce a quasi-$\star$-ideal when $R^\star \ne R$ (e.g., $x = 6$ for
  $\star = \mathrm{ofSubalgebra}(\mathbb{Z}[1/2])$ on $\mathbb{Z}$); starting from $(0)$ or using
  $I_1 = \sqrt{(x)^\star \cap R}$ repairs the chain without altering the statement.
- **Corollary 2.14 (line 551)**: The statement omits repeating the finite-type assumption from
  Proposition 2.13, but the conclusion holds unconditionally both with and without `s.IsFinitary`
  because a $\star$-SFT-ring transfers to $\star_f$ and every quasi-$\star$-ideal is a
  quasi-$\star_f$-ideal.
- **Proof of Proposition 2.15 (line 576)**: $(L_1)^\star (L_1)^\star \subseteq (L_1 L_2)^\star$ is
  a typographical slip for $(L_1)^\star (L_2)^\star \subseteq (L_1 L_2)^\star$.

## Module Architecture

| Module | Mathematical Scope |
|:--- |:--- |
| [`MinimalPrimes.lean`](Papers/arxiv_0809_1307/MinimalPrimes.lean) | Section 1 $\star$-$\mathrm{Min}(I)$ (`starMin`) & unconditional minimal-prime inclusion; Lemma 2.1; Remark 2.2; Theorem 2.3; Corollaries 2.4–2.6 (Gilmer–Heinzer/Anderson, $t$-ideals, Noetherian overrings); Lemma 2.7; Corollaries 2.8–2.9 (stable & $\star$-Noetherian domains); non-Noetherian joint witnesses; comparison lemmas for `PaperLib`'s `semistarMinimalPrimes`. |
| [`AccAndSFT.lean`](Papers/arxiv_0809_1307/AccAndSFT.lean) | Proposition 2.10; Corollary 2.11; Arnold (1973) SFT ideals/rings and $\star$-Noetherian $\implies$ $\star$-SFT; Proposition 2.13; Corollary 2.14; Proposition 2.15; non-Noetherian $\star$-SFT and non-SFT separation witnesses. |
| [`ZeroDivisorAndBoolean.lean`](Papers/arxiv_0809_1307/ZeroDivisorAndBoolean.lean) | Remark 2.12(1) embedding (`PaperLib.RingTheory.SemistarOperation.toRingStarOperation`) and generalization of Theorem 2.3 to commutative rings with zero divisors (`RingStarOperation`, $t$, finitary $v$, `ℤ × ℤ` witnesses), plus Remark 2.12(2) classification of minimal primes of `EventConstZModTwo`. |
| [`ZeroDivisorCounterexample.lean`](Papers/arxiv_0809_1307/ZeroDivisorCounterexample.lean) | Counterexample for Remark 2.12(1) on `EventConstInt` with `(2)` and non-finitary `vRingStarOperation`. |

## Source-to-Lean Correspondence

All paper-specific declarations below reside in `namespace Papers.arxiv_0809_1307`; foundational
semistar and ring-star API declarations reside in `namespace PaperLib.RingTheory`.

| Source Location (`main.tex`) | Module | Lean Declarations |
|:--- |:--- |:--- |
| Section 1 (`lines 140–207`): $\overline{\mathcal{F}}(R)$, $\star_1$–$\star_3$, (1)–(3), (semi)star, quasi-$\star$-ideals, $\star_f$, $\star$-finite, $d_R, v_R, t_R$ | `PaperLib.RingTheory.Ideal.SemistarOperation.Basic` | `SemistarOperation`, `dSemistarOperation`, `eSemistarOperation`, `vSemistarOperation`, `tSemistarOperation`, `SemistarOperation.oneSubalgebra`, `IsSemistar`, `finitary`, `IsFinitary`, `IsSemistarFinite`, `idealClosure`, `IsQuasiIdeal`, `IsQuasiPrime`, `IsQuasiIdeal.of_mem_minimalPrimes` |
| Section 1 (`lines 195–202`): $\star$-$\mathrm{Min}(I)$, $d$-$\mathrm{Min}(I) = \mathrm{Min}(I)$, $\star$-$\mathrm{Min}(I) \subseteq \mathrm{Min}(I^\star \cap R)$, $\star_f$-$\mathrm{Min}(I) = \mathrm{Min}(I)$ | [`MinimalPrimes.lean`](Papers/arxiv_0809_1307/MinimalPrimes.lean) | `starMin`, `starMin_bot`, `starMin_subset_minimalPrimes_idealClosure`, `starMin_eq_minimalPrimes_of_isQuasiIdeal` |
| Lemma 2.1 (`lines 213–224`) | [`MinimalPrimes.lean`](Papers/arxiv_0809_1307/MinimalPrimes.lean) | `isQuasiIdeal_radical` |
| Remark 2.2 (`lines 226–234`) | [`MinimalPrimes.lean`](Papers/arxiv_0809_1307/MinimalPrimes.lean) | `idealInOneSubalgebra`, `comap_radical_idealInOneSubalgebra` |
| Theorem 2.3 (`lines 238–303`) | [`MinimalPrimes.lean`](Papers/arxiv_0809_1307/MinimalPrimes.lean) | `finite_minimalPrimes_of_forall_eq_radical`, `exists_nonNoetherian_theorem_gh_witness` |
| Corollary 2.4 (`lines 308–313`, Gilmer–Heinzer / Anderson) | [`MinimalPrimes.lean`](Papers/arxiv_0809_1307/MinimalPrimes.lean) | `finite_minimalPrimes_of_forall_eq_radical_fg` |
| Corollary 2.5 (`lines 320–323`, $t$-ideal case) | [`MinimalPrimes.lean`](Papers/arxiv_0809_1307/MinimalPrimes.lean) | `tSemistarOperation_finite_minimalPrimes_of_isQuasiIdeal` |
| Corollary 2.6 (`lines 325–338`, Noetherian overring $S$) | [`MinimalPrimes.lean`](Papers/arxiv_0809_1307/MinimalPrimes.lean) | `finite_minimalPrimes_of_isNoetherianRing_subalgebra`, `exists_nonNoetherian_subalgebra_minimalPrimes_witness` |
| Lemma 2.7 (`lines 340–363`, stable $\star$) | [`MinimalPrimes.lean`](Papers/arxiv_0809_1307/MinimalPrimes.lean) | `starMin_eq_minimalPrimes_idealClosure_of_isStable`, `comap_radical_idealInOneSubalgebra_eq_sInf_starMin` |
| Corollary 2.8 (`lines 365–377`) | [`MinimalPrimes.lean`](Papers/arxiv_0809_1307/MinimalPrimes.lean) | `finite_starMin_of_isStable` |
| Corollary 2.9 (`lines 379–390`, Picozza $\star$-Noetherian) | [`MinimalPrimes.lean`](Papers/arxiv_0809_1307/MinimalPrimes.lean), [`AccAndSFT.lean`](Papers/arxiv_0809_1307/AccAndSFT.lean) | `IsSemistarNoetherian`, `IsSemistarNoetherian.isSemistarFinite`, `IsSemistarNoetherian.finite_starMin`, `IsSemistarNoetherian.finite_starMin_unconditional` |
| Proposition 2.10 (`lines 395–450`) | [`AccAndSFT.lean`](Papers/arxiv_0809_1307/AccAndSFT.lean) | `IsAccRadicalQuasiIdeal`, `accRadicalQuasiIdeal_tfae` |
| Corollary 2.11 (`lines 452–460`) | [`AccAndSFT.lean`](Papers/arxiv_0809_1307/AccAndSFT.lean) | `finite_starMin_of_isAccRadicalQuasiIdeal` |
| Remark 2.12(1) (`lines 462–490`): rings with zero divisors, $*_1$–$*_3$, (i)–(iii), domain embedding, $v$, & counterexample | [`ZeroDivisorAndBoolean.lean`](Papers/arxiv_0809_1307/ZeroDivisorAndBoolean.lean), [`ZeroDivisorCounterexample.lean`](Papers/arxiv_0809_1307/ZeroDivisorCounterexample.lean), `PaperLib.RingTheory.Ideal.SemistarOperation.Bridge`, `PaperLib.RingTheory.Ideal.SemistarOperation.ZeroDivisor` | `RingStarOperation`, `SemistarOperation.toRingStarOperation`, `vRingStarOperation`, `tRingStarOperation`, `ringStar_finite_minimalPrimes_of_forall_eq_radical`, `tRingStarOperation_finite_minimalPrimes_of_isQuasiIdeal`, `vRingStarOperation_finite_minimalPrimes_of_isQuasiIdeal`, `exists_vRingStarOperation_infinite_minimalPrimes` |
| Remark 2.12(2) (`lines 505–514`): eventually constant $\mathbb{Z}/2\mathbb{Z}$ sequences | [`ZeroDivisorAndBoolean.lean`](Papers/arxiv_0809_1307/ZeroDivisorAndBoolean.lean) | `EventConstZModTwo`, `isBooleanRing_eventConstZModTwo`, `krullDimLE_zero_eventConstZModTwo`, `minimalPrimes_eventConstZModTwo_eq`, `infinite_minimalPrimes_eventConstZModTwo`, `isPrincipal_eventConstCoordPrime`, `not_exists_fg_radical_eq_eventConstLimitPrime` |
| Section 2 (`lines 519–536`): SFT & $\star$-SFT definitions | [`AccAndSFT.lean`](Papers/arxiv_0809_1307/AccAndSFT.lean), `PaperLib.RingTheory.Ideal.SemistarOperation.Basic` | `IsSFT`, `IsSFTRing`, `SemistarOperation.IsSemistarSFTIdeal`, `SemistarOperation.IsSemistarSFTRing`, `IsSemistarNoetherian.isSemistarSFTRing` |
| Proposition 2.13 (`lines 538–549`) | [`AccAndSFT.lean`](Papers/arxiv_0809_1307/AccAndSFT.lean) | `isSemistarSFTRing_isAccRadicalQuasiIdeal` |
| Corollary 2.14 (`lines 551–552`) | [`AccAndSFT.lean`](Papers/arxiv_0809_1307/AccAndSFT.lean) | `isSemistarSFTRing_finite_minimalPrimes_of_isQuasiIdeal`, `isQuasiIdeal_finite_minimalPrimes_of_isSemistarSFTRing` |
| Proposition 2.15 (`lines 557–580`) | [`AccAndSFT.lean`](Papers/arxiv_0809_1307/AccAndSFT.lean) | `isSemistarSFTRing_iff_forall_quasiPrime` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_0809_1307.MinimalPrimes Papers.arxiv_0809_1307.AccAndSFT \
  Papers.arxiv_0809_1307.ZeroDivisorAndBoolean Papers.arxiv_0809_1307.ZeroDivisorCounterexample
lake exe axioms --module Papers.arxiv_0809_1307.MinimalPrimes \
  --module Papers.arxiv_0809_1307.AccAndSFT \
  --module Papers.arxiv_0809_1307.ZeroDivisorAndBoolean \
  --module Papers.arxiv_0809_1307.ZeroDivisorCounterexample
```
