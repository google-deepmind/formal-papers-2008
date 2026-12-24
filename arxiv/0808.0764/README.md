# Formalization of `arxiv:0808.0764`

> This formalization is of v4 of the paper on arXiv; see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Paper:** Scott Morrison, Emily Peters, Noah Snyder, *Skein theory for the $D_{2n}$ planar algebras* (2008)
- **Source:** <https://arxiv.org/abs/0808.0764v4>
- **License:** Original paper licensed under `CC-BY-3.0` (<https://creativecommons.org/licenses/by/3.0/>), provided without warranties. This AI-generated Lean 4 formalization is an adapted work licensed under `Apache-2.0`; no endorsement by the original authors is implied.

## Main Results

All numbered definitions, facts, lemmas, theorems, corollaries, the Main Theorem, and Appendix A ($T_n$ tadpole planar algebras) of `arXiv:0808.0764v4` are formalized `sorry`-free under standard Lean axioms, with the scope restrictions listed under [Scope](#scope) below.

### Main Body (Sections 1-4)

| Source Result | Description | Lean Declaration |
| :--- | :--- | :--- |
| Definition 1.1 (`def:pa`) | Presentation of the planar algebra `D_{2n}` with generator `S` and 4 skein relations | `Papers.arxiv_0808_0764.D2nPA`, `Papers.arxiv_0808_0764.d2nPA_delta`, `Papers.arxiv_0808_0764.d2nPA_rotS`, `Papers.arxiv_0808_0764.d2nPA_capS`, `Papers.arxiv_0808_0764.d2nPA_twoS` |
| The Main Theorem (`thm:main`) | `D_{2n}` is a subfactor planar algebra (spherical, finite-dimensional, positive definite) with principal graph `D_{2n}` | `Papers.arxiv_0808_0764.d2nPA_main_theorem` |
| Definition 2.1 | Quantum integers `[k]_q` (specialised to `q = exp(i pi / (4n - 2))`; the general `[k]` is TauCeti's `qInt`) | `Papers.arxiv_0808_0764.qNum`, `Papers.arxiv_0808_0764.qNumReal`, `Papers.arxiv_0808_0764.qNum_eq_div` |
| Definition 2.2 | Temperley-Lieb pictures (not redefined: TauCeti's planar matchings) | `TauCeti.PlanarMatching`, `TauCeti.TLDiagram` |
| Definition 2.3 | Temperley-Lieb planar algebra, Kauffman crossing, and Jones-Wenzl idempotents (the image of TauCeti's `jonesWenzl` in any planar algebra) | `Papers.arxiv_0808_0764.UnshadedPlanarAlgebra.jwq`, `Papers.arxiv_0808_0764.UnshadedPlanarAlgebra.jwq_eq_tlMap`, `Papers.arxiv_0808_0764.D2nSpinTL`, `Papers.arxiv_0808_0764.D2nTLQuot`, `Papers.arxiv_0808_0764.delta_d2nA`, `Papers.arxiv_0808_0764.braid11_d2nA` |
| Fact (Sec. 2.2) | Wenzl's recursion, and the trace and partial trace of Jones-Wenzl idempotents | `Papers.arxiv_0808_0764.wenzl_relation_d2n`, `Papers.arxiv_0808_0764.planarTrace_jwD2n`, `Papers.arxiv_0808_0764.partialTrace_jwD2n` |
| Lemma 2.4 | Reconnecting strands cabled by `f^{(4n - 4)}` | `Papers.arxiv_0808_0764.jwQuot_top_reconnect` |
| Lemma 2.5 (`lem:f-twist`) | A strand twisted once and passed into `f^{(4n - 4)}` gives `i`, and the full twist on `f^{(4n - 4)}` equals `1` | `Papers.arxiv_0808_0764.jwD2n_single_strand_twist`, `Papers.arxiv_0808_0764.jwD2n_full_twist` |
| Lemma 2.6 | Overcrossing, undercrossing, and identity cabled by `f^{(4n - 4)}` agree | `Papers.arxiv_0808_0764.jwQuot_top_overcrossing_eq_id`, `Papers.arxiv_0808_0764.jwQuot_top_undercrossing_eq_id` |
| Theorem 3.1 (`easyconsequences`) | Consequences of Definition 1.1: `S^2`, all caps on `S`, `f^{(4n - 3)} = 0`, and `enoughcappings` | `Papers.arxiv_0808_0764.d2nPA_StimesS`, `Papers.arxiv_0808_0764.d2nPA_otherScaps`, `Papers.arxiv_0808_0764.d2nPA_jw_top_eq_zero`, `Papers.arxiv_0808_0764.d2nPA_enoughcappings` |
| Theorem 3.2 (`thm:passacrossS`) | Pulling a strand over/under `S` (`Z^+ = 1`, `Z^- = -1`) | `Papers.arxiv_0808_0764.d2nPA_pullover`, `Papers.arxiv_0808_0764.d2nPA_pullunder` |
| Corollary 3.3 (`cor:atmost1S`) | Every diagram is a linear combination of diagrams with at most one `S` | `Papers.arxiv_0808_0764.d2nPA_at_most_one_S` |
| Corollary 3.4 (`cor:evaluation`) | Every closed diagram is a scalar multiple of the empty diagram | `Papers.arxiv_0808_0764.d2nPA_closed_eq_smul` |
| Corollary 3.5 (`cor:spherical`) | `D_{2n}` is spherical | `Papers.arxiv_0808_0764.d2nPA_isSpherical` |
| Theorem 3.6 | Consistency: the empty diagram is nonzero (`dim Hom(0, 0) = 1`); proved by a different route from the paper's, see [Scope](#scope) | `Papers.arxiv_0808_0764.d2nPA_id_zero_ne_zero`, `Papers.arxiv_0808_0764.d2nPA_finrank_zero` |
| Definition 3.7 (`defn:algorithm`) | Nondeterministic closed-diagram evaluation algorithm: a step picks a pair of `S` boxes joined by an arc and replaces them by two `f^{(4n - 4)}` boxes joined by a cable, with factor `[2n - 1]_q i^{r_1 + r_2}` | `Papers.arxiv_0808_0764.EvalAlgorithm`, `Papers.arxiv_0808_0764.sPairE`, `Papers.arxiv_0808_0764.fPairE` |
| Theorem 3.8 (`thm:algorithm-well-defined`) | The algorithm can be run on every closed diagram, and every run returns the evaluation of the diagram, so the result is independent of the choices of pairs, arcs and order | `Papers.arxiv_0808_0764.evalAlgorithm_existsUnique`, `Papers.arxiv_0808_0764.evalAlgorithm_exists`, `Papers.arxiv_0808_0764.evalAlgorithm_well_defined`, `Papers.arxiv_0808_0764.evalAlgorithm_sound`, `Papers.arxiv_0808_0764.evalAlgorithm_d2n_existsUnique`, `Papers.arxiv_0808_0764.evalAlgorithm_ssClosed`, `Papers.arxiv_0808_0764.evalAlgorithm_crossed_exists` |
| Definition 4.1 | Projection tensor category `C_P` of a planar algebra | `Papers.arxiv_0808_0764.ProjObj`, `Papers.arxiv_0808_0764.ProjHom` |
| Definition 4.2 | Matrix category `Mat(C_P)` | `Papers.arxiv_0808_0764.MatObj`, `Papers.arxiv_0808_0764.MatHom`, `Papers.arxiv_0808_0764.MatIso` |
| Lemma 4.3 | Orthogonal sum of projections `pi_1 + pi_2 ≅ pi_1 ⊕ pi_2` | `Papers.arxiv_0808_0764.matIsoAddOrth` |
| Definition 4.4 | Minimal projections | `Papers.arxiv_0808_0764.IsMinimalProj` |
| Definition 4.5 | Semisimple planar algebras | `Papers.arxiv_0808_0764.IsSemisimplePA` |
| Definition 4.6 | Principal (multi-)graph | `Papers.arxiv_0808_0764.principalGraphMult` |
| Theorem 4.7 | `D_{2n}` is semisimple with minimal projections `{f^{(0)}, ..., f^{(2n-3)}, P, Q}` and principal graph `D_{2n}` | `Papers.arxiv_0808_0764.d2nPA_isSemisimple`, `Papers.arxiv_0808_0764.d2nPA_principalGraphMult` |
| Remark (Sec. 4.1) | Self-adjointness and duality of `f^{(k)}`, `P`, `Q` | `Papers.arxiv_0808_0764.adj_d2nObj`, `Papers.arxiv_0808_0764.dual_d2nObj_jw`, `Papers.arxiv_0808_0764.dual_d2nObj_P`, `Papers.arxiv_0808_0764.dual_d2nObj_Q` |
| Lemma 4.8 (`LemmasA1`) | Minimality of `f^{(k)}` (`0 <= k <= 2n - 3`) | `Papers.arxiv_0808_0764.isMinimalProj_jw` |
| Lemma 4.9 (`LemmasA2`) | Minimality of `P` and `Q` | `Papers.arxiv_0808_0764.isMinimalProj_P`, `Papers.arxiv_0808_0764.isMinimalProj_Q` |
| Lemma 4.10 (`lem:no-homs`) | Orthogonality of distinct minimal projections | `Papers.arxiv_0808_0764.d2nObj_orthogonal` |
| Lemma 4.11 (`LemmasB1`) | `f^{(k)} ⊗ X ≅ f^{(k - 1)} ⊕ f^{(k + 1)}` (`1 <= k <= 2n - 4`) | `Papers.arxiv_0808_0764.matIsoJwTensorX` |
| Lemma 4.12 (`LemmasB2`) | `f^{(2n - 3)} ⊗ X ≅ f^{(2n - 4)} ⊕ P ⊕ Q` | `Papers.arxiv_0808_0764.matIsoJwLastTensorX` |
| Lemma 4.13 (`LemmasB3`) | `P ⊗ X ≅ f^{(2n - 3)}` and `Q ⊗ X ≅ f^{(2n - 3)}` | `Papers.arxiv_0808_0764.matIsoPTensorX`, `Papers.arxiv_0808_0764.matIsoQTensorX` |
| Theorem 4.14 | Full commutative fusion table for `D_{2n}`, with `f^{(j)} ⊗ f^{(k)}` for all `j, k <= 2n - 2` (`f^{(2n - 2)} ≅ P ⊕ Q`) | `Papers.arxiv_0808_0764.matIso_jw_tensor_jw_small`, `Papers.arxiv_0808_0764.matIso_jw_tensor_jw_large`, `Papers.arxiv_0808_0764.jwObj`, `Papers.arxiv_0808_0764.matIsoJwObjTop`, `Papers.arxiv_0808_0764.matIso_P_tensor_jw_odd`, `Papers.arxiv_0808_0764.matIso_Q_tensor_jw_odd`, `Papers.arxiv_0808_0764.matIso_P_tensor_jw_even`, `Papers.arxiv_0808_0764.matIso_Q_tensor_jw_even`, `Papers.arxiv_0808_0764.matIso_P_tensor_P`, `Papers.arxiv_0808_0764.matIso_Q_tensor_Q`, `Papers.arxiv_0808_0764.matIso_P_tensor_Q`, `Papers.arxiv_0808_0764.matIso_Q_tensor_P`, `Papers.arxiv_0808_0764.matIso_tensor_comm` |
| Definition 4.15 | Theta symbols and quantum dimensions (the closed theta diagram of the chosen trivalent vertices equals the value table `d2nThetaReal`) | `Papers.arxiv_0808_0764.d2nThetaReal`, `Papers.arxiv_0808_0764.d2nStep_closed_theta`, `Papers.arxiv_0808_0764.d2nThetaReal_jw_succ`, `Papers.arxiv_0808_0764.d2nThetaReal_jw_P`, `Papers.arxiv_0808_0764.d2nThetaReal_jw_Q` |
| Definition 4.16 | Tree diagrams indexed by principal-graph paths (all boundary labels `X`, the case the paper uses) | `Papers.arxiv_0808_0764.D2nPathTo`, `Papers.arxiv_0808_0764.D2nClosedPath`, `Papers.arxiv_0808_0764.treeBasisElem` |
| Theorem 4.17 (`thm:identity-tree`) | Decomposition of `id_k` as a weighted sum of tree diagrams | `Papers.arxiv_0808_0764.d2nPA_id_eq_sum_tree` |
| Theorem 4.18 | Orthogonal positive basis of tree diagrams for `Hom(0, k)` | `Papers.arxiv_0808_0764.d2nTreeBasis`, `Papers.arxiv_0808_0764.treeBasisElem_inner`, `Papers.arxiv_0808_0764.treeNormReal_pos` |
| Corollary 4.19 | Positive definiteness of `D_{2n}` | `Papers.arxiv_0808_0764.d2nPA_pos_def` |

### Appendix A: The Tadpole Planar Algebras `T_n`

| Source Result | Description | Lean Declaration |
| :--- | :--- | :--- |
| Appendix A (v4 rotation sign check) | Literal v4 `rot S = i • S` collapses odd-strand `T_n` (`S = 0`, `id 0 = 0`) | `Papers.arxiv_0808_0764.tnPA_genS_eq_zero_of_rot_eq_I_smul` |
| Appendix A (Presentation) | Presentation of `T_n` with `k = 2n + 1` strands, `q = exp(i pi / (2n + 3))`, `rot S = S` | `Papers.arxiv_0808_0764.TnPA` |
| Appendix A (Braiding) | Pulling a strand over/under `S` (`Z^+ = Z^- = (-1)^{n + 1}`); the sign is `+1` for `k ≡ 3 (mod 4)`, and for `k ≡ 1 (mod 4)` after negating the crossings | `Papers.arxiv_0808_0764.tnPA_pullover`, `Papers.arxiv_0808_0764.tnPA_pullunder`, `Papers.arxiv_0808_0764.tnPA_braided_mod4_eq3`, `Papers.arxiv_0808_0764.tnPA_bosonCrossing_eq_neg_mod4_eq1` |
| Appendix A (Evaluation & Consistency) | Closed diagrams evaluate to scalars, sphericity, and consistency (`id 0 ≠ 0`) | `Papers.arxiv_0808_0764.tnPA_closed_eq_smul`, `Papers.arxiv_0808_0764.tnPA_isSpherical`, `Papers.arxiv_0808_0764.tnPA_id_zero_ne_zero` |
| Appendix A (Principal graph `T_n`) | Mirror isomorphism `f^{(i)} ≅ f^{(2n + 1 - i)}`, semisimplicity, and principal graph `T_n` | `Papers.arxiv_0808_0764.tnPAIsoMirror`, `Papers.arxiv_0808_0764.tnPA_isSemisimple`, `Papers.arxiv_0808_0764.tnPA_principalGraphMult` |

## Scope

- **Theorem 3.6 (consistency)** is not proved by the paper's route through the evaluation algorithm. Instead `D2nPA` is mapped, by its universal property (`D2nPA.lift`), into a `Z/2`-graded extension of the Temperley-Lieb quotient by `f^{(4n - 4)}` (`BosonExtData.toPA`, `D2nEvalModel`), in which the empty diagram is visibly nonzero. The same model is what makes the algorithm sound.
- **Definition 3.7 and Theorem 3.8.** `EvalAlgorithm` is the algorithm on closed diagrams built from `S`, `f^{(4n - 4)}` and crossings, with isotopy taken to be equality in the free planar algebra. A choice in Step 1 of a pair of `S` boxes and an arc joining them is recorded as an isotopy of the diagram to `X ; (S rotated r_1 times ⊗ id_m ⊗ S rotated r_2 times) ; Y`, and the step replaces the middle by two `f^{(4n - 4)}` boxes joined by `4n - 4` strands that cross the `m` strands. Theorem 3.8 (`evalAlgorithm_existsUnique`) has two parts. Uniqueness (`evalAlgorithm_well_defined`) is deduced from soundness (`evalAlgorithm_sound`: every run returns the value of the diagram in `D2nPA`), so the logical order is the reverse of the paper's, which proves independence of choices by hand and deduces Theorem 3.6. Existence (`evalAlgorithm_exists`) is by induction on the number of `S` boxes: isolate one `S` box in a layer of its own, then a second one above or below it, and bend the strands of the part between them that lie to the right of the upper box down around it (`exists_S_pair`), which brings the two boxes to one height with the arc crossing the strands between them. The runs built this way use unrotated boxes; `evalAlgorithm_crossed_exists` gives a run with a rotated box and a crossed strand, and `evalAlgorithm_ssClosed` computes the value `[2n - 1]_q` on `tr(S' S)`.
- **Theorem 3.1(4) (`d2nPA_enoughcappings`)** is stated for windows of consecutive boundary points that do not pass the marked point; the general case follows by rotating with `d2nPA_rotS`, which is not stated separately.
- **Definition 4.16 (tree diagrams)** is formalized for boundary labels all equal to `X = f^{(1)}`, which is the only case the paper uses (Theorems 4.17 and 4.18).
- **Definitions 4.1 and 4.5.** Objects of the projection category (`ProjObj`) are idempotents, where Definition 4.1 asks for projections (self-adjoint idempotents), and semisimplicity (`IsSemisimplePA`) is stated relative to a family of minimal objects, where Definition 4.5 is intrinsic. Both make the results proved about them stronger, and they imply the paper's forms.
- **Quantum integers (Definition 2.1)** are specialised to `q = exp(i pi / (4n - 2))` (`qNum`); the generic quantum integer is TauCeti's `qInt`, and `qNum n k = qInt (q + q^{-1}) k`.

## Formalization Notes

During formalization of `arXiv:0808.0764v4`, we found the following discrepancies in the v4 manuscript. None affects the main results; each was resolved to its corrected statement (and the printed version is witnessed in Lean where relevant):

1. **Definition 3.7 / Theorem 3.8 (Evaluation algorithm, Step 1 factor):**
   In v4 (`consistency.tex`), Step 1 of the evaluation algorithm scales by `1 / [2n - 1]_q` when eliminating a pair of `S` boxes. By Relation 4 (`d2nPA_twoS`), `S_up ∘ S_down = [2n - 1]_q • f^{(4n - 4)}`, so the factor is `[2n - 1]_q`. For example, at `n = 2` the closure `tr(S' S)` evaluates to `[3]_q = 2`, while the printed factor gives `1 / 2` (`Papers.arxiv_0808_0764.trace_SS_ne_inv_qNum`). `EvalAlgorithm` uses the factor `[2n - 1]_q`.

2. **Definition 3.7 (Direction of the replacement strands):**
   The text and Figure 3 of `consistency.tex` say that the `4n - 4` replacement strands cross *above* the strands of the diagram. With the crossing convention of `ResolvedCrossing.tex` and the signs of Theorem 3.2 (a strand pulled over `S` gives `+1`, under `S` gives `-1`), sliding one `S` box along the arc requires the strands of the diagram to pass over it, so the replacement strands must pass *under*; strands above give an extra factor `-1` for each strand crossed. For one crossed strand the pair of `S` boxes is `-[2n - 1]_q` times the replacement with strands above (`Papers.arxiv_0808_0764.sPair_eq_neg_overCable`), and it is nonzero (`Papers.arxiv_0808_0764.algEval_sPairE_one_ne_zero`). This is not a matter of drawing convention: the paper's own statements fix the direction. By Theorem 3.2 as printed (`braiding.tex`), a strand moves freely above an `S` box and picks up `-1` below it, equivalently (introduction, `intro.tex`) `S` pulled over a strand becomes `-S`; so sliding one `S` box along the arc to its partner without a sign takes it under the strands the arc crosses. Also, in the second row of Figure 3 (`arc-connection2`) a single strand is wrapped around `f^{(4n - 4)}` with undercrossings for that strand, which is `i` by the first part of Lemma 2.5, so with the cable above the two rows of Figure 3 differ by `i · i = -1`, although they are the same diagram with two choices of arc; with the cable below, Lemma 2.5 gives `-i` and the factor `i` put in by hand cancels it, as Stage iv of the proof of Theorem 3.8 intends. The formalized algorithm crosses under.

3. **Theorem 4.14 (Upper summation bounds for `P ⊗ Q`):**
   In v4 (`category.tex`), the macros for the `4l` and `4l + 2` sums use upper bounds `(n - 3) / 2` and `(n - 4) / 2`, respectively. Because `2n - 4` is divisible by `4` when `n` is even and congruent to `2 (mod 4)` when `n` is odd, these upper bounds omit the top summand `f^{(2n - 4)}` from `P ⊗ Q` for every `n >= 2` (for example, at `n = 2` even the printed bound `(2 - 3) / 2 < 0` gives an empty sum instead of `P ⊗ Q ≅ f^{(0)}`, and at `n = 3` odd `(3 - 4) / 2 < 0` gives an empty sum instead of `P ⊗ Q ≅ f^{(2)}`; the dimensions then do not add up to `dim P · dim Q = ([2n - 1]_q / 2)^2`). Replacing the upper bounds by the ranges `4l <= 2n - 4` and `4l + 2 <= 2n - 4` (`matIso_P_tensor_Q`, `matIso_Q_tensor_P`) restores `f^{(2n - 4)}` in `P ⊗ Q`; the `P ⊗ P` and `Q ⊗ Q` lines are correct as printed (`matIso_P_tensor_P`, `matIso_Q_tensor_Q`).

4. **Proof of Theorem 4.18 (Traces of `P` and `Q`):**
   In the proof of Theorem 4.18 (`basis.tex`), v4 writes `tr(P) = tr(Q) = [2n - 2]_q / 2`. Since `P + Q = f^{(2n - 2)}` and `tr(f^{(2n - 2)}) = [2n - 1]_q`, the trace is `[2n - 1]_q / 2` (`Papers.arxiv_0808_0764.rightTrace_d2nObj`, `Papers.arxiv_0808_0764.d2nTraceReal`).

5. **Proof of Theorem 3.1(3) (Coefficient in `JWzeroputinS`):**
   In the proof that `f^{(4n - 3)} = 0` (figure `JWzeroputinS`), the coefficient `[2]_q / [2n - 2]_q^2` should be `[2]_q / [2n - 1]_q^2`: each of the two copies of `f^{(4n - 4)}` is replaced by `S S / [2n - 1]_q`.

6. **Appendix A (Rotation relation and indexing for `T_n`):**
   In v4 (`appendix.tex`), the presentation reuses the `D_{2n}` rotation relation `rot S = i • S`. For odd `k = 2n + 1`, `k`-fold rotation is the identity on `0 -> k` morphisms, whereas `i^{2n + 1} = ±i ≠ 1`, so `rot S = i • S` forces `S = 0` and (via `S_up ∘ S_down = [n + 1]_q • f^{(2n + 1)}`) forces `id 0 = 0` (`Papers.arxiv_0808_0764.tnPA_genS_eq_zero_of_rot_eq_I_smul`). The rotation relation consistent with `Z^+ = Z^- = (-1)^{(k + 1) / 2} = (-1)^{n + 1}` is `rot S = S`, which is used in `Papers.arxiv_0808_0764.TnPA`. Additionally, the opening paragraph of Appendix A mixes two indexing conventions (`A_{2n}` with `f^{(2n - 2)}` vs. `k = 2n + 1` with `q = exp(i pi / (2n + 3))`, which corresponds to `A_{2n + 2}` and `f^{(2n)}`); our formalization uniformly adopts `k = 2n + 1`, `q = exp(i pi / (2n + 3))` from the presentation, so `T_n` has `n + 1` simple objects `{f^{(0)}, ..., f^{(n)}}` with a self-loop at `f^{(n)}` (the graph called `T_{n+1}` in the indexing of the opening paragraph).

7. **Minor typos.**
   - `presentation.tex` (the Remark in Section 3.1): at the special value `[2]_q = 2 cos(pi / (k + 2))` the Jones-Wenzl idempotent that vanishes is `f^{(k + 1)}`, not `f^{(k)}` (as stated correctly in `background.tex`).
   - Proofs of Lemmas 4.11 and 4.12 (`category.tex`): the ratio `[m]_q / [m + 1]_q` uses an unbound `m`; it is `[k]_q / [k + 1]_q` in Lemma 4.11 and `[2n - 3]_q / [2n - 2]_q` in Lemma 4.12.
   - Lemma 4.8 reads "`k = 0, ..., f^{(2n - 3)}`" for "`k = 0, ..., 2n - 3`", and the set of minimal projections in the proof of Theorem 4.7 starts at `f^{(1)}`, omitting `f^{(0)}`.
   - `basis.tex`: in the second display of the proof of Theorem 4.17 the sum over `γ ∈ P_k` should be over the path set `Γ_{k - 1}`; the statement of Theorem 4.18 writes `X^{⊗ n}`, reusing the global `n`, for `X^{⊗ k}`; and the first display of Theorem 4.17 has a stray closing parenthesis.
