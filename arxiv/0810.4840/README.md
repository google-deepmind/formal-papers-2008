# The Pursuit For Uniqueness: Extending Valiant–Vazirani Theorem to the Probabilistic and Quantum Settings

Standalone Lean 4 (`v4.36.0`) formalization of the 2008 preliminary preprint by Dorit Aharonov,
Michael Ben-Or, Fernando G. S. L. Brandao, and Or Sattath, *"The Pursuit For Uniqueness: Extending
Valiant-Vazirani Theorem to the Probabilistic and Quantum Settings (preliminary version)"*
(`arXiv:0810.4840v1`, `unique_qma.tex`; later revised and published as *"The Pursuit of Uniqueness:
Extending Valiant-Vazirani Theorem to the Probabilistic and Quantum Settings"* in *Quantum* 6, 668
(2022), DOI `10.22331/q-2022-03-17-668`).

Every compiled definition, observation, lemma, proposition, algorithm, example, and theorem in
`unique_qma.tex` is formalized without `sorry` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical definitions from `Mathlib`
and `Cslib` (`PromiseNP`, `PromiseRP`, `PromiseQMA`, `Complexity.NP`, `Complexity.UP`,
`Complexity.MA`, `Complexity.RP`, `UniformVerifierFamily`, `PhaseGateCode`, `GateCode`, and
`ComputableInPolyTime`).

## Source & Attribution

- **Title (Formalized Preprint)**: *The Pursuit For Uniqueness: Extending Valiant-Vazirani Theorem to the Probabilistic and Quantum Settings (preliminary version)* (`arXiv:0810.4840v1`, submitted 2008-10-27)
- **Published Journal Version**: *The Pursuit of Uniqueness: Extending Valiant-Vazirani Theorem to the Probabilistic and Quantum Settings*, *Quantum* 6, 668 (2022), DOI: https://doi.org/10.22331/q-2022-03-17-668
- **Author(s)**: Dorit Aharonov, Michael Ben-Or, Fernando G. S. L. Brandao, Or Sattath
- **Copyright**: Copyright © 2008 Dorit Aharonov, Michael Ben-Or, Fernando G. S. L. Brandao, Or Sattath (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/0810.4840v1 (`arXiv:0810.4840v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the 2008 source preprint (`arXiv:0810.4840v1`, `unique_qma.tex`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Inventory

Root export: [`Papers/arxiv_0810_4840.lean`](Papers/arxiv_0810_4840/) re-exports all 39 submodules
in `namespace Papers.arxiv_0810_4840`:

| Module | Role |
| :--- | :--- |
| `Defs.lean` | Randomized reductions (`PolyRPReducible`, `PromiseClassRPEquiv`), promise classes (`PromiseUP`, `PromiseMA`, `PromiseUMA`, `PromiseQCMA`, `PromiseUQCMA`, `PromiseUQMA`, `PromiseUQMASpectral`, `PromisePGQMA`), `rRestrict`, `IsLightweightGap` |
| `Binomial.lean` | Finite binomial Chebyshev bounds and independent-block threshold amplification |
| `ValiantVazirani.lean` | Section 3 (`TNPP`, `UNPPP`, pairwise-independent hashing, `PromiseNP_rpEquiv_PromiseUP`) + lightweight-gap combinatorics |
| `MA.lean` | Section 4 (`TMAPP`, `UMAPP`, `transform_to_lightweight_gap_of_four_le`, `PromiseMA_rpEquiv_PromiseUMA`) |
| `QCMABase.lean`, `QCMACircuit.lean`, `QCMA.lean`, `TQCMAPP.lean` | Section 5 (`TQCMAPP`, `UQCMAPP`, `PromiseUQCMA_subset_PromiseUQMA`, `PromiseQCMA_rpEquiv_PromiseUQCMA`) |
| `JordanAmplify.lean`, `MarriottWatrousBase.lean`, `MarriottWatrous.lean`, `MarriottWatrousMix.lean` | Alternating-projection Jordan algebra and explicit `PhaseGateCode` Marriott–Watrous amplification & spectral mixing circuits |
| `UQMA.lean`, `PGQMA.lean` | Section 6 complexity classes: `PromiseUQMA_eq_PromiseUQMASpectral`, amplification (`PromiseUQMAWith_subset_PromiseUQMA`), and `PromisePGQMA_rpEquiv_PromiseUQMA` |
| `HamiltonianDefs.lean` | 1-D 2-local Hamiltonians on `n` `d`-dimensional qudits (`OneDLocalHamInst`, `OneDULH`, `OneDPGLH`, `minEigenvalue`, `secondMinEigenvalue`, Kempe–Kitaev–Regev projection lemma) |
| `HamiltonianContainmentBase.lean`, `HamiltonianReversible.lean`, `HamiltonianGadgetHelpers.lean`, `HamiltonianGadgetBase.lean`, `HamiltonianGadget.lean`, `HamiltonianVerifierBase.lean`, `HamiltonianVerifierPerSeed.lean`, `HamiltonianVerifier.lean`, `HamiltonianContainment.lean` | Containment `OneDULH ∈ PromiseUQMA` and `OneDPGLH ∈ PromisePGQMA` via explicit uniform `PhaseGateCode` random-term sampling verifiers |
| `HamiltonianHardnessSchedule.lean`, `HamiltonianHardnessCompile.lean`, `HamiltonianHardnessEnc.lean`, `HamiltonianHardnessBase.lean`, `HamiltonianHardnessClock.lean`, `HamiltonianHardnessPropBase.lean`, `HamiltonianHardnessPropA.lean`, `HamiltonianHardnessProp.lean`, `HamiltonianHardnessGap.lean`, `HamiltonianHardnessEval.lean`, `HamiltonianHardness.lean` | 1-D 2-local 12-state AGIK history-state clock construction, path-Laplacian spectral gap, and `UQMA`/`PGQMA`-hardness reductions (`OneDULH_UQMA_hard`, `OneDPGLH_PGQMA_hard`) |
| `Hamiltonian.lean` | Section 1.2 & Section 6 headline theorems (`OneDULH_PromiseComplete_UQMA`, `OneDPGLH_PromiseComplete_PGQMA`, `OneDULH_PromiseHardUnderRP_QCMA`, `OneDPGLH_PromiseHardUnderRP_QCMA`, `corapprox_qcma_rpEquiv_np`) + non-vacuity witnesses |
| `QMAImpossibility.lean` | Section 7.1: `unitaryHaar N`, random-projection example (`randomProjGap`), trace bound (`haar_integral_norm_trace_conj_proj_le`), and Proposition `failQMA` (`random_projection_fails_QMA`) |
| `QMADesign.lean`, `QMAFourDesign.lean` | Section 7.2: exact degree-8 single-row Haar moments, Radhakrishnan–Rötteler–Sen random-basis separation (`radhakrishnan_haar_basis_tvd`), Ambainis–Emerson approximate `(4, 4)`-design theorem (`ambainis_emerson_fourDesign_tvd`), distinguishing-event gap (`distinguishing_event_gap_of_tvd`), and exact 12-vertex icosahedron witness (`icosahedron_isExactFourDesignPOVM`) |

## Mapping to Compiled Source (`unique_qma.tex`)

All declarations live in `namespace Papers.arxiv_0810_4840` unless prefixed with `Cslib.`.

### Section 1: Introduction and Results

| Source (`unique_qma.tex`) | Lean declaration(s) |
| :--- | :--- |
| Thm 1 (`thm:uma_subset_rp`, L232–235): `MA =^R UMA` | `PromiseMA_rpEquiv_PromiseUMA` (`MA.lean`) |
| Thm 2 (`thm:qcma_subset_rp`, L237–240): `UQCMA =^R QCMA` | `PromiseQCMA_rpEquiv_PromiseUQCMA` (`QCMA.lean`) |
| Def (L275–277): `k`-Local Hamiltonian | `OneDLocalHamInst`, `evalOneDHam`, `minEigenvalue` (`HamiltonianDefs.lean`) |
| Lem 4 (`ULHcomplete`, `le:onedulh_is_uqmac`, L323–326): `1D-ULH` is `UQMA`-complete | `OneDULH_PromiseComplete_UQMA` (`Hamiltonian.lean`) |
| Thm 5 (`thm:onedulh_is_qcma_hard`, L332–335): `1D-ULH` is `QCMA`-hard under RP reductions | `OneDULH_PromiseHardUnderRP_QCMA` (`Hamiltonian.lean`) |
| Thm 6 (`corapprox`, L344–347): Ground-state approximation implies `QCMA =^R NP` | `ClassicalStateFamily`, `ApproximatesPolyGappedGroundStates`, `OneDULH_mem_PromiseNP_of_approximates`, `corapprox_qcma_rpEquiv_np` (`Hamiltonian.lean`) |
| Thm 7 (`polygappedQCMAhard`, `thm:onedplh_is_qcma_hard`, L357–360): `1D-PGLH` is `QCMA`-hard under RP reductions | `OneDPGLH_PromiseHardUnderRP_QCMA` (`Hamiltonian.lean`) |
| Ex 1 (`ex:qma_2_accepting_states`, L374–377): 2-dimensional accepting subspace under random projection | `rankProj`, `restrictedProjMatrix`, `randomProjGap` (`QMAImpossibility.lean`) |

### Section 2: Definitions

| Source (`unique_qma.tex`) | Lean declaration(s) |
| :--- | :--- |
| Def `NP` (L434–440) | `Cslib.Complexity.PromiseNP`, `Cslib.Complexity.NP` |
| Def `UP` (L442–449) | `PromiseUP`, `ofSet_mem_PromiseUP_of_mem_UP`, `PromiseUP_subset_PromiseNP` (`Defs.lean`) |
| Def `MA` (L450–456) | `IsMAVerifier`, `PromiseMAWith`, `PromiseMA`, `ofSet_mem_PromiseMA_iff` (`Defs.lean`) |
| Def `QCMA` (L458–465) | `IsQCMAVerifier`, `PromiseQCMAWith`, `PromiseQCMA` (`Defs.lean`) |
| Def `QMA` (`QMAdef`, L467–474) | `Cslib.Complexity.PromiseQMA`, `UniformPhaseVerifierFamily` (`Defs.lean`) |
| Def `UMA` (L480–486) | `IsUMAVerifier`, `PromiseUMAWith`, `PromiseUMA`, `PromiseUMA_subset_PromiseMA` (`Defs.lean`) |
| Def `UQCMA` (L488–495) | `IsUQCMAVerifier`, `PromiseUQCMAWith`, `PromiseUQCMA`, `PromiseUQCMA_subset_PromiseQCMA` (`Defs.lean`) |
| Def `UQMA` (`def:uqma`, L497–507) | `IsUQMAVerifier`, `PromiseUQMAWith`, `PromiseUQMA` (`Defs.lean`) |

### Section 3: The Valiant–Vazirani Proof Revisited

| Source (`unique_qma.tex`) | Lean declaration(s) |
| :--- | :--- |
| Thm 16 (L514–516): `UP ⊆ RP ⇒ NP ⊆ RP` | `PromiseNP_rpEquiv_PromiseUP`, `PromiseNP_subset_PromiseRP_of_PromiseUP_subset_PromiseRP` (`ValiantVazirani.lean`) |
| Def `TNPP` (L520–524) | `TNPPInst`, `TNPP`, `TNPP_complete` (`ValiantVazirani.lean`) |
| Def `UNPPP` (L527–532) | `UNPPP`, `UNPPP_mem_PromiseUP` (`ValiantVazirani.lean`) |
| Def `def:r-restriction` (L545–552): `R`-restriction | `rRestrict`, `rRestrict_witnessYes`, `rRestrict_witnessGap` (`Defs.lean`) |
| Lem 20 (`le:completeness_and_soundness`, L571–574) | `bernoulli_approx_filter_ge_exp_neg_two` (`ValiantVazirani.lean`) |
| Def `def:universal_hash_function` (L598–607): pairwise-independent hash family | `hashZeroBits`, `seedOfBits`, `seedEquiv` (`ValiantVazirani.lean`) |
| Alg `alg:tnpp` (L614–637) | `TNPP_polyRPReducible_UNPPP` (`ValiantVazirani.lean`) |
| Lem 22 (`le:vv`, L650–656): Valiant–Vazirani hashing lemma | `valiant_vazirani_hash_three_sixteenths`, `valiant_vazirani_hash` (`ValiantVazirani.lean`) |

### Section 4: Valiant–Vazirani Extended to `MA`

| Source (`unique_qma.tex`) | Lean declaration(s) |
| :--- | :--- |
| Thm 23 (L668–670): `UMA ⊆ RP ⇒ MA ⊆ RP` | `PromiseMA_rpEquiv_PromiseUMA`, `PromiseMA_subset_PromiseRP_of_PromiseUMA_subset_PromiseRP` (`MA.lean`) |
| Def `TMAPP` (L672–678) & `UMAPP` | `TMAPPInst`, `TMAPP`, `UMAPP`, `TMAPP_complete`, `UMAPP_mem_PromiseUMA` (`MA.lean`) |
| Obs `ob:ftag` (L714–728): `R`-restriction of acceptance probabilities | `rRestrict_witnessYes`, `rRestrict_witnessGap` (`Defs.lean`) |
| Def (L750–752): lightweight-gap instance | `IsLightweightGap` (`Defs.lean`) |
| Lem 27 (`le:transforming_to_lightweight_gap`, L755–762) | `transform_to_lightweight_gap_of_four_le` (`MA.lean`) |
| Obs `ob:devision` (L766–773): interval narrowing | `witnessYes_mono_subinterval`, `witnessNo_mono_subinterval` (`Defs.lean`) |
| Obs `ob:existence_of_lightweight_range` (L779–783) | `exists_lightweight_gap_of_four_le`, `exists_lightweight_gap_uniform`, `lightweight_range_counterexample_l3` (`ValiantVazirani.lean`; see Notes) |
| Lem 30 (`le:lwgap_works`, L802–805) | `bernoulli_lwgap_filter_ge` (`ValiantVazirani.lean`) |
| Lem 31 (`le:alternative_vv`, L812–818) | `alternative_valiant_vazirani_three_sixteenths`, `alternative_valiant_vazirani`, `alternative_valiant_vazirani_lightweight_gap` (`ValiantVazirani.lean`) |
| Alg `alg:tmapp` (L825–849) | `TMAPP_polyRPReducible_UMAPP` (`MA.lean`) |

### Section 5: Valiant–Vazirani Extended to `QCMA`

| Source (`unique_qma.tex`) | Lean declaration(s) |
| :--- | :--- |
| Thm 32 (L859–861): `UQCMA ⊆ RP ⇒ QCMA ⊆ RP` | `PromiseQCMA_rpEquiv_PromiseUQCMA`, `PromiseQCMA_subset_PromiseRP_of_PromiseUQCMA_subset_PromiseRP` (`QCMA.lean`) |
| Def `TQCMAPP` (L864–870) | `TQCMAPPInst`, `TQCMAPP`, `TQCMAPP_hard` (`TQCMAPP.lean`) |
| Def `UQCMAPP` (L873–879) | `UQCMAPP` (`TQCMAPP.lean`) |
| Alg `alg:tqcmapp` (L885–909) | `TQCMAPP_polyRPReducible_UQCMAPP` (`TQCMAPP.lean`), `PromiseUQCMA_subset_PromiseUQMA` (`QCMABase.lean`) |

### Section 6: The Robustness of `UQMA` and `PGQMA`

| Source (`unique_qma.tex`) | Lean declaration(s) |
| :--- | :--- |
| Def `def:uqma_watrous` (L946–955): spectral `UQMA` | `IsUQMASpectralVerifier`, `PromiseUQMASpectralWith`, `PromiseUQMASpectral` (`Defs.lean`) |
| Lem 36 (L957–959): equivalence of `def:uqma` and `def:uqma_watrous` + amplification | `isUQMAVerifier_iff_isUQMASpectralVerifier`, `PromiseUQMA_eq_PromiseUQMASpectral`, `PromiseUQMAWith_subset_PromiseUQMA` (`UQMA.lean`) |
| Def `1D-ULH` (L976–978) | `OneDLocalHamInst`, `OneDULH` (`HamiltonianDefs.lean`), `OneDULH_mem_PromiseUQMA` (`HamiltonianContainment.lean`), `OneDULH_UQMA_hard` (`HamiltonianHardness.lean`), `OneDULH_PromiseComplete_UQMA` (`Hamiltonian.lean`) |
| Def `PGQMA` (L989–996) | `IsPGQMAVerifier`, `PromisePGQMAWith`, `PromisePGQMA` (`Defs.lean`) |
| Def `1D-PGLH` (L1001–1003) | `OneDPGLHInst`, `OneDPGLH` (`HamiltonianDefs.lean`) |
| Lem 40 (L1007–1009): `1D-PGLH` is `PGQMA`-complete | `OneDPGLH_mem_PromisePGQMA` (`HamiltonianContainment.lean`), `OneDPGLH_PGQMA_hard` (`HamiltonianHardness.lean`), `OneDPGLH_PromiseComplete_PGQMA` (`Hamiltonian.lean`) |
| Lem 41 (L1013–1015): `PGQMA =^R UQMA` | `PromiseUQMA_subset_PromisePGQMA`, `PromisePGQMA_rpEquiv_PromiseUQMA` (`PGQMA.lean`), `PromisePGQMA_rpReducible_PromiseUQMA`, `pgqma_grid_counterexample` (`UQMA.lean`; see Notes) |

### Section 7: The `QMA` Case

| Source (`unique_qma.tex`) | Lean declaration(s) |
| :--- | :--- |
| Prop 1 (`failQMA`, L1069–1071): random projections fail to create an inverse-polynomial gap | `haar_integral_randomProjGap_lt`, `random_projection_fails_QMA` (`QMAImpossibility.lean`) |
| Lem 42 (`ineqqmau`, L1113–1119): Haar bound on `\|Tr(X U P_k U†)\|` | `haar_integral_sq_trace_conj_proj`, `haar_integral_norm_trace_conj_proj_le` (`QMAImpossibility.lean`; see Notes) |
| Thm 43 (L1147–1151, citing Radhakrishnan–Rötteler–Sen): random-basis `Ω(1)` separation | `haar_rowNormMoment_values`, `radhakrishnan_haar_basis_tvd` (`QMADesign.lean`) |
| Thm 44 (`design`, L1157–1163, Ambainis–Emerson): approximate `(4, 4)`-design POVM `Ω(1)` separation | `IsApproxFourDesignPOVM`, `ambainis_emerson_fourDesign_tvd`, `distinguishing_event_gap_of_tvd`, `icosahedron_isExactFourDesignPOVM` (`QMAFourDesign.lean`) |

## Formalization Notes

During formalization of `arXiv:0810.4840v1` (`unique_qma.tex`), three
small boundary or typographical adjustments were needed relative to the literal text; in all three
cases the paper's main theorems hold in full and are proved cleanly:

1. **Lightweight-range boundary at `l = 3` (`unique_qma.tex:755–783`, Lemma 27 / Observation `ob:existence_of_lightweight_range`)**:
   The text defines a lightweight-gap instance by the inequality `|Y_gap| ≤ 3 |Y_yes|`, forms
   `l - 2` sub-interval instances `I_j` with thresholds `(j / l, (j + 1) / l)` for `1 ≤ j ≤ l - 2`,
   and asserts in Observation `ob:existence_of_lightweight_range` that at least one range satisfies
   `|Y_j| < 3 |Y_{j+1}|` (and hence `|Y_gap| ≤ 3 |Y_yes|` for `I_j`). For `l = 3`, however,
   `l - 2 = 1`, so only a single sub-interval `I_1` with thresholds `(1/3, 2/3)` is formed. Among
   the `2^3 = 8` witnesses, placing `1` witness at acceptance probability `≥ 2/3` (`|Y_yes| = 1`)
   and between `4` and `7` witnesses in `(1/3, 2/3)` (`|Y_gap| ∈ {4, 5, 6, 7}`) violates
   `|Y_gap| ≤ 3 |Y_yes|` (and `|Y_1| < 3 |Y_2|`) on that unique sub-interval. This `l = 3`
   counterexample is proved in `Papers.arxiv_0810_4840.lightweight_range_counterexample_l3`
   (`ValiantVazirani.lean`). The sharp repairs `exists_lightweight_gap_of_four_le` (for all
   `l ≥ 4`) and `exists_lightweight_gap_uniform` (for every `l ≥ 1`, using `l + 2` buckets) are
   proved in `ValiantVazirani.lean` and used in `transform_to_lightweight_gap_of_four_le` and
   `PromiseMA_rpEquiv_PromiseUMA` (`MA.lean`).

2. **Threshold grid lower endpoint for `PGQMA ≤^R UQMA` (`unique_qma.tex:1013–1026`, Lemma 41)**:
   The proof sketch iterates thresholds `p_j = 2/3 + j (δ / 2)` starting at `j = 1`, which gives
   `p_1 = 2/3 + δ / 2 > 2/3` and therefore misses a valid yes-instance whose top two eigenvalues are
   `λ_1 = 2/3` and `λ_2 = 2/3 - δ`. This boundary witness is verified in
   `Papers.arxiv_0810_4840.pgqma_grid_counterexample` (`UQMA.lean`). Covering the interval
   `[1/3, 1]` with step `δ / 2` (keeping all lower thresholds `≥ 1/3` so that soundness is
   preserved on no-instances, where `λ_1 ≤ 1/3`) resolves the boundary case and gives the
   unconditional reduction `PromisePGQMA_rpReducible_PromiseUQMA` (`UQMA.lean`) and equivalence
   `PromisePGQMA_rpEquiv_PromiseUQMA` (`PGQMA.lean`).

3. **Typographical factor inside Lemma 42 (`ineqqmau`, `unique_qma.tex:1113–1119`)**:
   The displayed statement of Lemma 42 prints `k (k - K)` under the square root instead of
   `k (N - k)`, whereas the paper's own proof (lines 1135–1139) derives the exact factor
   `k (N - k) / (N (N - 1) (N + 1))` (with `N ≥ 2` and `Tr(X) = 0`). Both the exact second-moment
   identity `haar_integral_sq_trace_conj_proj` and the resulting `L^1` upper bound
   `haar_integral_norm_trace_conj_proj_le` are proved in `QMAImpossibility.lean` and used to derive
   Proposition 1 (`failQMA`, `random_projection_fails_QMA`).
