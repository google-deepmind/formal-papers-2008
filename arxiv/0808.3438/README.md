# Formalization of `arXiv:0808.3438v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shuji Watanabe, *A mathematical proof that the transition to a
superconducting state is a second-order phase transition*, `arXiv:0808.3438v1`
(Far East Journal of Mathematical Sciences, vol. 34 (2009), 37–57).

## Scope

Every definition, lemma, proposition, and theorem in the compiled source
`main.tex` (Sections 1–6) is formalized and proved inside
`namespace Papers.arxiv_0808_3438` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero additional axioms and zero `sorry`s.

Both the positive-cutoff (`\varepsilon > 0`) standing hypotheses (Proposition 2.2 and Theorem 2.3)
and the zero-cutoff (`\varepsilon = 0`) hypotheses (Proposition 2.4) are verified jointly
inhabited on concrete non-degenerate physical parameter tuples with a non-constant density of
states `N(\xi) = 1 + \sqrt{\max(\xi, 0)}`.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_0808_3438/Defs.lean` | §1–§2, §4 (Def. 1.1, Eq. (1.1), Eqs. (1.2)–(1.4), Def. 1.4, Def. 1.7, Eqs. (2.1)–(2.3), Eq. (4.1)) | `IsTransitionTemperature`, `IsSmallCutoff`, `IsAdmissibleDOS`, `gapF`, `deltaZero`, `deltaGap`, `domainW`, `auxG`, `auxBigG`, `potentialV`, `normalPotential`, `gapPotentialDiff`, `thermodynamicalPotential`, `IsSecondOrderPhaseTransition`, `partialFst`, `partialSnd` |
| `Papers/arxiv_0808_3438/AuxiliaryHyperbolic.lean` | §2–§5 (`\Delta < \Delta_0`, `F(0, \Delta^2) = 0`, Eq. (2.2), Eq. (2.3), Eq. (4.1), Eq. (5.1), analyticity/bounds of `g`, `G`) | `tanhDiv`, `contDiff_auxG`, `auxG_neg`, `contDiff_auxBigG`, `deriv_auxG_eq`, `deltaGap_lt_deltaZero`, `gapF_zero_eq_zero` |
| `Papers/arxiv_0808_3438/FirstPartials.lean` | §3, §5 (Lemmas 3.1–3.3, Eq. (5.1): `F(T_c, 0) = 0`) | `lemma_gproperty`, `gapF_Tc_zero`, `hasDerivAt_gapF_fst_of_pos`, `hasDerivWithinAt_gapF_fst_zero`, `hasDerivAt_gapF_snd_of_pos`, `hasDerivAt_gapF_snd_zero`, `partialFst_gapF_neg`, `partialSnd_gapF_neg` |
| `Papers/arxiv_0808_3438/GapContinuity.lean` | §3 (Lemmas 3.4–3.6) | `contDiffOn_one_gapF_W₁`, `continuousOn_gapF_W`, `continuousOn_partialFst_gapF_W`, `continuousOn_partialSnd_gapF_W`, `contDiffOn_one_gapF_W` |
| `Papers/arxiv_0808_3438/SecondPartials.lean` | §4 (Lemmas 4.1–4.3, Eq. (4.2)) | `lemma_cgproperty`, `partialFst_partialFst_gapF`, `partialSnd_partialFst_eq_partialFst_partialSnd_gapF`, `partialSnd_partialSnd_gapF`, `contDiffOn_two_gapF_W₁` |
| `Papers/arxiv_0808_3438/GapExistence.lean` | §5 (Lemmas 5.2–5.4, Eq. (5.2)) | `gapRoot`, `existsUnique_continuousOn_gapRoot`, `contDiffOn_one_gapRoot`, `gapRoot_derivWithin_Icc_zero`, `gapRoot_derivWithin_Icc_Tc`, `strictAntiOn_gapRoot` |
| `Papers/arxiv_0808_3438/GapSecondDeriv.lean` | §2, §5 (Lemma 5.5, Eqs. (5.3)–(5.4), Proposition 2.2) | `contDiffOn_two_gapRoot`, `iteratedDerivWithin_two_gapRoot_zero`, `iteratedDerivWithin_two_gapRoot_Tc`, `proposition_gapfunction` |
| `Papers/arxiv_0808_3438/PotentialReg.lean` | §1, §6 (Remark 1.3, Lemmas 6.1–6.2) | `potentialV_integrable`, `contDiffOn_two_potentialV`, `contDiffOn_two_normalPotential` |
| `Papers/arxiv_0808_3438/PhaseTransition.lean` | §2, §6 (Lemmas 6.3–6.4, Eqs. (6.1)–(6.3), Remark 6.5, Theorem 2.3) | `contDiffOn_two_gapPotentialDiff`, `deriv2_gapPotentialDiff_Tc_eq`, `contDiffOn_one_thermodynamicalPotential`, `continuousOn_deriv2_thermodynamicalPotential`, `thermodynamicalPotential_deriv2_jump`, `theorem_phasetransition` |
| `Papers/arxiv_0808_3438/ZeroCutoffGap.lean` | §2 (Proposition 2.4 `\varepsilon = 0` gap curve) | `criticalDerivZero`, `criticalDerivZero_neg`, `gapRootZero`, `continuousOn_gapRootZero`, `hasDerivWithinAt_gapRootZero_Tc` |
| `Papers/arxiv_0808_3438/SpecificHeat.lean` | §2 (Proposition 2.4, Eq. (2.4)) | `specificHeat`, `proposition_specificheat`, `zero_cutoff_hypotheses_nonvacuous` |
| `Papers/arxiv_0808_3438/NonVacuity.lean` | §1–§2 joint satisfiability witness (Def. 1.1, Eq. (2.2), Remark 1.3) | `standing_hypotheses_nonvacuous` |
| `Papers/arxiv-0808.3438.lean` | Umbrella export | Re-exports all 12 submodules |

## Source & Attribution

- **Title**: *A mathematical proof that the transition to a superconducting state is a second-order phase transition*
- **Author(s)**: Shuji Watanabe
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/0808.3438 (`arXiv:0808.3438v1`); Far East Journal of Mathematical Sciences, vol. 34 (2009), 37-57
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
