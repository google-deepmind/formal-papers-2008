# Artinianness of Local Cohomology Modules (`arXiv:0809.3814v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Artinianness of local cohomology modules* by Moharram Aghapournahr and
Leif Melkersson (`arXiv:0809.3814v1`).

## Source & Attribution

- **Title**: *Artinianness of local cohomology modules*
- **Authors**: Moharram Aghapournahr and Leif Melkersson
- **Preprint**: `arXiv:0809.3814v1` — <https://arxiv.org/abs/0809.3814>
- **Copyright**: Copyright © 2008 Moharram Aghapournahr and Leif Melkersson
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) —
  <https://creativecommons.org/licenses/by/3.0/> (legal code:
  <https://creativecommons.org/licenses/by/3.0/legalcode>), provided without warranties
  (Sections 5–6 of CC BY 3.0).
- **Modifications / Adaptation Notice**: This directory and `Papers/arxiv-0809.3814.lean` constitute
  an AI-generated Lean 4 formalization and accompanying documentation adapted from the source
  preprint `arXiv:0809.3814v1`, translating its mathematical definitions, remarks, lemmas,
  propositions, corollaries, and theorems into machine-checked Lean 4 declarations under Apache-2.0.
  No endorsement by the original authors is implied.

## Scope

This formalization covers the definitions and examples of Section 1 together with every numbered
theorem, proposition, lemma, corollary, and remark of Section 2 (items 2.1 through 2.18) in
`main.tex`, formalized in `namespace Papers.arxiv_0809_3814` over a
commutative Noetherian ring `A` using Mathlib and `PaperLib` local cohomology (`localCohomology`),
`Ext`, module support (`Module.support`, `Module.supportDim`), and abelian Serre classes
(`ObjectProperty.IsSerreClass`).

## Module Map

- `Papers/arxiv-0809.3814.lean`: Top-level umbrella module re-exporting all submodules.
- `Papers/arxiv-0809.3814/Defs.lean`:
  - Section 1 Serre subcategories (`ModuleCat.isArtinianProperty`, `ModuleCat.isFiniteLength`,
    `finiteSupportClass`, `cofiniteArtinianClass`), quotient functor `M / fb M` (`modIdealQuotObj`,
    `localCohomologyQuotObj`), Hartshorne `fa`-cofiniteness (`IsCofinite`), cohomological dimension
    (`HasCohomologicalDimension`, `cohomologicalDimension`), and arithmetic rank
    (`HasArithmeticRankLE`, `arithmeticRank`).
  - Melkersson's Lemma 3.1 (`kerObj_localCohomology_zero_map_mem`,
    `cokerObj_localCohomology_zero_map_mem`, `kerObj_localCohomology_succ_map_mem`,
    `cokerObj_localCohomology_succ_map_mem`, `localCohomology_obj_mem_iff_of_kerObj_of_cokerObj`).
  - **Lemma 2.17**: `localCohomology_add_two_ker_mem_iff_coker_mem`.
- `Papers/arxiv-0809.3814/LocalizationCriteria.lean`:
  - Brodmann–Sharp Theorem 7.1.2 (`isArtinian_of_powerTorsion_span_singleton`,
    `isArtinian_of_powerTorsion_of_torsionBySet`) and Proposition 8.1.2
    (`exists_localCohomology_sup_span_singleton_exact`).
  - Change-of-ideal isomorphism (`localCohomologyObjEquivSupOfPowerTorsion`) and Melkersson's
    cofinite Artinian criteria (`finite_ext_of_support_subset_zeroLocus`,
    `cofiniteArtinianClass_iff_support_and_isFiniteLength_torsionBySet`,
    `instIsSerreClassCofiniteArtinianClass`).
- `Papers/arxiv-0809.3814/CofiniteArtinian.lean`:
  - **Proposition 2.9**: `isArtinian_localCohomology_of_isCofinite` and
    `isArtinian_localCohomology_of_isArtinianRing_quotient`.
  - **Corollary 2.10**: `isCofinite_localCohomology_of_isPrincipal` and
    `isArtinian_localCohomology_localCohomology_of_isPrincipal`.
  - **Lemma 2.13**: `cofiniteArtinianClass_powerTorsion_of_finite_torsionBySet`
    and `cofiniteArtinianClass_localCohomology_zero_of_finite_torsionBySet`.
  - Dibaei–Yassemi Theorem 6.3.9(b) (`finite_torsionBySet_localCohomology_of_finite_ext`),
    **Corollary 2.14**
    (`cofiniteArtinianClass_localCohomology_zero_localCohomology_of_finite_ext`), and
    **Corollary 2.15**
    (`cofiniteArtinianClass_localCohomology_zero_localCohomology_of_isCofinite_lt`).
- `Papers/arxiv-0809.3814/SerreQuotient.lean`:
  - Gruson's theorem and `localCohomology_mem_ge_of_support_subset`.
  - **Theorem 2.1**: `localCohomologyQuotObj_mem_of_modIdealQuotObj`.
  - **Corollary 2.2**: `isArtinian_localCohomologyQuotObj`.
  - **Corollary 2.3**:
    `isArtinian_localCohomologyQuotObj_of_isArtinianRing_quotient_sup`.
  - **Corollary 2.4**: `isArtinian_localCohomologyQuotObj_self`.
  - **Remark 2.5**: `not_isArtinian_localCohomologyQuotObj_zero_of_not_isArtinianRing`
    and `remark_2_5_polynomial_int_witness`.
  - **Corollary 2.6**: `cofiniteArtinianClass_localCohomologyQuotObj`,
    `finiteSupportClass_localCohomologyQuotObj`, `isFiniteLength_localCohomologyQuotObj_self`, and
    `finite_support_localCohomologyQuotObj_self`.
  - **Corollary 2.7**:
    `smul_top_localCohomology_eq_top_of_hasCohomologicalDimension` and
    `smul_top_localCohomology_eq_top_of_cohomologicalDimension_eq`.
  - **Corollary 2.8**: `not_finite_localCohomology_of_hasCohomologicalDimension`
    and `not_finite_localCohomology_of_cohomologicalDimension_eq`.
- `Papers/arxiv-0809.3814/LowDimComposite.lean`:
  - Grothendieck vanishing on Artinian modules (`subsingleton_localCohomology_succ_of_isArtinian`,
    `isArtinian_localCohomology_of_isArtinian`).
  - **Theorem 2.11**:
    `isArtinian_localCohomology_localCohomology_of_supportDim_le_one`.
  - **Theorem 2.12**:
    `isArtinian_localCohomology_one_localCohomology_of_supportDim_le_two`.
- `Papers/arxiv-0809.3814/CompositeCohomology.lean`:
  - **Theorem 2.16**:
    `isArtinian_powerTorsion_and_localCohomology_one_of_finite`,
    `isArtinian_localCohomology_zero_localCohomology_one`, and
    `isArtinian_localCohomology_one_localCohomology_one`.
  - **Theorem 2.18**:
    `isArtinian_localCohomology_two_iff_add_two_one_of_arithmeticRank_le_two` and
    `isArtinian_localCohomology_two_iff_add_two_one_of_arithmeticRank_eq_two`.
  - Concrete intended-domain joint non-vacuity witnesses (`serre_quotient_joint_nonvacuity` and
    `composite_cohomology_ara_two_joint_nonvacuity`).
