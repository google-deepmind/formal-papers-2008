# Composition-Diamond Lemma for Tensor Product of Free Algebras

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of L. A. Bokut, Yuqun Chen, and Yongshan Chen, *Composition-Diamond Lemma for Tensor Product of Free Algebras*.

## Source & Attribution

- **Title**: *Composition-Diamond Lemma for Tensor Product of Free Algebras*
- **Author(s)**: L. A. Bokut, Yuqun Chen, Yongshan Chen
- **Copyright**: Copyright © 2008 L. A. Bokut, Yuqun Chen, Yongshan Chen (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0804.2115 (`arXiv:0804.2115v2`); DOI: https://doi.org/10.1016/j.jalgebra.2010.02.021; Journal of Algebra, 323(2010), 2520-2537.
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, theorems, examples, and remarks in `main.tex` (`arXiv:0804.2115v2`). All declarations reside in `namespace Papers.arxiv_0804_2115`, compile without `sorry`, and rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no megatheorems or conjecture axioms.

See [Formalization Notes](#formalization-notes) below for explicit well-ordering hypotheses and notation clarifications relative to the source preprint.

## Module Map

| Module | Contents |
|---|---|
| `Papers.arxiv_0804_2115` (`Papers/arxiv_0804_2115.lean`) | Umbrella module re-exporting all 9 leaf modules. |
| `Papers.arxiv_0804_2115.Basic` | Monomial orders (`IsMonomialOrder`, `prodMonomialOrder`, `revProdMonomialOrder`, `degLexOrder`), leading words/coefficients, Lemma 3.1, algebra isomorphisms `k⟨X⟩ ⊗ k⟨Y⟩ ≃ k[X* × Y*] ≃ k⟨X ⊕ Y | T⟩`, triviality modulo `< w`, irreducible words, and associative compositions/Gröbner–Shirshov bases. |
| `Papers.arxiv_0804_2115.TensorReduction` | Two-sided ideal span characterizations, well-founded reduction decomposition (Lemma 3.3), disjoint-support congruence, and word relative-position lemmas. |
| `Papers.arxiv_0804_2115.TensorCD` | All 12 families (16 cases) of tensor compositions, Lemma 3.2, Theorem 3.4 (Composition-Diamond Lemma for `k⟨X⟩ ⊗ k⟨Y⟩` under any monomial order, covering Remark 1), and explicit quotient bases. |
| `Papers.arxiv_0804_2115.CommutativeBridge` | Canonical maps `γ : k⟨X⟩ → k[X]` and `δ : k[X] → k⟨X⟩`, lifted order `<_ε`, commutator set `S_c`, middle-monomial sets `U(m)`, and the Eisenbud–Peeva–Sturmfels lift set `S*`. |
| `Papers.arxiv_0804_2115.EisenbudLift` | Lemma 4.3, Lemma 4.4, and Theorem 4.5 (lifting a minimal commutative Gröbner basis in `k[X]` to a Gröbner–Shirshov basis in `k⟨X⟩`). |
| `Papers.arxiv_0804_2115.MixedTensorCD` | Mikhalev–Zolotykh mixed compositions (`C_1, C_2, C_3`) and Composition-Diamond Lemma for `k[X] ⊗ k⟨Y⟩`, plus Theorem 4.6 (lifting a minimal mixed Gröbner–Shirshov basis in `k[X] ⊗ k⟨Y⟩` to a tensor Gröbner–Shirshov basis in `k⟨X⟩ ⊗ k⟨Y⟩`). |
| `Papers.arxiv_0804_2115.AssocCD` | Tensor factor embeddings and Lemma 2.1 (associative Composition-Diamond Lemma, derived from Theorem 3.4 via `Y = Empty` as noted in Remark 2). |
| `Papers.arxiv_0804_2115.Applications` | Example 4.1 (Gröbner–Shirshov basis and presentation isomorphism for `k⟨X | S₁⟩ ⊗ k⟨Y | S₂⟩`) and Example 4.2 (special case `k[X] ⊗ k⟨Y⟩`). |
| `Papers.arxiv_0804_2115.Witnesses` | Concrete non-degenerate witnesses over `ℚ` instantiating Theorem 3.4, Theorem 4.5 (with non-empty middle-monomial sets), Mikhalev–Zolotykh CD, and Theorem 4.6. |

## Paper-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_0804_2115`) |
|---|---|
| Lemma 2.1 (line 256) & Remark 2 (line 850) | `assoc_composition_diamond_tfae`, `basisQuotientOfAssocGSB` (`AssocCD.lean`) |
| Algebra presentations `k⟨X⟩ ⊗ k⟨Y⟩ ≃ k[X* × Y*] ≃ k⟨X ⊕ Y \| T⟩` (§3, lines 272–296) | `monoidAlgebraTensorAlgEquiv`, `tensorAlgEquivMonoidAlgebra`, `freeAlgebraSumQuotEquivTensor`, `freeAlgebraSumQuotEquivMonoidAlgebra` (`Basic.lean`) |
| Lemma 3.1 (line 318) | `leadingWord_mul_left_mul_right` (`Basic.lean`) |
| Tensor compositions (12 families / 16 cases, lines 322–489) | `IsTensorComposition`, `isTensorComposition_lt`, `IsTensorGroebnerShirshovBasis` (`TensorCD.lean`) |
| Lemma 3.2 (line 493) | `equivModLT_of_eq_mul_leadingWord` (`TensorCD.lean`) |
| Lemma 3.3 (line 759) | `exists_reduction_decomp` (`TensorReduction.lean`) |
| Theorem 3.4 (line 783) & Remark 1 (line 845) | `tensor_composition_diamond_tfae`, `basisQuotientOfTensorGSB`, `basisTensorQuotientOfTensorGSB`, `basisSumQuotOfTensorGSB` (`TensorCD.lean`) |
| Example 4.1 (line 860) | `isTensorGroebnerShirshovBasis_union_of_assocGSB`, `isTensorGroebnerShirshovBasis_union_degLex`, `quotientTensorQuotientAlgEquiv`, `quotientTensorQuotientSumAlgEquiv` (`Applications.lean`) |
| Example 4.2 (line 880) | `isAssocGroebnerShirshovBasis_commutatorSetX_degLex`, `isTensorGroebnerShirshovBasis_commutatorSetX_tensor`, `mvPolynomialAlgEquivQuotCommutatorSetX`, `mvPolynomialTensorFreeAlgebraAlgEquiv`, `mvPolynomialTensorFreeAlgebraSumAlgEquiv` (`Applications.lean`) |
| Lemma 4.3 (line 924) | `equivModLT_mul_deltaLinMap_mul` (`EisenbudLift.lean`) |
| Lemma 4.4 (line 940) | `equivModLT_deltaLinMap_tail_mul` (`EisenbudLift.lean`) |
| Theorem 4.5 (line 953) | `isAssocGroebnerShirshovBasis_eisenbudLiftSet` (`EisenbudLift.lean`) |
| Mikhalev–Zolotykh Composition-Diamond Lemma for `k[X] ⊗ k⟨Y⟩` (lines 1058–1124) | `IsMixedComposition`, `IsMixedGroebnerShirshovBasis`, `mixed_composition_diamond_tfae`, `basisQuotientOfMixedGSB` (`MixedTensorCD.lean`) |
| Theorem 4.6 (line 1128) | `isTensorGroebnerShirshovBasis_mixedLiftSet` (`MixedTensorCD.lean`) |
| Non-vacuity / intended-domain witnesses | `isTensorGroebnerShirshovBasis_tensorWitnessSet`, `isAssocGroebnerShirshovBasis_eisenbudLiftSet_epsWitness`, `isMixedGroebnerShirshovBasis_mixedWitnessSet`, `isTensorGroebnerShirshovBasis_mixedLiftSet_witness` (`Witnesses.lean`) |

## Formalization Notes

- **Example 4.1 (well-ordering hypothesis for the deg-lex order)**: In Section 2 (`main.tex`, lines 209–217) and Section 3 (`main.tex`, line 274), a monomial order is defined as a well-order compatible with word multiplication, while the deg-lex order is introduced on linearly ordered sets `X` and `Y`. If an alphabet is linearly ordered without being well-ordered (for example, `X = ℤ` with the usual order), the one-letter words `0 > -1 > -2 > ⋯` form an infinite strictly descending chain in `degLexOrder X`, so the deg-lex order fails well-foundedness and is not a monomial order. In the deg-lex specialization of Example 4.1 (`isTensorGroebnerShirshovBasis_union_degLex` in `Applications.lean`), the formalization therefore makes `[WellFoundedLT X]` and `[WellFoundedLT Y]` explicit, matching the well-ordering hypothesis stated later in Section 4 (`main.tex`, line 892). The general statement `isTensorGroebnerShirshovBasis_union_of_assocGSB` holds for arbitrary monomial orders on `FreeMonoid X` and `FreeMonoid Y`, and the algebra presentation isomorphisms (`quotientTensorQuotientAlgEquiv`, `quotientTensorQuotientSumAlgEquiv`) require no ordering hypotheses.
- **Example 4.2 (well-ordering hypothesis and nontrivial base ring)**: Example 4.2 (`main.tex`, lines 880–886) states that `S = {x_i x_j - x_j x_i | x_i > x_j}` is a Gröbner–Shirshov basis under the deg-lex order for linearly ordered sets `X` and `Y`. For the same reason as in Example 4.1, `isAssocGroebnerShirshovBasis_commutatorSetX_degLex` adds `[WellFoundedLT X]` and `isTensorGroebnerShirshovBasis_commutatorSetX_tensor` adds `[WellFoundedLT X]` and `[WellFoundedLT Y]` so that the deg-lex orders on `FreeMonoid X` and `FreeMonoid Y` are well-founded monomial orders. Because the formalization generalizes the base field `k` to a commutative ring `[CommRing k]`, `[Nontrivial k]` (automatic for fields) is also assumed so that `1 ≠ 0` and each commutator generator is monic. The algebra isomorphisms (`mvPolynomialAlgEquivQuotCommutatorSetX`, `mvPolynomialTensorFreeAlgebraAlgEquiv`, `mvPolynomialTensorFreeAlgebraSumAlgEquiv`) require only `[LinearOrder X]` and `[CommRing k]`.
- **Clarified nonzero and leading-term conventions (Lemma 2.1, Theorem 3.4, and Lemma 4.4)**: In Lemma 2.1(2) (`assoc_composition_diamond_tfae`) and Theorem 3.4(2) (`tensor_composition_diamond_tfae`), the formalization explicitly requires `f ≠ 0` (matching the proof of Theorem 3.4 at `main.tex`, line 800, which assumes `0 ≠ f ∈ Id(S)`), since leading words are defined only for nonzero elements. In Lemma 4.4 (`equivModLT_deltaLinMap_tail_mul`), the formalization explicitly requires `g ≠ 0` and writes `f - m.leadingTerm f` rather than `f - f̄` so that the identity holds for arbitrary `f ∈ k[X]` (agreeing with `f - f̄` whenever `f` is monic). Throughout the package, the base field `k` is generalized to `[CommRing k]` (adding `[Nontrivial k]` where monicity of explicit generators is required, as in Example 4.2, Theorem 4.5, and Theorem 4.6).
