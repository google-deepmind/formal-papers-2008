# Asymptotic Behavior of Individual Orbits of Discrete Systems (`arXiv:0811.0544v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Nguyen Van Minh, *Asymptotic Behavior of Individual Orbits of Discrete Systems* (`arXiv:0811.0544v4`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Summary

Every definition, lemma, proposition, theorem, corollary, and remark in the compiled manuscript `main.tex` is formalized in `namespace Papers.arxiv_0811_0544` over an arbitrary complex Banach space `X` (`[NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]`):

1. **Quotient Shift Operators (`QuotientShift.lean`)**: models `l^∞(X)` as `lp (fun _ : ℕ ↦ X) ∞`, defines `c₀(X)` (`c0Submodule X`), the left shift `shiftOp` (`S`) and right shift `rightShiftOp` (`R`), and the admissible subspace axioms `ConditionH M` (Section 3). Proves that the induced quotient shift `shiftQuot M` (`\bar S`) is a surjective linear isometry on `lp (fun _ : ℕ ↦ X) ∞ ⧸ M`, establishes `σ(\bar S) ⊆ Γ` and the resolvent bound `‖R(λ, \bar S)‖ ≤ |‖λ‖ - 1|⁻¹` (Eq. (1.2)), constructs the lifted operator `liftQuot M B` (`\bar B`) with `σ(\bar B) ⊆ σ(B)`, and defines `IsDifferenceSol B x y` for `x(n + 1) = B x(n) + y(n)` (Eq. (1.1)).
2. **Isolated Singularities (`IsolatedSingularity.lean`)**: defines regular points (`IsRegularPoint`), the orbit spectrum `σ_M(x)` (`orbitSpectrum M x`, Definition 2.4), the canonical analytic extension `resolventExt` on `(orbitSpectrumQuot M q)ᶜ`, and the radial ray limit `TendstoRay` (`\lim_{λ ↓ z} F(λ)`). Proves Carleman `(w² + r²)` Cauchy coefficient estimates, **Lemma 2.2** (isolated singularities on `Γ` are removable or first-order poles), and **Lemma 2.3** (radial vanishing `\lim_{λ ↓ ξ₀} (λ - ξ₀) R(λ, \bar S)\bar x = 0` implies removability).
3. **Katznelson–Tzafriri Theorem for Individual Orbits (`IndividualOrbits.lean`)**: proves resolvent agreement `R(λ, \bar S)\bar x = \bar{R(λ, B)}\bar x` off `Γ ∪ σ(B)`, **Lemma 2.5** (`σ_M(x) ⊆ σ(B) ∩ Γ`), the Liouville entire vanishing lemma, and **Theorem 2.1** (`lim_{n → ∞} (x(n + 1) - x(n)) = 0` whenever `σ(B) ∩ Γ ⊆ {1}` and `y ∈ c₀(X)`, without assuming `B` is power-bounded).
4. **Cyclic Shift Subspace (`CyclicShiftSubspace.lean`)**: constructs the closed bi-invariant cyclic subspace `\mathcal{M}_{\bar x}` (`cyclicShiftSubspace`), proves `\bar S|_{\mathcal{M}_{\bar x}}` is a surjective linear isometry (`restrictedShiftQuotEquiv`), and proves **Lemma 2.7**: `σ_M(x) = ∅ ↔ x ∈ M` and `σ_M(x) = σ(\bar S|_{\mathcal{M}_{\bar x}})` when `σ_M(x) ≠ ∅`.
5. **Tauberian Stability Theorems (`TauberianStability.lean`)**: proves the first-order pole eigenvector property, the Cantor–Baire isolated-point lemma, **Theorem 2.8** (`x ∈ M` when `σ_M(x)` is countable and the radial limit vanishes at every `ξ₀ ∈ σ_M(x)`), **Remark 2.9** (alternative derivation of Theorem 2.1 from Lemma 2.5 and Theorem 2.8), and **Theorem 2.10** (strong asymptotic stability `lim_{n → ∞} x(n) = 0` when `σ(B) ∩ Γ` is countable).
6. **Almost Periodic & Asymptotically Almost Periodic Sequences (`AlmostPeriodicSequences.lean`)**: constructs `AP(ℤ, X)` (`apSubmoduleZ`), `AP(ℕ, X)` (`apSubmoduleNat`), and `AAP(ℕ, X) = c₀(X) ⊔ AP(ℕ, X)` (`aapSubmodule`), proves the restriction isometry `‖restrictZToNat X f‖ = ‖f‖` on `AP(ℤ, X)` and closedness of `AAP(ℕ, X)`, and equips `aapSubmodule X` with a global `ConditionH` instance.
7. **Applications & Extensions (`Discussion.lean`)**: proves **Theorem 3.2** (individual-orbit Katznelson–Tzafriri for power-bounded operators), **Theorem 3.1** (Eq. (3.1), operator-norm Katznelson–Tzafriri `lim_{n → ∞} ‖T^{n+1} - T^n‖ = 0`), **Corollary 3.3**, **Remark 3.4** (Eqs. (3.7)–(3.9), resolvent growth bound `‖R(λ, B)‖ ≤ C / |‖λ‖ - 1|` and the discrete Arendt–Batty–Lyubich–Vũ theorem when `Rσ(B) ∩ Γ = ∅`), and **Theorems 3.5, 3.6, and 3.7** (for `AAP(ℕ, X)`).
8. **Non-Vacuity & Sharpness Witnesses (`Examples.lean`)**: constructs concrete witnesses on `ℂ` and `ℂ × ℂ`, including strict inclusion `c₀(ℂ) < AAP(ℕ, ℂ)`, a non-power-bounded Jordan block operator satisfying Theorem 2.1, sharpness of `σ(B) ∩ Γ ⊆ {1}` via `-I`, and an `AAP(ℕ, ℂ) \ c₀(ℂ)` orbit witnessing Theorem 3.5.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_0811_0544/QuotientShift.lean` | Section 1 (Eqs. (1.1)–(1.2)), Section 3 (Condition H) | `c0Submodule`, `shiftOp`, `rightShiftOp`, `ConditionH`, `shiftQuot`, `shiftQuotEquiv`, `spectrum_shiftQuot_subset_sphere`, `norm_resolvent_shiftQuot_le`, `liftQuot`, `spectrum_liftQuot_subset`, `IsDifferenceSol` |
| `Papers/arxiv_0811_0544/IsolatedSingularity.lean` | Section 2.1 (Lemmas 2.2–2.3, Definition 2.4) | `IsRegularPoint`, `orbitSpectrum`, `resolventExt`, `TendstoRay`, `isolated_singularity_pole_order_le_one`, `removable_singularity_of_tendstoRay` |
| `Papers/arxiv_0811_0544/IndividualOrbits.lean` | Section 2.1 (Lemma 2.5, Theorem 2.1) | `resolvent_shiftQuot_eq_resolvent_liftQuot`, `orbitSpectrum_subset_spectrum_inter_sphere`, `shift_sub_self_mem_of_spectrum_inter_sphere_subset_one`, `tendsto_sub_atTop_nhds_zero_of_spectrum_inter_sphere_subset_one` |
| `Papers/arxiv_0811_0544/CyclicShiftSubspace.lean` | Section 2.2 (Lemma 2.7) | `cyclicShiftSubspace`, `restrictedShiftQuot`, `restrictedShiftQuotEquiv`, `orbitSpectrum_eq_empty_iff`, `orbitSpectrum_eq_spectrum_restrictedShiftQuot` |
| `Papers/arxiv_0811_0544/TauberianStability.lean` | Section 2.2 (Theorem 2.8, Remark 2.9, Theorem 2.10) | `exists_eigenvector_of_isolated_orbitSpectrumQuot`, `mem_of_countable_orbitSpectrum`, `tendsto_atTop_nhds_zero_of_countable_orbitSpectrum`, `shift_sub_self_mem_of_spectrum_inter_sphere_subset_one_via_tauberian`, `mem_of_countable_spectrum_inter_sphere`, `tendsto_atTop_nhds_zero_of_countable_spectrum_inter_sphere` |
| `Papers/arxiv_0811_0544/AlmostPeriodicSequences.lean` | Section 3 (`AP(ℤ, X)`, `AP(ℕ, X)`, `AAP(ℕ, X)`) | `apSubmoduleZ`, `apSubmoduleNat`, `norm_restrictZToNat_eq`, `aapSubmodule`, `isClosed_aapSubmodule`, `conditionH_aapSubmodule` |
| `Papers/arxiv_0811_0544/Discussion.lean` | Section 3 (Theorems 3.1–3.2, Corollary 3.3, Remark 3.4, Theorems 3.5–3.7) | `IsPowerBounded`, `tendsto_pow_sub_atTop_nhds_zero`, `tendsto_pow_sub_apply_atTop_nhds_zero`, `tendsto_pow_apply_atTop_nhds_zero_of_countable_spectrum`, `residualSpectrum`, `tendsto_pow_apply_atTop_nhds_zero_of_disjoint_residualSpectrum`, `shift_sub_self_mem_aapSubmodule_of_spectrum_inter_sphere_subset_one`, `mem_aapSubmodule_of_countable_orbitSpectrum`, `mem_aapSubmodule_of_countable_spectrum_inter_sphere` |
| `Papers/arxiv_0811_0544/Examples.lean` | Non-vacuity & sharpness witnesses | `c0Submodule_lt_aapSubmodule_complex`, `jordanBlockOp`, `not_isPowerBounded_jordanBlockOp`, `jordanBlockOp_bounded_orbit_tendsto_sub`, `sharpness_negId_not_tendsto_sub`, `aap_forced_orbit_witness` |
| `Papers/arxiv_0811_0544.lean` | Top-level umbrella export | Re-exports all modules above |

## Formalization Notes

- **Sequence indexing**: Sequences in `l^∞(X)` are indexed by Lean's 0-based `ℕ` rather than `{1, 2, ...}`; the two indexings are isometrically isomorphic under the shift, leaving all asymptotic and spectral statements unchanged.
- **Residual spectrum convention (Remark 3.4)**: Following the semigroup-theory convention used in the proof of Remark 3.4, `residualSpectrum B` is defined as `{z ∈ spectrum ℂ B | ¬ DenseRange (z • id - B)}` (the compression spectrum, i.e., points where `z I - B` does not have dense range), ensuring that `Rσ(B) ∩ Γ = ∅` implies `DenseRange (ξ₀ I - B)` for every `ξ₀ ∈ σ(B) ∩ Γ`.

## Source & Attribution

- **Title**: *Asymptotic Behavior of Individual Orbits of Discrete Systems*
- **Author(s)**: Nguyen Van Minh
- **Copyright**: Copyright © 2008 Nguyen Van Minh (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0811.0544 (`arXiv:0811.0544v4`); arXiv math.DS (2008)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
