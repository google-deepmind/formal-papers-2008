# Lean 4 Formalization of *Electrodynamic spherical harmonic* (`arXiv:0803.4093v1`)

## Formalization Notes

The notes below record three mathematical and indexing discrepancies identified in the compiled LaTeX
source (`main.tex`, `arXiv:0803.4093v1`), together with compiling
counterexamples and the corresponding repaired formalizations in `Papers.arxiv_0803_4093`.

### 1. Missing Factor $\mathrm{i}$ in Ladder Operators $L_\pm$ (Section 3.2, lines 263–273)

- **Compiled claim**: Line 263 defines $L_\pm = L_x \pm L_y$ (omitting $\mathrm{i}$ before $L_y$)
  and immediately states:
  $$\frac{\partial}{\partial \theta} = \frac{1}{2}\left(\mathrm{e}^{-\mathrm{i}\varphi} L_+ -
  \mathrm{e}^{\mathrm{i}\varphi} L_-\right), \qquad L_+ Y_{lm} = \sqrt{(l-m)(l+m+1)}\, Y_{l,m+1}.$$
- **Why the literal formula fails**: Expanding $\partial_\theta$ in Cartesian coordinates along
  $\mathbf{e}_\theta = (\cos\theta\cos\varphi, \cos\theta\sin\varphi, -\sin\theta)$ yields
  $\frac{1}{2}(\mathrm{e}^{-\mathrm{i}\varphi}(L_x + \mathrm{i} L_y) -
  \mathrm{e}^{\mathrm{i}\varphi}(L_x - \mathrm{i} L_y))$. Without the factor $\mathrm{i}$ before
  $L_y$, the $\mathrm{e}^{\mp\mathrm{i}\varphi}$ linear combinations fail to reproduce
  $\partial_\theta$ and do not shift the azimuthal eigenvalue $m$ by $\pm 1$.
- **Counterexamples**:
  - `Papers.arxiv_0803_4093.deriv_theta_ne_half_naive_ladder` in
    `Papers/arxiv-0803.4093/AngularMomentum.lean` evaluates $f(\mathbf{x}) = x_2$ at
    $(r, \theta, \varphi) = (1, \pi/2, 0)$, where $\partial_\theta f = -1$ whereas
    $\frac{1}{2}((L_x + L_y) f - (L_x - L_y) f) = \mathrm{i} \neq -1$.
  - `Papers.arxiv_0803_4093.naiveAngMomPlus_scalarHarmonic3D_one_zero_ne` in
    `Papers/arxiv-0803.4093/SphericalHarmonics.lean` proves that
    $(L_x + L_y) Y_{10} \neq \sqrt{2}\, Y_{11}$ at $(r, \theta, \varphi) = (1, \pi/2, 0)$.
- **Formalization**: `angMomPlus` and `angMomMinus` implement $L_\pm = L_x \pm \mathrm{i} L_y$, under
  which `deriv_theta_eq_half_ladder`, `angMomPlus_scalarHarmonic3D`,
  `angMomMinus_scalarHarmonic3D`, `electrodynamicHarmonic_eq_ladder`, and
  `electrodynamicHarmonic_eq_scalarHarmonics` hold unconditionally.

### 2. Unprimed Bra Index in Orthonormalization Identity (Section 3.1, Eq. (14), line 229)

- **Compiled claim**: Immediately after computing $F_{l'm'}^+ F_{lm}$ in Eq. (13) (line
  218), Eq. (14) (lines 229–231) writes:
  $$\int_0^\pi \int_0^{2\pi} F_{lm}^+(\theta, \varphi) F_{lm}(\theta, \varphi) \sin\theta\,
  \mathrm{d}\theta\, \mathrm{d}\varphi = \mathbf{1}\, \delta_{l'l} \delta_{m'm}.$$
- **Why the literal formula fails**: The left-hand side omits the primes on $F_{lm}^+$, so for
  $(l, m) = (1, 0)$ and $(l', m') = (1, 1)$ the integral evaluates to $\mathbf{1}$ while the
  right-hand side evaluates to $\mathbf{1}\,\delta_{1,1}\delta_{1,0} = 0$.
- **Counterexample**: `Papers.arxiv_0803_4093.orthog_electrodynamicHarmonic_diag_ne_offDiag` in
  `Papers/arxiv-0803.4093/ElectrodynamicHarmonic.lean` proves that the diagonal integral for
  $(l, m) = (1, 0)$ is not equal to `if ((1, 1) = (1, 0)) then 1 else 0`.
- **Formalization**: `orthog_inSphericalFrame_electrodynamicHarmonic` and
  `orthog_electrodynamicHarmonicSpherical` integrate $(F_{l'm'}^{\mathrm{sph}})^+
  F_{lm}^{\mathrm{sph}}$, matching Eq. (13).

### 3. $l = 0$ Summand and $(l, m)$-Dependence of Amplitudes in General Solution and Mode Extraction (Section 5, Eqs. (43)–(44), lines 518–541)

- **Compiled claim**: Equation (43) (lines 518–525) starts the multipole series at
  $l = 0$ with radial amplitude vectors $\mathbf{c}_{1,2}^l$ indexed only by $l$, and Equation
  (44) (lines 533–541) states mode extraction for $V^l(r)(\eta_1^l \mathbf{c}_1^l + \eta_2^l
  \mathbf{c}_2^l, \zeta_1^l \mathbf{c}_1^l + \zeta_2^l \mathbf{c}_2^l)$ without restricting to
  $l \ge 1$ (even though lines 557–559 write $a_E(l, m)$ and $a_M(l, m)$ depending on $(l, m)$).
- **Why the literal formula fails**: At $l = 0$, $Y_{00}$ is constant so $\mathbf{X}_{00} = 0$ and
  the longitudinal lift factor $\sqrt{l(l+1)} = 0$, causing the entire 3D $l = 0$ partial wave
  `(partialWaveH 0 m, partialWaveE 0 m)` to vanish identically (`partialWave_zero_eq_zero`). Thus
  the mode-extraction integral for $(l, m) = (0, 0)$ is identically $0$, whereas $V^0(r) W^0(r)$
  retains nonzero transverse components whenever $f_1(r) \mathbf{c}_{1\theta} \neq 0$ (no
  electromagnetic monopole mode exists). In addition, distinct azimuthal modes $m \in [-l, l]$
  carry independent constant spherical-frame amplitudes $\mathbf{c}_{1,2}^{\mathrm{sph}}(l, m)$.
- **Counterexample**: `Papers.arxiv_0803_4093.mode_extraction_zero_ne_radialPartialWave` in
  `Papers/arxiv-0803.4093/MultipoleExpansion.lean` proves for $l = 0$, $m = 0$,
  $f_1(r) = j_0(r)$, and $\mathbf{c}_1^{\mathrm{sph}} = (0, 1, 0)$ at $r = 1$ that the left-hand
  side integral vanishes while the right-hand side `radialPartialWave` has $\theta$-component
  $\sin(1) \neq 0$.
- **Formalization**: `generalMaxwellSuperpositionH` and `generalMaxwellSuperpositionE` index amplitudes by
  `(l, m)` in the spherical frame, and the mode-extraction theorems
  `mode_extraction_superpositionH`, `mode_extraction_superpositionE`, and
  `mode_extraction_radialPartialWave` include the exact non-monopole hypothesis `1 ≤ l` (and
  `|m| ≤ l`, `l ≤ Lmax`).

## Source & Attribution

- **Title**: *Electrodynamic spherical harmonic*
- **Author(s)**: Andrey Novitsky
- **Copyright**: Copyright © 2008 Andrey Novitsky (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0803.4093 (`arXiv:0803.4093v1`); arXiv math-ph (2008)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the tensor identities, spherical harmonic constructions, radial ODE
reductions, separation-of-variables equivalences, and multipole decompositions in Andrey
Novitsky's *Electrodynamic spherical harmonic* (`arXiv:0803.4093v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `PaperLib`, `TauCeti`, and
`Mathlib` carriers. For the general partial-wave expansion (Eq. (43), written formally as
$\sum_{l=0}^\infty$ in Section 5) and orthonormal mode extraction (Eq. (44)), the formalization
treats arbitrary finite truncations `Lmax : ℕ` (without infinite-series convergence proofs or an
$L^2(\mathbb{S}^2)$-completeness theorem for arbitrary solutions of Maxwell's equations). Three
mathematical and indexing discrepancies in the source preprint are documented with compiling
counterexamples and amended theorems in `## Formalization Notes`.

## Module Structure & Source Correspondence

- **`Papers/arxiv-0803.4093.lean`**: Root module re-exporting the formalization.
- **`Papers/arxiv-0803.4093/AngularMomentum.lean`** (Sections 2 & 3.2, unnumbered projection
  decomposition at lines 93–98, Eqs. (1)–(4), (15)):
  - `radialProjector`, `tangentialProjector`, `radialProjector_add_tangentialProjector`,
    `tangentialUnitProjector_eq_neg_sq_cross`, `crossProductMatrix_colatUnitRadial_eq_dyads`.
  - `orbitalAngMomOp`, `orbitalAngMomSq`, `orbitalAngMomDiv`, `orbitalAngMomCross`,
    `grad3DC_eq_radial_sub_cross_angMom`, `laplacian3DC_eq_radial_sub_angMomSq`,
    `dot_orbitalAngMomOp_eq_zero`, `orbitalAngMomDiv_radial_eq_zero`,
    `orbitalAngMomSq_comp_comm`, `orbitalAngMomCross_eq_I_smul`.
  - `orbitalAngMomOp_eq_angMomSpherical`, `angMomPlus`, `angMomMinus`,
    `deriv_phi_eq_I_mul_orbitalAngMomZ`, `deriv_theta_eq_half_ladder`, and formalization note counterexample
    `deriv_theta_ne_half_naive_ladder`.
- **`Papers/arxiv-0803.4093/SphericalHarmonics.lean`** (Sections 2 & 3.2, Eqs. (5)–(11), (17)):
  - `scalarSphericalHarmonic`, `scalarHarmonic3D`, `orbitalAngMomSq_scalarHarmonic3D`,
    `orbitalAngMomZ_scalarHarmonic3D`, `angMomPlus_scalarHarmonic3D`,
    `angMomMinus_scalarHarmonic3D`, `naiveAngMomPlus_scalarHarmonic3D_one_zero_ne`,
    `orthog_scalarSphericalHarmonic`.
  - `vecSphericalHarmonic`, `vecHarmonic3D`, `orbitalAngMomSq_vecHarmonic3D`,
    `orthog_vecSphericalHarmonic`, `orthog_cross_vecSphericalHarmonic`,
    `orbitalAngMomDiv_vecHarmonic3D`, `orbitalAngMomDiv_radial_cross_vecHarmonic3D`.
- **`Papers/arxiv-0803.4093/ElectrodynamicHarmonic.lean`** (Section 3, Eqs. (12)–(14), (16), (18)–(23)):
  - `electrodynamicHarmonic`, `sphericalFrameMat`, `inSphericalFrame`,
    `electrodynamicHarmonicSpherical`, `electrodynamicHarmonic3D`.
  - `conjTranspose_electrodynamicHarmonic_mul`, `orthog_inSphericalFrame_electrodynamicHarmonic`,
    `orthog_electrodynamicHarmonicSpherical`, `orthog_electrodynamicHarmonicSpherical_mulVec`, and
    formalization note counterexample `orthog_electrodynamicHarmonic_diag_ne_offDiag`.
  - `electrodynamicHarmonic_eq_deriv`, `electrodynamicHarmonic_eq_ladder`,
    `electrodynamicHarmonic_eq_scalarHarmonics`, commutation with `radialUnitProjector`,
    `tangentialUnitProjector`, and `crossProductMatrix_radial`.
  - `trace_electrodynamicHarmonic`, `det_electrodynamicHarmonic`,
    `adjugate_electrodynamicHarmonic`, `trace_adjugate_electrodynamicHarmonic`,
    `trace_sq_electrodynamicHarmonic`, `generalizedElectrodynamicHarmonic`,
    `orthog_generalizedElectrodynamicHarmonic`, `trace_generalizedElectrodynamicHarmonic_neg_phi`.
- **`Papers/arxiv-0803.4093/RadialBessel.lean`** (Sections 4–5, Eqs. (34)–(42)):
  - `sphericalBesselNeg`, `riccatiBesselNeg`, `riccatiHankel2`,
    `wronskian_sphericalBesselJ_neg`, `wronskian_sphericalHankel1_hankel2`.
  - `IsRadialRiccatiSolution`, solutions for $j_l, j_{-l-1}, h_l^{(1)}, h_l^{(2)}$, and
    superposition.
  - `IsRadialMaxwellPair`, `radial_electric_comp_eq`, `radial_magnetic_comp_eq`,
    `IsTangentialEvolution`, `isTangentialEvolution_of_isRadialMaxwellPair`,
    `phi_pair_of_tangentialEvolution`, `isRadialRiccatiSolution_theta_of_tangentialEvolution`.
  - `etaTensor`, `zetaTensor`, `transverseWaveW`, `longitudinalLiftV`, `radialPartialWave`,
    `reconstruction_longitudinalLiftV_transverseWaveW`, `reconstruction_sphericalBessel`,
    `reconstruction_sphericalHankel`.
- **`Papers/arxiv-0803.4093/CurlSeparation.lean`** (Section 4, Eqs. (25)–(28), (30)):
  - `radialDerivVec`, `orbitalAngMomVec`, `curl3DC_eq_radial_angMom`,
    `orbitalAngMomOp_unitRadialNormal_dot`, `radialSphericalVec`, `separatedField3D`,
    `separatedField3D_sphericalPt`, `cross_radialDerivVec_separatedField3D_sphericalPt`.
- **`Papers/arxiv-0803.4093/MaxwellSeparation.lean`** (Section 4, Eqs. (24), (29), (31)–(34)):
  - `orbitalAngMomOp_dot_separatedField3D_sphericalPt`,
    `orbitalAngMomDiv_separatedField3D_sphericalPt`, `curl3DC_separatedField3D`,
    `curl3DC_separatedField3D_sphericalPt`.
  - `SatisfiesIsotropicMonochromaticMaxwell`, bridges to
    `Electromagnetism.SatisfiesComplexMaxwellEquations` and
    `Electromagnetism.SatisfiesFreeSpaceMaxwell`, and the bidirectional equivalence
    `separatedField3D_satisfiesMaxwell_iff_isRadialMaxwellPair`.
- **`Papers/arxiv-0803.4093/PartialWaves.lean`** (Sections 4–5, Eq. (43)):
  - `partialWaveH`, `partialWaveE`, `partialWave_zero_eq_zero`,
    `partialWave_satisfiesIsotropicMonochromaticMaxwell`, `generalMaxwellSuperpositionH`,
    `generalMaxwellSuperpositionE`, `besselSuperposition_satisfiesComplexMaxwellEquations`,
    `hankelSuperposition_satisfiesComplexMaxwellEquations`.
- **`Papers/arxiv-0803.4093/MultipoleExpansion.lean`** (Section 5, Eq. (44) and multipoles):
  - `mode_extraction_superpositionH`, `mode_extraction_superpositionE`,
    `mode_extraction_radialPartialWave`, `mode_extraction_zero_ne_radialPartialWave`.
  - `partialWave_c1_zero`, `partialWave_c2_zero`, `electricMultipoleAmp`,
    `magneticMultipoleAmp`, `partialWave_multipole_decomposition`, and non-vacuity witness
    `exists_nontrivial_multipole_freeSpaceMaxwell`.
